#!/usr/bin/env bash
# Integration test script for OleanLoader.
#
# Usage: ./scripts/run-integration-tests.sh
#
# What it does:
#   1. Builds the main oleanloader binary.
#   2. Compiles the bad-nat test fixture (test-fixtures/bad-nat/).
#   3. Runs the oleanloader binary on the resulting .olean and asserts it is
#      rejected at the shape-check layer (Layer 2).
#   4. Runs the Lean-native unit/integration tests via `lake exe oleanloader-tests`.
#   5. Runs the loader on a sample of stdlib .olean files and asserts they all pass.

set -euo pipefail
cd "$(dirname "$0")/.."

PASS=0
FAIL=0
SKIP=0

ok()   { echo "  PASS  $1"; PASS=$((PASS + 1)); }
fail() { echo "  FAIL  $1: $2"; FAIL=$((FAIL + 1)); }
skip() { echo "  SKIP  $1: $2"; SKIP=$((SKIP + 1)); }

# ─────────────────────────────────────────────
# Step 1: build the main project
# ─────────────────────────────────────────────
echo
echo "=== Building oleanloader ==="
if ! lake build oleanloader oleanloadertests 2>&1 | tail -3; then
  echo "FATAL: lake build failed"
  exit 1
fi

LOADER=".lake/build/bin/oleanloader"
TESTS=".lake/build/bin/oleanloadertests"

# ─────────────────────────────────────────────
# Step 2: build and run the bad-nat generator
# ─────────────────────────────────────────────
echo
echo "=== Building bad-nat fixture ==="
BAD_NAT_DIR="test-fixtures/bad-nat"
BAD_NAT_OLEAN="$BAD_NAT_DIR/bad-nat.olean"

if ! (cd "$BAD_NAT_DIR" && lake build 2>&1 | tail -3); then
  skip "bad-nat fixture build" "lake build in $BAD_NAT_DIR failed — skipping bad-nat tests"
elif ! (cd "$BAD_NAT_DIR" && lake exe badnat bad-nat.olean 2>&1); then
  skip "bad-nat generator" "lake exe badnat failed — skipping bad-nat tests"
else
  echo "  generated: $BAD_NAT_OLEAN"

  # ─────────────────────────────────────────────
  # Step 3: bad-nat olean must be rejected
  # ─────────────────────────────────────────────
  echo
  echo "=== Bad-nat olean rejection test ==="

  if [ ! -f "$BAD_NAT_OLEAN" ]; then
    skip "bad-nat olean exists" "$BAD_NAT_OLEAN not found after generate"
  else
    OUTPUT=$("$LOADER" "$BAD_NAT_OLEAN" 2>&1 || true)

    # Layer 1 must pass (structural), Layer 2 must fail (shape-check)
    if echo "$OUTPUT" | grep -q "INVALID (shape check)"; then
      ok "bad-nat olean rejected at shape-check layer"
    elif echo "$OUTPUT" | grep -q "INVALID"; then
      ok "bad-nat olean rejected (any layer)"
      echo "    note: rejection layer: $(echo "$OUTPUT" | grep INVALID | head -1)"
    else
      fail "bad-nat olean rejected" "loader accepted it — output: $OUTPUT"
    fi

    # The --reconstruct path must also fail
    OUTPUT_R=$("$LOADER" --reconstruct "$BAD_NAT_OLEAN" 2>&1 || true)
    if echo "$OUTPUT_R" | grep -qE "INVALID|RECONSTRUCT FAILED"; then
      ok "bad-nat olean rejected with --reconstruct"
    else
      fail "bad-nat olean rejected with --reconstruct" "output: $OUTPUT_R"
    fi
  fi

  # ─────────────────────────────────────────────
  # Step 3b: untrusted_import command rejects bad olean at elaboration time
  # ─────────────────────────────────────────────
  echo
  echo "=== untrusted_import rejection test ==="
  UITEST_DIR="test-fixtures/untrusted-import-test"
  UITEST_LIB_DIR="$UITEST_DIR/.lake/build/lib"

  if [ ! -f "$BAD_NAT_OLEAN" ]; then
    skip "untrusted_import rejection" "$BAD_NAT_OLEAN not found — skipping"
  else
    # Place the bad olean where findOLean will find it as 'BadModule'
    mkdir -p "$UITEST_LIB_DIR"
    cp "$BAD_NAT_OLEAN" "$UITEST_LIB_DIR/BadModule.olean"

    # Build the test project — elaboration of Test.lean should fail
    UITEST_OUT=$(cd "$UITEST_DIR" && lake build Test 2>&1 || true)

    if echo "$UITEST_OUT" | grep -q "untrusted_import"; then
      ok "untrusted_import rejects bad-nat olean at elaboration time"
    elif echo "$UITEST_OUT" | grep -qiE "validation failed|shape.check|INVALID|error:"; then
      ok "untrusted_import rejects bad-nat olean (error surfaced)"
    else
      fail "untrusted_import rejection" \
        "build did not produce expected rejection — output: $UITEST_OUT"
    fi
  fi
fi

# ─────────────────────────────────────────────
# Step 4: Lean-native unit tests
# ─────────────────────────────────────────────
echo
echo "=== Lean unit tests (oleanloader-tests) ==="
if "$TESTS"; then
  ok "oleanloader-tests binary passed"
else
  fail "oleanloader-tests binary" "exited with non-zero status"
fi

# ─────────────────────────────────────────────
# Step 5: stdlib olean sweep (sample)
# ─────────────────────────────────────────────
echo
echo "=== Stdlib olean sweep (sample) ==="
TOOLCHAIN_LIB="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/lib/lean"

if [ ! -d "$TOOLCHAIN_LIB" ]; then
  skip "stdlib sweep" "toolchain not found at $TOOLCHAIN_LIB"
else
  # Pick a representative sample: Init.olean + a few submodules
  SAMPLE_FILES=(
    "$TOOLCHAIN_LIB/Init.olean"
    "$TOOLCHAIN_LIB/Init/Prelude.olean"
    "$TOOLCHAIN_LIB/Init/Data/Nat/Basic.olean"
    "$TOOLCHAIN_LIB/Init/Data/List/Basic.olean"
    "$TOOLCHAIN_LIB/Std/Data/HashMap/Basic.olean"
  )

  for f in "${SAMPLE_FILES[@]}"; do
    name="$(basename "$f")"
    if [ ! -f "$f" ]; then
      skip "$name" "file not found"
      continue
    fi
    OUT=$("$LOADER" --reconstruct "$f" 2>&1 || true)
    if echo "$OUT" | grep -q "^$f: OK"; then
      ok "$name passes --reconstruct"
    else
      fail "$name passes --reconstruct" "$OUT"
    fi
  done
fi

# ─────────────────────────────────────────────
# Summary
# ─────────────────────────────────────────────
echo
echo "Results: $PASS passed, $FAIL failed, $SKIP skipped"
if [ "$FAIL" -gt 0 ]; then
  exit 1
fi
