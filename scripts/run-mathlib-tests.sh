#!/usr/bin/env bash
# Mathlib integration test for OleanLoader.
#
# Usage: ./scripts/run-mathlib-tests.sh
#
# What it does:
#   1. Builds the main oleanloader project (needed as a local dependency).
#   2. Sets up the Mathlib test fixture (lake update + lake exe cache get).
#   3. Builds and runs the mathlib-test executable, which:
#      a. Imports all of Mathlib via the native Lean API.
#      b. Reconstructs every module's .olean via OleanLoader.
#      c. Compares type, value, and levelParams for Real.exp, Nat.add, PowerSeries.
#
# First run downloads ~5 GB of Mathlib olean cache.

set -euo pipefail
cd "$(dirname "$0")/.."

MATHLIB_DIR="test-fixtures/mathlib"

# ─────────────────────────────────────────────
# Step 1: Ensure Mathlib oleans are available
# ─────────────────────────────────────────────
echo
echo "=== Setting up Mathlib test fixture ==="

if [ -d "$MATHLIB_DIR/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]; then
  echo "  Mathlib oleans already cached -- skipping download."
else
  echo "  Running lake update..."
  (cd "$MATHLIB_DIR" && lake update 2>&1 | tail -5)

  echo "  Downloading Mathlib olean cache (this may take a while)..."
  (cd "$MATHLIB_DIR" && lake exe cache get 2>&1 | tail -10)
fi

# Verify oleans exist
if [ ! -d "$MATHLIB_DIR/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]; then
  echo "FATAL: Mathlib oleans not found after setup."
  echo "  Expected: $MATHLIB_DIR/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib"
  exit 1
fi
echo "  Mathlib oleans: OK"

# ─────────────────────────────────────────────
# Step 2: Build and run the test
# ─────────────────────────────────────────────
echo
echo "=== Building mathlib-test ==="
(cd "$MATHLIB_DIR" && lake build mathlib-test 2>&1 | tail -5)

echo
echo "=== Running mathlib-test ==="
(cd "$MATHLIB_DIR" && lake exe mathlib-test)
EXIT=$?

echo
if [ "$EXIT" -eq 0 ]; then
  echo "Mathlib integration test: PASSED"
else
  echo "Mathlib integration test: FAILED (exit code $EXIT)"
fi
exit $EXIT
