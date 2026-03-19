import OleanLoader

/-!
Mathlib integration test for OleanLoader reconstruction.

Builds two views of the Mathlib environment:
1. **Native**: via `Lean.importModules` (the standard Lean API)
2. **Reconstructed**: via `OleanLoader.ReconEnvironment.loadFromNativeEnv`

Then compares `type`, `value`, and `levelParams` for a set of target constants
(`Real.exp`, `Nat.add`, `PowerSeries`).
-/

open Lean in

/-- Human-readable kind for a `ConstantInfo`. -/
def constKind (ci : ConstantInfo) : String := match ci with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

open Lean in

/-- Strip all `mdata` nodes from an `Expr`, leaving only the structural content.
    Our reconstructor currently drops `MData` entries (using `{}`), while the native
    loader preserves them (e.g. `borrowed:1`). This lets us compare the structural
    content without false mismatches from metadata differences. -/
partial def stripMData : Expr → Expr
  | .mdata _ e       => stripMData e
  | .app f a         => .app (stripMData f) (stripMData a)
  | .lam n t b bi    => .lam n (stripMData t) (stripMData b) bi
  | .forallE n t b bi => .forallE n (stripMData t) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj s i e      => .proj s i (stripMData e)
  | e                => e

open Lean in

/-- Compare two `ConstantInfo` values field-by-field.
    Returns a list of mismatch descriptions (empty = all match).
    Note: MData is stripped before comparison since our reconstructor
    currently drops MData entries (a known, documented limitation). -/
def compareConstants (native recon : ConstantInfo) : List String := Id.run do
  let mut mismatches : List String := []
  if constKind native != constKind recon then
    mismatches := mismatches ++ [s!"kind: native={constKind native}, recon={constKind recon}"]
  if native.levelParams != recon.levelParams then
    mismatches := mismatches ++ [s!"levelParams: native={native.levelParams}, recon={recon.levelParams}"]
  if stripMData native.type != stripMData recon.type then
    mismatches := mismatches ++ [s!"type: MISMATCH\n      native: {native.type}\n      recon:  {recon.type}"]
  match native.value?, recon.value? with
  | some nv, some rv =>
    if stripMData nv != stripMData rv then
      mismatches := mismatches ++ [s!"value: MISMATCH\n      native: {nv}\n      recon:  {rv}"]
  | none, none => pure ()
  | some _, none =>
    mismatches := mismatches ++ ["value: native has value, reconstructed does not"]
  | none, some _ =>
    mismatches := mismatches ++ ["value: reconstructed has value, native does not"]
  return mismatches

open Lean in
open OleanLoader in

def main : IO UInt32 := do
  initSearchPath (← findSysroot)

  -- ────────────────────────────────────────────
  -- Part 1: native import of Mathlib
  -- ────────────────────────────────────────────
  IO.println "=== Part 1: Importing Mathlib via native Lean API ==="
  let nativeEnv ← importModules #[{ module := `Mathlib }] {}
  let nModules := nativeEnv.header.moduleNames.size
  IO.println s!"  {nativeEnv.constants.toList.length} constants across {nModules} modules"

  -- ────────────────────────────────────────────
  -- Part 2: reconstruct all modules via OleanLoader
  -- ────────────────────────────────────────────
  IO.println "\n=== Part 2: Reconstructing all modules via ReconEnvironment ==="
  let result ← ReconEnvironment.loadFromNativeEnv nativeEnv
  let reconEnv := result.env
  IO.println s!"  Done: {reconEnv.numModules} modules loaded, {result.errors.size} failed"
  IO.println s!"  Reconstructed: {reconEnv.numConstants} constants"

  if result.errors.size > 0 then
    for (modName, e) in result.errors.toList.take 20 do
      IO.eprintln s!"  FAIL: {modName}: {e}"

  -- ────────────────────────────────────────────
  -- Part 3: compare target constants
  -- ────────────────────────────────────────────
  IO.println "\n=== Part 3: Comparing target constants ==="
  let targets : Array Name := #[`Real.exp, `Nat.add, `PowerSeries]
  let mut allPassed := true

  for name in targets do
    IO.println s!"\n--- {name} ---"
    let some nativeConst := nativeEnv.constants.find? name | do
      IO.println s!"  FAIL: not found in native environment"
      allPassed := false
      continue
    IO.println s!"  native:        {constKind nativeConst}"

    if let some modName := reconEnv.getModuleFor? name then
      IO.println s!"  defined in:    {modName}"

    let some reconConst := reconEnv.findConstant? name | do
      IO.println s!"  FAIL: not found in reconstructed environment"
      allPassed := false
      continue
    IO.println s!"  reconstructed: {constKind reconConst}"

    let mismatches := compareConstants nativeConst reconConst
    if mismatches.isEmpty then
      IO.println s!"  type:          MATCH"
      IO.println s!"  levelParams:   MATCH"
      if nativeConst.value?.isSome then
        IO.println s!"  value:         MATCH"
      else
        IO.println s!"  value:         (none -- expected for {constKind nativeConst})"
    else
      for m in mismatches do
        IO.println s!"  MISMATCH: {m}"
      allPassed := false

  -- ────────────────────────────────────────────
  -- Part 4: kernel-check reconstructed constants
  -- ────────────────────────────────────────────
  IO.println "\n=== Part 4: Kernel-checking a reconstructed module ==="

  -- Pick a single module to kernel-check: the one defining Real.exp.
  -- We reconstruct its constants, then build a base environment from its
  -- imports (not the full native env, which already contains these constants).
  let targetModName := `Mathlib.Analysis.SpecialFunctions.ExpDeriv
  IO.println s!"  Target module: {targetModName}"
  let targetPath ← Lean.findOLean targetModName
  match ← ReconEnvironment.reconstructFromFile targetPath targetModName with
  | .error e =>
    IO.println s!"  FAIL: could not reconstruct {targetModName}: {e}"
    allPassed := false
  | .ok modResult =>
    IO.println s!"  Reconstructed {modResult.constants.size} constants from {targetModName}"
    IO.println s!"  Module imports: {modResult.imports.map (·.module)}"
    -- Build a base environment from this module's imports.
    -- This gives us all dependencies without the module's own constants.
    IO.println "  Building base environment from imports..."
    let baseEnv ← importModules modResult.imports {}
    IO.println s!"  Base env: {baseEnv.constants.toList.length} constants"
    -- Replay the reconstructed constants through the Lean kernel.
    try
      let kernelEnv ← baseEnv.replay modResult.constants
      let kernelCount := kernelEnv.constants.toList.length
      IO.println s!"  Kernel accepted all constants (env now has {kernelCount} constants)"
    catch e =>
      IO.println s!"  FAIL: kernel rejected constants: {e}"
      allPassed := false

  -- ────────────────────────────────────────────
  -- Summary
  -- ────────────────────────────────────────────
  IO.println "\n=== Summary ==="
  IO.println s!"  Modules: {reconEnv.numModules}/{nModules} reconstructed successfully"
  IO.println s!"  Constants in reconstructed env: {reconEnv.numConstants}"
  if allPassed && result.errors.size == 0 then
    IO.println "  RESULT: ALL PASSED"
    return 0
  else if allPassed then
    IO.println s!"  RESULT: target constants matched, but {result.errors.size} modules failed reconstruction"
    return 1
  else
    IO.println "  RESULT: FAILED -- target constant mismatches detected"
    return 1
