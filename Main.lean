import OleanLoader

/-!
CLI entry point for the `.olean` validator/reconstructor.
Supports `--stats`, `--no-shape-check`, and `--reconstruct` flags.
-/

open OleanLoader in
/-- Print a summary of object tag distribution and scalar/pointer counts for a validated file. -/
def printStats (map : OffsetMap) : IO Unit := do
  let mut tagCounts : Std.HashMap UInt8 Nat := {}
  let mut totalPtrs : Nat := 0
  let mut totalScalarBytes : Nat := 0
  for (_, info) in map.entries do
    tagCounts := tagCounts.alter info.header.tag fun
      | some n => some (n + 1)
      | none => some 1
    totalPtrs := totalPtrs + info.ptrFields
    if info.header.tag <= maxCtorTag then
      let scalarBytes := info.size - 8 - 8 * info.ptrFields
      totalScalarBytes := totalScalarBytes + scalarBytes
  IO.println s!"  Objects: {map.entries.size}"
  IO.println s!"  Total pointer fields: {totalPtrs}"
  IO.println s!"  Total scalar bytes (ctors): {totalScalarBytes}"
  IO.println "  Objects by tag:"
  let tagNames : Array (UInt8 × String) := #[
    (arrayTag, "Array"),
    (structArrayTag, "StructArray"),
    (sarrayTag, "ScalarArray"),
    (stringTag, "String"),
    (mpzTag, "MPZ"),
    (thunkTag, "Thunk"),
    (taskTag, "Task"),
    (refTag, "Ref"),
    (promiseTag, "Promise")
  ]
  for (tag, count) in tagCounts do
    let name := tagNames.findSome? fun (t, n) => if t == tag then some n else none
    let tagStr := match name with
      | some n => n
      | none => if tag.toNat <= 243 then s!"Ctor({tag})" else s!"Tag({tag})"
    IO.println s!"    {tagStr}: {count}"

/-- CLI entry point: validate and optionally reconstruct `.olean` files.
    Flags: `--stats`, `--no-shape-check`, `--reconstruct`. -/
def main (args : List String) : IO UInt32 := do
  let showStats := args.contains "--stats"
  let noShapeCheck := args.contains "--no-shape-check"
  let doReconstruct := args.contains "--reconstruct"
  let doForwardReconstruct := args.contains "--forward-reconstruct"
  let listConstants := args.contains "--list-constants"
  let doReconstruct := doReconstruct || listConstants || doForwardReconstruct
  let files := args.filter fun a => !a.startsWith "--"

  if files.isEmpty then
    IO.eprintln "Usage: oleanloader <file.olean> [--stats] [--no-shape-check] [--reconstruct] [--list-constants]"
    return 2

  let mut exitCode : UInt32 := 0
  for file in files do
    IO.print s!"{file}: "
    let data ← IO.FS.readBinFile file
    match OleanLoader.parseHeader data with
    | .error e =>
      IO.println s!"INVALID (header): {e}"
      exitCode := 1
      continue
    | .ok header =>
      match OleanLoader.validateStructural data header with
      | .error e =>
        IO.println s!"INVALID (structural): {e}"
        exitCode := 1
        continue
      | .ok map =>
        if noShapeCheck && !doReconstruct then
          IO.println s!"OK (structural only, {map.entries.size} objects)"
          if showStats then printStats map
          continue
        let baseAddr := header.baseAddr.toNat
        let tcState : OleanLoader.ShapeCheckState := { map }
        let tcResult := (OleanLoader.ShapeChecker.validateModuleData data map.rootOffset baseAddr).run tcState
        match tcResult.1 with
        | .error e =>
          IO.println s!"INVALID (shape check): {e}"
          exitCode := 1
        | .ok () =>
          if !doReconstruct then
            IO.println s!"OK ({map.entries.size} objects)"
            if showStats then printStats map
          else
            -- Reconstruction
            let reconResult :=
              if doForwardReconstruct then
                OleanLoader.ForwardReconstruct.forwardReconstructModule data map baseAddr
              else
                OleanLoader.Reconstruct.reconstructModule data map baseAddr
            match reconResult with
            | .error e =>
              IO.println s!"RECONSTRUCT FAILED: {e}"
              exitCode := 1
            | .ok (imports, constMap, constOrder) =>
              IO.println s!"OK (reconstructed {constMap.size} constants, {imports.size} imports)"
              if showStats then
                printStats map
                IO.println s!"  Constants by kind:"
                let mut counts : Std.HashMap String Nat := {}
                for (_, ci) in constMap do
                  let kind := match ci with
                    | .axiomInfo _ => "axiom"
                    | .defnInfo _ => "def"
                    | .thmInfo _ => "theorem"
                    | .opaqueInfo _ => "opaque"
                    | .quotInfo _ => "quot"
                    | .inductInfo _ => "inductive"
                    | .ctorInfo _ => "constructor"
                    | .recInfo _ => "recursor"
                  counts := counts.alter kind fun
                    | some n => some (n + 1)
                    | none => some 1
                for (kind, count) in counts do
                  IO.println s!"    {kind}: {count}"
              -- Print first few constant names as a sanity check
              IO.println s!"  First constants: {constOrder.toList.take 5}"
              if listConstants then
                for name in constOrder do
                  IO.println s!"  CONST: {name}"
  return exitCode
