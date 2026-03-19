import Std
import OleanLoader.Error
import OleanLoader.Util
import OleanLoader.Reader
import OleanLoader.Header
import OleanLoader.Object

/-!
Layer 1: single forward-pass structural validation of the compacted object region.
Scans every object header, validates sizes and pointer references, and builds an
`OffsetMap` mapping file offsets to `ObjectInfo` for use by the type-aware validator.
-/

namespace OleanLoader

/-- Result of Layer 1 structural validation: maps file offsets to validated `ObjectInfo`,
    plus the resolved root pointer offset. -/
structure OffsetMap where
  entries    : Std.HashMap Nat ObjectInfo
  rootOffset : Nat


/-- Single forward pass through the compacted region.
    Validates all object headers, sizes, and pointer references.
    Returns an OffsetMap for use by the type-aware validator. -/
def validateStructural (data : ByteArray) (header : OleanHeader) : Except OleanError OffsetMap := do
  let fileSize := data.size
  if fileSize < headerSize + 8 then
    throw (.boundsError headerSize 8 (fileSize - headerSize))

  let baseAddr := header.baseAddr.toNat
  let rootPtrRaw := readU64Raw data headerSize

  -- The objects start right after the root pointer slot
  let objectsStart := headerSize + 8
  let regionEnd := fileSize

  -- Use Reader monad for the scan
  let state : ReaderState := {
    data, pos := objectsStart, regionStart := objectsStart,
    regionEnd, baseAddr := header.baseAddr
  }

  let scanResult := (ExceptT.run (scan regionEnd baseAddr) |>.run state).1
  match scanResult with
  | .error e => .error e
  | .ok entries =>
    -- Resolve root pointer
    let rootOffset := resolveRootPtr rootPtrRaw baseAddr regionEnd
    match rootOffset with
    | .error e => .error e
    | .ok rootOff =>
      if !entries.contains rootOff then
        .error (.pointerError headerSize 0 rootOff "root pointer does not reference a known object")
      else
        .ok { entries, rootOffset := rootOff }
where
  resolveRootPtr (raw : UInt64) (baseAddr : Nat) (regionEnd : Nat) : Except OleanError Nat := do
    let ptrVal := raw.toNat
    if ptrVal &&& 1 == 1 then
      throw (.pointerError headerSize 0 ptrVal "root pointer is a scalar")
    if ptrVal < baseAddr then
      throw (.pointerError headerSize 0 ptrVal "root pointer below base address")
    let fileOffset := ptrVal - baseAddr
    if fileOffset >= regionEnd then
      throw (.pointerError headerSize 0 ptrVal "root pointer beyond region end")
    if fileOffset % 8 != 0 then
      throw (.alignError fileOffset)
    return fileOffset

  scan (regionEnd baseAddr : Nat) : Reader (Std.HashMap Nat ObjectInfo) := do
    let mut entries : Std.HashMap Nat ObjectInfo := {}
    while (← Reader.getPos) < regionEnd do
      let objOffset ← Reader.getPos
      if objOffset % 8 != 0 then
        throw (.alignError objOffset)
      let hdr ← parseObjectHeader
      let (totalSize, ptrFields) ← computeObjectSize hdr objOffset
      if objOffset + totalSize > regionEnd then
        throw (.boundsError objOffset totalSize (regionEnd - objOffset))
      let ptrStart :=
        if hdr.tag <= maxCtorTag then 8
        else if hdr.tag == arrayTag then 24
        else 8
      for i in [:ptrFields] do
        let fieldOffset := objOffset + ptrStart + 8 * i
        let rawPtr ← Reader.readUInt64At fieldOffset
        if rawPtr.toNat &&& 1 == 1 then
          pure ()
        else
          let ptrVal := rawPtr.toNat
          if ptrVal < baseAddr then
            throw (.pointerError objOffset i ptrVal "pointer below base address")
          let targetOffset := ptrVal - baseAddr
          if targetOffset >= regionEnd then
            throw (.pointerError objOffset i ptrVal "pointer beyond region end")
          if targetOffset % 8 != 0 then
            throw (.pointerError objOffset i ptrVal "pointer target not 8-byte aligned")
          if !entries.contains targetOffset then
            throw (.pointerError objOffset i ptrVal
              s!"forward reference: target offset {targetOffset} not yet seen (children must precede parents)")
      let info : ObjectInfo := {
        offset := objOffset, header := hdr, size := totalSize, ptrFields
      }
      entries := entries.insert objOffset info
      Reader.setPos (objOffset + totalSize)
    return entries

end OleanLoader
