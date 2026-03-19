import OleanLoader.Error

/-!
Byte-level reader monad for `.olean` file parsing. Provides bounds-checked sequential
and random-access reads over a `ByteArray`, plus pointer resolution from the compacted region.
-/

namespace OleanLoader

/-- Mutable state for the byte-level reader monad.
    Tracks the current position and the valid region within the file. -/
structure ReaderState where
  data        : ByteArray
  pos         : Nat
  regionStart : Nat    -- start of compacted payload (after header)
  regionEnd   : Nat    -- end of file
  baseAddr    : UInt64  -- from header, for pointer relocation

/-- Byte-level reader monad: stateful cursor over a `ByteArray` with bounds-checked reads. -/
abbrev Reader := ExceptT OleanError (StateM ReaderState)

namespace Reader

/-- Run a `Reader` computation over the given byte data and region bounds.
    Named `run'` to avoid shadowing `ExceptT.run`. -/
def run' (r : Reader α) (data : ByteArray) (regionStart regionEnd : Nat)
    (baseAddr : UInt64) : Except OleanError α :=
  let state : ReaderState := {
    data, pos := regionStart, regionStart, regionEnd, baseAddr
  }
  (ExceptT.run r |>.run state).1

/-- Get the current reader state. -/
def getState : Reader ReaderState :=
  ExceptT.lift get

/-- Modify the reader state with a function. -/
def modifyState (f : ReaderState → ReaderState) : Reader Unit :=
  ExceptT.lift (modify f)

/-- Get the current cursor position. -/
def getPos : Reader Nat := do
  return (← getState).pos

/-- Set the cursor position. -/
def setPos (pos : Nat) : Reader Unit :=
  modifyState fun s => { s with pos }

/-- Check if the cursor has reached or passed the end of the region. -/
def atEnd : Reader Bool := do
  let s ← getState
  return s.pos >= s.regionEnd

/-- Assert that at least `n` bytes remain from the current position. -/
def ensureBytes (n : Nat) : Reader Unit := do
  let s ← getState
  if s.pos + n > s.regionEnd then
    throw (.boundsError s.pos n (s.regionEnd - s.pos))

/-- Read a single byte and advance the cursor. -/
def readUInt8 : Reader UInt8 := do
  ensureBytes 1
  let s ← getState
  let v := s.data.get! s.pos
  modifyState fun s => { s with pos := s.pos + 1 }
  return v

/-- Read a little-endian UInt16 and advance the cursor by 2 bytes. -/
def readUInt16LE : Reader UInt16 := do
  ensureBytes 2
  let s ← getState
  let b0 := s.data.get! s.pos       |>.toUInt16
  let b1 := s.data.get! (s.pos + 1) |>.toUInt16
  modifyState fun s => { s with pos := s.pos + 2 }
  return b0 ||| (b1 <<< 8)

/-- Read a little-endian UInt32 and advance the cursor by 4 bytes. -/
def readUInt32LE : Reader UInt32 := do
  ensureBytes 4
  let s ← getState
  let b0 := s.data.get! s.pos       |>.toUInt32
  let b1 := s.data.get! (s.pos + 1) |>.toUInt32
  let b2 := s.data.get! (s.pos + 2) |>.toUInt32
  let b3 := s.data.get! (s.pos + 3) |>.toUInt32
  modifyState fun s => { s with pos := s.pos + 4 }
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Read a little-endian UInt64 and advance the cursor by 8 bytes. -/
def readUInt64LE : Reader UInt64 := do
  ensureBytes 8
  let s ← getState
  let b0 := s.data.get! s.pos       |>.toUInt64
  let b1 := s.data.get! (s.pos + 1) |>.toUInt64
  let b2 := s.data.get! (s.pos + 2) |>.toUInt64
  let b3 := s.data.get! (s.pos + 3) |>.toUInt64
  let b4 := s.data.get! (s.pos + 4) |>.toUInt64
  let b5 := s.data.get! (s.pos + 5) |>.toUInt64
  let b6 := s.data.get! (s.pos + 6) |>.toUInt64
  let b7 := s.data.get! (s.pos + 7) |>.toUInt64
  modifyState fun s => { s with pos := s.pos + 8 }
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
         (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-- Read a single byte without advancing the cursor. -/
def peekUInt8 : Reader UInt8 := do
  ensureBytes 1
  let s ← getState
  return s.data.get! s.pos

/-- Read `n` bytes as a `ByteArray` and advance the cursor. -/
def readBytes (n : Nat) : Reader ByteArray := do
  ensureBytes n
  let s ← getState
  let result := s.data.extract s.pos (s.pos + n)
  modifyState fun s => { s with pos := s.pos + n }
  return result

/-- Skip `n` bytes, advancing the cursor without reading. -/
def skip (n : Nat) : Reader Unit := do
  ensureBytes n
  modifyState fun s => { s with pos := s.pos + n }

/-- Read a UInt64 at a specific offset without moving the cursor -/
def readUInt64At (offset : Nat) : Reader UInt64 := do
  let s ← getState
  if offset + 8 > s.regionEnd then
    throw (.boundsError offset 8 (s.regionEnd - offset))
  let b0 := s.data.get! offset       |>.toUInt64
  let b1 := s.data.get! (offset + 1) |>.toUInt64
  let b2 := s.data.get! (offset + 2) |>.toUInt64
  let b3 := s.data.get! (offset + 3) |>.toUInt64
  let b4 := s.data.get! (offset + 4) |>.toUInt64
  let b5 := s.data.get! (offset + 5) |>.toUInt64
  let b6 := s.data.get! (offset + 6) |>.toUInt64
  let b7 := s.data.get! (offset + 7) |>.toUInt64
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
         (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-- Read a UInt8 at a specific offset without moving the cursor -/
def readUInt8At (offset : Nat) : Reader UInt8 := do
  let s ← getState
  if offset + 1 > s.regionEnd then
    throw (.boundsError offset 1 (s.regionEnd - offset))
  return s.data.get! offset

/-- Read a UInt16LE at a specific offset without moving the cursor -/
def readUInt16At (offset : Nat) : Reader UInt16 := do
  let s ← getState
  if offset + 2 > s.regionEnd then
    throw (.boundsError offset 2 (s.regionEnd - offset))
  let b0 := s.data.get! offset       |>.toUInt16
  let b1 := s.data.get! (offset + 1) |>.toUInt16
  return b0 ||| (b1 <<< 8)

/-- Resolve a raw pointer value from the compacted region.
    Returns the region-relative offset for non-scalar values.
    Scalars (bit 0 set) are returned as-is (as Nat with high bit). -/
def resolvePointer (raw : UInt64) (srcOffset fieldIdx : Nat) : Reader Nat := do
  -- Scalar check: bit 0 set means it's a boxed scalar, not a pointer
  if raw.toNat &&& 1 == 1 then
    return raw.toNat  -- scalar value, pass through
  let s ← getState
  let baseAddr := s.baseAddr.toNat
  let ptrVal := raw.toNat
  -- The pointer was stored as baseAddr + offset_in_region
  -- We need to convert it to a file offset
  if ptrVal < baseAddr then
    throw (.pointerError srcOffset fieldIdx ptrVal "pointer below base address")
  let regionOffset := ptrVal - baseAddr
  -- The region in the file starts at regionStart, but the base_addr accounts for the header
  -- So the file offset = regionOffset (since base_addr includes the header offset)
  let fileOffset := regionOffset
  if fileOffset < s.regionStart then
    throw (.pointerError srcOffset fieldIdx ptrVal "pointer into header region")
  if fileOffset >= s.regionEnd then
    throw (.pointerError srcOffset fieldIdx ptrVal "pointer beyond region end")
  if fileOffset % 8 != 0 then
    throw (.pointerError srcOffset fieldIdx ptrVal "pointer not 8-byte aligned")
  return fileOffset

end Reader

end OleanLoader
