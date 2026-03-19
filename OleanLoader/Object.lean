import OleanLoader.Error
import OleanLoader.Reader

/-!
Object header parsing and tag constants. Defines the 8-byte Lean runtime object header layout,
tag constants from `lean.h`, and size/pointer-count computation for each object type.
-/

namespace OleanLoader

-- Object tag constants from lean.h.
-- Tags ≤ 243 are constructor tags; higher values denote special runtime object types.

/-- Maximum valid constructor tag. -/
def maxCtorTag     : UInt8 := 243
/-- Promise object (pending async result). -/
def promiseTag     : UInt8 := 244
/-- Closure object — illegal in `.olean` files. -/
def closureTag     : UInt8 := 245
/-- Polymorphic array (`lean_array_object`). -/
def arrayTag       : UInt8 := 246
/-- Struct array: fixed-size scalar-only elements. -/
def structArrayTag : UInt8 := 247
/-- Scalar array: raw byte buffer with uniform element size. -/
def sarrayTag      : UInt8 := 248
/-- UTF-8 string object. -/
def stringTag      : UInt8 := 249
/-- Arbitrary-precision integer (GMP `mpz`). -/
def mpzTag         : UInt8 := 250
/-- Thunk (lazy value). -/
def thunkTag       : UInt8 := 251
/-- Task (async computation). -/
def taskTag        : UInt8 := 252
/-- Ref (mutable reference cell). -/
def refTag         : UInt8 := 253
/-- External object — illegal in `.olean` files. -/
def externalTag    : UInt8 := 254
/-- Reserved tag (unused). -/
def reservedTag    : UInt8 := 255

/-- The 8-byte header at the start of every Lean runtime object.
    Layout: `{ int m_rc; unsigned m_cs_sz:16; unsigned m_other:8; unsigned m_tag:8; }` -/
structure ObjectHeader where
  rc     : UInt32    -- stored as int32, must be 0 in compacted regions
  csSz   : UInt16    -- compact size
  other  : UInt8     -- num_objs (ctor) / elem_size (sarray)
  tag    : UInt8     -- object type tag
  deriving Repr

/-- Validated object metadata: header plus computed size and pointer field count. -/
structure ObjectInfo where
  offset    : Nat
  header    : ObjectHeader
  size      : Nat     -- computed total size (8-byte aligned)
  ptrFields : Nat     -- number of pointer-sized fields to validate
  deriving Repr

/-- Align a value up to the next 8-byte boundary -/
def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- Parse the 8-byte object header at the current position -/
def parseObjectHeader : Reader ObjectHeader := do
  let s ← Reader.getState
  let offset := s.pos
  -- Object header: 4 bytes rc, 2 bytes cs_sz, 1 byte other, 1 byte tag
  -- Layout: struct { int m_rc; unsigned m_cs_sz:16; unsigned m_other:8; unsigned m_tag:8; }
  let rc ← Reader.readUInt32LE
  let csSz ← Reader.readUInt16LE
  let other ← Reader.readUInt8
  let tag ← Reader.readUInt8
  -- Validate rc == 0 in compacted region
  if rc != 0 then
    throw (.rcError offset rc.toNat)
  -- Reject illegal tags
  if tag == closureTag then
    throw (.tagError offset tag "closures cannot appear in .olean files")
  if tag == externalTag then
    throw (.tagError offset tag "external objects cannot appear in .olean files")
  if tag == reservedTag then
    throw (.tagError offset tag "reserved tag")
  return { rc, csSz, other, tag }

/-- Compute the total byte size and pointer field count for an object.
    The offset parameter is the file offset of the object header (for reading extra fields). -/
def computeObjectSize (hdr : ObjectHeader) (objOffset : Nat) : Reader (Nat × Nat) := do
  let tag := hdr.tag
  if tag <= maxCtorTag then
    -- Constructor: size is csSz (already 8-byte aligned by the runtime)
    let numObjs := hdr.other.toNat
    let totalSize := hdr.csSz.toNat
    -- Validate: csSz >= 8 (header) + 8 * numObjs
    let minSize := 8 + 8 * numObjs
    if totalSize < minSize then
      throw (.sizeError objOffset minSize totalSize)
    return (totalSize, numObjs)
  else if tag == arrayTag then
    -- Array: header(8) + size(8) + capacity(8) + data(8*capacity)
    -- Read size and capacity from after the header
    let size ← Reader.readUInt64At (objOffset + 8)
    let capacity ← Reader.readUInt64At (objOffset + 16)
    if size > capacity then
      throw (.sizeError objOffset capacity.toNat size.toNat)
    let totalSize := align8 (24 + 8 * capacity.toNat)
    return (totalSize, size.toNat)
  else if tag == structArrayTag then
    -- StructArray (lean_struct_array_object): used for arrays of fixed-size structs
    -- that contain only scalar fields (no pointers). All pointer-traversal is skipped
    -- (ptrFields = 0) because StructArray elements are scalar-only in olean files;
    -- if elements contained pointers they would use the regular Array layout instead.
    let size ← Reader.readUInt64At (objOffset + 8)
    let capacity ← Reader.readUInt64At (objOffset + 16)
    if size > capacity then
      throw (.sizeError objOffset capacity.toNat size.toNat)
    let elemSize := hdr.other.toNat
    let totalSize := align8 (24 + elemSize * capacity.toNat)
    return (totalSize, 0)
  else if tag == sarrayTag then
    -- ScalarArray: header(8) + size(8) + capacity(8) + data(elem_size * capacity)
    let size ← Reader.readUInt64At (objOffset + 8)
    let capacity ← Reader.readUInt64At (objOffset + 16)
    if size > capacity then
      throw (.sizeError objOffset capacity.toNat size.toNat)
    let elemSize := hdr.other.toNat
    let totalSize := align8 (24 + elemSize * capacity.toNat)
    return (totalSize, 0)
  else if tag == stringTag then
    -- String: header(8) + size(8) + capacity(8) + length(8) + data(capacity)
    let size ← Reader.readUInt64At (objOffset + 8)
    let capacity ← Reader.readUInt64At (objOffset + 16)
    let _length ← Reader.readUInt64At (objOffset + 24)
    if size > capacity then
      throw (.sizeError objOffset capacity.toNat size.toNat)
    if size.toNat == 0 then
      throw (.sizeError objOffset 1 0)  -- strings must have at least a null terminator
    let totalSize := align8 (32 + capacity.toNat)
    return (totalSize, 0)
  else if tag == mpzTag then
    -- MPZ: header(8) + _mp_alloc(4) + _mp_size(4) + _mp_d ptr(8) = 24 bytes minimum,
    -- followed by inline limb data. csSz stores the full object size (set via
    -- lean_set_non_heap_header in the compactor). A csSz of 0 would cause an
    -- infinite scan loop, so we enforce the minimum before aligning.
    if hdr.csSz.toNat < 24 then
      throw (.sizeError objOffset 24 hdr.csSz.toNat)
    let totalSize := align8 hdr.csSz.toNat
    return (totalSize, 0)
  else if tag == thunkTag then
    -- Thunk: header(8) + value(8) + closure(8) = 24
    -- Only value is a pointer to fix in compacted region
    return (24, 1)
  else if tag == taskTag then
    -- Task: header(8) + value(8) + imp(8) = 24
    -- Only value is a pointer to fix
    return (24, 1)
  else if tag == refTag then
    -- Ref: header(8) + value(8) = 16
    return (16, 1)
  else if tag == promiseTag then
    -- Promise: header(8) + result(8) = 16
    return (16, 1)
  else
    throw (.tagError objOffset tag "unknown tag")

end OleanLoader
