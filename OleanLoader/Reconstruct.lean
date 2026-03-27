import Std
import Lean
import OleanLoader.Error
import OleanLoader.Object
import OleanLoader.Structural
import OleanLoader.ShapeCheck

/-!
Reconstruction of live Lean objects (`Name`, `Level`, `Expr`, `ConstantInfo`, `Import`)
from validated `.olean` binary data. Operates on an already-validated `OffsetMap` and
caches reconstructed objects in hash maps to handle DAG sharing efficiently.
-/

namespace OleanLoader.Reconstruct

open Lean

/-- Mutable state for the reconstruction pass: caches reconstructed objects to handle DAG sharing. -/
structure State where
  data     : ByteArray
  baseAddr : Nat
  map      : OffsetMap
  nameMap  : Std.HashMap Nat Name := {}
  levelMap : Std.HashMap Nat Level := {}
  exprMap  : Std.HashMap Nat Expr := {}
  constMap : Std.HashMap Name ConstantInfo := {}
  constOrder : Array Name := #[]

/-- Reconstruction monad: stateful with string error reporting. -/
abbrev M := ExceptT String (StateM State)

/-- Read a little-endian UInt64, delegating to `ShapeChecker.readU64`. -/
private def readU64 (data : ByteArray) (offset : Nat) : UInt64 :=
  ShapeChecker.readU64 data offset

/-- Check if a raw pointer value is a scalar (bit 0 set). -/
private def isScalar (raw : UInt64) : Bool :=
  ShapeChecker.isScalar raw

/-- Extract the unboxed value from a scalar pointer (shift right by 1). -/
private def unboxScalar (raw : UInt64) : Nat :=
  ShapeChecker.unboxScalar raw

/-- Look up validated `ObjectInfo` for a file offset from the offset map. -/
private def getInfo (offset : Nat) : M ObjectInfo := do
  let s ← get
  match s.map.entries[offset]? with
  | some info => return info
  | none => throw s!"offset {offset} not in object map"

/-- Read the raw UInt64 value of pointer field `i` at object `offset`. -/
private def field (offset : Nat) (info : ObjectInfo) (i : Nat) : M UInt64 := do
  return ShapeChecker.getPtrField (← get).data offset info i

/-- Convert a raw pointer value to a file offset by subtracting `baseAddr`. -/
private def toOffset (raw : UInt64) : M Nat := do
  return raw.toNat - (← get).baseAddr

-- ========== Primitives ==========

/-- Reconstruct a `Nat`: scalars are unboxed directly; heap objects are GMP `mpz` with inline limbs. -/
private def reconstructNat (raw : UInt64) : M Nat := do
  if isScalar raw then return unboxScalar raw
  let offset ← toOffset raw
  let info ← getInfo offset
  if info.header.tag != mpzTag then throw s!"Nat: expected mpz at {offset}"
  let s ← get
  -- GMP layout: header(8) + _mp_alloc(4) + _mp_size(4) + _mp_d(8) + limbs...
  -- _mp_size at offset+12 (Int32, sign encoded: negative = negative number)
  let b0 := (s.data.get! (offset + 12)).toNat
  let b1 := (s.data.get! (offset + 13)).toNat
  let b2 := (s.data.get! (offset + 14)).toNat
  let b3 := (s.data.get! (offset + 15)).toNat
  let mpSizeRaw := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  -- Check sign: if bit 31 is set, the number is negative
  if mpSizeRaw &&& (1 <<< 31) != 0 then throw s!"Nat: negative MPZ at {offset}"
  let numLimbs := mpSizeRaw
  if numLimbs == 0 then return 0
  -- Limbs start at offset+24 (after header+alloc+size+pointer), 8 bytes each on 64-bit
  let limbsStart := offset + 24
  let mut result : Nat := 0
  for i in [:numLimbs] do
    let lOff := limbsStart + 8 * i
    let limb := readU64 s.data lOff
    result := result + limb.toNat * (2 ^ (64 * i))
  return result

/-- Reconstruct a `String` from a heap string object (tag 249). -/
private def reconstructString (raw : UInt64) : M String := do
  if isScalar raw then throw "String: expected heap object"
  let s ← get
  let offset ← toOffset raw
  let info ← getInfo offset
  if info.header.tag != stringTag then throw s!"String: expected tag 249 at {offset}"
  let size := readU64 s.data (offset + 8)
  let dataStart := offset + 32
  let strBytes := s.data.extract dataStart (dataStart + size.toNat - 1)
  match String.fromUTF8? strBytes with
  | some str => return str
  | none => throw s!"String: invalid UTF-8 at {offset}"

-- ========== Name ==========

/-- Reconstruct a `Name` from binary data. Caches results in `nameMap` for DAG sharing. -/
partial def reconstructName (raw : UInt64) : M Name := do
  if isScalar raw then
    if unboxScalar raw == 0 then return .anonymous
    else throw s!"Name: unexpected scalar {unboxScalar raw}"
  let offset ← toOffset raw
  if let some n := (← get).nameMap[offset]? then return n
  let info ← getInfo offset
  let name ← match info.header.tag.toNat with
  | 0 => pure .anonymous
  | 1 =>
    let pre ← reconstructName (← field offset info 0)
    let str ← reconstructString (← field offset info 1)
    pure (.str pre str)
  | 2 =>
    let pre ← reconstructName (← field offset info 0)
    let num ← reconstructNat (← field offset info 1)
    pure (.num pre num)
  | t => throw s!"Name: unexpected tag {t} at {offset}"
  modify fun s => { s with nameMap := s.nameMap.insert offset name }
  return name

-- ========== Level ==========

/-- Reconstruct a `Level` from binary data. Caches results in `levelMap` for DAG sharing. -/
partial def reconstructLevel (raw : UInt64) : M Level := do
  if isScalar raw then
    if unboxScalar raw == 0 then return .zero
    else throw s!"Level: unexpected scalar {unboxScalar raw}"
  let offset ← toOffset raw
  if let some l := (← get).levelMap[offset]? then return l
  let info ← getInfo offset
  let level ← match info.header.tag.toNat with
  | 0 => pure .zero
  | 1 =>
    pure (.succ (← reconstructLevel (← field offset info 0)))
  | 2 =>
    let l1 ← reconstructLevel (← field offset info 0)
    let l2 ← reconstructLevel (← field offset info 1)
    pure (.max l1 l2)
  | 3 =>
    let l1 ← reconstructLevel (← field offset info 0)
    let l2 ← reconstructLevel (← field offset info 1)
    pure (.imax l1 l2)
  | 4 =>
    pure (.param (← reconstructName (← field offset info 0)))
  | 5 => -- mvar: unwrap LMVarId structure
    let idRaw ← field offset info 0
    let idOff ← toOffset idRaw
    let idInfo ← getInfo idOff
    let name ← reconstructName (← field idOff idInfo 0)
    pure (.mvar ⟨name⟩)
  | t => throw s!"Level: unexpected tag {t} at {offset}"
  modify fun s => { s with levelMap := s.levelMap.insert offset level }
  return level

-- ========== Generic containers ==========

/-- Reconstruct a `List α` by walking cons cells. Each element is reconstructed by `f`. -/
partial def reconstructList (raw : UInt64) (f : UInt64 → M α) : M (List α) := do
  if isScalar raw then
    if unboxScalar raw == 0 then return [] else throw "List: unexpected scalar"
  let offset ← toOffset raw
  let info ← getInfo offset
  match info.header.tag.toNat with
  | 0 => return []
  | 1 =>
    let head ← f (← field offset info 0)
    let tail ← reconstructList (← field offset info 1) f
    return head :: tail
  | t => throw s!"List: unexpected tag {t} at {offset}"

/-- Reconstruct an `Array α` by reading size and iterating elements. Each is reconstructed by `f`. -/
partial def reconstructArray (raw : UInt64) (f : UInt64 → M α) : M (Array α) := do
  if isScalar raw then throw "Array: expected heap object"
  let s ← get
  let offset ← toOffset raw
  let info ← getInfo offset
  if info.header.tag != arrayTag then throw s!"Array: expected tag 246 at {offset}"
  let size := readU64 s.data (offset + 8)
  let mut result : Array α := Array.mkEmpty size.toNat
  for i in [:size.toNat] do
    let elemRaw := readU64 s.data (offset + 24 + 8 * i)
    result := result.push (← f elemRaw)
  return result

/-- Read a Bool from the scalar area of an object.
    In Lean 4 v4.28.0, Bool fields in structures are unboxed to UInt8 in the scalar area.
    `numPtrs` is m_other (number of pointer fields), `scalarIdx` is the byte offset within the scalar area. -/
private def readScalarBool (objOffset : Nat) (numPtrs : Nat) (scalarIdx : Nat) : M Bool := do
  let s ← get
  let byteOff := objOffset + 8 + 8 * numPtrs + scalarIdx
  return s.data.get! byteOff != 0

/-- Read a UInt8 from the scalar area. -/
private def readScalarUInt8 (objOffset : Nat) (numPtrs : Nat) (scalarIdx : Nat) : M UInt8 := do
  let s ← get
  let byteOff := objOffset + 8 + 8 * numPtrs + scalarIdx
  return s.data.get! byteOff

/-- Read a UInt32 from the scalar area. -/
private def readScalarUInt32 (objOffset : Nat) (numPtrs : Nat) (scalarIdx : Nat) : M UInt32 := do
  let s ← get
  let byteOff := objOffset + 8 + 8 * numPtrs + scalarIdx
  let b0 := (s.data.get! byteOff).toUInt32
  let b1 := (s.data.get! (byteOff + 1)).toUInt32
  let b2 := (s.data.get! (byteOff + 2)).toUInt32
  let b3 := (s.data.get! (byteOff + 3)).toUInt32
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

-- ========== Expr helpers ==========

/-- Read the `BinderInfo` enum from scalar byte 8 of an Expr object (after the 8-byte `Data` field). -/
private def getBinderInfo (offset : Nat) (numObjs : Nat) : M BinderInfo := do
  -- All Expr constructors have an 8-byte Data field at scalar bytes 0-7.
  -- BinderInfo is the next scalar field, at byte 8 of the scalar area.
  let b ← readScalarUInt8 offset numObjs 8
  match b.toNat with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | v => throw s!"BinderInfo: unexpected byte {v}"

/-- Read the `nonDep` Bool from scalar byte 8 of an `Expr.letE` object (after the 8-byte `Data` field). -/
private def getNonDep (offset : Nat) (numObjs : Nat) : M Bool := do
  -- All Expr constructors have an 8-byte Data field at scalar bytes 0-7.
  -- nonDep Bool is the next scalar field, at byte 8 of the scalar area.
  readScalarBool offset numObjs 8

-- ========== Expr ==========

/-- Reconstruct an `Expr` from binary data (tags 0-11). Caches results in `exprMap` for DAG sharing. -/
partial def reconstructExpr (raw : UInt64) : M Expr := do
  if isScalar raw then
    throw s!"Expr: unexpected scalar value {unboxScalar raw} (raw={raw})"
  let offset ← toOffset raw
  if let some e := (← get).exprMap[offset]? then return e
  let info ← getInfo offset
  let n := info.header.other.toNat
  let expr ← match info.header.tag.toNat with
  | 0 => -- bvar
    pure (.bvar (← reconstructNat (← field offset info 0)))
  | 1 => -- fvar: unwrap FVarId
    let idOff ← toOffset (← field offset info 0)
    let idInfo ← getInfo idOff
    pure (.fvar ⟨← reconstructName (← field idOff idInfo 0)⟩)
  | 2 => -- mvar: unwrap MVarId
    let idOff ← toOffset (← field offset info 0)
    let idInfo ← getInfo idOff
    pure (.mvar ⟨← reconstructName (← field idOff idInfo 0)⟩)
  | 3 => -- sort
    pure (.sort (← reconstructLevel (← field offset info 0)))
  | 4 => -- const
    let name ← reconstructName (← field offset info 0)
    let levels ← reconstructList (← field offset info 1) reconstructLevel
    pure (.const name levels)
  | 5 => -- app
    let fn ← reconstructExpr (← field offset info 0)
    let arg ← reconstructExpr (← field offset info 1)
    pure (.app fn arg)
  | 6 => -- lam
    let bName ← reconstructName (← field offset info 0)
    let ty ← reconstructExpr (← field offset info 1)
    let body ← reconstructExpr (← field offset info 2)
    let bi ← getBinderInfo offset n
    pure (.lam bName ty body bi)
  | 7 => -- forallE
    let bName ← reconstructName (← field offset info 0)
    let ty ← reconstructExpr (← field offset info 1)
    let body ← reconstructExpr (← field offset info 2)
    let bi ← getBinderInfo offset n
    pure (.forallE bName ty body bi)
  | 8 => -- letE
    let bName ← reconstructName (← field offset info 0)
    let ty ← reconstructExpr (← field offset info 1)
    let val ← reconstructExpr (← field offset info 2)
    let body ← reconstructExpr (← field offset info 3)
    let nd ← getNonDep offset n
    pure (.letE bName ty val body nd)
  | 9 => -- lit
    let litRaw ← field offset info 0
    let litOff ← toOffset litRaw
    let litInfo ← getInfo litOff
    let lit ← match litInfo.header.tag.toNat with
    | 0 => pure (Literal.natVal (← reconstructNat (← field litOff litInfo 0)))
    | 1 => pure (Literal.strVal (← reconstructString (← field litOff litInfo 0)))
    | t => throw s!"Literal: unexpected tag {t}"
    pure (.lit lit)
  | 10 => -- mdata
    pure (.mdata {} (← reconstructExpr (← field offset info 1)))
  | 11 => -- proj
    let tName ← reconstructName (← field offset info 0)
    let idx ← reconstructNat (← field offset info 1)
    let struct ← reconstructExpr (← field offset info 2)
    pure (.proj tName idx struct)
  | t => throw s!"Expr: unexpected tag {t} at {offset}"
  modify fun s => { s with exprMap := s.exprMap.insert offset expr }
  return expr

-- ========== ConstantInfo helpers ==========

/-- Reconstruct `ReducibilityHints` (scalar 0=opaque, 1=abbrev; heap tag 2=regular with UInt32 depth). -/
private def reconstructReducibilityHints (raw : UInt64) : M ReducibilityHints := do
  if isScalar raw then
    match unboxScalar raw with
    | 0 => return .opaque
    | 1 => return .abbrev
    | _ => return .opaque
  let offset ← toOffset raw
  let info ← getInfo offset
  match info.header.tag.toNat with
  | 0 => return .opaque
  | 1 => return .abbrev
  | 2 =>
    let s ← get
    let scOff := offset + 8  -- after header, 0 ptr fields
    let b0 := (s.data.get! scOff).toNat
    let b1 := (s.data.get! (scOff + 1)).toNat
    let b2 := (s.data.get! (scOff + 2)).toNat
    let b3 := (s.data.get! (scOff + 3)).toNat
    return .regular (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)).toUInt32
  | t => throw s!"ReducibilityHints: unexpected tag {t}"

/-- Reconstruct a `RecursorRule` (3 fields: ctor Name, nfields Nat, rhs Expr). -/
private def reconstructRecursorRule (raw : UInt64) : M RecursorRule := do
  let offset ← toOffset raw
  let info ← getInfo offset
  let ctor ← reconstructName (← field offset info 0)
  let nfields ← reconstructNat (← field offset info 1)
  let rhs ← reconstructExpr (← field offset info 2)
  return { ctor, nfields, rhs }

/-- Reconstruct the ConstantVal pointed to by field 0 of a *Val object.
    `extends ConstantVal` stores ConstantVal as a nested object at field 0. -/
private def valBase (off : Nat) (vi : ObjectInfo) :
    M (Name × List Name × Expr) := do
  let cvOff ← toOffset (← field off vi 0)
  let cvInfo ← getInfo cvOff
  let name ← reconstructName (← field cvOff cvInfo 0)
  let lps ← reconstructList (← field cvOff cvInfo 1) reconstructName
  let ty ← reconstructExpr (← field cvOff cvInfo 2)
  return (name, lps, ty)

-- ========== ConstantInfo ==========

/-- Reconstruct a `ConstantInfo` (tags 0-7) and its nested `*Val` object into a live Lean value. -/
partial def reconstructConstantInfo (raw : UInt64) : M ConstantInfo := do
  let offset ← toOffset raw
  let info ← getInfo offset
  let tag := info.header.tag
  -- ConstantInfo is a wrapper: tag=0-7, 1 ptr field pointing to the *Val object
  let valOff ← toOffset (← field offset info 0)
  let vi ← getInfo valOff
  -- Bool and enum fields in *Val types are unboxed into the scalar area.
  let np := vi.header.other.toNat  -- number of pointer fields in *Val
  match tag.toNat with
  | 0 => -- axiomInfo: AxiomVal { toConstantVal(ptr) | isUnsafe(scalar) }
    let (name, lps, ty) ← valBase valOff vi
    let isUnsafe ← readScalarBool valOff np 0
    return .axiomInfo { name, levelParams := lps, type := ty, isUnsafe }
  | 1 => -- defnInfo: DefinitionVal { toConstantVal(ptr), value(ptr), hints(ptr), all(ptr) | safety(scalar) }
    let (name, lps, ty) ← valBase valOff vi
    let value ← reconstructExpr (← field valOff vi 1)
    let hints ← reconstructReducibilityHints (← field valOff vi 2)
    let all ← reconstructList (← field valOff vi 3) reconstructName
    let safetyByte ← readScalarUInt8 valOff np 0
    let safety : DefinitionSafety := match safetyByte.toNat with
      | 0 => .unsafe | 1 => .safe | _ => .partial
    return .defnInfo { name, levelParams := lps, type := ty, value, hints, safety, all }
  | 2 => -- thmInfo: TheoremVal { toConstantVal(ptr), value(ptr), all(ptr) }
    let (name, lps, ty) ← valBase valOff vi
    let value ← reconstructExpr (← field valOff vi 1)
    let all ← reconstructList (← field valOff vi 2) reconstructName
    return .thmInfo { name, levelParams := lps, type := ty, value, all }
  | 3 => -- opaqueInfo: OpaqueVal { toConstantVal(ptr), value(ptr), all(ptr) | isUnsafe(scalar) }
    let (name, lps, ty) ← valBase valOff vi
    let value ← reconstructExpr (← field valOff vi 1)
    let all ← reconstructList (← field valOff vi 2) reconstructName
    let isUnsafe ← readScalarBool valOff np 0
    return .opaqueInfo { name, levelParams := lps, type := ty, value, isUnsafe, all }
  | 4 => -- quotInfo: QuotVal { toConstantVal(ptr) | kind(scalar) }
    let (name, lps, ty) ← valBase valOff vi
    let kindByte ← readScalarUInt8 valOff np 0
    let kind : QuotKind ← match kindByte.toNat with
      | 0 => pure .type | 1 => pure .ctor | 2 => pure .lift | 3 => pure .ind
      | v => throw s!"QuotKind: unexpected byte {v}"
    return .quotInfo { name, levelParams := lps, type := ty, kind }
  | 5 => -- inductInfo: InductiveVal { toConstantVal(ptr), numParams(ptr), numIndices(ptr), all(ptr), ctors(ptr), numNested(ptr) | isRec(sc), isUnsafe(sc), isReflexive(sc) }
    let (name, lps, ty) ← valBase valOff vi
    let numParams ← reconstructNat (← field valOff vi 1)
    let numIndices ← reconstructNat (← field valOff vi 2)
    let all ← reconstructList (← field valOff vi 3) reconstructName
    let ctors ← reconstructList (← field valOff vi 4) reconstructName
    let numNested ← reconstructNat (← field valOff vi 5)
    let isRec ← readScalarBool valOff np 0
    let isUnsafe ← readScalarBool valOff np 1
    let isReflexive ← readScalarBool valOff np 2
    return .inductInfo {
      name, levelParams := lps, type := ty, numParams, numIndices,
      all, ctors, numNested, isRec, isUnsafe, isReflexive
    }
  | 6 => -- ctorInfo: ConstructorVal { toConstantVal(ptr), induct(ptr), cidx(ptr), numParams(ptr), numFields(ptr) | isUnsafe(scalar) }
    let (name, lps, ty) ← valBase valOff vi
    let induct ← reconstructName (← field valOff vi 1)
    let cidx ← reconstructNat (← field valOff vi 2)
    let numParams ← reconstructNat (← field valOff vi 3)
    let numFields ← reconstructNat (← field valOff vi 4)
    let isUnsafe ← readScalarBool valOff np 0
    return .ctorInfo {
      name, levelParams := lps, type := ty, induct, cidx, numParams, numFields, isUnsafe
    }
  | 7 => -- recInfo: RecursorVal { toConstantVal(ptr), all(ptr), numParams(ptr), numIndices(ptr), numMotives(ptr), numMinors(ptr), rules(ptr) | k(sc), isUnsafe(sc) }
    let (name, lps, ty) ← valBase valOff vi
    let all ← reconstructList (← field valOff vi 1) reconstructName
    let numParams ← reconstructNat (← field valOff vi 2)
    let numIndices ← reconstructNat (← field valOff vi 3)
    let numMotives ← reconstructNat (← field valOff vi 4)
    let numMinors ← reconstructNat (← field valOff vi 5)
    let rules ← reconstructList (← field valOff vi 6) reconstructRecursorRule
    let k ← readScalarBool valOff np 0
    let isUnsafe ← readScalarBool valOff np 1
    return .recInfo {
      name, levelParams := lps, type := ty, all, numParams, numIndices,
      numMotives, numMinors, rules, k, isUnsafe
    }
  | t => throw s!"ConstantInfo: unexpected tag {t} at {offset}"

-- ========== Import ==========

/-- Reconstruct an `Import` (1 pointer field: module Name, 3 scalar bools). -/
def reconstructImport (raw : UInt64) : M Import := do
  let offset ← toOffset raw
  let info ← getInfo offset
  -- Import { module(ptr) | importAll(sc), isExported(sc), isMeta(sc) }
  let np := info.header.other.toNat
  let module ← reconstructName (← field offset info 0)
  let importAll ← readScalarBool offset np 0
  let isExported ← readScalarBool offset np 1
  let isMeta ← readScalarBool offset np 2
  return { module, importAll, isExported, isMeta }

-- ========== Top-level ==========

/-- Reconstruct all constants from a validated .olean file.
    Returns (imports, constant map, ordered constant names). -/
def reconstructModule (data : ByteArray) (offsetMap : OffsetMap) (baseAddr : Nat) :
    Except String (Array Import × Std.HashMap Name ConstantInfo × Array Name) :=
  let initState : State := { data, baseAddr, map := offsetMap }
  let result := go.run initState
  match result.1 with
  | .error e => .error e
  | .ok v => .ok v
where
  go : M (Array Import × Std.HashMap Name ConstantInfo × Array Name) := do
    let rootOff := (← get).map.rootOffset
    let rootInfo ← getInfo rootOff
    let numObjs := rootInfo.header.other.toNat
    if numObjs < 5 then throw s!"ModuleData: expected ≥5 pointer fields, got {numObjs}"
    -- ModuleData layout (v4.28.0):
    --   isModule : Bool (scalar, after ptr fields)
    --   ptr 0: imports : Array Import
    --   ptr 1: constNames : Array Name
    --   ptr 2: constants : Array ConstantInfo
    --   ptr 3: extraConstNames : Array Name
    --   ptr 4: entries : Array (Name × Array EnvExtensionEntry)
    let imports ← reconstructArray (← field rootOff rootInfo 0) reconstructImport
    let constants ← reconstructArray (← field rootOff rootInfo 2) reconstructConstantInfo
    let mut cmap : Std.HashMap Name ConstantInfo := {}
    let mut corder : Array Name := #[]
    for ci in constants do
      cmap := cmap.insert ci.name ci
      corder := corder.push ci.name
    return (imports, cmap, corder)

/-- Reconstruct a `ModuleData` from a validated .olean file.
    Note: `entries` is set to `#[]` because `EnvExtensionEntry` is opaque
    and cannot be reconstructed from binary data. -/
def reconstructModuleData (data : ByteArray) (offsetMap : OffsetMap) (baseAddr : Nat) :
    Except String ModuleData :=
  let initState : State := { data, baseAddr, map := offsetMap }
  let result := go.run initState
  match result.1 with
  | .error e => .error e
  | .ok v => .ok v
where
  go : M ModuleData := do
    let rootOff := (← get).map.rootOffset
    let rootInfo ← getInfo rootOff
    let numObjs := rootInfo.header.other.toNat
    if numObjs < 5 then throw s!"ModuleData: expected ≥5 pointer fields, got {numObjs}"
    let np := numObjs
    let isModule ← readScalarBool rootOff np 0
    let imports ← reconstructArray (← field rootOff rootInfo 0) reconstructImport
    let constNames ← reconstructArray (← field rootOff rootInfo 1) reconstructName
    let constants ← reconstructArray (← field rootOff rootInfo 2) reconstructConstantInfo
    let extraConstNames ← reconstructArray (← field rootOff rootInfo 3) reconstructName
    return {
      isModule
      imports
      constNames
      constants
      extraConstNames
      entries := #[]
    }

end OleanLoader.Reconstruct
