import Std
import OleanLoader.Error
import OleanLoader.Reader
import OleanLoader.Object
import OleanLoader.Structural

/-!
Layer 2: recursive type-aware validation. Walks the object DAG from the root, checking
that each object's tag, arity, and field types match the expected Lean type
(`Name`, `Level`, `Expr`, `List`, `Array`, etc.). Uses a visited set for DAG dedup.
-/

namespace OleanLoader

/-- State for shape-check validation: tracks visited offsets to handle DAG sharing. -/
structure ShapeCheckState where
  visited : Std.HashSet Nat := {}
  map     : OffsetMap

/-- Monad for Layer 2 shape-check validation: error reporting plus visited-set tracking. -/
abbrev ShapeChecker := ExceptT OleanError (StateM ShapeCheckState)

namespace ShapeChecker

/-- Retrieve the `OffsetMap` from the shape-checker state. -/
def getMap : ShapeChecker OffsetMap := do
  return (← get).map

/-- Check whether the object at `offset` has already been validated (DAG dedup). -/
def isVisited (offset : Nat) : ShapeChecker Bool := do
  return (← get).visited.contains offset

/-- Record that the object at `offset` has been validated. -/
def markVisited (offset : Nat) : ShapeChecker Unit :=
  modify fun s => { s with visited := s.visited.insert offset }

/-- Look up the `ObjectInfo` for a given file offset, or throw if not found. -/
def lookupObject (offset : Nat) : ShapeChecker ObjectInfo := do
  let map ← getMap
  match map.entries[offset]? with
  | some info => return info
  | none => throw (.pointerError offset 0 offset "offset not in object map")

/-- Check if a raw pointer value is a scalar (bit 0 set) -/
def isScalar (raw : UInt64) : Bool := raw.toNat &&& 1 == 1

/-- Get the unboxed scalar value -/
def unboxScalar (raw : UInt64) : Nat := raw.toNat >>> 1

/-- Read a little-endian UInt64, delegating to `readU64Raw`. -/
def readU64 (data : ByteArray) (offset : Nat) : UInt64 :=
  readU64Raw data offset

/-- Get the pointer field at index i for an object at the given offset -/
def getPtrField (data : ByteArray) (objOffset : Nat) (info : ObjectInfo) (i : Nat)
    : UInt64 :=
  let ptrStart :=
    if info.header.tag <= maxCtorTag then 8
    else if info.header.tag == arrayTag then 24
    else 8
  readU64 data (objOffset + ptrStart + 8 * i)

-- ========== Primitive validators ==========

/-- Validate that a raw pointer value is a scalar-encoded `Bool` (0 or 1). -/
def validateScalarBool (raw : UInt64) (context : String) (offset : Nat) : ShapeChecker Unit := do
  if !isScalar raw then
    throw (.typeError offset [context] "scalar Bool" "non-scalar pointer")
  let v := unboxScalar raw
  if v > 1 then
    throw (.typeError offset [context] "Bool (0 or 1)" s!"scalar {v}")

/-- Validate a `Nat` value: either a scalar (unboxed small Nat) or a heap MPZ object. -/
def validateNat (_data : ByteArray) (raw : UInt64) (baseAddr : Nat) (offset : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then return ()
  let targetOffset := raw.toNat - baseAddr
  let info ← lookupObject targetOffset
  if info.header.tag != mpzTag then
    throw (.typeError offset ["Nat"] "mpz tag (250)" s!"tag {info.header.tag}")

/-- Validate that a raw pointer refers to a heap `String` object (tag 249). -/
def validateString' (raw : UInt64) (baseAddr : Nat) (offset : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError offset ["String"] "string object" "scalar")
  let targetOffset := raw.toNat - baseAddr
  let info ← lookupObject targetOffset
  if info.header.tag != stringTag then
    throw (.typeError offset ["String"] "string tag (249)" s!"tag {info.header.tag}")

-- ========== Core type validators ==========

/-- Recursively validate a `Name` object (tags 0-2: anonymous, str, num).
    Accepts `lean_box(0)` as `Name.anonymous`. -/
partial def validateName (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    -- lean_box(0) is the runtime representation of Name.anonymous
    if unboxScalar raw != 0 then
      throw (.typeError 0 ["Name"] "Name.anonymous (lean_box(0))" s!"scalar {unboxScalar raw}")
    return ()
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  let tag := info.header.tag
  let numObjs := info.header.other.toNat
  match tag.toNat with
  | 0 => -- Name.anonymous
    if numObjs != 0 then
      throw (.arityError offset "Name.anonymous" 0 numObjs)
  | 1 => -- Name.str: prefix, str, hash
    if numObjs != 2 then
      throw (.arityError offset "Name.str" 2 numObjs)
    let prefixRaw := getPtrField data offset info 0
    let strRaw := getPtrField data offset info 1
    validateName data prefixRaw baseAddr
    validateString' strRaw baseAddr offset
  | 2 => -- Name.num: prefix, num, hash
    if numObjs != 2 then
      throw (.arityError offset "Name.num" 2 numObjs)
    let prefixRaw := getPtrField data offset info 0
    let numRaw := getPtrField data offset info 1
    validateName data prefixRaw baseAddr
    validateNat data numRaw baseAddr offset
  | _ =>
    throw (.tagError offset tag "Name (expected tags 0-2)")

/-- Recursively validate a `Level` object (tags 0-5: zero, succ, max, imax, param, mvar).
    Accepts `lean_box(0)` as `Level.zero`. -/
partial def validateLevel (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    -- lean_box(0) is the runtime representation of Level.zero
    if unboxScalar raw != 0 then
      throw (.typeError 0 ["Level"] "Level.zero (lean_box(0))" s!"scalar {unboxScalar raw}")
    return ()
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  let tag := info.header.tag
  let numObjs := info.header.other.toNat
  match tag.toNat with
  | 0 =>
    if numObjs != 0 then throw (.arityError offset "Level.zero" 0 numObjs)
  | 1 =>
    if numObjs != 1 then throw (.arityError offset "Level.succ" 1 numObjs)
    validateLevel data (getPtrField data offset info 0) baseAddr
  | 2 =>
    if numObjs != 2 then throw (.arityError offset "Level.max" 2 numObjs)
    validateLevel data (getPtrField data offset info 0) baseAddr
    validateLevel data (getPtrField data offset info 1) baseAddr
  | 3 =>
    if numObjs != 2 then throw (.arityError offset "Level.imax" 2 numObjs)
    validateLevel data (getPtrField data offset info 0) baseAddr
    validateLevel data (getPtrField data offset info 1) baseAddr
  | 4 =>
    if numObjs != 1 then throw (.arityError offset "Level.param" 1 numObjs)
    validateName data (getPtrField data offset info 0) baseAddr
  | 5 =>
    if numObjs != 1 then throw (.arityError offset "Level.mvar" 1 numObjs)
    -- LMVarId wraps a Name
    let mvarIdRaw := getPtrField data offset info 0
    validateLMVarId data mvarIdRaw baseAddr
  | _ =>
    throw (.tagError offset tag "Level (expected tags 0-5)")
where
  validateLMVarId (data : ByteArray) (raw : UInt64) (baseAddr : Nat) : ShapeChecker Unit := do
    if isScalar raw then
      throw (.typeError 0 ["LMVarId"] "heap object" "scalar")
    let offset := raw.toNat - baseAddr
    if ← isVisited offset then return ()
    markVisited offset
    let info ← lookupObject offset
    if info.header.tag != 0 then
      throw (.tagError offset info.header.tag "LMVarId (expected tag 0)")
    if info.header.other.toNat != 1 then
      throw (.arityError offset "LMVarId" 1 info.header.other.toNat)
    validateName data (getPtrField data offset info 0) baseAddr

/-- Validate a `Literal` object (tag 0: natVal, tag 1: strVal). -/
partial def validateLiteral (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["Literal"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  match info.header.tag.toNat with
  | 0 =>
    if info.header.other.toNat != 1 then
      throw (.arityError offset "Literal.natVal" 1 info.header.other.toNat)
    validateNat data (getPtrField data offset info 0) baseAddr offset
  | 1 =>
    if info.header.other.toNat != 1 then
      throw (.arityError offset "Literal.strVal" 1 info.header.other.toNat)
    validateString' (getPtrField data offset info 0) baseAddr offset
  | _ =>
    throw (.tagError offset info.header.tag "Literal (expected tags 0-1)")

/-- Validate a `List α` (tag 0: nil, tag 1: cons). Accepts `lean_box(0)` as nil.
    Each element is validated by the provided callback. -/
partial def validateList (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    (validateElem : UInt64 → ShapeChecker Unit) : ShapeChecker Unit := do
  if isScalar raw then
    if unboxScalar raw != 0 then
      throw (.typeError 0 ["List"] "nil (lean_box(0))" s!"scalar {unboxScalar raw}")
    return ()
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  match info.header.tag.toNat with
  | 0 =>
    if info.header.other.toNat != 0 then
      throw (.arityError offset "List.nil" 0 info.header.other.toNat)
  | 1 =>
    if info.header.other.toNat != 2 then
      throw (.arityError offset "List.cons" 2 info.header.other.toNat)
    validateElem (getPtrField data offset info 0)
    validateList data (getPtrField data offset info 1) baseAddr validateElem
  | _ =>
    throw (.tagError offset info.header.tag "List (expected tags 0-1)")

/-- Validate an `Array α` (tag 246). Each element is validated by the provided callback. -/
partial def validateArray (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    (validateElem : UInt64 → ShapeChecker Unit) : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["Array"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  if info.header.tag != arrayTag then
    throw (.tagError offset info.header.tag "Array (expected tag 246)")
  let size := readU64 data (offset + 8)
  for i in [:size.toNat] do
    let elemRaw := readU64 data (offset + 24 + 8 * i)
    validateElem elemRaw

/-- Validate an `Option α` (tag 0: none, tag 1: some). Accepts `lean_box(0)` as none. -/
partial def validateOption (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    (validateSome : UInt64 → ShapeChecker Unit) : ShapeChecker Unit := do
  if isScalar raw then
    if unboxScalar raw != 0 then
      throw (.typeError 0 ["Option"] "none (lean_box(0))" s!"scalar {unboxScalar raw}")
    return ()
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  match info.header.tag.toNat with
  | 0 =>
    if info.header.other.toNat != 0 then
      throw (.arityError offset "Option.none" 0 info.header.other.toNat)
  | 1 =>
    if info.header.other.toNat != 1 then
      throw (.arityError offset "Option.some" 1 info.header.other.toNat)
    validateSome (getPtrField data offset info 0)
  | _ =>
    throw (.tagError offset info.header.tag "Option (expected tags 0-1)")

/-- Validate a `Prod α β` (tag 0, 2 pointer fields). -/
def validateProd (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    (validateFst validateSnd : UInt64 → ShapeChecker Unit) : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["Prod"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  if info.header.tag != 0 then
    throw (.tagError offset info.header.tag "Prod (expected tag 0)")
  if info.header.other.toNat != 2 then
    throw (.arityError offset "Prod" 2 info.header.other.toNat)
  validateFst (getPtrField data offset info 0)
  validateSnd (getPtrField data offset info 1)

/-- Recursively validate an `Expr` object (tags 0-11: bvar through proj). -/
partial def validateExpr (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["Expr"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  let tag := info.header.tag
  let numObjs := info.header.other.toNat
  match tag.toNat with
  | 0 => -- Expr.bvar
    if numObjs != 1 then throw (.arityError offset "Expr.bvar" 1 numObjs)
    validateNat data (getPtrField data offset info 0) baseAddr offset
  | 1 => -- Expr.fvar
    if numObjs != 1 then throw (.arityError offset "Expr.fvar" 1 numObjs)
    validateNameWrapper data (getPtrField data offset info 0) baseAddr "FVarId"
  | 2 => -- Expr.mvar
    if numObjs != 1 then throw (.arityError offset "Expr.mvar" 1 numObjs)
    validateNameWrapper data (getPtrField data offset info 0) baseAddr "MVarId"
  | 3 => -- Expr.sort
    if numObjs != 1 then throw (.arityError offset "Expr.sort" 1 numObjs)
    validateLevel data (getPtrField data offset info 0) baseAddr
  | 4 => -- Expr.const: Name, List Level
    if numObjs != 2 then throw (.arityError offset "Expr.const" 2 numObjs)
    validateName data (getPtrField data offset info 0) baseAddr
    validateList data (getPtrField data offset info 1) baseAddr
      (validateLevel data · baseAddr)
  | 5 => -- Expr.app
    if numObjs != 2 then throw (.arityError offset "Expr.app" 2 numObjs)
    validateExpr data (getPtrField data offset info 0) baseAddr
    validateExpr data (getPtrField data offset info 1) baseAddr
  | 6 => -- Expr.lam: Name, Expr, Expr
    if numObjs != 3 then throw (.arityError offset "Expr.lam" 3 numObjs)
    validateName data (getPtrField data offset info 0) baseAddr
    validateExpr data (getPtrField data offset info 1) baseAddr
    validateExpr data (getPtrField data offset info 2) baseAddr
  | 7 => -- Expr.forallE: Name, Expr, Expr
    if numObjs != 3 then throw (.arityError offset "Expr.forallE" 3 numObjs)
    validateName data (getPtrField data offset info 0) baseAddr
    validateExpr data (getPtrField data offset info 1) baseAddr
    validateExpr data (getPtrField data offset info 2) baseAddr
  | 8 => -- Expr.letE: Name, Expr, Expr, Expr
    if numObjs != 4 then throw (.arityError offset "Expr.letE" 4 numObjs)
    validateName data (getPtrField data offset info 0) baseAddr
    validateExpr data (getPtrField data offset info 1) baseAddr
    validateExpr data (getPtrField data offset info 2) baseAddr
    validateExpr data (getPtrField data offset info 3) baseAddr
  | 9 => -- Expr.lit
    if numObjs != 1 then throw (.arityError offset "Expr.lit" 1 numObjs)
    validateLiteral data (getPtrField data offset info 0) baseAddr
  | 10 => -- Expr.mdata: MData, Expr
    if numObjs != 2 then throw (.arityError offset "Expr.mdata" 2 numObjs)
    -- MData is complex; just verify it's a valid object
    let mdataRaw := getPtrField data offset info 0
    if !isScalar mdataRaw then
      let _ ← lookupObject (mdataRaw.toNat - baseAddr)
    validateExpr data (getPtrField data offset info 1) baseAddr
  | 11 => -- Expr.proj: typeName (Name), idx (Nat), struct (Expr)
    if numObjs != 3 then throw (.arityError offset "Expr.proj" 3 numObjs)
    validateName data (getPtrField data offset info 0) baseAddr
    validateNat data (getPtrField data offset info 1) baseAddr offset
    validateExpr data (getPtrField data offset info 2) baseAddr
  | _ =>
    throw (.tagError offset tag "Expr (expected tags 0-11)")
where
  validateNameWrapper (data : ByteArray) (raw : UInt64) (baseAddr : Nat) (typeName : String)
      : ShapeChecker Unit := do
    if isScalar raw then
      throw (.typeError 0 [typeName] "heap object" "scalar")
    let offset := raw.toNat - baseAddr
    if ← isVisited offset then return ()
    markVisited offset
    let info ← lookupObject offset
    if info.header.tag != 0 then
      throw (.tagError offset info.header.tag s!"{typeName} (expected tag 0)")
    if info.header.other.toNat != 1 then
      throw (.arityError offset typeName 1 info.header.other.toNat)
    validateName data (getPtrField data offset info 0) baseAddr

end ShapeChecker

end OleanLoader
