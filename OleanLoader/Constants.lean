import OleanLoader.ShapeCheck

/-!
Layer 2 continued: type-aware validation of `ConstantInfo`, `ConstantVal`, `Import`,
`ReducibilityHints`, `RecursorRule`, and the root `ModuleData` object. Each validator
checks tag, arity, pointer fields, and scalar-area enums/bools against the expected layout.
-/

namespace OleanLoader

namespace ShapeChecker

-- ========== Scalar area helpers ==========

/-- Read a raw byte from the scalar area of an object.
    Scalar area starts at: objOff + 8 (header) + 8*numPtrs (pointer fields). -/
private def readScalarAreaByte (data : ByteArray) (objOff : Nat) (numPtrs : Nat)
    (scalarIdx : Nat) : UInt8 :=
  data.get! (objOff + 8 + 8 * numPtrs + scalarIdx)

/-- Validate a Bool in the scalar area (raw byte must be 0 or 1). -/
private def validateScalarAreaBool (data : ByteArray) (objOff : Nat) (numPtrs : Nat)
    (scalarIdx : Nat) (context : String) : ShapeChecker Unit := do
  let b := readScalarAreaByte data objOff numPtrs scalarIdx
  if b > 1 then
    throw (.typeError objOff [context] "Bool (0 or 1)" s!"byte {b.toNat}")

/-- Validate an enum byte in the scalar area (must be in [0, maxVal]). -/
private def validateScalarAreaEnum (data : ByteArray) (objOff : Nat) (numPtrs : Nat)
    (scalarIdx : Nat) (context : String) (maxVal : Nat) : ShapeChecker Unit := do
  let b := readScalarAreaByte data objOff numPtrs scalarIdx
  if b.toNat > maxVal then
    throw (.typeError objOff [context] s!"0-{maxVal}" s!"byte {b.toNat}")

-- ========== Type validators ==========

/-- Validate `ReducibilityHints` (scalar 0=opaque, 1=abbrev; heap tag 2=regular with UInt32 depth). -/
def validateReducibilityHints (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    let v := unboxScalar raw
    -- Scalar encodings: 0 = opaque, 1 = abbrev.
    -- v=2 (regular) carries a UInt32 payload and is always a heap object, never a scalar.
    if v > 1 then
      throw (.typeError 0 ["ReducibilityHints"] "scalar 0 or 1" s!"scalar {v}")
    return ()
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  match info.header.tag.toNat with
  | 0 | 1 => pure ()
  | 2 =>
    if info.header.other.toNat != 0 then
      throw (.arityError offset "ReducibilityHints.regular" 0 info.header.other.toNat)
  | _ =>
    throw (.tagError offset info.header.tag "ReducibilityHints (expected tags 0-2)")

/-- Validate a `RecursorRule` object (tag 0, 3 fields: ctor Name, nfields Nat, rhs Expr). -/
def validateRecursorRule (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["RecursorRule"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  if info.header.tag != 0 then
    throw (.tagError offset info.header.tag "RecursorRule (expected tag 0)")
  if info.header.other.toNat != 3 then
    throw (.arityError offset "RecursorRule" 3 info.header.other.toNat)
  validateName data (getPtrField data offset info 0) baseAddr
  validateNat data (getPtrField data offset info 1) baseAddr offset
  validateExpr data (getPtrField data offset info 2) baseAddr

/-- Validate an Import object.
    Layout: 1 pointer field (module : Name), then 3 scalar bool bytes
    (importAll, isExported, isMeta) in the scalar area. -/
def validateImport (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["Import"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  if info.header.tag != 0 then
    throw (.tagError offset info.header.tag "Import (expected tag 0)")
  -- Import has exactly 1 pointer field (module : Name); the 3 bool fields
  -- (importAll, isExported, isMeta) are unboxed scalar bytes in the scalar area.
  if info.header.other.toNat != 1 then
    throw (.arityError offset "Import" 1 info.header.other.toNat)
  validateName data (getPtrField data offset info 0) baseAddr
  validateScalarAreaBool data offset 1 0 "Import.importAll"
  validateScalarAreaBool data offset 1 1 "Import.isExported"
  validateScalarAreaBool data offset 1 2 "Import.isMeta"

/-- Validate the ConstantVal sub-object nested inside any *Val object.
    `extends ConstantVal` stores toConstantVal as a separate heap object at field 0.
    ConstantVal has 3 pointer fields: name, levelParams, type. -/
private def validateConstantVal (data : ByteArray) (valOff : Nat) (vi : ObjectInfo)
    (baseAddr : Nat) (typeName : String) : ShapeChecker Unit := do
  let cvRaw := getPtrField data valOff vi 0
  if isScalar cvRaw then
    throw (.typeError valOff [typeName, "ConstantVal"] "heap object" "scalar")
  let cvOff := cvRaw.toNat - baseAddr
  if ← isVisited cvOff then return ()
  markVisited cvOff
  let cvInfo ← lookupObject cvOff
  if cvInfo.header.tag != 0 then
    throw (.tagError cvOff cvInfo.header.tag s!"{typeName}.ConstantVal (expected tag 0)")
  if cvInfo.header.other.toNat != 3 then
    throw (.arityError cvOff s!"{typeName}.ConstantVal" 3 cvInfo.header.other.toNat)
  validateName data (getPtrField data cvOff cvInfo 0) baseAddr
  validateList data (getPtrField data cvOff cvInfo 1) baseAddr (validateName data · baseAddr)
  validateExpr data (getPtrField data cvOff cvInfo 2) baseAddr

/-- Common validation for *Val objects (all extend ConstantVal).
    Checks tag==0, numObjs==expectedFields, validates the nested ConstantVal at
    field 0, then runs validateExtra for *Val-specific fields (indices 1..n). -/
private def validateValFields (data : ByteArray) (valOff : Nat) (vi : ObjectInfo)
    (baseAddr : Nat) (typeName : String) (expectedFields : Nat)
    (validateExtra : ShapeChecker Unit) : ShapeChecker Unit := do
  if vi.header.tag != 0 then
    throw (.tagError valOff vi.header.tag s!"{typeName} (expected tag 0)")
  if vi.header.other.toNat != expectedFields then
    throw (.arityError valOff typeName expectedFields vi.header.other.toNat)
  validateConstantVal data valOff vi baseAddr typeName
  validateExtra

/-- Validate a `ConstantInfo` wrapper (tags 0-7) and its nested `*Val` object.
    Each variant (AxiomVal, DefinitionVal, TheoremVal, etc.) has specific pointer and scalar fields. -/
partial def validateConstantInfo (data : ByteArray) (raw : UInt64) (baseAddr : Nat)
    : ShapeChecker Unit := do
  if isScalar raw then
    throw (.typeError 0 ["ConstantInfo"] "heap object" "scalar")
  let offset := raw.toNat - baseAddr
  if ← isVisited offset then return ()
  markVisited offset
  let info ← lookupObject offset
  let tag := info.header.tag
  if tag.toNat > 7 then
    throw (.tagError offset tag "ConstantInfo (expected tags 0-7)")
  if info.header.other.toNat != 1 then
    throw (.arityError offset "ConstantInfo" 1 info.header.other.toNat)
  let valRaw := getPtrField data offset info 0
  if isScalar valRaw then
    throw (.typeError offset ["ConstantInfo.*Val"] "heap object" "scalar")
  let valOff := valRaw.toNat - baseAddr
  if ← isVisited valOff then return ()
  markVisited valOff
  let vi ← lookupObject valOff
  let np := vi.header.other.toNat  -- number of pointer fields in *Val
  match tag.toNat with
  | 0 => -- AxiomVal: { toConstantVal(0) | isUnsafe(scalar[0]) }
    validateValFields data valOff vi baseAddr "AxiomVal" 1 do
      validateScalarAreaBool data valOff np 0 "AxiomVal.isUnsafe"
  | 1 => -- DefinitionVal: { toConstantVal(0), value(1), hints(2), all(3) | safety(scalar[0]) }
    validateValFields data valOff vi baseAddr "DefinitionVal" 4 do
      validateExpr data (getPtrField data valOff vi 1) baseAddr
      validateReducibilityHints (getPtrField data valOff vi 2) baseAddr
      validateList data (getPtrField data valOff vi 3) baseAddr (validateName data · baseAddr)
      validateScalarAreaEnum data valOff np 0 "DefinitionSafety" 2
  | 2 => -- TheoremVal: { toConstantVal(0), value(1), all(2) }
    validateValFields data valOff vi baseAddr "TheoremVal" 3 do
      validateExpr data (getPtrField data valOff vi 1) baseAddr
      validateList data (getPtrField data valOff vi 2) baseAddr (validateName data · baseAddr)
  | 3 => -- OpaqueVal: { toConstantVal(0), value(1), all(2) | isUnsafe(scalar[0]) }
    validateValFields data valOff vi baseAddr "OpaqueVal" 3 do
      validateExpr data (getPtrField data valOff vi 1) baseAddr
      validateList data (getPtrField data valOff vi 2) baseAddr (validateName data · baseAddr)
      validateScalarAreaBool data valOff np 0 "OpaqueVal.isUnsafe"
  | 4 => -- QuotVal: { toConstantVal(0) | kind(scalar[0]) }
    validateValFields data valOff vi baseAddr "QuotVal" 1 do
      validateScalarAreaEnum data valOff np 0 "QuotKind" 3
  | 5 => -- InductiveVal: { toConstantVal(0), numParams(1), numIndices(2), all(3), ctors(4), numNested(5) | isRec(sc[0]), isUnsafe(sc[1]), isReflexive(sc[2]) }
    validateValFields data valOff vi baseAddr "InductiveVal" 6 do
      validateNat data (getPtrField data valOff vi 1) baseAddr valOff
      validateNat data (getPtrField data valOff vi 2) baseAddr valOff
      validateList data (getPtrField data valOff vi 3) baseAddr (validateName data · baseAddr)
      validateList data (getPtrField data valOff vi 4) baseAddr (validateName data · baseAddr)
      validateNat data (getPtrField data valOff vi 5) baseAddr valOff
      validateScalarAreaBool data valOff np 0 "InductiveVal.isRec"
      validateScalarAreaBool data valOff np 1 "InductiveVal.isUnsafe"
      validateScalarAreaBool data valOff np 2 "InductiveVal.isReflexive"
  | 6 => -- ConstructorVal: { toConstantVal(0), induct(1), cidx(2), numParams(3), numFields(4) | isUnsafe(sc[0]) }
    validateValFields data valOff vi baseAddr "ConstructorVal" 5 do
      validateName data (getPtrField data valOff vi 1) baseAddr
      validateNat data (getPtrField data valOff vi 2) baseAddr valOff
      validateNat data (getPtrField data valOff vi 3) baseAddr valOff
      validateNat data (getPtrField data valOff vi 4) baseAddr valOff
      validateScalarAreaBool data valOff np 0 "ConstructorVal.isUnsafe"
  | 7 => -- RecursorVal: { toConstantVal(0), all(1), numParams(2), numIndices(3), numMotives(4), numMinors(5), rules(6) | k(sc[0]), isUnsafe(sc[1]) }
    validateValFields data valOff vi baseAddr "RecursorVal" 7 do
      validateList data (getPtrField data valOff vi 1) baseAddr (validateName data · baseAddr)
      validateNat data (getPtrField data valOff vi 2) baseAddr valOff
      validateNat data (getPtrField data valOff vi 3) baseAddr valOff
      validateNat data (getPtrField data valOff vi 4) baseAddr valOff
      validateNat data (getPtrField data valOff vi 5) baseAddr valOff
      validateList data (getPtrField data valOff vi 6) baseAddr
        (validateRecursorRule data · baseAddr)
      validateScalarAreaBool data valOff np 0 "RecursorVal.k"
      validateScalarAreaBool data valOff np 1 "RecursorVal.isUnsafe"
  | _ => throw (.tagError offset tag "ConstantInfo (expected tags 0-7)")

/-- Validate an EnvExtensionEntry by checking pointer validity only.
    The entry payload is extension-specific and opaque to the validator; we cannot
    know its type, so we merely confirm the pointer is not dangling. -/
def skipOpaque (raw : UInt64) (baseAddr : Nat) : ShapeChecker Unit := do
  if isScalar raw then return ()
  let _ ← lookupObject (raw.toNat - baseAddr)

/-- Validate the root ModuleData object and all objects it transitively references.
    ModuleData layout (v4.28.0): 5 pointer fields followed by an unboxed scalar Bool:
      f0: imports         : Array Import
      f1: constNames      : Array Name
      f2: constants       : Array ConstantInfo
      f3: extraConstNames : Array Name
      f4: entries         : Array (Name × Array EnvExtensionEntry)
      isModule            : Bool (scalar byte in scalar area, not a pointer field) -/
partial def validateModuleData (data : ByteArray) (rootOffset : Nat) (baseAddr : Nat)
    : ShapeChecker Unit := do
  let info ← lookupObject rootOffset
  if info.header.tag != 0 then
    throw (.tagError rootOffset info.header.tag "ModuleData (expected tag 0)")
  let numObjs := info.header.other.toNat
  if numObjs < 5 then
    throw (.arityError rootOffset "ModuleData" 5 numObjs)
  let f0 := getPtrField data rootOffset info 0
  let f1 := getPtrField data rootOffset info 1
  let f2 := getPtrField data rootOffset info 2
  let f3 := getPtrField data rootOffset info 3
  let f4 := getPtrField data rootOffset info 4
  validateArray data f0 baseAddr (validateImport data · baseAddr)
  validateArray data f1 baseAddr (validateName data · baseAddr)
  validateArray data f2 baseAddr (validateConstantInfo data · baseAddr)
  validateArray data f3 baseAddr (validateName data · baseAddr)
  validateArray data f4 baseAddr fun entryRaw => do
    validateProd data entryRaw baseAddr
      (validateName data · baseAddr)
      (fun arrRaw => validateArray data arrRaw baseAddr (skipOpaque · baseAddr))

end ShapeChecker

end OleanLoader
