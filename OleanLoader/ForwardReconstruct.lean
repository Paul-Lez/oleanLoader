import Std
import Lean
import OleanLoader.Error
import OleanLoader.Object
import OleanLoader.Structural
import OleanLoader.ShapeCheck

/-!
Forward-pass (bottom-up) reconstruction of live Lean objects from validated `.olean` data.

Instead of recursing top-down from the root (as `Reconstruct.lean` does), we exploit the
compacted region's topological invariant: objects at lower offsets are always referenced by
objects at higher offsets. A single linear scan in offset order builds a generic `ReconValue`
tree, then typed extraction functions interpret it top-down from the root.

**Phase 1 (forward pass):** Walk every object in offset order. For each object, resolve its
pointer fields (which are guaranteed to already be in the `built` map), read scalar bytes,
and store a `ReconValue` node.

**Phase 2 (extraction):** Starting from the root `ModuleData` node, type-directed functions
convert the `ReconValue` tree into live `Name`, `Level`, `Expr`, `ConstantInfo`, etc.
-/

namespace OleanLoader.ForwardReconstruct

open Lean

-- ════════════════════════════════════════════════════════════════════
-- Phase 1: Forward pass — build untyped ReconValue tree
-- ════════════════════════════════════════════════════════════════════

/-- A generic reconstructed value. Typed interpretation is deferred to Phase 2. -/
inductive ReconValue where
  /-- A scalar (unboxed) pointer value, e.g. `lean_box(0)` for `Name.anonymous`. -/
  | scalar     : Nat → ReconValue
  /-- A constructor object: tag, resolved pointer fields, raw scalar bytes. -/
  | ctor       : UInt8 → Array ReconValue → ByteArray → ReconValue
  /-- A heap string object. -/
  | string     : String → ReconValue
  /-- A heap MPZ natural number. -/
  | nat        : Nat → ReconValue
  /-- A polymorphic array with resolved elements. -/
  | array      : Array ReconValue → ReconValue
  /-- An object type we don't need to interpret (thunk, task, ref, etc.). -/
  | other      : ReconValue
  deriving Inhabited

/-- State for the forward pass. -/
structure FwdState where
  data     : ByteArray
  baseAddr : Nat
  omap     : OffsetMap
  built    : Std.HashMap Nat ReconValue := {}

/-- Forward-pass monad. -/
abbrev FwdM := ExceptT String (StateM FwdState)

/-- Resolve a raw pointer value to an already-built `ReconValue`. -/
private def resolveRaw (raw : UInt64) : FwdM ReconValue := do
  if ShapeChecker.isScalar raw then
    return .scalar (ShapeChecker.unboxScalar raw)
  let offset := raw.toNat - (← get).baseAddr
  match (← get).built[offset]? with
  | some v => return v
  | none => throw s!"forward reference to offset {offset} not yet built"

/-- Build a `ReconValue` for the object at `offset`. -/
private def buildAtOffset (offset : Nat) (info : ObjectInfo) : FwdM ReconValue := do
  let s ← get
  let tag := info.header.tag
  if tag == stringTag then
    let size := ShapeChecker.readU64 s.data (offset + 8)
    let dataStart := offset + 32
    let strBytes := s.data.extract dataStart (dataStart + size.toNat - 1)
    match String.fromUTF8? strBytes with
    | some str => return .string str
    | none => throw s!"String: invalid UTF-8 at {offset}"
  else if tag == mpzTag then
    -- GMP layout: header(8) + _mp_alloc(4) + _mp_size(4) + _mp_d(8) + limbs...
    let b0 := (s.data.get! (offset + 12)).toNat
    let b1 := (s.data.get! (offset + 13)).toNat
    let b2 := (s.data.get! (offset + 14)).toNat
    let b3 := (s.data.get! (offset + 15)).toNat
    let mpSizeRaw := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
    if mpSizeRaw &&& (1 <<< 31) != 0 then throw s!"Nat: negative MPZ at {offset}"
    let numLimbs := mpSizeRaw
    if numLimbs == 0 then return .nat 0
    let limbsStart := offset + 24
    let mut result : Nat := 0
    for i in [:numLimbs] do
      let lOff := limbsStart + 8 * i
      let limb := ShapeChecker.readU64 s.data lOff
      result := result + limb.toNat * (2 ^ (64 * i))
    return .nat result
  else if tag == arrayTag then
    let size := ShapeChecker.readU64 s.data (offset + 8)
    let mut elems := Array.mkEmpty size.toNat
    for i in [:size.toNat] do
      let elemRaw := ShapeChecker.readU64 s.data (offset + 24 + 8 * i)
      elems := elems.push (← resolveRaw elemRaw)
    return .array elems
  else if tag <= maxCtorTag then
    let n := info.header.other.toNat
    -- Resolve pointer fields
    let mut fields := Array.mkEmpty n
    for i in [:n] do
      let raw := ShapeChecker.getPtrField s.data offset info i
      fields := fields.push (← resolveRaw raw)
    -- Copy scalar bytes
    let scalarStart := offset + 8 + 8 * n
    let scalarEnd := offset + info.size
    let scalarBytes := s.data.extract scalarStart scalarEnd
    return .ctor tag fields scalarBytes
  else
    -- thunk, task, ref, promise, structArray, scalarArray — not needed for reconstruction
    return .other

/-- Run the forward pass: process every object in offset order. -/
private def runForwardPass : FwdM Unit := do
  let entries := (← get).omap.entries.toArray
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  for (offset, info) in sorted do
    let val ← buildAtOffset offset info
    modify fun s => { s with built := s.built.insert offset val }

-- ════════════════════════════════════════════════════════════════════
-- Phase 2: Type-directed extraction from ReconValue tree
-- ════════════════════════════════════════════════════════════════════

/-- Extraction monad (pure, error-only). -/
abbrev ExtractM := Except String

private def extractString : ReconValue → ExtractM String
  | .string s => .ok s
  | _ => .error "expected String"

private def extractNat : ReconValue → ExtractM Nat
  | .nat n => .ok n
  | .scalar n => .ok n
  | _ => .error "expected Nat"

-- ────────── Name ──────────

partial def extractName : ReconValue → ExtractM Name
  | .scalar 0 => .ok .anonymous
  | .ctor 0 _ _ => .ok .anonymous
  | .ctor 1 fields _ => do
    let pre ← extractName fields[0]!
    let str ← extractString fields[1]!
    .ok (.str pre str)
  | .ctor 2 fields _ => do
    let pre ← extractName fields[0]!
    let num ← extractNat fields[1]!
    .ok (.num pre num)
  | _ => .error "expected Name"

-- ────────── Wrapper types (FVarId, MVarId, LMVarId) ──────────

/-- Extract a Name from a wrapper struct (e.g. FVarId, MVarId, LMVarId) that has
    a single Name field. -/
private def extractNameFromWrapper : ReconValue → ExtractM Name
  | .ctor _ fields _ => extractName fields[0]!
  | _ => .error "expected name wrapper struct"

-- ────────── Level ──────────

partial def extractLevel : ReconValue → ExtractM Level
  | .scalar 0 => .ok .zero
  | .ctor 0 _ _ => .ok .zero
  | .ctor 1 fields _ =>
    if fields.size == 1 then do
      .ok (.succ (← extractLevel fields[0]!))
    else .error s!"Level.succ: expected 1 field, got {fields.size}"
  | .ctor 2 fields _ =>
    if fields.size == 2 then do
      .ok (.max (← extractLevel fields[0]!) (← extractLevel fields[1]!))
    else .error s!"Level.max: expected 2 fields, got {fields.size}"
  | .ctor 3 fields _ => do
    .ok (.imax (← extractLevel fields[0]!) (← extractLevel fields[1]!))
  | .ctor 4 fields _ => do
    .ok (.param (← extractName fields[0]!))
  | .ctor 5 fields _ => do
    let inner ← extractNameFromWrapper fields[0]!
    .ok (.mvar ⟨inner⟩)
  | _ => .error "expected Level"

-- ────────── Generic containers ──────────

partial def extractList (v : ReconValue) (f : ReconValue → ExtractM α) : ExtractM (List α) :=
  match v with
  | .scalar 0 => .ok []
  | .ctor 0 _ _ => .ok []
  | .ctor 1 fields _ => do
    let head ← f fields[0]!
    let tail ← extractList fields[1]! f
    .ok (head :: tail)
  | _ => .error "expected List"

def extractArrayOf (v : ReconValue) (f : ReconValue → ExtractM α) : ExtractM (Array α) :=
  match v with
  | .array elems => elems.mapM f
  | _ => .error "expected Array"

-- ────────── Scalar area helpers ──────────

private def scalarBool (scalarBytes : ByteArray) (idx : Nat) : Bool :=
  scalarBytes.get! idx != 0

private def scalarUInt8 (scalarBytes : ByteArray) (idx : Nat) : UInt8 :=
  scalarBytes.get! idx

private def scalarUInt32 (scalarBytes : ByteArray) (idx : Nat) : UInt32 :=
  let b0 := (scalarBytes.get! idx).toUInt32
  let b1 := (scalarBytes.get! (idx + 1)).toUInt32
  let b2 := (scalarBytes.get! (idx + 2)).toUInt32
  let b3 := (scalarBytes.get! (idx + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

-- ────────── BinderInfo / nonDep ──────────

private def extractBinderInfo (scalarBytes : ByteArray) : ExtractM BinderInfo :=
  -- Expr scalars: bytes 0-7 = Data (packed UInt64), byte 8 = BinderInfo
  match (scalarBytes.get! 8).toNat with
  | 0 => .ok .default
  | 1 => .ok .implicit
  | 2 => .ok .strictImplicit
  | 3 => .ok .instImplicit
  | v => .error s!"BinderInfo: unexpected byte {v}"

private def extractNonDep (scalarBytes : ByteArray) : Bool :=
  scalarBytes.get! 8 != 0

-- ────────── Expr ──────────

partial def extractExpr : ReconValue → ExtractM Expr
  | .ctor 0 fields _ => do -- bvar
    .ok (.bvar (← extractNat fields[0]!))
  | .ctor 1 fields _ =>
    if fields.size == 1 then do -- fvar: unwrap FVarId
      let name ← extractNameFromWrapper fields[0]!
      .ok (.fvar ⟨name⟩)
    else .error s!"Expr.fvar: expected 1 field, got {fields.size}"
  | .ctor 2 fields _ =>
    if fields.size == 1 then do -- mvar: unwrap MVarId
      let name ← extractNameFromWrapper fields[0]!
      .ok (.mvar ⟨name⟩)
    else .error s!"Expr.mvar: expected 1 field, got {fields.size}"
  | .ctor 3 fields _ =>
    if fields.size == 1 then do -- sort
      .ok (.sort (← extractLevel fields[0]!))
    else .error s!"Expr.sort: expected 1 field, got {fields.size}"
  | .ctor 4 fields _ => do -- const
    let name ← extractName fields[0]!
    let levels ← extractList fields[1]! extractLevel
    .ok (.const name levels)
  | .ctor 5 fields _ => do -- app
    .ok (.app (← extractExpr fields[0]!) (← extractExpr fields[1]!))
  | .ctor 6 fields sc => do -- lam
    let bName ← extractName fields[0]!
    let ty ← extractExpr fields[1]!
    let body ← extractExpr fields[2]!
    let bi ← extractBinderInfo sc
    .ok (.lam bName ty body bi)
  | .ctor 7 fields sc => do -- forallE
    let bName ← extractName fields[0]!
    let ty ← extractExpr fields[1]!
    let body ← extractExpr fields[2]!
    let bi ← extractBinderInfo sc
    .ok (.forallE bName ty body bi)
  | .ctor 8 fields sc => do -- letE
    let bName ← extractName fields[0]!
    let ty ← extractExpr fields[1]!
    let val ← extractExpr fields[2]!
    let body ← extractExpr fields[3]!
    .ok (.letE bName ty val body (extractNonDep sc))
  | .ctor 9 fields _ => do -- lit: field 0 is the Literal wrapper
    let lit ← extractLiteral fields[0]!
    .ok (.lit lit)
  | .ctor 10 fields _ => do -- mdata: drop metadata (known limitation)
    .ok (.mdata {} (← extractExpr fields[1]!))
  | .ctor 11 fields _ => do -- proj
    let tName ← extractName fields[0]!
    let idx ← extractNat fields[1]!
    let struct ← extractExpr fields[2]!
    .ok (.proj tName idx struct)
  | _ => .error "expected Expr"

where
  extractLiteral : ReconValue → ExtractM Literal
    | .ctor 0 fields _ => do .ok (.natVal (← extractNat fields[0]!))
    | .ctor 1 fields _ => do .ok (.strVal (← extractString fields[0]!))
    | _ => .error "expected Literal"

-- ────────── ReducibilityHints ──────────

private def extractReducibilityHints : ReconValue → ExtractM ReducibilityHints
  | .scalar 0 => .ok .opaque
  | .scalar 1 => .ok .abbrev
  | .ctor 0 _ _ => .ok .opaque
  | .ctor 1 _ _ => .ok .abbrev
  | .ctor 2 _ sc => .ok (.regular (scalarUInt32 sc 0))
  | _ => .error "expected ReducibilityHints"

-- ────────── RecursorRule ──────────

private def extractRecursorRule : ReconValue → ExtractM RecursorRule
  | .ctor _ fields _ => do
    let ctor ← extractName fields[0]!
    let nfields ← extractNat fields[1]!
    let rhs ← extractExpr fields[2]!
    .ok { ctor, nfields, rhs }
  | _ => .error "expected RecursorRule"

-- ────────── ConstantVal (shared base for all *Val types) ──────────

/-- Extract the ConstantVal pointed to by field 0 of a *Val object. -/
private def extractConstantVal : ReconValue → ExtractM (Name × List Name × Expr)
  | .ctor _ fields _ => do
    let name ← extractName fields[0]!
    let lps ← extractList fields[1]! extractName
    let ty ← extractExpr fields[2]!
    .ok (name, lps, ty)
  | _ => .error "expected ConstantVal"

-- ────────── ConstantInfo ──────────

/-- Extract a `ConstantInfo` from a ConstantInfo wrapper (tags 0-7).
    The wrapper has 1 pointer field pointing to the *Val object. -/
partial def extractConstantInfo : ReconValue → ExtractM ConstantInfo
  | .ctor tag fields _ => do
    -- The wrapper points to the *Val object at field 0
    let val := fields[0]!
    match tag.toNat with
    | 0 => extractAxiomInfo val
    | 1 => extractDefnInfo val
    | 2 => extractThmInfo val
    | 3 => extractOpaqueInfo val
    | 4 => extractQuotInfo val
    | 5 => extractInductInfo val
    | 6 => extractCtorInfo val
    | 7 => extractRecInfo val
    | t => .error s!"ConstantInfo: unexpected tag {t}"
  | _ => .error "expected ConstantInfo"
where
  extractAxiomInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let isUnsafe := scalarBool sc 0
      .ok (.axiomInfo { name, levelParams := lps, type := ty, isUnsafe })
    | _ => .error "expected AxiomVal"

  extractDefnInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let value ← extractExpr fields[1]!
      let hints ← extractReducibilityHints fields[2]!
      let all ← extractList fields[3]! extractName
      let safetyByte := scalarUInt8 sc 0
      let safety : DefinitionSafety := match safetyByte.toNat with
        | 0 => .unsafe | 1 => .safe | _ => .partial
      .ok (.defnInfo { name, levelParams := lps, type := ty, value, hints, safety, all })
    | _ => .error "expected DefinitionVal"

  extractThmInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields _ =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let value ← extractExpr fields[1]!
      let all ← extractList fields[2]! extractName
      .ok (.thmInfo { name, levelParams := lps, type := ty, value, all })
    | _ => .error "expected TheoremVal"

  extractOpaqueInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let value ← extractExpr fields[1]!
      let all ← extractList fields[2]! extractName
      let isUnsafe := scalarBool sc 0
      .ok (.opaqueInfo { name, levelParams := lps, type := ty, value, isUnsafe, all })
    | _ => .error "expected OpaqueVal"

  extractQuotInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let kindByte := scalarUInt8 sc 0
      let kind : QuotKind ← match kindByte.toNat with
        | 0 => .ok .type | 1 => .ok .ctor | 2 => .ok .lift | 3 => .ok .ind
        | v => .error s!"QuotKind: unexpected byte {v}"
      .ok (.quotInfo { name, levelParams := lps, type := ty, kind })
    | _ => .error "expected QuotVal"

  extractInductInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let numParams ← extractNat fields[1]!
      let numIndices ← extractNat fields[2]!
      let all ← extractList fields[3]! extractName
      let ctors ← extractList fields[4]! extractName
      let numNested ← extractNat fields[5]!
      let isRec := scalarBool sc 0
      let isUnsafe := scalarBool sc 1
      let isReflexive := scalarBool sc 2
      .ok (.inductInfo {
        name, levelParams := lps, type := ty, numParams, numIndices,
        all, ctors, numNested, isRec, isUnsafe, isReflexive
      })
    | _ => .error "expected InductiveVal"

  extractCtorInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let induct ← extractName fields[1]!
      let cidx ← extractNat fields[2]!
      let numParams ← extractNat fields[3]!
      let numFields ← extractNat fields[4]!
      let isUnsafe := scalarBool sc 0
      .ok (.ctorInfo {
        name, levelParams := lps, type := ty, induct, cidx, numParams, numFields, isUnsafe
      })
    | _ => .error "expected ConstructorVal"

  extractRecInfo (val : ReconValue) : ExtractM ConstantInfo := do
    match val with
    | .ctor _ fields sc =>
      let (name, lps, ty) ← extractConstantVal fields[0]!
      let all ← extractList fields[1]! extractName
      let numParams ← extractNat fields[2]!
      let numIndices ← extractNat fields[3]!
      let numMotives ← extractNat fields[4]!
      let numMinors ← extractNat fields[5]!
      let rules ← extractList fields[6]! extractRecursorRule
      let k := scalarBool sc 0
      let isUnsafe := scalarBool sc 1
      .ok (.recInfo {
        name, levelParams := lps, type := ty, all, numParams, numIndices,
        numMotives, numMinors, rules, k, isUnsafe
      })
    | _ => .error "expected RecursorVal"

-- ────────── Import ──────────

private def extractImport : ReconValue → ExtractM Import
  | .ctor _ fields sc => do
    let module ← extractName fields[0]!
    let importAll := scalarBool sc 0
    let isExported := scalarBool sc 1
    let isMeta := scalarBool sc 2
    .ok { module, importAll, isExported, isMeta }
  | _ => .error "expected Import"

-- ════════════════════════════════════════════════════════════════════
-- Top-level entry point
-- ════════════════════════════════════════════════════════════════════

/-- Reconstruct all constants from a validated `.olean` file using the forward-pass strategy.
    Returns `(imports, constant map, ordered constant names)`. -/
def forwardReconstructModule (data : ByteArray) (offsetMap : OffsetMap) (baseAddr : Nat) :
    Except String (Array Import × Std.HashMap Name ConstantInfo × Array Name) := do
  -- Phase 1: forward pass
  let initState : FwdState := { data, baseAddr, omap := offsetMap }
  let (result, finalState) := (ExceptT.run runForwardPass).run initState
  match result with
  | .error e => .error s!"forward pass: {e}"
  | .ok () =>
    -- Phase 2: extract from root
    let rootOff := offsetMap.rootOffset
    match finalState.built[rootOff]? with
    | none => .error "root object not found in built map"
    | some rootVal => extractModuleRoot rootVal
where
  extractModuleRoot (root : ReconValue) :
      Except String (Array Import × Std.HashMap Name ConstantInfo × Array Name) := do
    match root with
    | .ctor _ fields _ =>
      if fields.size < 5 then .error s!"ModuleData: expected >= 5 fields, got {fields.size}"
      let imports ← extractArrayOf fields[0]! extractImport
      let constants ← extractArrayOf fields[2]! extractConstantInfo
      let mut cmap : Std.HashMap Name ConstantInfo := {}
      let mut corder : Array Name := #[]
      for ci in constants do
        cmap := cmap.insert ci.name ci
        corder := corder.push ci.name
      .ok (imports, cmap, corder)
    | _ => .error "root is not a constructor object"

end OleanLoader.ForwardReconstruct
