import OleanLoader
/-!
# OleanLoader test suite

Run with: `lake exe oleanloadertests`

Covers:
- Header validation (synthetic bytes)
- Structural validation (synthetic minimal olean)
- Type-aware validation (real stdlib oleans + hand-crafted malformation)
- Reconstruction via `reconstructModuleData` (real stdlib olean)
-/

open OleanLoader
open OleanLoader.Reconstruct

-- ========== Test harness ==========

private structure TestState where
  passed : Nat := 0
  failed : Nat := 0

private abbrev T := StateT TestState IO

private def pass_ (name : String) : T Unit := do
  IO.println s!"  PASS  {name}"
  modify fun s => { s with passed := s.passed + 1 }

private def fail_ (name : String) (msg : String) : T Unit := do
  IO.println s!"  FAIL  {name}: {msg}"
  modify fun s => { s with failed := s.failed + 1 }

private def check (name : String) (cond : Bool) (msg : String := "") : T Unit :=
  if cond then pass_ name else fail_ name msg

private def checkErr (name : String) {α : Type} (r : Except OleanError α) : T Unit :=
  match r with
  | .error _ => pass_ name
  | .ok _    => fail_ name "expected error but got ok"

private def checkErrStr (name : String) {α : Type} (r : Except String α) : T Unit :=
  match r with
  | .error _ => pass_ name
  | .ok _    => fail_ name "expected error but got ok"

private def checkOk (name : String) {α : Type} (r : Except OleanError α) : T Unit :=
  match r with
  | .ok _    => pass_ name
  | .error e => fail_ name (toString e)

private def checkOkStr (name : String) {α : Type} (r : Except String α) : T Unit :=
  match r with
  | .ok _    => pass_ name
  | .error e => fail_ name e

-- ========== Byte-building helpers ==========

private def u64LE (v : UInt64) : Array UInt8 :=
  #[ (v >>> 0).toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8
   , (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8 ]

private def u32LE (v : UInt32) : Array UInt8 :=
  #[ (v >>> 0).toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8 ]

private def u16LE (v : UInt16) : Array UInt8 :=
  #[ (v >>> 0).toUInt8, (v >>> 8).toUInt8 ]

private def zeroBytes (n : Nat) : Array UInt8 :=
  List.replicate n (0 : UInt8) |>.toArray

-- Build the 88-byte header:
--   [0-4]   "olean"
--   [5]     version (usually 2)
--   [6]     flags
--   [7-39]  leanVersion (33 bytes, null-padded)
--   [40-79] githash    (40 bytes, null-padded)
--   [80-87] baseAddr   (uint64 LE)
private def buildHeader (version : UInt8 := 2) (flags : UInt8 := 0)
    (baseAddr : UInt64 := 0x10000) : ByteArray :=
  let magic   : Array UInt8 := #[0x6F, 0x6C, 0x65, 0x61, 0x6E] -- "olean"
  let ver     : Array UInt8 := #[version]
  let flg     : Array UInt8 := #[flags]
  let leanVer : Array UInt8 := zeroBytes 33
  let hash    : Array UInt8 := zeroBytes 40
  let ba      : Array UInt8 := u64LE baseAddr
  ByteArray.mk (magic ++ ver ++ flg ++ leanVer ++ hash ++ ba)

-- Build one empty Array object (tag 246, size=0, capacity=0 → 24 bytes).
private def emptyArrayObj : Array UInt8 :=
  u32LE 0        -- rc = 0
  ++ u16LE 0     -- csSz (ignored for arrays; computeObjectSize uses size/capacity)
  ++ #[0]        -- other = 0
  ++ #[246]      -- tag = arrayTag
  ++ u64LE 0     -- size = 0
  ++ u64LE 0     -- capacity = 0

-- Build a ModuleData constructor object with 5 pointer fields.
-- `ptrs` must have exactly 5 entries (raw heap addresses of the 5 arrays).
-- Scalar area: isModule=false (0x00) + 7 padding bytes.
-- Total size: 8 (header) + 5*8 (ptrs) + 8 (scalar) = 56 bytes.
private def moduleDataObj (ptrs : Array UInt64) : Array UInt8 :=
  u32LE 0                  -- rc = 0
  ++ u16LE 56              -- csSz = 56
  ++ #[5]                  -- other = 5 (5 pointer fields)
  ++ #[0]                  -- tag = 0 (constructor)
  ++ (ptrs.foldl (fun acc p => acc ++ u64LE p) #[])
  ++ zeroBytes 8           -- scalar area: isModule=0 + 7 padding bytes

/-!
### Minimal valid olean

Layout (all offsets from file start):
  [0-87]   : header (88 bytes)
  [88-95]  : root pointer = address of ModuleData
  [96-119] : empty Array 0  (imports)
  [120-143]: empty Array 1  (constNames)
  [144-167]: empty Array 2  (constants)
  [168-191]: empty Array 3  (extraConstNames)
  [192-215]: empty Array 4  (entries)
  [216-271]: ModuleData (56 bytes)

baseAddr = 0x10000.  heap address of object at file offset F = F + 0x10000.
-/
private def minimalOlean : ByteArray :=
  let baseAddr : UInt64 := 0x10000
  let objsStart : UInt64 := 96  -- 88 (header) + 8 (rootPtr slot)
  let arr0Addr := objsStart + 0 * 24 + baseAddr   -- 0x10060
  let arr1Addr := objsStart + 1 * 24 + baseAddr   -- 0x10078
  let arr2Addr := objsStart + 2 * 24 + baseAddr   -- 0x10090
  let arr3Addr := objsStart + 3 * 24 + baseAddr   -- 0x100A8
  let arr4Addr := objsStart + 4 * 24 + baseAddr   -- 0x100C0
  let mdAddr   := objsStart + 5 * 24 + baseAddr   -- 0x100D8
  let header   := buildHeader (baseAddr := baseAddr)
  let rootPtr  := ByteArray.mk (u64LE mdAddr)
  let arrs     := ByteArray.mk (emptyArrayObj ++ emptyArrayObj ++ emptyArrayObj ++
                                emptyArrayObj ++ emptyArrayObj)
  let md       := ByteArray.mk (moduleDataObj #[arr0Addr, arr1Addr, arr2Addr,
                                                arr3Addr, arr4Addr])
  header ++ rootPtr ++ arrs ++ md

-- Variant: change imports-array tag (byte at file offset 103 = 96+7) from 246 to 0.
-- Keep csSz = 24 so the structural scan still treats it as a 24-byte object.
-- Type-check then fails: validateArray expects tag 246, gets tag 0.
private def malformedOlean_badArrayTag : ByteArray :=
  -- Array 0 header: offset 96.  Bytes: rc(4) csSz(2) other(1) tag(1)
  -- csSz is at offset 100 (u16LE), other at 102, tag at 103.
  -- For a constructor (tag=0, other=0, csSz=24): minSize = 8 + 8*0 = 8 ≤ 24  ✓
  let b := minimalOlean
  b.set! 103 0  -- tag: 246 → 0 (constructor)
  -- csSz stays 0; for a constructor, computeObjectSize uses csSz.
  -- csSz=0 < minSize=8 → sizeError.  Set csSz=24 to pass structural.
  |>.set! 100 24  -- csSz low byte = 24
  |>.set! 101 0   -- csSz high byte = 0

/-!
### Olean with a bogus Literal.natVal (the "bad nat" exploit)

This mirrors the FLT-proof exploit where `unsafeCast (-1 : Int)` produces
a Nat whose runtime representation is an `Int.negSucc 0` heap object (tag=1,
one pointer field) rather than a valid mpz (tag=250) or scalar.

Object layout (file offsets, baseAddr=0x10000):
  [96 ]  fake-nat  : tag=1 ctor, csSz=16, 1 ptr = scalar(lean_box(0)=1)
  [112]  Literal   : tag=0 (natVal), csSz=16, ptr → fake-nat
  [128]  Expr.lit  : tag=9, csSz=24, ptr → Literal,  scalar(Data)=0
  [152]  Expr.sort : tag=3, csSz=24, ptr=scalar(1=Level.zero), scalar(Data)=0
  [176]  ConstVal  : tag=0, csSz=32, ptrs=[scalar(1=anon), scalar(1=[]), Expr.sort]
  [208]  DefnVal   : tag=0, csSz=48, ptrs=[ConstVal,Expr.lit,scalar(1=hints),scalar(1=[])]
                     scalar[0]=1(safe)
  [256]  ConstInfo : tag=1(defnInfo), csSz=16, ptr → DefnVal
  [272]  constNamesArr : Array(1)=[scalar 1 = Name.anonymous]
  [304]  constantsArr  : Array(1)=[ConstInfo]
  [336]  imports empty array
  [360]  extraConstNames empty array
  [384]  entries empty array
  [408]  ModuleData : 5 ptrs=[imports,constNames,constants,extra,entries]
rootPtr = 0x10198
-/
private def badNatLiteralOlean : ByteArray :=
  let ba : UInt64 := 0x10000
  let s  : UInt64 := 96  -- objects start (= headerSize + 8)
  -- heap addr of object at file offset f = f + ba
  let a0 := s + 0   + ba   -- 0x10060  fake nat
  let a1 := s + 16  + ba   -- 0x10070  Literal
  let a2 := s + 32  + ba   -- 0x10080  Expr.lit
  let a3 := s + 56  + ba   -- 0x10098  Expr.sort
  let a4 := s + 80  + ba   -- 0x100B0  ConstantVal
  let a5 := s + 112 + ba   -- 0x100D0  DefinitionVal
  let a6 := s + 160 + ba   -- 0x10100  ConstantInfo
  let a7 := s + 176 + ba   -- 0x10110  constNamesArr
  let a8 := s + 208 + ba   -- 0x10130  constantsArr
  let a9 := s + 240 + ba   -- 0x10150  imports (empty)
  let a10:= s + 264 + ba   -- 0x10168  extraConstNames (empty)
  let a11:= s + 288 + ba   -- 0x10180  entries (empty)
  let a12:= s + 312 + ba   -- 0x10198  ModuleData
  -- Object 0: fake nat (tag=1, csSz=16, other=1, 1 ptr field = scalar lean_box(0)=1)
  let obj0 : Array UInt8 :=
    u32LE 0 ++ u16LE 16 ++ #[1] ++ #[1]  -- rc, csSz=16, other=1, tag=1
    ++ u64LE 1                             -- ptr[0] = scalar 1
  -- Object 1: Literal (tag=0 = natVal, csSz=16, other=1, ptr → fake nat)
  let obj1 : Array UInt8 :=
    u32LE 0 ++ u16LE 16 ++ #[1] ++ #[0]  -- tag=0
    ++ u64LE a0
  -- Object 2: Expr.lit (tag=9, csSz=24, other=1, ptr → Literal, Data=0)
  let obj2 : Array UInt8 :=
    u32LE 0 ++ u16LE 24 ++ #[1] ++ #[9]  -- tag=9
    ++ u64LE a1
    ++ u64LE 0  -- Data scalar
  -- Object 3: Expr.sort Level.zero (tag=3, csSz=24, other=1, ptr=scalar 1=Level.zero)
  let obj3 : Array UInt8 :=
    u32LE 0 ++ u16LE 24 ++ #[1] ++ #[3]  -- tag=3
    ++ u64LE 1  -- ptr[0] = scalar 1 = Level.zero
    ++ u64LE 0  -- Data scalar
  -- Object 4: ConstantVal (tag=0, csSz=32, other=3)
  --   ptr[0]=scalar 1 (Name.anonymous), ptr[1]=scalar 1 ([]), ptr[2]=Expr.sort
  let obj4 : Array UInt8 :=
    u32LE 0 ++ u16LE 32 ++ #[3] ++ #[0]  -- tag=0
    ++ u64LE 1   -- ptr[0]: Name.anonymous
    ++ u64LE 1   -- ptr[1]: []
    ++ u64LE a3  -- ptr[2]: Expr.sort
  -- Object 5: DefinitionVal (tag=0, csSz=48, other=4)
  --   ptr[0]=ConstantVal, ptr[1]=Expr.lit, ptr[2]=scalar 1 (hints.opaque), ptr[3]=scalar 1 ([])
  --   scalar[0]=1 (safe), [1-7]=padding
  let obj5 : Array UInt8 :=
    u32LE 0 ++ u16LE 48 ++ #[4] ++ #[0]  -- tag=0
    ++ u64LE a4  -- ptr[0]: ConstantVal
    ++ u64LE a2  -- ptr[1]: Expr.lit
    ++ u64LE 1   -- ptr[2]: scalar (ReducibilityHints.opaque = lean_box(0) = 1)
    ++ u64LE 1   -- ptr[3]: scalar ([])
    ++ #[1] ++ zeroBytes 7  -- scalar area: safety=1 (safe) + padding
  -- Object 6: ConstantInfo.defnInfo (tag=1, csSz=16, other=1, ptr → DefinitionVal)
  let obj6 : Array UInt8 :=
    u32LE 0 ++ u16LE 16 ++ #[1] ++ #[1]  -- tag=1
    ++ u64LE a5  -- ptr[0]: DefinitionVal
  -- Object 7: constNames Array(1) = [scalar 1 = Name.anonymous]
  let obj7 : Array UInt8 :=
    u32LE 0 ++ u16LE 0 ++ #[0] ++ #[246]  -- tag=246 (array)
    ++ u64LE 1  -- size = 1
    ++ u64LE 1  -- capacity = 1
    ++ u64LE 1  -- element[0] = scalar 1 (Name.anonymous)
  -- Object 8: constants Array(1) = [ConstantInfo]
  let obj8 : Array UInt8 :=
    u32LE 0 ++ u16LE 0 ++ #[0] ++ #[246]
    ++ u64LE 1    -- size = 1
    ++ u64LE 1    -- capacity = 1
    ++ u64LE a6   -- element[0] = ConstantInfo
  -- Objects 9, 10, 11: empty arrays
  let empArr : Array UInt8 := emptyArrayObj
  -- Object 12: ModuleData
  let obj12 : Array UInt8 := moduleDataObj #[a9, a7, a8, a10, a11]
  let header  := buildHeader (baseAddr := ba)
  let rootPtr := ByteArray.mk (u64LE a12)
  let body := ByteArray.mk (
    obj0 ++ obj1 ++ obj2 ++ obj3 ++ obj4 ++ obj5 ++ obj6 ++
    obj7 ++ obj8 ++ empArr ++ empArr ++ empArr ++ obj12)
  header ++ rootPtr ++ body

-- ========== Section 1: Header validation ==========

private def headerTests : T Unit := do
  IO.println "\n=== Header validation ==="

  checkErr "too short (empty)"
    (parseHeader (ByteArray.mk #[]))

  checkErr "too short (7 bytes)"
    (parseHeader (ByteArray.mk (zeroBytes 7)))

  checkErr "wrong magic byte"
    (parseHeader (buildHeader.set! 0 0xFF))

  checkErr "wrong version (3)"
    (parseHeader (buildHeader (version := 3)))

  checkErr "baseAddr not 64KB aligned"
    (parseHeader (buildHeader (baseAddr := 0x10001)))

  checkOk "valid header bytes"
    (parseHeader (buildHeader))

-- ========== Section 2: Structural validation ==========

private def structuralTests : T Unit := do
  IO.println "\n=== Structural validation ==="

  let hdr := buildHeader
  match parseHeader hdr with
  | .error e => fail_ "prerequisite: parse minimal header" (toString e)
  | .ok header =>

  checkErr "no rootPtr slot (header only)"
    (validateStructural hdr header)

  let mo := minimalOlean
  match parseHeader mo with
  | .error e => fail_ "parse minimalOlean header" (toString e)
  | .ok mh =>
  checkOk "minimal empty olean passes structural"
    (validateStructural mo mh)

  -- Root pointer with bit 0 set → scalar → rejected
  let scalarRoot : ByteArray :=
    (List.range 8).foldl (fun (acc : ByteArray) i =>
      acc.set! (88 + i) (if i == 0 then 1 else 0)) minimalOlean
  match parseHeader scalarRoot with
  | .error e => fail_ "parse scalarRoot header" (toString e)
  | .ok srh =>
  checkErr "scalar root pointer"
    (validateStructural scalarRoot srh)

-- ========== Section 3: Type-aware validation ==========

private def typeAwareTests : T Unit := do
  IO.println "\n=== Type-aware validation ==="

  let mo := minimalOlean
  match parseHeader mo with
  | .error e => fail_ "minimal olean header" (toString e)
  | .ok mh =>
  match validateStructural mo mh with
  | .error e => fail_ "minimal olean structural" (toString e)
  | .ok omap =>
  let tcInit : ShapeCheckState := { map := omap }
  let tcr := (ShapeChecker.validateModuleData mo omap.rootOffset mh.baseAddr.toNat).run tcInit
  checkOk "minimal empty olean passes shape-check" tcr.1

  let bad := malformedOlean_badArrayTag
  match parseHeader bad with
  | .error e => fail_ "badArrayTag olean header" (toString e)
  | .ok bh =>
  match validateStructural bad bh with
  | .error e => fail_ "badArrayTag olean structural" (toString e)
  | .ok bomap =>
  let tcInit2 : ShapeCheckState := { map := bomap }
  let tcr2 := (ShapeChecker.validateModuleData bad bomap.rootOffset bh.baseAddr.toNat).run tcInit2
  checkErr "malformed array tag rejected by shape-check" tcr2.1

  -- Bad-nat literal: structural passes, shape-check fails at validateNat (tag=1 ≠ 250)
  let badNat := badNatLiteralOlean
  match parseHeader badNat with
  | .error e => fail_ "badNatLiteral olean header" (toString e)
  | .ok bnh =>
  match validateStructural badNat bnh with
  | .error e => fail_ "badNatLiteral olean structural (expected pass)" (toString e)
  | .ok bnmap =>
  let tcInit3 : ShapeCheckState := { map := bnmap }
  let tcr3 := (ShapeChecker.validateModuleData badNat bnmap.rootOffset bnh.baseAddr.toNat).run tcInit3
  checkErr "bad-nat literal olean rejected by shape-check" tcr3.1
  checkErrStr "bad-nat literal olean rejected by reconstructor"
    (reconstructModule badNat bnmap bnh.baseAddr.toNat)

-- ========== Section 4: reconstructModuleData ==========

private def reconstructTests : T Unit := do
  IO.println "\n=== reconstructModuleData ==="

  let mo := minimalOlean
  match parseHeader mo with
  | .error e => fail_ "minimal olean header" (toString e)
  | .ok mh =>
  match validateStructural mo mh with
  | .error e => fail_ "minimal olean structural" (toString e)
  | .ok omap =>
  let r := reconstructModuleData mo omap mh.baseAddr.toNat
  checkOkStr "reconstructModuleData on minimal olean" r
  match r with
  | .error _ => pure ()
  | .ok md =>
  check "isModule = false"      (!md.isModule)
  check "imports empty"         md.imports.isEmpty
  check "constNames empty"      md.constNames.isEmpty
  check "constants empty"       md.constants.isEmpty
  check "extraConstNames empty" md.extraConstNames.isEmpty
  check "entries empty"         md.entries.isEmpty

-- ========== Section 5: Real stdlib olean ==========

-- Init.olean itself has zero constants (it merely re-exports).
-- Init/Prelude.olean has 2165 constants and is the simplest non-empty module.
private def stdlibOleanPath : System.FilePath :=
  ⟨"/Users/pl24/.elan/toolchains/leanprover--lean4---v4.28.0/lib/lean/Init/Prelude.olean"⟩

private def stdlibTests : T Unit := do
  IO.println "\n=== Stdlib olean (Init/Prelude.olean) ==="
  let mdata ← do
    try
      let bytes ← IO.FS.readBinFile stdlibOleanPath
      pure (some bytes)
    catch _ =>
      pure none
  match mdata with
  | none =>
    IO.println s!"  SKIP  Init/Prelude.olean not found at {stdlibOleanPath}"
    return
  | some data =>

  match parseHeader data with
  | .error e => fail_ "Init/Prelude.olean header" (toString e); return
  | .ok hdr =>
  match validateStructural data hdr with
  | .error e => fail_ "Init/Prelude.olean structural" (toString e); return
  | .ok omap =>

  let tcInit : ShapeCheckState := { map := omap }
  let tcr := (ShapeChecker.validateModuleData data omap.rootOffset hdr.baseAddr.toNat).run tcInit
  checkOk "Init/Prelude.olean passes shape-check" tcr.1

  let r := reconstructModuleData data omap hdr.baseAddr.toNat
  checkOkStr "Init/Prelude.olean reconstructModuleData ok" r
  match r with
  | .error _ => pure ()
  | .ok md =>
  check "Init/Prelude.olean has constants"   (md.constants.size > 0)
  check "constNames.size == constants.size"
    (md.constNames.size == md.constants.size)

-- ========== Section 6: Bad-nat olean test ==========

-- Generated by: cd test-fixtures/bad-nat && lake build && lake exe badnat bad-nat.olean
private def badNatOleanPath : System.FilePath :=
  ⟨"test-fixtures/bad-nat/bad-nat.olean"⟩

private def badNatTests : T Unit := do
  IO.println "\n=== Bad-nat olean (generated fixture) ==="
  let mdata ← do
    try
      let bytes ← IO.FS.readBinFile badNatOleanPath
      pure (some bytes)
    catch _ =>
      pure none
  match mdata with
  | none =>
    IO.println s!"  SKIP  {badNatOleanPath} not found"
    IO.println  "         Generate: cd test-fixtures/bad-nat && lake build && lake exe badnat bad-nat.olean"
    return
  | some data =>

  match parseHeader data with
  | .error e => fail_ "bad-nat olean header" (toString e); return
  | .ok hdr =>
  match validateStructural data hdr with
  | .error e => fail_ "bad-nat olean structural (expected pass)" (toString e); return
  | .ok omap =>

  -- Layer 2 MUST reject: validateNat finds tag=1 instead of mpzTag=250
  let tcInit : ShapeCheckState := { map := omap }
  let tcr := (ShapeChecker.validateModuleData data omap.rootOffset hdr.baseAddr.toNat).run tcInit
  checkErr "bad-nat olean rejected by shape-check" tcr.1

  -- reconstructModule MUST also fail on the bad literal
  checkErrStr "bad-nat olean rejected by reconstructor"
    (reconstructModule data omap hdr.baseAddr.toNat)

-- ========== Main ==========

def main : IO UInt32 := do
  IO.println "OleanLoader test suite"
  let ((), st) ← (do
    headerTests
    structuralTests
    typeAwareTests
    reconstructTests
    stdlibTests
    badNatTests
    : T Unit).run {}
  IO.println s!"\n{st.passed} passed, {st.failed} failed"
  return if st.failed == 0 then 0 else 1
