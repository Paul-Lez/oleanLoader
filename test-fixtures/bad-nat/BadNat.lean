import Lean
/-!
# Bad-nat olean generator

Writes a synthesised `.olean` file containing a `defnInfo` constant whose
`value` is `Expr.lit (Literal.natVal fakeNat)` where `fakeNat` is a
heap object with tag=1 (a constructor) instead of tag=250 (mpz) or a scalar.

This mimics the runtime binary produced by `unsafeCast (-1 : Int)` used
in the FLT-proof exploit:

    unsafe def badNatUnsafe : ℕ := unsafeCast (-1 : Int)
    @[implemented_by badNatUnsafe] opaque badNatVal : ℕ
    run_elab addDecl <| .defnDecl { value := .lit <| .natVal badNatVal, ... }

rather than relying on Lean's metaprogramming evaluator (which refuses to
evaluate unsafe/opaque terms in `run_elab` due to sorry-safety checks).

Expected OleanLoader behaviour on the output file:
  Layer 1 (structural): PASS  — tag-1 object is a valid heap structure.
  Layer 2 (shape-check): FAIL  — validateNat finds tag=1, expects mpz (250).
  Reconstructor:        FAIL  — reconstructNat throws "Nat: expected mpz".

Usage:  lake exe badnat [output-path]
        (default output: bad-nat.olean in current directory)
-/

-- ─── Byte helpers ───────────────────────────────────────────────────────────

private def u64LE (v : UInt64) : Array UInt8 :=
  #[ (v >>> 0).toUInt8,  (v >>> 8).toUInt8,  (v >>> 16).toUInt8, (v >>> 24).toUInt8
   , (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8 ]

private def u32LE (v : UInt32) : Array UInt8 :=
  #[ (v >>> 0).toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8 ]

private def u16LE (v : UInt16) : Array UInt8 :=
  #[ (v >>> 0).toUInt8, (v >>> 8).toUInt8 ]

private def zeroBytes (n : Nat) : Array UInt8 :=
  List.replicate n (0 : UInt8) |>.toArray

private def emptyArrayObj : Array UInt8 :=
  u32LE 0 ++ u16LE 0 ++ #[0] ++ #[246] ++ u64LE 0 ++ u64LE 0

private def moduleDataObj (ptrs : Array UInt64) : Array UInt8 :=
  u32LE 0 ++ u16LE 56 ++ #[5] ++ #[0]
  ++ (ptrs.foldl (fun acc p => acc ++ u64LE p) #[])
  ++ zeroBytes 8

-- ─── The bad olean ──────────────────────────────────────────────────────────

/-!
Object layout (baseAddr=0x10000, objects start at file offset 96):

 Offset  Size  Description
 ------  ----  -----------
  96      16   Object 0: fake-nat  tag=1 ctor, csSz=16, 1 ptr=scalar(1)
 112      16   Object 1: Literal   tag=0 (natVal), ptr → fake-nat
 128      24   Object 2: Expr.lit  tag=9, ptr → Literal,  Data=0
 152      24   Object 3: Expr.sort tag=3, ptr=scalar(1)=Level.zero, Data=0
 176      32   Object 4: ConstantVal tag=0, ptrs=[scalar(1), scalar(1), Expr.sort]
 208      48   Object 5: DefinitionVal tag=0, ptrs=[CVal,Expr.lit,scalar,scalar]
                         scalar[0]=1(safe)
 256      16   Object 6: ConstantInfo tag=1(defnInfo), ptr → DefinitionVal
 272      32   Object 7: constNames Array(1)=[scalar 1=Name.anon]
 304      32   Object 8: constants Array(1)=[ConstantInfo]
 336      24   Object 9: imports     (empty array)
 360      24   Object 10: extraConstNames (empty array)
 384      24   Object 11: entries    (empty array)
 408      56   Object 12: ModuleData
              rootPtr = 408 + 0x10000 = 0x10198
-/
private def buildBadNatOlean : ByteArray :=
  let ba : UInt64 := 0x10000
  let s  : UInt64 := 96
  let a0 := s + 0   + ba
  let a1 := s + 16  + ba
  let a2 := s + 32  + ba
  let a3 := s + 56  + ba
  let a4 := s + 80  + ba
  let a5 := s + 112 + ba
  let a6 := s + 160 + ba
  let a7 := s + 176 + ba
  let a8 := s + 208 + ba
  let a9 := s + 240 + ba
  let a10:= s + 264 + ba
  let a11:= s + 288 + ba
  let a12:= s + 312 + ba
  -- Header
  let magic   : Array UInt8 := #[0x6F, 0x6C, 0x65, 0x61, 0x6E]
  let header  := ByteArray.mk (
    magic ++ #[2, 0] ++ zeroBytes 33 ++ zeroBytes 40 ++ u64LE ba)
  let rootPtr := ByteArray.mk (u64LE a12)
  -- Objects
  let obj0 : Array UInt8 :=  -- fake nat (tag=1, csSz=16, 1 ptr=scalar 1)
    u32LE 0 ++ u16LE 16 ++ #[1, 1] ++ u64LE 1
  let obj1 : Array UInt8 :=  -- Literal.natVal (tag=0, 1 ptr → fake nat)
    u32LE 0 ++ u16LE 16 ++ #[1, 0] ++ u64LE a0
  let obj2 : Array UInt8 :=  -- Expr.lit (tag=9, 1 ptr → Literal, Data=0)
    u32LE 0 ++ u16LE 24 ++ #[1, 9] ++ u64LE a1 ++ u64LE 0
  let obj3 : Array UInt8 :=  -- Expr.sort (tag=3, ptr=scalar 1=Level.zero, Data=0)
    u32LE 0 ++ u16LE 24 ++ #[1, 3] ++ u64LE 1 ++ u64LE 0
  let obj4 : Array UInt8 :=  -- ConstantVal (tag=0, 3 ptrs: anon,[], Expr.sort)
    u32LE 0 ++ u16LE 32 ++ #[3, 0] ++ u64LE 1 ++ u64LE 1 ++ u64LE a3
  let obj5 : Array UInt8 :=  -- DefinitionVal (tag=0, 4 ptrs, safety=1)
    u32LE 0 ++ u16LE 48 ++ #[4, 0]
    ++ u64LE a4 ++ u64LE a2 ++ u64LE 1 ++ u64LE 1
    ++ #[1] ++ zeroBytes 7
  let obj6 : Array UInt8 :=  -- ConstantInfo.defnInfo (tag=1, 1 ptr → DefnVal)
    u32LE 0 ++ u16LE 16 ++ #[1, 1] ++ u64LE a5
  let obj7 : Array UInt8 :=  -- constNames Array(1)=[scalar 1]
    u32LE 0 ++ u16LE 0 ++ #[0, 246] ++ u64LE 1 ++ u64LE 1 ++ u64LE 1
  let obj8 : Array UInt8 :=  -- constants Array(1)=[ConstantInfo]
    u32LE 0 ++ u16LE 0 ++ #[0, 246] ++ u64LE 1 ++ u64LE 1 ++ u64LE a6
  let body := ByteArray.mk (
    obj0 ++ obj1 ++ obj2 ++ obj3 ++ obj4 ++ obj5 ++ obj6 ++ obj7 ++ obj8
    ++ emptyArrayObj ++ emptyArrayObj ++ emptyArrayObj
    ++ moduleDataObj #[a9, a7, a8, a10, a11])
  header ++ rootPtr ++ body

-- ─── Main ────────────────────────────────────────────────────────────────────

def main (args : List String) : IO UInt32 := do
  let outPath := args.head?.getD "bad-nat.olean"
  let bytes := buildBadNatOlean
  IO.FS.writeBinFile outPath bytes
  IO.println s!"Wrote {bytes.size} bytes to {outPath}"
  return 0
