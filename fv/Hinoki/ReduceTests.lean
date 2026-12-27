import Hinoki.DecoderTests

/-! Forms from the linked reduce prefixes before and after decision 0005. The wider product runs
two independent 128-bit operations. The count selects one of two words. -/
namespace Hinoki.ReduceTests
open Isa Isa.Core Isa.X86 Isa.X86.Dec
open Hinoki.DecoderTests (cert runOne)

set_option maxHeartbeats 2500000

private abbrev pair (bs : Bytes) (d a b : Nat) (imm : W) (j : Nat) : Prop :=
  cert bs (vI .vpclmulqdq [.v d 256, .v a 256, .v b 256, .imm imm])
    (Machine.regs (Vec.setLanes d 4 fun l =>
      let i := if l < 2 then j else j + 2
      .op2 (if l = 0 ∨ l = 2 then .clmulLo else .clmulHi)
        (.reg (Loc.v a i)) (.reg (Loc.v b i))))

/-- Eight encodings for nine instructions. YMM6 × YMM7 occurs twice. -/
theorem products :
    pair [0xc4,0x43,0x4d,0x44,0xd0,0x00] 10 6 8 0 0 ∧
    pair [0xc4,0x43,0x4d,0x44,0xd0,0x11] 10 6 8 17 1 ∧
    pair [0xc4,0x43,0x45,0x44,0xd1,0x00] 10 7 9 0 0 ∧
    pair [0xc4,0x43,0x45,0x44,0xd1,0x11] 10 7 9 17 1 ∧
    pair [0xc4,0xc3,0x4d,0x44,0xf0,0x00] 6 6 8 0 0 ∧
    pair [0xc4,0xe3,0x4d,0x44,0xf7,0x00] 6 6 7 0 0 ∧
    pair [0xc4,0x63,0x4d,0x44,0xc7,0x00] 8 6 7 0 0 ∧
    pair [0xc4,0x63,0x4d,0x44,0xc7,0x11] 8 6 7 17 1 := by
  decide +kernel

def shld : Bytes := [0x4d, 0x0f, 0xa5, 0xc2]
def testCl : Bytes := [0xf6, 0xc1, 0x40]
def nop : Bytes := [0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]

theorem selection :
    let n := (E.reg 1).ext 0 6
    let bit := E.and ((E.reg 1).trunc 8) (.c 64)
    cert shld (sI .shld [.r 10 64, .r 8 64, .r 1 8])
      (Machine.regs [(10, .or (.op2 .shl (.reg 10) n)
        (.op2 .shr (.reg 8) (.sub (.c 64) n)))] [.cf,.zf,.sf,.of]) ∧
    cert testCl (sI .test [.r 1 8, .imm 64])
      (Machine.regs [(.cf,.c 0), (.of,.c 0), (.zf,.op1 .eqz (bit.trunc 8)),
        (.sf,bit.ext 7 1)]) ∧
    cert nop (sI .nop []) (Machine.regs []) := by
  decide +kernel

private def selectCase (i : W) :=
  let r := fun (x : Loc) => if x = 1 then i else if x = 8 then 1 else 3
  (runOne shld r [10], runOne testCl r [.zf])

theorem boundaries :
    selectCase 0 = (some [3], some [1]) ∧
    selectCase 63 = (some [(1 : W) <<< 63], some [1]) ∧
    selectCase 64 = (some [3], some [0]) ∧
    selectCase 127 = (some [(1 : W) <<< 63], some [0]) ∧
    runOne [0xc4,0xe3,0x4d,0x44,0xf7,0x00]
      (fun r => if r = Loc.v 6 0 then 4 else if r = Loc.v 6 2 then 8 else 3)
      [.v 6 0,.v 6 1,.v 6 2,.v 6 3,.v 6 4] = some [12,0,24,0,0] := by
  decide +kernel

theorem rejects :
    X86.decode (nop.take 11) = none ∧ X86.decode (nop.set 11 1) = none ∧
    X86.decode (shld.take 3) = none ∧ X86.decode (testCl.take 2) = none ∧
    X86.decode [0xc4,0x43,0x4d,0x44,0xd0] = none := by
  decide +kernel

/-- The AVX2 dot product clears a YMM register and uses two overlapping
32-byte stores to initialize the three 16-byte product accumulators. -/
private abbrev clearAt (bs : Bytes) (offset : W) : Prop :=
  cert bs (vI .vmovups [.mem {base := some 4, disp := offset}, .v 0 256])
    { acc := some { addr := .add (.reg 4) (.c offset), size := 32, store := [.reg (.v 0 0), .reg (.v 0 1), .reg (.v 0 2), .reg (.v 0 3)] } }

theorem clears :
    cert [0xc5,0xf8,0x57,0xc0] (vI .vxorps [.v 0 128, .v 0 128, .v 0 128])
      (Machine.regs (Vec.setLanes 0 2 fun _ => .c 0)) ∧
    clearAt [0xc5,0xfc,0x11,0x44,0x24,0x20] 32 ∧
    clearAt [0xc5,0xfc,0x11,0x44,0x24,0x10] 16 ∧
    X86.decode [0xc5,0xfc,0x11,0x44,0x24] = none ∧
    X86.decode [0xc5,0xf4,0x11,0x44,0x24,0x20] = none ∧
    X86.decode [0xc5,0xf8,0x57] = none := by
  decide +kernel

end Hinoki.ReduceTests
