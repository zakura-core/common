import Hinoki.DecoderTests

/-! Legacy SSE instruction fixtures from the PCLMUL-only `accumulate_shifted`.
Check operands, lengths and complete micro-operations independently of the
kernel image. The legacy operations preserve every lane above bit 127. -/
namespace Hinoki.PclTests
open Isa Isa.Core Isa.X86 Isa.X86.Dec
open Hinoki.DecoderTests (cert)

set_option maxHeartbeats 2000000

private def lanes (d : Nat) (lo hi : E) : List (Loc × E) :=
  [(.v d 0, lo), (.v d 1, hi)]

private abbrev aligned (bs : Bytes) (d b i : Nat) : Prop :=
  cert bs (vI .movdqa [.v d 128, .mem {base := some b, index := some (i, 1)}])
    { acc := some {addr := .add (.reg i) (.add (.reg b) (.c 0)),
                   size := 16, align := 16, load := true},
      sets := lanes d (.m 0) (.m 1) }

private abbrev copy (bs : Bytes) (d a : Nat) : Prop :=
  cert bs (vI .movdqa [.v d 128, .v a 128])
    (Machine.regs (lanes d (.reg (.v a 0)) (.reg (.v a 1))))

theorem moves :
    aligned [0x66, 0x0f, 0x6f, 0x0c, 0x03] 1 3 0 ∧
    aligned [0x66, 0x41, 0x0f, 0x6f, 0x1c, 0x08] 3 8 1 ∧
    copy [0x66, 0x0f, 0x6f, 0xe3] 4 3 ∧
    copy [0x66, 0x0f, 0x6f, 0xf4] 6 4 := by
  decide +kernel

/-- The first source is the old destination. Bits 0 and 4 of the immediate
choose lanes i and j of the respective source registers. -/
private abbrev product (bs : Bytes) (d a : Nat) (imm : W) (i j : Nat) : Prop :=
  cert bs (vI .pclmulqdq [.v d 128, .v a 128, .imm imm])
    (Machine.regs (lanes d
      (.op2 .clmulLo (.reg (.v d i)) (.reg (.v a j)))
      (.op2 .clmulHi (.reg (.v d i)) (.reg (.v a j)))))

theorem products :
    product [0x66, 0x0f, 0x3a, 0x44, 0xd9, 0x00] 3 1 0x00 0 0 ∧
    product [0x66, 0x0f, 0x3a, 0x44, 0xe1, 0x11] 4 1 0x11 1 1 ∧
    product [0x66, 0x0f, 0x3a, 0x44, 0xea, 0x00] 5 2 0x00 0 0 ∧
    product [0x66, 0x0f, 0x3a, 0x44, 0xf0, 0x01] 6 0 0x01 1 0 ∧
    product [0x66, 0x0f, 0x3a, 0x44, 0xf0, 0x00] 6 0 0x00 0 0 := by
  decide +kernel

theorem shift :
    cert [0x66, 0x0f, 0x73, 0xfd, 0x08] (vI .pslldq [.v 5 128, .imm 8])
      (Machine.regs (lanes 5
        (Vec.pack 8 (fun _ => .c 0) 0)
        (Vec.pack 8 (fun i => (E.reg (.v 5 0)).ext (8*i) 8) 0))) := by
  decide +kernel

private def nop : Bytes :=
  [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]

/-- The ModRM addressing mode of this NOP causes no data access. -/
theorem padding : cert nop (sI .nop []) (Machine.regs []) ∧
    X86.decode (nop ++ [0xf3, 0x4d, 0x0f, 0xbc, 0xe3]) = some (sI .nop [], 14) := by
  decide +kernel

private def runOne (bs : Bytes) (reg : Loc → W) (d : Nat) : Option (List W) := do
  let (μ, n) ← Machine.decode ⟨false, bs, [], []⟩ 0
  let (s, _) ← μ.step (fun _ => 0) (.ofNat 64 n) (fun _ => 0) ⟨reg, fun _ => 0, 0⟩
  return [s.reg (.v d 0), s.reg (.v d 1), s.reg (.v d 2), s.reg (.v d 7)]

private def shiftCase (n : Byte) :=
  runOne [0x66, 0x0f, 0x73, 0xfd, n]
    (fun r => if r = Loc.v 5 0 then 0x0123456789abcdef else 1) 5

private def loadCase (p : W) :=
  runOne [0x66, 0x41, 0x0f, 0x6f, 0x1c, 0x08]
    (fun r => if r = 8 then p else if r = 1 then 16 else 7) 3

/-- Nonzero sentinels in the upper lanes distinguish these instructions
from VEX.128. An unaligned MOVDQA load fails in the CPU model. -/
theorem boundaries :
    loadCase 0 = some [0, 0, 7, 7] ∧ loadCase 1 = none ∧
    shiftCase 0 = some [0x0123456789abcdef, 1, 1, 1] ∧
    shiftCase 8 = some [0, 0x0123456789abcdef, 1, 1] ∧
    shiftCase 15 = some [0, 0xef00000000000000, 1, 1] ∧
    shiftCase 16 = some [0, 0, 1, 1] ∧ shiftCase 255 = some [0, 0, 1, 1] ∧
    product [0x66, 0x45, 0x0f, 0x3a, 0x44, 0xd9, 0xfe] 11 9 0xfe 0 1 ∧
    runOne [0x66, 0x0f, 0x3a, 0x44, 0xd9, 0x00]
      (fun _ => 0x8000000000000003) 3 =
        some [5, 0x4000000000000000, 0x8000000000000003, 0x8000000000000003] := by
  decide +kernel

/-- Truncations, missing mandatory prefixes, a wrong digit, and memory
forms outside the supported register-only product and shift subset. -/
theorem rejects :
    X86.decode [0x66, 0x0f, 0x6f, 0x0c] = none ∧
    X86.decode [0x0f, 0x6f, 0x0c, 0x03] = none ∧
    X86.decode [0x66, 0x0f, 0x3a, 0x44, 0xd9] = none ∧
    X86.decode [0x0f, 0x3a, 0x44, 0xd9, 0x00] = none ∧
    X86.decode [0x66, 0x0f, 0x3a, 0x44, 0x19, 0x00] = none ∧
    X86.decode [0x66, 0x0f, 0x73, 0xfd] = none ∧
    X86.decode [0x66, 0x0f, 0x73, 0xcd, 0x08] = none ∧
    X86.decode [0x66, 0x0f, 0x73, 0x3d, 0x08] = none ∧
    X86.decode (nop.take 13) = none ∧ X86.decode (nop.set 13 1) = none := by
  decide +kernel

end Hinoki.PclTests
