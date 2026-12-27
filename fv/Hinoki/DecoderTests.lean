import Machine.Segment

/-! Kernel-checked regressions for the local x86 decoder rows. These fixtures
come from the AVX2 `accumulate_shifted` in coverage.json. They check individual
encodings, independently of the ELF check for the multiply-by-X leaf. -/
namespace Hinoki.DecoderTests
open Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 2000000

/-- Check both the decoded operands and their full micro-operation, including
instruction length, register writes, flags, accesses and observer effects. -/
abbrev cert (bs : Bytes) (ins : Instr) (μ : Micro) : Prop :=
  X86.decode bs = some (ins, bs.length) ∧
  Machine.decode ⟨false, bs, [], []⟩ 0 = some (μ, bs.length)

/-- The expected source lane numbers are supplied explicitly. This checks
which source is selected by bit 0 and which by bit 4 of the immediate. -/
abbrev product (bs : Bytes) (d a b : Nat) (imm : W) (i j : Nat) : Prop :=
  cert bs (vI .vpclmulqdq [.v d 128, .v a 128, .v b 128, .imm imm])
    (Machine.regs (Vec.setLanes d 2 fun l =>
      .op2 (if l = 0 then .clmulLo else .clmulHi) (.reg (Loc.v a i)) (.reg (Loc.v b j))))

theorem products :
    product [0xc4, 0xe3, 0x61, 0x44, 0xe1, 0x00] 4 3 1 0x00 0 0 ∧
    product [0xc4, 0xe3, 0x61, 0x44, 0xe9, 0x11] 5 3 1 0x11 1 1 ∧
    product [0xc4, 0xe3, 0x61, 0x44, 0xda, 0x00] 3 3 2 0x00 0 0 ∧
    product [0xc4, 0xe3, 0x51, 0x44, 0xf0, 0x01] 6 5 0 0x01 1 0 ∧
    product [0xc4, 0xe3, 0x51, 0x44, 0xe8, 0x00] 5 5 0 0x00 0 0 := by
  decide +kernel

/-- Low lane filled with zeros, high lane assembled from the old low lane.
The destination aliases the source in this instruction. -/
theorem shift :
    cert [0xc5, 0xe1, 0x73, 0xfb, 0x08] (vI .vpslldq [.v 3 128, .v 3 128, .imm 8])
      (Machine.regs (Vec.setLanes 3 2 (Vec.pack 8 fun j =>
        if j < 8 then .c 0 else (E.reg (Loc.v 3 0)).ext (8 * (j - 8)) 8))) := by
  decide +kernel

abbrev count (bs : Bytes) (d a : Nat) : Prop :=
  let v := E.op1 .tzcnt (.reg a)
  cert bs (sI .tzcnt [.r d 64, .r a 64])
    (Machine.regs [(d, v), (.cf, .op1 .eqz (.reg a)), (.zf, .op1 .eqz v)] [.sf, .of])

theorem counts :
    count [0xf3, 0x4d, 0x0f, 0xbc, 0xe3] 12 11 ∧
    count [0xf3, 0x4d, 0x0f, 0xbc, 0xef] 13 15 := by
  decide +kernel

private def runOne (bs : Bytes) (reg : Loc → W) (out : List Loc) : Option (List W) := do
  let (μ, n) ← Machine.decode ⟨false, bs, [], []⟩ 0
  let (s, _) ← μ.step (fun _ => 0) (.ofNat 64 n) (fun _ => 0) ⟨reg, fun _ => 0, 0⟩
  return out.map s.reg

private def countCase (x : W) :=
  runOne [0xf3, 0x4d, 0x0f, 0xbc, 0xe3] (fun _ => x) [12, .cf, .zf]

/-- Shift xmm3 into xmm2, initializing every register to a nonzero value.
The third result checks zeroing above the 128-bit destination. -/
private def shiftCase (n : Byte) :=
  runOne [0xc5, 0xe9, 0x73, 0xfb, n]
    (fun r => if r = Loc.v 3 0 then 0x0123456789abcdef else 1)
    [Loc.v 2 0, Loc.v 2 1, Loc.v 2 2]

theorem boundaries :
    countCase 0 = some [64, 1, 0] ∧ countCase 1 = some [0, 0, 1] ∧
    countCase (1 <<< 63) = some [63, 0, 0] ∧
    shiftCase 0 = some [0x0123456789abcdef, 1, 0] ∧
    shiftCase 8 = some [0, 0x0123456789abcdef, 0] ∧
    shiftCase 15 = some [0, 0xef00000000000000, 0] ∧
    shiftCase 16 = some [0, 0, 0] ∧ shiftCase 255 = some [0, 0, 0] ∧
    product [0xc4, 0xe3, 0x61, 0x44, 0xe1, 0xfe] 4 3 1 0xfe 0 1 ∧
    runOne [0xc4, 0xe3, 0x61, 0x44, 0xe1, 0x00]
      (fun _ => 0x8000000000000003) [Loc.v 4 0, Loc.v 4 1, Loc.v 4 2] =
      some [5, 0x4000000000000000, 0] := by
  decide +kernel

/-- Truncated instructions, wrong mandatory prefix, and legal encodings outside
the supported subset (memory, 256-bit vectors and 32-bit counts). -/
theorem rejects :
    X86.decode [0xc4, 0xe3, 0x61, 0x44, 0xe1] = none ∧
    X86.decode [0xc5, 0xe1, 0x73, 0xfb] = none ∧
    X86.decode [0xf3, 0x4d, 0x0f, 0xbc] = none ∧
    X86.decode [0xc4, 0xe3, 0x60, 0x44, 0xe1, 0x00] = none ∧
    X86.decode [0xc4, 0xe3, 0x61, 0x44, 0x21, 0x00] = none ∧
    X86.decode [0xc4, 0xe3, 0x65, 0x44, 0xe1, 0x00] = none ∧
    X86.decode [0xc5, 0xe5, 0x73, 0xfb, 0x08] = none ∧
    X86.decode [0xc5, 0xe1, 0x73, 0x3b, 0x08] = none ∧
    X86.decode [0xf3, 0x4d, 0x0f, 0xbc, 0x23] = none ∧
    X86.decode [0xf3, 0x45, 0x0f, 0xbc, 0xe3] = none := by
  decide +kernel

end Hinoki.DecoderTests
