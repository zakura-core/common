import Kernels.BinaryField.Carryless
import Machine.X86.Instruction

namespace Kernels.BinaryField.X86.Pclmul
open Isa Isa.Core

/-- PCLMULQDQ xmm3, xmm1, 0 in Intel syntax. -/
def bytes : List Byte := [0x66, 0x0f, 0x3a, 0x44, 0xd9, 0x00]

private def ins := Isa.X86.Dec.vI .pclmulqdq [.v 3 128, .v 1 128, .imm 0]

private def effect : Micro :=
  { sets := [
      (.v 3 0, .op2 .clmulLo (.reg (.v 3 0)) (.reg (.v 1 0))),
      (.v 3 1, .op2 .clmulHi (.reg (.v 3 0)) (.reg (.v 1 0)))] }

private theorem decoded : Isa.X86.decode bytes = some (ins, bytes.length) ∧
    sem ins = some effect := by
  decide +kernel

/-- Multiply the low limbs over GF(2) and write the complete product into
XMM3. All other locations, including upper lanes and flags, retain their
values. The modeled event observes only the instruction address. -/
theorem correct (tail : List Byte) (s : State) (u : Loc → W) :
    let p := Spec.F128.times (s.reg (.v 3 0)) (s.reg (.v 1 0))
    let reg := fun r => if r = Loc.v 3 1 then p.2 else if r = Loc.v 3 0 then p.1 else s.reg r
    Machine.X86.stepBytes (bytes ++ tail) s u =
      some (⟨reg, s.mem, s.rip + 6⟩, ⟨s.rip, 0, 0, false, []⟩) := by
  simp only [Machine.X86.stepBytes, Isa.X86.decode_append decoded.1, bind, Option.bind, decoded.2]
  rw [← Carryless.low, ← Carryless.high]
  rfl

end Kernels.BinaryField.X86.Pclmul
