import Hinoki.Pcl.Ordinary
import Hinoki.Pcl.ProductSteps

/-! Finish reduction with the low limb of XMM0. PSLLDQ contributes
the low half of XMM5 to the high half of the result. -/
namespace Hinoki.Pcl.ProductEnd
open Isa Isa.Core Machine ProductSteps

private theorem shuf : decode Kernel.image 0xf1 =
    some (vec 6 (shuffle 5) (shuffle 5), 5) := by decide +kernel
private theorem prep : decode Kernel.image 0xf6 = some (xorVec 6 4, 4) := by decide +kernel
private theorem mul : decode Kernel.image 0xfa = some (multiply 6 0 0 0, 6) := by decide +kernel
private theorem shift : decode Kernel.image 0x100 =
    some (vec 5 zeros (shifted 5), 5) := by decide +kernel
private theorem combine : decode Kernel.image 0x105 = some (xorVec 5 3, 4) := by decide +kernel
private theorem finish : decode Kernel.image 0x109 = some (xorVec 5 6, 4) := by decide +kernel

def events (base : W) :=
  [quiet (base+0xf1), quiet (base+0xf6), quiet (base+0xfa),
   quiet (base+0x100), quiet (base+0x105), quiet (base+0x109)]

theorem plain (base : W) : ∀ e ∈ events base, Scan.Plain Kernel.image base e := by
  simp only [events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply Ordinary.silent | apply And.intro
  all_goals decide +kernel

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x10d
  mem : t.mem = s.mem
  low : t.reg (.v 5 0) =
    Op.clmulLo.eval (s.reg (.v 4 0) ^^^ s.reg (.v 5 1)) (s.reg (.v 0 0)) 0 ^^^ s.reg (.v 3 0)
  high : t.reg (.v 5 1) =
    Op.clmulHi.eval (s.reg (.v 4 0) ^^^ s.reg (.v 5 1)) (s.reg (.v 0 0)) 0 ^^^
      (s.reg (.v 5 0) ^^^ s.reg (.v 3 1))
  frame : ∀ r : Loc, (r < Loc.v 5 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xf1) :
    ∃ t, runM X86.fetch .standard 6 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply vecStep rfl shuf hm pc
  dsimp only
  rw [shuffle_eq]
  refine vecStep (base := base) rfl prep hm rfl ?_
  refine vecStep (base := base) rfl mul hm rfl ?_
  refine vecStep (base := base) rfl shift hm rfl ?_
  dsimp only
  rw [zero_eq, shift_eq]
  refine vecStep (base := base) rfl combine hm rfl ?_
  refine vecStep (base := base) rfl finish hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (0#64 ^^^ s.reg (.v 3 0)) ^^^
      Op.clmulLo.eval (s.reg (.v 5 1) ^^^ s.reg (.v 4 0)) (s.reg (.v 0 0)) 0 = _
    rw [BitVec.zero_xor, BitVec.xor_comm, BitVec.xor_comm (s.reg (.v 5 1))]
  · change (s.reg (.v 5 0) ^^^ s.reg (.v 3 1)) ^^^
      Op.clmulHi.eval (s.reg (.v 5 1) ^^^ s.reg (.v 4 0)) (s.reg (.v 0 0)) 0 = _
    rw [BitVec.xor_comm, BitVec.xor_comm (s.reg (.v 5 1))]
  · intro r h
    have h5 : r < Loc.v 5 0 ∨ Loc.v (5+1) 0 ≤ r := h.imp_right (Nat.le_trans (by decide))
    have h6 : r < Loc.v 6 0 ∨ Loc.v (6+1) 0 ≤ r := h.imp_left (fun a => Nat.lt_of_lt_of_le a (by decide))
    simp only [keeps _ _ _ _ h5, keeps _ _ _ _ h6]

end Hinoki.Pcl.ProductEnd
