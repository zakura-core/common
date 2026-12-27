import Hinoki.Pcl.Ordinary
import Hinoki.Pcl.ProductSteps

/-! Copy the high product from XMM4, multiply its high limb by the low
limb of XMM0, and combine all four partial products in XMM5. -/
namespace Hinoki.Pcl.ProductMiddle
open Isa Isa.Core Machine ProductSteps

private theorem duplicate : decode Kernel.image 0xdb = some (copy 6 4, 4) := by decide +kernel
private theorem product : decode Kernel.image 0xdf = some (multiply 6 0 1 0, 6) := by decide +kernel
private theorem xor3 : decode Kernel.image 0xe5 = some (xorVec 5 3, 4) := by decide +kernel
private theorem xor4 : decode Kernel.image 0xe9 = some (xorVec 5 4, 4) := by decide +kernel
private theorem xor6 : decode Kernel.image 0xed = some (xorVec 5 6, 4) := by decide +kernel

def events (base : W) :=
  [quiet (base+0xdb), quiet (base+0xdf), quiet (base+0xe5), quiet (base+0xe9), quiet (base+0xed)]

theorem plain (base : W) : ∀ e ∈ events base, Scan.Plain Kernel.image base e := by
  simp only [events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply Ordinary.silent | apply And.intro
  all_goals decide +kernel

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0xf1
  mem : t.mem = s.mem
  low : t.reg (.v 5 0) = s.reg (.v 5 0) ^^^ s.reg (.v 3 0) ^^^ s.reg (.v 4 0) ^^^
    Op.clmulLo.eval (s.reg (.v 4 1)) (s.reg (.v 0 0)) 0
  high : t.reg (.v 5 1) = s.reg (.v 5 1) ^^^ s.reg (.v 3 1) ^^^ s.reg (.v 4 1) ^^^
    Op.clmulHi.eval (s.reg (.v 4 1)) (s.reg (.v 0 0)) 0
  frame : ∀ r : Loc, (r < Loc.v 5 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xdb) :
    ∃ t, runM X86.fetch .standard 5 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply vecStep rfl duplicate hm pc
  refine vecStep (base := base) rfl product hm rfl ?_
  refine vecStep (base := base) rfl xor3 hm rfl ?_
  refine vecStep (base := base) rfl xor4 hm rfl ?_
  refine vecStep (base := base) rfl xor6 hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h
  have h5 : r < Loc.v 5 0 ∨ Loc.v (5+1) 0 ≤ r := h.imp_right (Nat.le_trans (by decide))
  have h6 : r < Loc.v 6 0 ∨ Loc.v (6+1) 0 ≤ r := h.imp_left (fun a => Nat.lt_of_lt_of_le a (by decide))
  simp only [keeps _ _ _ _ h5, keeps _ _ _ _ h6]

end Hinoki.Pcl.ProductMiddle
