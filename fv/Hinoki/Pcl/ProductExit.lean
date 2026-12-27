import Hinoki.Pcl.Ordinary
import Hinoki.Pcl.ProductSteps

/-! The low limb goes to R9. PSHUFD duplicates the high limb of XMM5
into XMM3 so MOVQ can copy it to R10. The mask is copied to R15:R11. -/
namespace Hinoki.Pcl.ProductExit
open Isa Isa.Core Machine ProductSteps

private theorem extractLow : decode Kernel.image 0x10d =
    some (regs [(9, .reg (.v 5 0))], 5) := by decide +kernel
private theorem shuf : decode Kernel.image 0x112 =
    some (vec 3 (shuffle 5) (shuffle 5), 5) := by decide +kernel
private theorem extractHigh : decode Kernel.image 0x117 =
    some (regs [(10, .reg (.v 3 0))], 5) := by decide +kernel
private theorem copyLow : decode Kernel.image 0x11c =
    some (regs [(11, .reg 7)], 3) := by decide +kernel
private theorem copyHigh : decode Kernel.image 0x11f =
    some (regs [(15, .reg 6)], 3) := by decide +kernel
/-- The 14-byte alignment NOP performs no data access. -/
private theorem nop : decode Kernel.image 0x122 = some (regs [], 14) := by decide +kernel

def events (base : W) :=
  [quiet (base+0x10d), quiet (base+0x112), quiet (base+0x117),
   quiet (base+0x11c), quiet (base+0x11f), quiet (base+0x122)]

theorem plain (base : W) : ∀ e ∈ events base, Scan.Plain Kernel.image base e := by
  simp only [events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply Ordinary.silent | apply And.intro
  all_goals decide +kernel

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x130
  mem : t.mem = s.mem
  high : t.reg 10 = s.reg (.v 5 1)
  low : t.reg 9 = s.reg (.v 5 0)
  maskLo : t.reg 11 = s.reg 7
  maskHi : t.reg 15 = s.reg 6
  frame : ∀ r : Loc, r ∉ [9,10,11,15,Loc.v 3 0,Loc.v 3 1] → t.reg r = s.reg r

theorem Post.product {base : W} {s t : State} (p : Post base s t) :
    t.reg 10 ++ t.reg 9 = s.reg (.v 5 1) ++ s.reg (.v 5 0) := by
  rw [p.high, p.low]

theorem Post.mask {base : W} {s t : State} (p : Post base s t) :
    t.reg 15 ++ t.reg 11 = t.reg 6 ++ t.reg 7 := by
  rw [p.maskHi, p.maskLo, p.frame 6 (by decide), p.frame 7 (by decide)]

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x10d) :
    ∃ t, runM X86.fetch .standard 6 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply regStep rfl extractLow hm pc
  refine vecStep (base := base) rfl shuf hm rfl ?_
  dsimp only
  rw [shuffle_eq]
  refine regStep (base := base) rfl extractHigh hm rfl ?_
  refine regStep (base := base) rfl copyLow hm rfl ?_
  refine regStep (base := base) rfl copyHigh hm rfl ?_
  refine regStep (base := base) rfl nop hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h9,h10,h11,h15,lo,hi⟩ := h
  simp only [update, write, lanes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    setAll, h9, h10, h11, h15, lo, hi, ite_false]

end Hinoki.Pcl.ProductExit
