import Hinoki.Kernel
import Machine.Scan

/-! Enter the coordinate loop with the XMM3 product in R9:R10 and a
working copy of the weight in R15:R11. The original weight in RSI:RDI
remains available for the weight update after the loop. -/
namespace Hinoki.ProductExit
open Isa Isa.Core Machine

private theorem extractHigh : decode Kernel.image 0x107 =
    some (regs [(9, .reg (.v 3 1))], 6) := by decide +kernel
private theorem extractLow : decode Kernel.image 0x10d =
    some (regs [(10, .reg (.v 3 0))], 5) := by decide +kernel
private theorem copyLow : decode Kernel.image 0x112 =
    some (regs [(11, .reg 7)], 3) := by decide +kernel
private theorem copyHigh : decode Kernel.image 0x115 =
    some (regs [(15, .reg 6)], 3) := by decide +kernel
/-- The eight-byte alignment NOP has no data access despite its ModR/M operand. -/
private theorem nop : decode Kernel.image 0x118 = some (regs [], 8) := by decide +kernel

def events (base : W) :=
  [quiet (base+0x107), quiet (base+0x10d), quiet (base+0x112), quiet (base+0x115),
   quiet (base+0x118)]

theorem plain (base : W) : ∀ e ∈ events base, Machine.Scan.Plain Kernel.image base e := by
  intro e h
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨0x107, 0xc4, rfl, rfl, by decide⟩, nofun⟩
  · exact ⟨⟨0x10d, 0xc4, rfl, rfl, by decide⟩, nofun⟩
  · exact ⟨⟨0x112, 0x49, rfl, rfl, by decide⟩, nofun⟩
  · exact ⟨⟨0x115, 0x49, rfl, rfl, by decide⟩, nofun⟩
  · exact ⟨⟨0x118, 0x0f, rfl, rfl, by decide⟩, nofun⟩

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x120
  mem : t.mem = s.mem
  high : t.reg 9 = s.reg (.v 3 1)
  low : t.reg 10 = s.reg (.v 3 0)
  maskLo : t.reg 11 = s.reg 7
  maskHi : t.reg 15 = s.reg 6
  frame : ∀ r : Loc, r ∉ [9,10,11,15] → t.reg r = s.reg r

theorem Post.product {base : W} {s t : State} (p : Post base s t) :
    t.reg 9 ++ t.reg 10 = s.reg (.v 3 1) ++ s.reg (.v 3 0) := by
  rw [p.high, p.low]

theorem Post.mask {base : W} {s t : State} (p : Post base s t) :
    t.reg 15 ++ t.reg 11 = t.reg 6 ++ t.reg 7 := by
  rw [p.maskHi, p.maskLo, p.frame 6 (by decide), p.frame 7 (by decide)]

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x107) :
    ∃ t, runM X86.fetch .standard 5 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply regStep rfl extractHigh hm pc
  refine regStep (base := base) rfl extractLow hm rfl ?_
  refine regStep (base := base) rfl copyLow hm rfl ?_
  refine regStep (base := base) rfl copyHigh hm rfl ?_
  refine regStep (base := base) rfl nop hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h9,h10,h11,h15⟩ := h
  simp only [update, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    setAll, h9, h10, h11, h15, ite_false]

end Hinoki.ProductExit
