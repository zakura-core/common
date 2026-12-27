import Hinoki.Ordinary

/-! Four instructions in the carry-less product. Immediate 0x01 selects
the high limb of XMM5 and low limb of XMM0. The three XORs combine both
limbs of that product with the partial products already in XMM3–5.
The statement leaves the value in XMM0 to the calling segment. -/
namespace Hinoki.ProductMiddle
open Isa Isa.Core Machine

private def multiply := X86.Vec.setLanes 6 2 fun i =>
  .op2 (if i = 0 then .clmulLo else .clmulHi) (.reg (.v 5 1)) (.reg (.v 0 0))

private def mix (r : Nat) := X86.Vec.setLanes 3 2 fun i =>
  .xor (.reg (.v 3 i)) (.reg (.v r i))

private theorem product : decode Kernel.image 0xd9 = some (regs multiply, 6) := by decide +kernel
private theorem xor4 : decode Kernel.image 0xdf = some (regs (mix 4), 4) := by decide +kernel
private theorem xor5 : decode Kernel.image 0xe3 = some (regs (mix 5), 4) := by decide +kernel
private theorem xor6 : decode Kernel.image 0xe7 = some (regs (mix 6), 4) := by decide +kernel

def events (base : W) :=
  [quiet (base+0xd9), quiet (base+0xdf), quiet (base+0xe3), quiet (base+0xe7)]

theorem plain (base : W) : ∀ e ∈ events base, Scan.Plain Kernel.image base e := by
  intro e h
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact Ordinary.silent (by decide +kernel)

private theorem preserved (s : State) (nx : W) (u : Loc → W) {d : Nat} (f : Nat → E)
    {r : Nat} (out : r < Loc.v d 0 ∨ Loc.v (d+1) 0 ≤ r) :
    (update s nx u (X86.Vec.setLanes d 2 f) []).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v d i := by
    change r < 32 + 8*d + 0 ∨ 32 + 8*(d+1) + 0 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [update, X86.Vec.setLanes,
    show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
    List.map_cons, List.map_nil, List.append_nil, setAll, keep, ite_false]

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0xeb
  mem : t.mem = s.mem
  low : t.reg (.v 3 0) = s.reg (.v 3 0) ^^^ s.reg (.v 4 0) ^^^ s.reg (.v 5 0) ^^^
    Op.clmulLo.eval (s.reg (.v 5 1)) (s.reg (.v 0 0)) 0
  high : t.reg (.v 3 1) = s.reg (.v 3 1) ^^^ s.reg (.v 4 1) ^^^ s.reg (.v 5 1) ^^^
    Op.clmulHi.eval (s.reg (.v 5 1)) (s.reg (.v 0 0)) 0
  productLow : t.reg (.v 6 0) = Op.clmulLo.eval (s.reg (.v 5 1)) (s.reg (.v 0 0)) 0
  productHigh : t.reg (.v 6 1) = Op.clmulHi.eval (s.reg (.v 5 1)) (s.reg (.v 0 0)) 0
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 4 0 ≤ r) →
    (r < Loc.v 6 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xd9) :
    ∃ t, runM X86.fetch .standard 4 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply regStep rfl product hm pc
  refine regStep (base := base) rfl xor4 hm rfl ?_
  refine regStep (base := base) rfl xor5 hm rfl ?_
  refine regStep (base := base) rfl xor6 hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h3 h6
  unfold mix multiply
  rw [preserved _ _ _ _ h3, preserved _ _ _ _ h3, preserved _ _ _ _ h3, preserved _ _ _ _ h6]

end Hinoki.ProductMiddle
