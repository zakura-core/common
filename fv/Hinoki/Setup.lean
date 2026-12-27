import Hinoki.Kernel

/-! Setup after the copy returns. The compiler loads the basis address
relative to the next RIP, places the reduction constant in XMM0 and jumps
over the increment and bounds check to the first row. -/
namespace Hinoki.Setup
open Isa Isa.Core Machine

private def clear := E.xor ((E.reg 0).ext 0 32) ((E.reg 0).ext 0 32)
private def lanes : List (Loc × E) :=
  [(.v 0 0, .reg 2), (.v 0 1, .c 0), (.v 0 2, .c 0), (.v 0 3, .c 0),
   (.v 0 4, .c 0), (.v 0 5, .c 0), (.v 0 6, .c 0), (.v 0 7, .c 0)]

private theorem reset : decode Kernel.image 0x24 = some (regs
    ((0, clear.ext 0 32) :: X86.logicFlags 32 clear), 2) := by decide +kernel
private theorem lea : decode Kernel.image 0x26 =
    some (regs [(1, .add .next (.c 0xffffffffffd91333))], 7) := by decide +kernel
private theorem mov : decode Kernel.image 0x2d =
    some (regs [(2, (E.c 0x87).ext 0 32)], 5) := by decide +kernel
private theorem vmov : decode Kernel.image 0x32 = some (regs lanes, 5) := by decide +kernel
private theorem jump : decode Kernel.image 0x37 =
    some ({ next := .jump (.add .next (.c 0x17)) }, 2) := by decide +kernel

def events (base : W) :=
  [quiet (base+0x24), quiet (base+0x26), quiet (base+0x2d), quiet (base+0x32), quiet (base+0x37)]

private theorem jumpStep {s : State} {u : Choices} {base : W} {P : State → Prop}
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x37)
    (k : P {s with rip := base+0x50}) :
    Runs s u [quiet (base+0x37)] P := by
  apply cons (t := {s with rip := base+0x50})
  · rw [stepAt rfl jump hm pc]
    change some ({s with rip := base+0x39+0x17}, quiet s.rip) = _
    rw [BitVec.add_assoc, pc]; rfl
  · exact ⟨_, rfl, k⟩

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x50
  mem : t.mem = s.mem
  index : t.reg 0 = 0
  basis : t.reg 1 = base - 0x26eca0
  rdx : t.reg 2 = 0x87
  low : t.reg (.v 0 0) = 0x87
  high : t.reg (.v 0 1) = 0
  frame : ∀ r : Loc, r ∉ [0, 1, 2, Loc.cf, Loc.zf, Loc.sf, Loc.of] →
    (r < Loc.v 0 0 ∨ Loc.v 1 0 ≤ r) → t.reg r = s.reg r

/-- The basis address follows from the linked LEA displacement. The setup
does not read through that pointer, so it requires no basis contents. -/
theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x24) :
    ∃ t, runM X86.fetch .standard 5 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply regStep rfl reset hm pc
  refine regStep (base := base) rfl lea hm rfl ?_
  refine regStep (base := base) rfl mov hm rfl ?_
  refine regStep (base := base) rfl vmov hm rfl ?_
  refine jumpStep (base := base) hm rfl ?_
  have ptr : base + 0x2d + 0xffffffffffd91333 = base - 0x26eca0 := by
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  refine ⟨rfl, rfl, ?_, ptr, rfl, rfl, rfl, ?_⟩
  · change W.ext ((W.ext (s.reg 0) 0 32) ^^^ (W.ext (s.reg 0) 0 32)) 0 32 = 0
    rw [BitVec.xor_self]; rfl
  · intro r h out
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h0, h1, h2, cf, zf, sf, ofl⟩ := h
    have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v 0 i := by
      have bound (x : Nat) (h : x < 32 ∨ 40 ≤ x) : x ≠ 32 + i := by omega
      exact bound r out
    have vector (v : State) (nx : W) (c : Loc → W) :
        (update v nx c lanes []).reg r = v.reg r := by
      simp (disch := decide) only [update, lanes, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, setAll, keep, ite_false]
    simp only [vector]
    simp only [update, X86.logicFlags, X86.zs, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, setAll, h0, h1, h2, cf, zf, sf, ofl,
      ite_false]

end Hinoki.Setup
