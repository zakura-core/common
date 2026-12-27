import Hinoki.ReducePrefix
import Hinoki.Pcl.ReducePrefix
import Hinoki.Dot
import Hinoki.Pcl.Dot

/-! The two releases use identical argument moves for the mask dot product
at reduce + 0x81. Only the signed CALL displacement changes. -/
namespace Hinoki.DotCall
open Isa Isa.Core Machine

structure Layout (image : Image) (disp : W) : Prop where
  x86 : image.a64 = false
  right : decode image 0x81 = some (regs [(2, .reg 5)], 3)
  count : decode image 0x84 = some (regs [(1, .reg 6)], 3)
  call : decode image 0x87 = some (X86.pushWord .next (.jump (.add .next (.c disp))), 5)
  plain : ∀ i ∈ [0x81, 0x84, 0x87], image.bytes[i]?.any (· != 0xf3)

def events (base sp : W) := [quiet (base+0x81), quiet (base+0x84),
  Prologue.store (base+0x87) (sp-8)]

/-- At dot entry, RDI:RSI and RDX:RCX describe equal-length slices.
The buffers and the original register inputs are still caller premises. -/
structure Post (base target : W) (s t : State) : Prop where
  pc : t.rip = target
  left : t.reg 7 = s.reg 7
  right : t.reg 2 = s.reg 5
  count : t.reg 6 = s.reg 6
  equal : t.reg 1 = t.reg 6
  sp : t.reg 4 = s.reg 4 - 8
  ret : t.mem.word (s.reg 4 - 8) 8 0 = base + 0x8c
  kept : ∀ r : Loc, r ≠ 1 → r ≠ 2 → r ≠ 4 → t.reg r = s.reg r
  frame : ∀ a, ¬ Within a (s.reg 4 - 8) 8 → t.mem a = s.mem a

variable {image : Image} {disp base : W}

private theorem step (bmi1 : Bool) (h : Layout image disp) {a n : Nat}
    {s t : State} {e : Event} {u : Loc → W} {μ : Micro}
    (d : decode image a = some (μ,n)) (atPC : a ∈ [0x81, 0x84, 0x87])
    (hm : image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (go : μ.step (fun _ => 0) (base + BitVec.ofNat 64 (a+n)) u s = some (t,e)) :
    Scan.step bmi1 u s = some (t,[e]) := by
  obtain ⟨b, hb, ne⟩ := (Option.any_eq_true _ _).mp (h.plain a atPC)
  have first : s.mem s.rip ≠ 0xf3 := by
    rw [pc, hm a b hb]
    exact bne_iff_ne.mp ne
  rw [Scan.step, ite_eq_right (fun bad => first bad.2)]
  exact Indirect.ordinary ((stepAt h.x86 d hm pc u).trans go)

def Reaches (image : Image) (entry : W → W) : Prop :=
  ∀ (bmi1 : Bool) (base : W) (s : State) (u : Choices), image.In base s.mem →
    s.rip = base + 0x81 → 8 ≤ (s.reg 4).toNat →
    ∃ t, Scan.run bmi1 3 u s = some (t, events base (s.reg 4)) ∧ Post base (entry base) s t

private theorem transfer (h : Layout image disp) (entry : W → W)
    (target : ∀ b, b + 0x8c + disp = entry b) : Reaches image entry := by
  intro bmi1 b s u hm pc room
  let v : State := ⟨fun r => if r = 2 then s.reg 5 else s.reg r, s.mem, b+0x84⟩
  let w : State := ⟨fun r => if r = 1 then s.reg 6 else v.reg r, s.mem, b+0x87⟩
  let t : State := ⟨fun r => if r = 4 then s.reg 4 - 8 else w.reg r,
    s.mem.write (s.reg 4 - 8) 8 [b+0x8c], entry b⟩
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet (b+0x81)]) := by
    refine step bmi1 h h.right (by decide) hm pc ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v = some (w,[quiet (b+0x84)]) :=
    step bmi1 h h.count (by decide) (base := b) hm rfl rfl
  have three : Scan.step bmi1 (u 2) w =
      some (t,[Prologue.store (b+0x87) (s.reg 4-8)]) := by
    refine step bmi1 h h.call (by decide) (base := b) hm rfl ?_
    simp only [X86.pushWord, Micro.step, Nat.mod_one]
    change some ((⟨t.reg, t.mem, b + 0x8c + disp⟩ : State), Prologue.store (b+0x87) (s.reg 4-8)) = _
    rw [target]
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, rfl, Prologue.read_same _ _ _, ?_, ?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, three, pure]
    rfl
  · intro r h1 h2 h4
    simp only [t, w, v, h1, h2, h4, ite_false]
  · intro a ha
    exact Prologue.write_out _ _ _ _ (by
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega) ha

set_option maxRecDepth 8000

theorem avx2 : Reaches ReducePrefix.image Dot.entry := by
  apply transfer (disp := 0xfb4e4)
  · constructor
    · rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide +kernel
  · intro b
    rw [BitVec.add_assoc]; rfl

theorem pclmul : Reaches Pcl.ReducePrefix.image Pcl.Dot.entry := by
  apply transfer (disp := 0xffffffffffff7c74)
  · constructor
    · rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide +kernel
  · intro b
    rw [BitVec.add_assoc]; rfl

end Hinoki.DotCall
