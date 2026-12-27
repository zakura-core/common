import Machine.ScanStep
import Hinoki.ReducePrefix
import Hinoki.Pcl.ReducePrefix
import Hinoki.Dot
import Hinoki.Pcl.Dot

/-! The two releases use the same length move for the mask dot product
at reduce + 0x6e. Only the signed CALL displacement changes. -/
namespace Hinoki.DotCall
open Isa Isa.Core Machine

structure Layout (image : Image) (disp : W) : Prop where
  x86 : image.a64 = false
  count : Scan.Decodes image 0x6e 3 (regs [(6, .reg 1)])
  call : Scan.Decodes image 0x71 5 (X86.pushWord .next (.jump (.add .next (.c disp))))

def events (base sp : W) := [quiet (base+0x6e),
  Prologue.store (base+0x71) (sp-8)]

/-- At dot entry, RDI:RSI and RDX:RCX describe equal-length slices.
The buffers and the original register inputs are still caller premises. -/
structure Post (base target : W) (s t : State) : Prop where
  pc : t.rip = target
  left : t.reg 7 = s.reg 7
  right : t.reg 2 = s.reg 2
  count : t.reg 6 = s.reg 1
  equal : t.reg 1 = t.reg 6
  sp : t.reg 4 = s.reg 4 - 8
  ret : t.mem.word (s.reg 4 - 8) 8 0 = base + 0x76
  kept : ∀ r : Loc, r ≠ 6 → r ≠ 4 → t.reg r = s.reg r
  frame : ∀ a, ¬ Within a (s.reg 4 - 8) 8 → t.mem a = s.mem a

variable {image : Image} {disp : W}

def Reaches (image : Image) (entry : W → W) : Prop :=
  ∀ (bmi1 : Bool) (base : W) (s : State) (u : Choices), image.In base s.mem →
    s.rip = base + 0x6e → 8 ≤ (s.reg 4).toNat →
    ∃ t, Scan.run bmi1 2 u s = some (t, events base (s.reg 4)) ∧ Post base (entry base) s t

private theorem transfer (h : Layout image disp) (entry : W → W)
    (target : ∀ b, b + 0x76 + disp = entry b) : Reaches image entry := by
  intro bmi1 b s u hm pc room
  let v : State := ⟨fun r => if r = 6 then s.reg 1 else s.reg r, s.mem, b+0x71⟩
  let t : State := ⟨fun r => if r = 4 then s.reg 4 - 8 else v.reg r,
    s.mem.write (s.reg 4 - 8) 8 [b+0x76], entry b⟩
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet (b+0x6e)]) := by
    refine Scan.atOffset bmi1 h.x86 h.count hm pc ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v =
      some (t,[Prologue.store (b+0x71) (s.reg 4-8)]) := by
    refine Scan.atOffset bmi1 h.x86 h.call (base := b) hm rfl ?_
    simp only [X86.pushWord, Micro.step, Nat.mod_one]
    change some ((⟨t.reg, t.mem, b + 0x76 + disp⟩ : State), Prologue.store (b+0x71) (s.reg 4-8)) = _
    rw [target]
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, rfl, Prologue.read_same _ _ _, ?_, ?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, pure]
    rfl
  · intro r h6 h4
    simp only [t, v, h6, h4, ite_false]
  · intro a ha
    exact Prologue.write_out _ _ _ _ (by
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega) ha

set_option maxRecDepth 8000

theorem avx2 : Reaches ReducePrefix.image Dot.entry := by
  apply transfer (disp := 0xfffffffffffaa47a)
  · constructor
    · rfl
    · decide +kernel
    · decide +kernel
  · intro b
    rw [BitVec.add_assoc]; rfl

theorem pclmul : Reaches Pcl.ReducePrefix.image Pcl.Dot.entry := by
  apply transfer (disp := 0xfffffffffffef81a)
  · constructor
    · rfl
    · decide +kernel
    · decide +kernel
  · intro b
    rw [BitVec.add_assoc]; rfl

end Hinoki.DotCall
