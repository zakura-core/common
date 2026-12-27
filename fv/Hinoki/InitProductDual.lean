import Hinoki.InitProductDefs
import Hinoki.InitProductSteps

/-! Reduce the dual element times the dot product. Account for the final XORs that follow the first scalar instructions. -/
namespace Hinoki.InitProduct.Dual
open Isa Isa.Core Machine Hinoki.InitProductSteps Spec.F128

private theorem de4 : Scan.Decodes ReducePrefix.image 0xe4 6
    (load true 4 2 9 0 16 16 1) := by decide +kernel
private theorem dea : Scan.Decodes ReducePrefix.image 0xea 6
    (product true 5 4 0 0 0) := by decide +kernel
private theorem df0 : Scan.Decodes ReducePrefix.image 0xf0 6
    (product true 6 4 1 0 1) := by decide +kernel
private theorem df6 : Scan.Decodes ReducePrefix.image 0xf6 7
    (load true 7 2 9 8 8 1 0) := by decide +kernel
private theorem dfd : Scan.Decodes ReducePrefix.image 0xfd 4
    (xorVec true 4 7 4) := by decide +kernel
private theorem d101 : Scan.Decodes ReducePrefix.image 0x101 6
    (product true 4 4 0 1 0) := by decide +kernel
private theorem d107 : Scan.Decodes ReducePrefix.image 0x107 6
    (product true 7 6 1 2 0) := by decide +kernel
private theorem d10d : Scan.Decodes ReducePrefix.image 0x10d 4
    (xorVec true 4 4 5) := by decide +kernel
private theorem d111 : Scan.Decodes ReducePrefix.image 0x111 4
    (xorVec true 4 4 6) := by decide +kernel
private theorem d115 : Scan.Decodes ReducePrefix.image 0x115 4
    (xorVec true 4 4 7) := by decide +kernel
private theorem d119 : Scan.Decodes ReducePrefix.image 0x119 5
    (shuf true 7 4) := by decide +kernel
private theorem d11e : Scan.Decodes ReducePrefix.image 0x11e 4
    (xorVec true 6 6 7) := by decide +kernel
private theorem d122 : Scan.Decodes ReducePrefix.image 0x122 6
    (product true 6 6 0 2 0) := by decide +kernel
private theorem d128 : Scan.Decodes ReducePrefix.image 0x128 5
    (shift true 4) := by decide +kernel
private theorem d12d : Scan.Decodes ReducePrefix.image 0x12d 4
    (xorVec true 3 3 4) := by decide +kernel
private theorem d131 : Scan.Decodes ReducePrefix.image 0x131 4
    (xorVec true 3 3 6) := by decide +kernel

private def startEvents (base p : W) : List Event :=
  [⟨base+0xe4, p, 16, false, []⟩, quiet (base+0xea), quiet (base+0xf0), ⟨base+0xf6, p+8, 8, false, []⟩,
   quiet (base+0xfd), quiet (base+0x101), quiet (base+0x107)]

private def finishEvents (base : W) : List Event :=
  [quiet (base+0x10d), quiet (base+0x111), quiet (base+0x115), quiet (base+0x119),
   quiet (base+0x11e), quiet (base+0x122), quiet (base+0x128),
   quiet (base+0x12d), quiet (base+0x131)]

def events (base p : W) := startEvents base p ++ finishEvents base

private def pair (s : State) (r : Nat) := (s.reg (.v r 0), s.reg (.v r 1))

private structure Partial (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x10d
  mem : t.mem = s.mem
  seed : pair t 3 = pair s 3
  low : pair t 5 = times (s.mem.word (dualPtr s) 16 0) (s.reg (.v 0 0))
  high : pair t 6 = times (s.mem.word (dualPtr s) 16 1) (s.reg (.v 0 1))
  mixed : pair t 4 =
    times (s.mem.word (dualPtr s) 16 1 ^^^ s.mem.word (dualPtr s) 16 0) (s.reg (.v 1 0))
  fold : pair t 7 = times (times (s.mem.word (dualPtr s) 16 1) (s.reg (.v 0 1))).2 (s.reg (.v 2 0))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem start (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xe4)
    (aligned : (dualPtr s).toNat % 16 = 0) :
    ∃ t, Scan.run bmi1 7 u s = some (t, startEvents base (dualPtr s)) ∧ Partial base s t := by
  change Scan.Runs bmi1 s u (startEvents base (dualPtr s)) (Partial base s)
  unfold startEvents
  refine readStep (base := base) de4 rfl hm pc ?_ aligned ?_
  · rw [show s.reg 9 + 0 = s.reg 9 from BitVec.add_zero _]; rfl
  refine productStep (base := base) dea rfl hm rfl ?_
  refine productStep (base := base) df0 rfl hm rfl ?_
  refine readStep (base := base) df6 rfl hm rfl ?_ (Nat.mod_one _) ?_
  · change s.reg 2 + (s.reg 9 + 8) = _
    rw [← BitVec.add_assoc]; rfl
  refine xorStep (base := base) dfd rfl hm rfl ?_
  refine productStep (base := base) d101 rfl hm rfl ?_
  refine productStep (base := base) d107 rfl hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · have same : s.mem.word (dualPtr s + 8) 8 0 = s.mem.word (dualPtr s) 16 1 := by
      simp only [Mem.word, Nat.mul_zero, BitVec.add_zero]
      rfl
    rw [← same]; rfl
  · intro r out
    simp (disch := decide) only [keeps _ out]

/-- The XMM pairs are stored low limb first. The mixed terms are
combined before the second reduction fold. -/
private def combine (sq l h k r : W × W) (p : W) : Element :=
  let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ r.1
  let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ r.2
  let z := times (h.1 ^^^ m1) p
  add (sq.2 ++ sq.1) ((z.2 ^^^ (m0 ^^^ l.2)) ++ (z.1 ^^^ l.1))

private theorem gather (a b c d e f g : W) :
    (a ^^^ b ^^^ c ^^^ d) ++ (e ^^^ f ^^^ g) = (a ^^^ (c ^^^ (b ^^^ d))) ++ (e ^^^ (f ^^^ g)) := by
  congr 1 <;> ac_rfl

private theorem regroup (sq l h k r : W × W) (p : W) :
    let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ r.1
    let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ r.2
    let z := times (h.1 ^^^ m1) p
    (sq.2 ^^^ m0 ^^^ z.2 ^^^ l.2) ++
      (sq.1 ^^^ 0#64 ^^^ z.1 ^^^ l.1) = combine sq l h k r p := by
  dsimp only [combine, add]
  rw [show ∀ a b c d : W, (a ++ b : Element) ^^^ (c ++ d) = (a ^^^ c) ++ (b ^^^ d)
      from fun _ _ _ _ => BitVec.xor_append,
    BitVec.xor_zero]
  exact gather _ _ _ _ _ _ _

private structure Reduced (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x135
  mem : t.mem = s.mem
  value : result t = combine (pair s 3) (pair s 5) (pair s 6)
    (pair s 4) (pair s 7) (s.reg (.v 2 0))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem finish (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0x10d) :
    ∃ t, Scan.run bmi1 9 u s = some (t, finishEvents base) ∧ Reduced base s t := by
  change Scan.Runs bmi1 s u (finishEvents base) (Reduced base s)
  unfold finishEvents
  refine xorStep (base := base) d10d rfl hm pc ?_
  refine xorStep (base := base) d111 rfl hm rfl ?_
  refine xorStep (base := base) d115 rfl hm rfl ?_
  refine shuffleStep (base := base) d119 rfl hm rfl ?_
  refine xorStep (base := base) d11e rfl hm rfl ?_
  refine productStep (base := base) d122 rfl hm rfl ?_
  refine shiftStep (base := base) d128 rfl hm rfl ?_
  refine xorStep (base := base) d12d rfl hm rfl ?_
  refine xorStep (base := base) d131 rfl hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · exact regroup (pair s 3) (pair s 5) (pair s 6) (pair s 4) (pair s 7) (s.reg (.v 2 0))
  · intro r out
    simp (disch := decide) only [keeps _ out]

structure Done (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x135
  mem : t.mem = s.mem
  value : result t =
    add (s.reg (.v 3 1) ++ s.reg (.v 3 0)) (mul (word s.mem (dualPtr s)) (dot s))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xe4)
    (aligned : (dualPtr s).toNat % 16 = 0)
    (cross : s.reg (.v 1 0) = s.reg (.v 0 1) ^^^ s.reg (.v 0 0))
    (poly : s.reg (.v 2 0) = 0x87) :
    ∃ t, Scan.run bmi1 16 u s = some (t, events base (dualPtr s)) ∧ Done base s t := by
  obtain ⟨v, first, a⟩ := start bmi1 s u base hm pc aligned
  obtain ⟨t, last, b⟩ := finish bmi1 v (fun q => u (q+7)) base (by rw [a.mem]; exact hm) a.pc
  refine ⟨t, Scan.append first last, b.pc, b.mem.trans a.mem, ?_, ?_⟩
  · rw [b.value, a.seed, a.low, a.fold, a.high, a.mixed, a.frame (.v 2 0) (by decide), poly, cross]
    exact congrArg (add (s.reg (.v 3 1) ++ s.reg (.v 3 0)))
      (Hinoki.Product.formula (s.mem.word (dualPtr s) 16 0) (s.mem.word (dualPtr s) 16 1)
        (s.reg (.v 0 0)) (s.reg (.v 0 1)))
  · exact fun r h => (b.frame r h).trans (a.frame r h)

end Hinoki.InitProduct.Dual
