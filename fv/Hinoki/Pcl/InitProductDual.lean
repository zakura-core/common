import Hinoki.Pcl.InitProductDefs
import Hinoki.InitProductSteps

/-! Reduce the dual element times the dot product. Account for the final XORs that follow the first scalar instructions. -/
namespace Hinoki.Pcl.InitProduct.Dual
open Isa Isa.Core Machine Hinoki.InitProductSteps Spec.F128

private theorem dec : Scan.Decodes ReducePrefix.image 0xec 6
    (load false 5 2 9 0 16 16 1) := by decide +kernel
private theorem df2 : Scan.Decodes ReducePrefix.image 0xf2 4
    (copyVec 6 5) := by decide +kernel
private theorem df6 : Scan.Decodes ReducePrefix.image 0xf6 5
    (shuf false 3 5) := by decide +kernel
private theorem dfb : Scan.Decodes ReducePrefix.image 0xfb 4
    (xorVec false 3 3 5) := by decide +kernel
private theorem dff : Scan.Decodes ReducePrefix.image 0xff 6
    (product false 5 5 0 1 0) := by decide +kernel
private theorem d105 : Scan.Decodes ReducePrefix.image 0x105 6
    (product false 6 6 1 1 1) := by decide +kernel
private theorem d10b : Scan.Decodes ReducePrefix.image 0x10b 6
    (product false 3 3 0 0 0) := by decide +kernel
private theorem d111 : Scan.Decodes ReducePrefix.image 0x111 4
    (copyVec 7 6) := by decide +kernel
private theorem d115 : Scan.Decodes ReducePrefix.image 0x115 6
    (product false 7 7 1 2 0) := by decide +kernel
private theorem d11b : Scan.Decodes ReducePrefix.image 0x11b 4
    (xorVec false 3 3 5) := by decide +kernel
private theorem d11f : Scan.Decodes ReducePrefix.image 0x11f 4
    (xorVec false 3 3 6) := by decide +kernel
private theorem d123 : Scan.Decodes ReducePrefix.image 0x123 4
    (xorVec false 3 3 7) := by decide +kernel
private theorem d127 : Scan.Decodes ReducePrefix.image 0x127 5
    (shuf false 7 3) := by decide +kernel
private theorem d12c : Scan.Decodes ReducePrefix.image 0x12c 4
    (xorVec false 7 7 6) := by decide +kernel
private theorem d130 : Scan.Decodes ReducePrefix.image 0x130 6
    (product false 7 7 0 2 0) := by decide +kernel
private theorem d136 : Scan.Decodes ReducePrefix.image 0x136 5
    (shift false 3) := by decide +kernel

private def startEvents (base p : W) : List Event :=
  [⟨base+0xec, p, 16, false, []⟩, quiet (base+0xf2), quiet (base+0xf6),
   quiet (base+0xfb), quiet (base+0xff), quiet (base+0x105),
   quiet (base+0x10b), quiet (base+0x111), quiet (base+0x115)]

private def finishEvents (base : W) : List Event :=
  [quiet (base+0x11b), quiet (base+0x11f), quiet (base+0x123),
   quiet (base+0x127), quiet (base+0x12c), quiet (base+0x130),
   quiet (base+0x136)]

def events (base p : W) := startEvents base p ++ finishEvents base

private def pair (s : State) (r : Nat) := (s.reg (.v r 0), s.reg (.v r 1))

private structure Partial (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x11b
  mem : t.mem = s.mem
  seed : pair t 4 = pair s 4
  low : pair t 5 = times (s.mem.word (dualPtr s) 16 0) (s.reg (.v 1 0))
  high : pair t 6 = times (s.mem.word (dualPtr s) 16 1) (s.reg (.v 1 1))
  mixed : pair t 3 =
    times (s.mem.word (dualPtr s) 16 1 ^^^ s.mem.word (dualPtr s) 16 0) (s.reg (.v 0 0))
  fold : pair t 7 = times (pair t 6).2 (s.reg (.v 2 0))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem start (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xec)
    (aligned : (dualPtr s).toNat % 16 = 0) :
    ∃ t, Scan.run bmi1 9 u s = some (t, startEvents base (dualPtr s)) ∧ Partial base s t := by
  change Scan.Runs bmi1 s u (startEvents base (dualPtr s)) (Partial base s)
  unfold startEvents
  refine readStep (base := base) dec rfl hm pc ?_ aligned ?_
  · rw [show s.reg 9 + 0 = s.reg 9 from BitVec.add_zero _]; rfl
  refine copyStep (base := base) df2 rfl hm rfl ?_
  refine shuffleStep (base := base) df6 rfl hm rfl ?_
  refine xorStep (base := base) dfb rfl hm rfl ?_
  refine productStep (base := base) dff rfl hm rfl ?_
  refine productStep (base := base) d105 rfl hm rfl ?_
  refine productStep (base := base) d10b rfl hm rfl ?_
  refine copyStep (base := base) d111 rfl hm rfl ?_
  refine productStep (base := base) d115 rfl hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · rfl
  · intro r out
    simp (disch := decide) only [keeps _ out]

/-- The XMM pairs are stored low limb first. The mixed terms are
combined before the second reduction fold. -/
private def combine (sq l h k r : W × W) (p : W) : Element :=
  let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ r.1
  let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ r.2
  let z := times (h.1 ^^^ m1) p
  add (sq.2 ++ sq.1) ((z.2 ^^^ (m0 ^^^ l.2)) ++ (z.1 ^^^ l.1))

private theorem regroup (sq l h k r : W × W) (p : W) :
    let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ r.1
    let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ r.2
    let z := times (m1 ^^^ h.1) p
    (m0 ^^^ sq.2 ^^^ z.2 ^^^ l.2) ++
      (0#64 ^^^ sq.1 ^^^ z.1 ^^^ l.1) = combine sq l h k r p := by
  dsimp only [combine, add]
  rw [show ∀ a b c d : W, (a ++ b : Element) ^^^ (c ++ d) = (a ^^^ c) ++ (b ^^^ d)
      from fun _ _ _ _ => BitVec.xor_append,
    BitVec.zero_xor, BitVec.xor_comm _ h.1]
  congr 1 <;> ac_rfl

private structure Reduced (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x13b
  mem : t.mem = s.mem
  value : result t = combine (pair s 4) (pair s 5) (pair s 6)
    (pair s 3) (pair s 7) (s.reg (.v 2 0))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem finish (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0x11b) :
    ∃ t, Scan.run bmi1 7 u s = some (t, finishEvents base) ∧ Reduced base s t := by
  change Scan.Runs bmi1 s u (finishEvents base) (Reduced base s)
  unfold finishEvents
  refine xorStep (base := base) d11b rfl hm pc ?_
  refine xorStep (base := base) d11f rfl hm rfl ?_
  refine xorStep (base := base) d123 rfl hm rfl ?_
  refine shuffleStep (base := base) d127 rfl hm rfl ?_
  refine xorStep (base := base) d12c rfl hm rfl ?_
  refine productStep (base := base) d130 rfl hm rfl ?_
  refine shiftStep (base := base) d136 rfl hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · exact regroup (pair s 4) (pair s 5) (pair s 6) (pair s 3) (pair s 7) (s.reg (.v 2 0))
  · intro r out
    simp (disch := decide) only [keeps _ out]

structure Done (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x13b
  mem : t.mem = s.mem
  value : result t =
    add (s.reg (.v 4 1) ++ s.reg (.v 4 0)) (mul (word s.mem (dualPtr s)) (dot s))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xec)
    (aligned : (dualPtr s).toNat % 16 = 0)
    (cross : s.reg (.v 0 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0))
    (poly : s.reg (.v 2 0) = 0x87) :
    ∃ t, Scan.run bmi1 16 u s = some (t, events base (dualPtr s)) ∧ Done base s t := by
  obtain ⟨v, first, a⟩ := start bmi1 s u base hm pc aligned
  obtain ⟨t, last, b⟩ := finish bmi1 v (fun q => u (q+9)) base (by rw [a.mem]; exact hm) a.pc
  refine ⟨t, Scan.append first last, b.pc, b.mem.trans a.mem, ?_, ?_⟩
  · rw [b.value, a.seed, a.low, a.fold, a.high, a.mixed, a.frame (.v 2 0) (by decide), poly, cross]
    exact congrArg (add (s.reg (.v 4 1) ++ s.reg (.v 4 0)))
      (Hinoki.Product.formula (s.mem.word (dualPtr s) 16 0) (s.mem.word (dualPtr s) 16 1)
        (s.reg (.v 1 0)) (s.reg (.v 1 1)))
  · exact fun r h => (b.frame r h).trans (a.frame r h)

end Hinoki.Pcl.InitProduct.Dual
