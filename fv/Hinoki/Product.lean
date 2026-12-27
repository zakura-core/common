import Hinoki.Carryless
import Hinoki.ProductStart
import Hinoki.ProductMiddle
import Hinoki.ProductEnd

/-! Five carry-less vector products implement the four schoolbook terms
and two reductions. The dual basis element comes from memory. The slice
and the XOR of its halves come from the outer loop. -/
namespace Hinoki.Product
open Isa Isa.Core Machine Spec.F128

private theorem formula (a b c d : W) :
    let l := times a c
    let h := times b d
    let k := times (b ^^^ a) (d ^^^ c)
    let r := times h.2 0x87
    let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ r.1
    let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ r.2
    let z := times (h.1 ^^^ m1) 0x87
    (z.2 ^^^ (m0 ^^^ l.2)) ++ (z.1 ^^^ l.1) = mul (b ++ a) (d ++ c) := by
  simp only [mul, expand, reduce, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]
  rw [Carryless.crossLow, Carryless.crossHigh,
    show residue.extractLsb' 0 64 = 0x87 by decide]
  rw [show (times b d).1 ^^^ ((times a d).2 ^^^ (times b c).2 ^^^ (times (times b d).2 0x87).2) =
    (times b d).1 ^^^ (times a d).2 ^^^ (times b c).2 ^^^ (times (times b d).2 0x87).2 by ac_rfl]
  congr 1 <;> ac_rfl

def slice (s : State) := s.reg (.v 1 1) ++ s.reg (.v 1 0)
def dual (s : State) := ProductStart.hi s ++ ProductStart.lo s
def result (s : State) := s.reg (.v 3 1) ++ s.reg (.v 3 0)

def events (base p : W) :=
  (ProductStart.events base p ++ ProductMiddle.events base) ++ ProductEnd.events base

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x107
  mem : t.mem = s.mem
  product : result t = mul (dual s) (slice s)
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

private theorem connect {base : W} {s a b t : State}
    (first : ProductStart.Post base s a) (mid : ProductMiddle.Post base a b)
    (last : ProductEnd.Post base b t)
    (poly : s.reg (.v 0 0) = 0x87)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    result t = mul (dual s) (slice s) := by
  rw [result, last.high, last.low, mid.low, mid.high,
    mid.frame (.v 5 0) (by decide) (by decide), mid.frame (.v 0 0) (by decide) (by decide),
    mid.frame (.v 4 0) (by decide) (by decide), mid.frame (.v 4 1) (by decide) (by decide),
    first.x3lo, first.x3hi, first.x4lo, first.x4hi, first.x5lo, first.x5hi,
    first.frame (.v 0 0) (by decide), poly, cross]
  simp only [Carryless.low, Carryless.high]
  exact formula (ProductStart.lo s) (ProductStart.hi s) (s.reg (.v 1 0)) (s.reg (.v 1 1))

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base+0xb6)
    (aligned : (ProductStart.pointer s).toNat % 16 = 0)
    (poly : s.reg (.v 0 0) = 0x87)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    ∃ t, Scan.run bmi1 16 u s = some (t, events base (ProductStart.pointer s)) ∧ Post base s t := by
  obtain ⟨a, x, first⟩ := ProductStart.correct s u base hm pc aligned
  have ha : Kernel.image.In base a.mem := by rw [first.mem]; exact hm
  obtain ⟨b, y, mid⟩ := ProductMiddle.correct a (fun j => u (j+6)) base ha first.pc
  have hb : Kernel.image.In base b.mem := by rw [mid.mem]; exact ha
  obtain ⟨t, z, last⟩ := ProductEnd.correct b (fun j => u (j+10)) base hb mid.pc
  have r := Scan.append (Scan.append (Scan.lift bmi1 hm x (ProductStart.plain _ _))
    (Scan.lift bmi1 ha y (ProductMiddle.plain _))) (Scan.lift bmi1 hb z (ProductEnd.plain _))
  refine ⟨t, r, last.pc, last.mem.trans (mid.mem.trans first.mem), connect first mid last poly cross, ?_⟩
  intro l h
  refine (last.frame l (h.imp_right Or.inr)).trans ((mid.frame l ?_ ?_).trans (first.frame l h))
  · exact h.imp_right (Nat.le_trans (by decide))
  · exact h.imp_left (fun lt => Nat.lt_of_lt_of_le lt (by decide))

end Hinoki.Product
