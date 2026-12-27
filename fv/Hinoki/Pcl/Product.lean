import Hinoki.Product
import Hinoki.Pcl.ProductStart
import Hinoki.Pcl.ProductMiddle
import Hinoki.Pcl.ProductEnd

/-! The PCLMUL-only build uses destructive two-operand operations.
After accounting for its register allocation and XOR order, the result
has the same polynomial formula as the AVX2 build. -/
namespace Hinoki.Pcl.Product
open Isa Isa.Core Machine Spec.F128

def slice (s : State) := s.reg (.v 1 1) ++ s.reg (.v 1 0)
def dual (s : State) := ProductStart.hi s ++ ProductStart.lo s
def result (s : State) := s.reg (.v 5 1) ++ s.reg (.v 5 0)

def events (base p : W) :=
  (ProductStart.events base p ++ ProductMiddle.events base) ++ ProductEnd.events base

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x10d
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
    mid.frame (.v 3 0) (by decide), mid.frame (.v 3 1) (by decide),
    mid.frame (.v 4 0) (by decide), mid.frame (.v 0 0) (by decide),
    first.x3lo, first.x3hi, first.x4lo, first.x4hi, first.x5lo, first.x5hi,
    first.frame (.v 0 0) (by decide), poly, cross]
  simp only [Carryless.low, Carryless.high]
  exact Hinoki.Product.formula (ProductStart.lo s) (ProductStart.hi s) (s.reg (.v 1 0)) (s.reg (.v 1 1))

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base+0xb6)
    (aligned : (ProductStart.pointer s).toNat % 16 = 0)
    (poly : s.reg (.v 0 0) = 0x87)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    ∃ t, Scan.run bmi1 18 u s = some (t, events base (ProductStart.pointer s)) ∧ Post base s t := by
  obtain ⟨a, x, first⟩ := ProductStart.correct s u base hm pc aligned
  have ha : Kernel.image.In base a.mem := by rw [first.mem]; exact hm
  obtain ⟨b, y, mid⟩ := ProductMiddle.correct a (fun j => u (j+7)) base ha first.pc
  have hb : Kernel.image.In base b.mem := by rw [mid.mem]; exact ha
  obtain ⟨t, z, last⟩ := ProductEnd.correct b (fun j => u (j+12)) base hb mid.pc
  have r := Scan.append (Scan.append (Scan.lift bmi1 hm x (ProductStart.plain _ _))
    (Scan.lift bmi1 ha y (ProductMiddle.plain _))) (Scan.lift bmi1 hb z (ProductEnd.plain _))
  refine ⟨t, r, last.pc, last.mem.trans (mid.mem.trans first.mem), connect first mid last poly cross, ?_⟩
  intro l h
  have outside : l < Loc.v 5 0 ∨ Loc.v 7 0 ≤ l := h.imp_left (fun a => Nat.lt_of_lt_of_le a (by decide))
  exact (last.frame l outside).trans ((mid.frame l outside).trans (first.frame l h))

end Hinoki.Pcl.Product
