import Hinoki.Pcl.InitProductSeed
import Hinoki.Pcl.InitProductDual

/-! Entry to the initialization loop through the start of target-bit
selection. The remaining vector XORs are accounted for in result. -/
namespace Hinoki.Pcl.InitProduct
open Isa Isa.Core Machine

def events (base seed dual : W) := Seed.events base seed ++ Dual.events base dual

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xb0)
    (alignedSeed : (seedPtr s).toNat % 16 = 0) (alignedDual : (dualPtr s).toNat % 16 = 0)
    (poly : s.reg (.v 2 0) = 0x87)
    (cross : s.reg (.v 0 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    ∃ t, Scan.run bmi1 28 u s = some (t, events base (seedPtr s) (dualPtr s)) ∧ Post base s t := by
  obtain ⟨v, first, sq⟩ := Seed.correct bmi1 s u base hm pc alignedSeed poly
  have ptr : dualPtr v = dualPtr s := by
    rw [dualPtr, sq.frame 2 (by decide), sq.frame 9 (by decide)]; rfl
  have input : dot v = dot s := by
    rw [dot, sq.frame (.v 1 1) (by decide), sq.frame (.v 1 0) (by decide)]; rfl
  obtain ⟨t, last, part⟩ := Dual.correct bmi1 v (fun j => u (j+12)) base
    (by rw [sq.mem]; exact hm) sq.pc (by rw [ptr]; exact alignedDual)
    (by rw [sq.frame (.v 0 0) (by decide), sq.frame (.v 1 1) (by decide),
      sq.frame (.v 1 0) (by decide), cross])
    ((sq.frame (.v 2 0) (by decide)).trans poly)
  rw [ptr] at last
  refine ⟨t, Scan.append first last, part.pc, part.mem.trans sq.mem, ?_, ?_⟩
  · rw [part.value, sq.value, sq.mem, ptr, input]
  · exact fun r h => (part.frame r h).trans (sq.frame r h)

end Hinoki.Pcl.InitProduct
