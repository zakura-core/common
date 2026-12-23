/- Minimum support after one arbitrary message adjustment per data block. -/
import W375EvaluationSplit
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev DataBlock := Fin 248

def messageWeight (d : Draws F) (b : DataBlock) (l : Lane) :=
  dot (unitVec (.inr (b,l))) (msg d 8 (b.val+8))

omit [DecidableEq F] in
theorem weightDelta (d : Draws F) (h : Interior d) (b : DataBlock) (l : Lane) :
    messageWeight d b l ≠ 0 ∧ ∀ i : Block,
      dot (unitVec (.inr (b,l))) (msg d 8 i.val) =
        if i.val = b.val+8 then messageWeight d b l else 0 := by
  obtain ⟨c,nz,hit⟩ := blockDelta d h b l
  have eq : messageWeight d b l = c := by
    have e := hit ⟨b.val+8,by omega⟩
    exact e.trans (ite_eq_left rfl)
  rw [eq]
  exact ⟨nz,hit⟩

omit [DecidableEq F] in
theorem proportional (d : Draws F) (h : Interior d) (m : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (b : DataBlock) :
    ∃ c : F, ∀ l : Lane, coeffAt m (b,l) = c * messageWeight d b l := by
  refine ⟨coeffAt m (b,0) * (messageWeight d b 0)⁻¹,?_⟩
  intro l
  obtain ⟨na,ha⟩ := weightDelta d h b 0
  obtain ⟨_,hc⟩ := weightDelta d h b l
  let k := messageWeight d b l * (messageWeight d b 0)⁻¹
  have zero := hm.2 (axpy k (unitVec (.inr (b,(0:Lane)))) (unitVec (.inr (b,l)))) (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    rw [dotAdd]
    change k * dot (unitVec _) (msg d 8 i.val) + dot (unitVec _) (msg d 8 i.val) = 0
    rw [ha,hc]
    have := Field.inv_mul_cancel na
    unfold k
    split <;> grind)
  rw [hm.1] at zero
  unfold k at zero
  unfold coeffAt
  grind

def deviations (d : Draws F) (g : Z F → F) (b : DataBlock) (c : F) :=
  ((List.finRange 256).filter fun l => coeffAt g (b,l) != c * messageWeight d b l).length

private def best (cost : F → Nat) : List F → F
  | [] => 0
  | x::xs => let t := best cost xs; if cost x ≤ cost t then x else t

omit [IsCharP F 2] [DecidableEq F] in
private theorem bestLe (cost : F → Nat) (xs : List F) (x : F) (hx : x ∈ xs) :
    cost (best cost xs) ≤ cost x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [best]
    rcases List.mem_cons.mp hx with rfl|mem
    · split <;> omega
    · specialize ih mem; split <;> omega

def mode (d : Draws F) (g : Z F → F) (b : DataBlock) :=
  best (deviations d g b) ((List.finRange 256).map fun l =>
    coeffAt g (b,l) * (messageWeight d b l)⁻¹)

def distance (d : Draws F) (g : Z F → F) (b : DataBlock) :=
  deviations d g b (mode d g b)

theorem distanceLe (d : Draws F) (h : Interior d) (g : Z F → F) (b : DataBlock) (c : F) :
    distance d g b ≤ deviations d g b c := by
  by_cases ex : ∃ l, coeffAt g (b,l) = c * messageWeight d b l
  · obtain ⟨l,eq⟩ := ex
    apply bestLe
    apply List.mem_map.mpr
    refine ⟨l,List.mem_finRange _,?_⟩
    have := Field.inv_mul_cancel (weightDelta d h b l).1
    grind
  · have full : deviations d g b c = 256 := by
      unfold deviations
      rw [List.filter_eq_self.mpr (by
        intro l _; exact bne_iff_ne.mpr (fun eq => ex ⟨l,eq⟩)),List.length_finRange]
    rw [full]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

def floorSum (d : Draws F) (g : Z F → F) :=
  tally (List.finRange 248) (distance d g)

#print axioms proportional
#print axioms distanceLe

end Layer.Direct.Witness
