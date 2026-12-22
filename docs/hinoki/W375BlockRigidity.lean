/- Changing the best cancellation ratio costs at least half a block. -/
import W375SupportFloor
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] msg messageWeight mode

omit [Field F] [IsCharP F 2] [DecidableEq F] in
private theorem coverLength (xs : List Lane) (p q : Lane → Bool)
    (cover : ∀ l, p l = true ∨ q l = true) :
    xs.length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons l xs ih =>
    rw [List.length_cons,List.filter_cons,List.filter_cons]
    have := cover l
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

theorem twoCosts (d : Draws F) (h : Interior d) (g : Z F → F) (b : DataBlock)
    (c t : F) (ne : c ≠ t) :
    256 ≤ deviations d g b c + deviations d g b t := by
  rw [← (show (List.finRange 256).length = 256 by simp)]
  apply coverLength
  intro l
  simp only [bne_iff_ne]
  have := Field.inv_mul_cancel (weightDelta d h b l).1
  grind

theorem rigid (d : Draws F) (h : Interior d) (g m f : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (eq : ∀ z, f z = g z + m z)
    (b : DataBlock) (small : blockLive f b < 128) :
    ∀ l, coeffAt f (b,l) = coeffAt g (b,l) + mode d g b * messageWeight d b l := by
  obtain ⟨c,hc⟩ := proportional d h m hm b
  have a (l : Lane) : coeffAt f (b,l) = coeffAt g (b,l) + c * messageWeight d b l := by
    rw [← hc]; exact eq _
  by_cases e : c = mode d g b
  · rw [← e]; exact a
  have upper := distanceLe d h g b c
  unfold distance at upper
  have lower := twoCosts d h g b c _ e
  rw [adjusted d g f b c a] at small
  omega

def crowded (f : Z F → F) :=
  (List.finRange 248).filter fun b => decide (128 ≤ blockLive f b)

theorem thresholdCost (bs : List DataBlock) (cost : DataBlock → Nat) (n : Nat) :
    n * (bs.filter fun b => decide (n ≤ cost b)).length ≤ tally bs cost := by
  unfold tally
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    next h => have := _root_.of_decide_eq_true h; rw [List.length_cons,Nat.mul_succ]; omega
    next => omega

omit [IsCharP F 2] in
theorem crowdedCost (f : Z F → F) :
    128 * (crowded f).length ≤ (live f dataSlots).length := by
  rw [supportSum]
  exact thresholdCost _ (blockLive f) 128

theorem forcedBlocks (d : Draws F) (h : Interior d) (g m f : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (eq : ∀ z, f z = g z + m z)
    (few : (live f dataSlots).length < 17820) :
    (crowded f).length ≤ 139 ∧
    ∀ b ∉ crowded f, ∀ l, coeffAt f (b,l) =
      coeffAt g (b,l) + mode d g b * messageWeight d b l := by
  refine ⟨by have := crowdedCost f; omega,?_⟩
  intro b hb
  apply rigid d h g m f hm eq
  exact Nat.lt_of_not_le fun big => hb (List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true big⟩)

#print axioms forcedBlocks

end Layer.Direct.Witness
