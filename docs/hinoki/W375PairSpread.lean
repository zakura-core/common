/- A nonzero test in each disjoint pair forces 128 live lanes per block. -/
import W375PairTest
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

omit [DecidableEq F] [IsCharP F 2] in
theorem testResponse (d : Draws F) (g : Z F → F) (lin : Lin g)
    (b : DataBlock) (j : PairIndex) :
    g (testPair d b j) = d.fold 0 * coeffAt g (b,leftLane j) +
      (1+d.fold 0) * coeffAt g (b,rightLane j) := by
  have z : g (fun _ => 0) = 0 := by
    have a := lin 1 (fun _ => 0) (fun _ => 0)
    rw [show axpy (1:F) (fun _ => 0) (fun _ : Addr Data => 0) = fun _ => 0 by
      funext; simp [axpy]; grind] at a
    grind
  unfold testPair coeffAt
  rw [lin,lin,z]; grind

omit [IsCharP F 2] in
theorem listedPairCost (d : Draws F) (f : Z F → F) (lin : Lin f) (b : DataBlock)
    (js : List PairIndex) (distinct : js.Nodup)
    (hit : ∀ j ∈ js, f (testPair d b j) ≠ 0) : js.length ≤ blockLive f b := by
  let pick := fun j => if coeffAt f (b,leftLane j) = 0 then rightLane j else leftLane j
  have ok (j : PairIndex) (hj : j ∈ js) : coeffAt f (b,pick j) ≠ 0 := by
    have h := hit j hj
    rw [testResponse d f lin] at h
    unfold pick
    split <;> grind
  have idx (j : PairIndex) : (pick j).val / 2 = j.val := by
    unfold pick; split <;> simp only [leftLane,rightLane] <;> omega
  have nd : (js.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ distinct
    intro a b ne eq
    exact ne (Fin.ext ((idx a).symm.trans (by rw [eq,idx])))
  unfold blockLive
  have bound := nd.length_le_of_subset (l₂ := (List.finRange 256).filter
      fun l => coeffAt f (b,l) != 0) (by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr (ok j hj)⟩)
  simpa only [List.length_map] using bound

theorem pairSpread (d : Draws F) (h : Interior d) (g : Z F → F) (lin : Lin g)
    (hit : ∀ b j, g (testPair d b j) ≠ 0) :
    (spreadBlocks d g).length = 248 ∧ 31744 ≤ floorSum d g := by
  have all (b : DataBlock) : 128 ≤ distance d g b := by
    let a := correctionRows d (mode d g) (List.finRange 248)
    have ha : InRows (List.ofFn (messages d)) a := correctionSpan _ _ _
    let f := fun z => g z + a z
    have lf : Lin f := by
      intro k x y; unfold f; rw [lin,ha.1]; grind
    have cost := listedPairCost d f lf b _ (List.nodup_finRange 128) (by
      intro j _; unfold f; rw [messageAfter d a ha b j]; have := hit b j; grind)
    rw [List.length_finRange,adjusted d g f b (mode d g b) (by
      intro l
      change coeffAt g (b,l) + coeffAt a (b,l) = _
      unfold a
      rw [correctionCoeff d h _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)])] at cost
    exact cost
  have len : (spreadBlocks d g).length = 248 := by
    unfold spreadBlocks
    rw [List.filter_eq_self.mpr (fun b _ => decide_eq_true (all b)),List.length_finRange]
  have := spreadCost d g
  exact ⟨len,by omega⟩

#print axioms pairSpread

end Layer.Direct.Witness
