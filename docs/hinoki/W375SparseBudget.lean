/- Average the sparse case, including the draws with two low outer coordinates. -/
import W375LowPair
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 800
attribute [local irreducible] wide novel

noncomputable def eventMass (s : Sampling F) (e : Experiment F)
    (ev : Draws F → Raw → Scales F → Prop) :=
  tally e.draws fun d => tally s.raw fun r => count s.scales.values (ev d r)

omit [IsCharP F 2] [DecidableEq F] in
theorem massUnion (s : Sampling F) (e : Experiment F)
    (a b c : Draws F → Raw → Scales F → Prop)
    (h : ∀ d r v, a d r v → b d r v ∨ c d r v) :
    eventMass s e a ≤ eventMass s e b + eventMass s e c := by
  have add {A : Type} (xs : List A) (u v w : A → Nat) (le : ∀ x, u x ≤ v x + w x) :
      tally xs u ≤ tally xs v + tally xs w := by
    induction xs with
    | nil => simp [tally]
    | cons x xs ih =>
      have := le x
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      omega
  unfold eventMass
  apply add; intro d; apply add; intro r
  exact eitherCount _ _ _ _ (h d r)

theorem sparseBudget (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^236 * eventMass s e (fun d r => SparseCancel (base p r) bits d) ≤
      (2^40+1) * samples s e := by
  classical
  let n := s.raw.length * s.scales.values.length
  let hits := fun d => tally s.raw fun r => count s.scales.values (SparseCancel (base p r) bits d)
  have per (d : Draws F) (ok : ¬twoLow bits d) : 2^196 * hits d ≤ n := by
    obtain ⟨ys,cap,cover⟩ := lowCover bits d ok
    have a := sumBound s.raw (fun r => count s.scales.values (SparseCancel (base p r) bits d))
      (fun _ => s.scales.values.length) (2^196) 1 (by
        intro r _; rw [Nat.one_mul]
        exact sparseScales (base p r) bits (regularBits bits enc) d ys cap cover s.scales e)
    simp only [Nat.one_mul,tally,Schedule.sumConst] at a
    exact a
  have aux (ds : List (Draws F)) :
      2^236 * tally ds hits ≤ 2^40 * (ds.length*n) + 2^236 * (count ds (twoLow bits)*n) := by
    induction ds with
    | nil => simp [tally,count]
    | cons d ds ih =>
      simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      rw [Nat.succ_mul ds.length n]
      by_cases h : twoLow bits d
      · have a := sumBound s.raw (fun r => count s.scales.values (SparseCancel (base p r) bits d))
          (fun _ => s.scales.values.length) 1 1 (by
            intro r _; simp only [Nat.one_mul]; exact List.length_filter_le _ _)
        simp only [Nat.one_mul,tally,Schedule.sumConst] at a
        change hits d ≤ n at a
        rw [show count (d::ds) (twoLow bits) = count ds (twoLow bits)+1 by simp [count,h],
          Nat.succ_mul (count ds (twoLow bits)) n]
        omega
      · have := per d h
        rw [show count (d::ds) (twoLow bits) = count ds (twoLow bits) by simp [count,h]]
        omega
  have a := Nat.mul_le_mul_right n (twoLowCost bits e)
  rw [Nat.mul_assoc] at a
  have b := aux e.draws
  change 2^236 * tally e.draws hits ≤ _
  rw [show samples s e = e.draws.length*n by unfold samples n; rw [Nat.mul_left_comm]]
  omega

def FirstStageCancel (p : Public Data F) (bits : Nat → F) (d : Draws F) :=
  fun v => Residual p v (selectedRows bits d (outerPoints bits d))

theorem firstStageBudget (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^259 * eventMass s e (fun d r => FirstStageCancel (base p r) bits d) ≤
      (2^63+2^23+1) * samples s e := by
  have sub := massUnion s e (fun d r => FirstStageCancel (base p r) bits d)
    (fun d r => SparseCancel (base p r) bits d)
    (fun d r => JointMixCancel (base p r) bits d) (by
      rintro d r v ⟨f,hf,data,miss⟩
      by_cases live : EightLanes f
      · exact .inr (.inr ⟨f,hf,widePads bits (regularBits bits enc) (outerPoints bits d)
          (by simp [outerPoints]) f (inLaneSpan bits _ _ (selectedMoments bits d _) f hf) live,miss⟩)
      · exact .inl ⟨f,hf,live,data,miss⟩)
  have := sparseBudget p bits enc s e
  have a : 2^259 * eventMass s e (fun d r => JointMixCancel (base p r) bits d) ≤ samples s e :=
    mixBudget p bits enc s e
  omega

#print axioms sparseBudget
#print axioms firstStageBudget


-- The selected family contains both pins, both halves of every round-zero
-- DEEP point and every lane at every first query, including repeated points.
omit [IsCharP F 2] in
theorem firstStageRows (bits : Nat → F) (d : Draws F) (q : Q F) :
    let s := wide bits d (fun _ => 0)
    q ∈ selectedRows bits d (outerPoints bits d) ↔
      (∃ i, q = s.pins i) ∨ (∃ j, q = s.deep₁ 0 j) ∨ ∃ i j, q = s.first i j := by
  rw [selectedIff]
  constructor
  · rintro (⟨i,_,eq⟩|⟨j,_,eq⟩|⟨i,j,_,eq⟩)
    · exact .inl ⟨i,eq⟩
    · exact .inr (.inl ⟨j,eq⟩)
    · exact .inr (.inr ⟨i,j,eq⟩)
  · simp only [atOuter,outerPoints,List.mem_append,List.mem_ofFn]
    rintro (⟨i,eq⟩|⟨j,eq⟩|⟨i,j,eq⟩)
    · exact .inl ⟨i,.inl (.inl ⟨i,rfl⟩),eq⟩
    · exact .inr (.inl ⟨j,.inl (.inr ⟨⟨j.val/2%6,by omega⟩,rfl⟩),eq⟩)
    · exact .inr (.inr ⟨i,j,.inr ⟨i,rfl⟩,eq⟩)

def BeyondFirst (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  ∃ f, UnresolvedWitness p bits d r v f ∧ ¬InRows (selectedRows bits d (outerPoints bits d)) f

theorem jointSparseCovered (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^259 * eventMass s e (fun d r v =>
      ¬BeyondFirst p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d) ≤
      ((16402 * 2^114 + 1) * 2^17 + 1 + 2^63 + 2^23) * samples s e := by
  let old := fun d r v => ¬StillOpen p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d
  have sub := massUnion s e
    (fun d r v => ¬BeyondFirst p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d)
    old (fun d r => SparseCancel (base p r) bits d) (by
      rintro d r v ⟨done,fail⟩
      by_cases h : StillOpen p bits d r v
      · obtain ⟨f,hf,_,rest⟩ := h
        have all := Classical.byContradiction fun no => done ⟨f,hf,no⟩
        exact .inr ⟨f,all,(rest all).2.1,hf.2.1,hf.2.2.1⟩
      · exact .inl ⟨h,fail⟩)
  have a : 2^259 * eventMass s e old ≤ ((16402 * 2^114 + 1) * 2^17 + 1) * samples s e :=
    jointMixedCovered p bits enc s e
  have := sparseBudget p bits enc s e
  omega

#print axioms firstStageRows
#print axioms jointSparseCovered

end Layer.Direct.Witness
