/- Average simultaneous cancellations over the concrete draws, placements and accepted scales. -/
import W375IsolatedPoint
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 800
attribute [local irreducible] wide novel

def JointMixCancel (p : Public Data F) (bits : Nat → F) (d : Draws F) (v : Scales F) :=
  MixedCancel p bits d v ∨ FullCancel p bits d v

theorem mixPerPlacement (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (d : Draws F) (s : Accepted F) (e : Experiment F) :
    2^259 * count s.values (JointMixCancel p bits d) ≤ s.values.length := by
  have := eitherCount s.values (MixedCancel p bits d) (FullCancel p bits d)
    (JointMixCancel p bits d) (fun _ h => h)
  have := mixedCost p bits enc d s e
  have := fullCost p bits enc d s e
  omega

noncomputable def mixTotal (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => tally s.raw fun r =>
    count s.scales.values (JointMixCancel (base p r) bits d)

theorem mixBudget (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^259 * mixTotal p bits s e ≤ samples s e := by
  have b := sumBound e.draws
    (fun d => tally s.raw fun r => count s.scales.values (JointMixCancel (base p r) bits d))
    (fun _ => s.raw.length * s.scales.values.length) (2^259) 1 (by
      intro d _
      have a := sumBound s.raw
        (fun r => count s.scales.values (JointMixCancel (base p r) bits d))
        (fun _ => s.scales.values.length) (2^259) 1 (by
          intro r _; rw [Nat.one_mul]; exact mixPerPlacement (base p r) bits enc d s.scales e)
      simp only [tally,Schedule.sumConst] at a
      exact a)
  simp only [Nat.one_mul,tally,Schedule.sumConst] at b
  unfold samples; rw [Nat.mul_left_comm]
  exact b

def StillOpen (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  ∃ f, UnresolvedWitness p bits d r v f ∧ ¬Mixed bits d f ∧
    (InRows (selectedRows bits d (outerPoints bits d)) f →
      ¬Surplus 624 7 f ∧ ¬EightLanes f ∧ ¬Separated bits d f)

theorem fixedAfterMixed (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (d : Draws F) (r : Raw) (v : Scales F) (h : Interior d)
    (out : ¬OuterException bits d) (ok : ¬Charged p bits d r v)
    (mix : ¬JointMixCancel (base p r) bits d v)
    (rest : ¬StillOpen p bits d r v) (g : Claim Data F) :
    FixedReady (base p r) g v bits d := by
  apply fixedAfterMajority p bits enc d r v h out ok _ g
  rintro ⟨f,hf⟩
  have miss := hf.2.2.1
  apply rest
  refine ⟨f,hf,fun small => mix (.inl ⟨f,small,hf.2.1,miss⟩),?_⟩
  intro all
  have few : ¬Surplus 624 7 f := fun many => mix (.inr ⟨f,all,many,miss⟩)
  have lanes : ¬EightLanes f := fun live =>
    few (widePads bits (regularBits bits enc) (outerPoints bits d) (by simp [outerPoints])
      f (inLaneSpan bits _ _ (selectedMoments bits d _) f all) live)
  exact ⟨few,lanes,fun sep => lanes (separatedLanes bits (regularBits bits enc) d out f sep)⟩

#print axioms mixBudget
#print axioms fixedAfterMixed


theorem jointMixedCovered (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^259 * tally e.draws (fun d => tally s.raw fun r => count s.scales.values fun v =>
      ¬StillOpen p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d) ≤
      ((16402 * 2^114 + 1) * 2^17 + 1) * samples s e := by
  let bad := fun d r v => ¬StillOpen p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d
  let mix := fun d r => JointMixCancel (base p r) bits d
  let left := fun d r v => bad d r v ∧ ¬mix d r v
  let except := fun d => ¬Interior d ∨ OuterException bits d
  have cost : 2^128 * count e.draws except ≤ 16402 * e.draws.length := by
    have := eitherCount e.draws (fun d => ¬Interior d) (OuterException bits) except (fun _ h => h)
    have := interiorCost e
    have := outerMass bits e
    omega
  have old := addDrawCost p bits s e except _ cost left (by
    rintro d r v out ⟨⟨rest,fail⟩,no⟩
    exact Classical.byContradiction fun ok =>
      fail (fixedAfterMixed p bits enc d r v
        (Classical.byContradiction fun h => out (.inl h)) (fun h => out (.inr h)) ok no rest))
  let total := fun (ev : Draws F → Raw → Scales F → Prop) =>
    tally e.draws fun d => tally s.raw fun r => count s.scales.values (ev d r)
  have sub : total bad ≤ total left + total mix := by
    have add {A : Type} (xs : List A) (u v w : A → Nat) (h : ∀ x, u x ≤ v x + w x) :
        tally xs u ≤ tally xs v + tally xs w := by
      induction xs with
      | nil => simp [tally]
      | cons a xs ih =>
        have := h a
        simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
        omega
    unfold total
    apply add; intro d; apply add; intro r
    apply eitherCount
    intro v hv
    by_cases h : mix d r v
    · exact .inr h
    · exact .inl ⟨hv,h⟩
  change 2^242 * total left ≤ _ at old
  have newCost : 2^259 * total mix ≤ samples s e := mixBudget p bits enc s e
  change 2^259 * total bad ≤ _
  omega

#print axioms jointMixedCovered

end Layer.Direct.Witness
