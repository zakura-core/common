/- After W375PinException, W375ResponseWitness and W375Scan. Charge rank loss once for
   the whole batch. The remaining exceptional classes are those for
   which no choice of the new evaluation coefficients passes. -/
import W375PinException
import W375ResponseWitness
import W375Scan
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

theorem eitherCount {A : Type} (xs : List A) (p q t : A → Prop)
    (sub : ∀ a, t a → p a ∨ q a) :
    count xs t ≤ count xs p + count xs q := by
  classical
  unfold count
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := sub x
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> grind

-- Impossible classes, if any, are counted at full mass. No
-- assumption on pin values, ranks or query positions is used.
theorem rankBounds (bits : Nat → F) (e : Experiment F) :
    let failures := count e.draws (fun d => ¬independentAt bits d)
    let blocked := count e.draws (fun d => ¬possible bits d)
    e.draws.length ≤ 2^256 * failures ∧
    (2^128-1) * failures ≤ (2^128-1) * blocked + 15 * count e.draws (possible bits) := by
  classical
  constructor
  · rw [← pinCount e]
    exact Nat.mul_le_mul_left _ (monotoneCount e.draws _ _ (fun d h => zeroPins bits d h))
  · have h := eitherCount e.draws (fun d => ¬possible bits d) (lost bits)
      (fun d => ¬independentAt bits d)
      (by intro d bad; by_cases t : possible bits d
          · exact Or.inr ⟨t,bad⟩
          · exact Or.inl t)
    apply Nat.le_trans (Nat.mul_le_mul_left (2^128-1) h)
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (batchLoss bits e) _

-- This split reserves 16 of 63 units for batching. For injective position
-- encodings, noPassingReference in W375ReferenceLimit
-- rules out the required reference with the remaining 47 guesses.
theorem obstruction (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (g : Fin 47 → Guess F)
    (reference : ∀ d, (∀ j, ¬matchesGuess (g j) d) →
      ∃ u, independentTest (scheduleAt bits (along d u 0)) = true)
    (scan : ∀ d, (∀ j, ¬matchesGuess (g j) d) → independentAt bits d →
      ∃ a : Scan, ∀ r, advances a r → Grouped (scheduleAt bits d) r) :
    2^122 * impossible p bits s e ≤ samples s e := by
  classical
  let hit := fun d => ∃ j, matchesGuess (g j) d
  let except := fun d => hit d ∨ lost bits d
  apply obstructionTarget p bits s e except
  · intro d good
    have clean : ∀ j, ¬matchesGuess (g j) d := fun j hj => good (.inl ⟨j,hj⟩)
    obtain ⟨u,ok⟩ := reference d clean
    have live : possible bits d := ⟨u,(concreteIndependence _ _).1 ok⟩
    have rank : independentAt bits d := Classical.byContradiction
      (fun bad => good (.inr ⟨live,bad⟩))
    obtain ⟨a,h⟩ := scan d clean rank
    refine ⟨rank,fun n => stalled a n 288,fun n _ => scanStreak a n _,?_⟩
    intro r fail
    exact Classical.byContradiction fun none =>
      fail (h r (fun n hn t => none ⟨n,hn,t⟩))
  · have h := Coverage.union e.draws hit
      (fun n d => matchesGuess (g ⟨n%47,by omega⟩) d) 47 (e.draws.length / 2^128)
      (by
        rintro d _ ⟨j,hj⟩
        exact ⟨j.val,j.isLt,by simpa only [Nat.mod_eq_of_lt j.isLt,Fin.eta] using hj⟩)
      (fun _ _ => guessCost _ e)
    have b := batchLoss bits e
    have le : count e.draws (possible bits) ≤ e.draws.length := List.length_filter_le _ _
    have total := eitherCount e.draws hit (lost bits) except (fun _ h => h)
    change count e.draws hit ≤ 47 * (e.draws.length / 2^128) at h
    omega

#print axioms rankBounds
#print axioms obstruction

-- The same batching bound applies to failure of the corrected
-- eight witnesses on draws admitting some successful assignment.
theorem responseLoss (bits : Nat → F) (e : Experiment F) :
    (2^128-1) * count e.draws (fun d => possible bits d ∧ ¬ResponseRank bits d) ≤
      15 * count e.draws (possible bits) := by
  simp only [responseIff]
  exact batchLoss bits e

#print axioms responseLoss

-- A reference may be certified using only the eight response tests.
-- The same 47 guesses are insufficient here. See noResponseReference in W375ReferenceLimit.
theorem fromResponses (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (g : Fin 47 → Guess F)
    (reference : ∀ d, (∀ j, ¬matchesGuess (g j) d) →
      ∃ u, ResponseRank bits (along d u 0))
    (scan : ∀ d, (∀ j, ¬matchesGuess (g j) d) → independentAt bits d →
      ∃ a : Scan, ∀ r, advances a r → Grouped (scheduleAt bits d) r) :
    2^122 * impossible p bits s e ≤ samples s e := by
  apply obstruction p bits s e g _ scan
  intro d clean
  obtain ⟨u,h⟩ := reference d clean
  exact ⟨u,(concreteIndependence _ _).2 (independentOfResponseRank h)⟩

#print axioms fromResponses
end Layer.BatchLine
