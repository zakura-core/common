/- After W375Coincidence. The 47 field equalities in the reference
   premise cannot cover the first-query coincidences. The conclusion
   concerns the rank certificate at the zero target multiplier only. -/
import W375Coincidence
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

-- Count all the excluded draws, allowing each prediction to depend
-- on the other field coordinates and the sorted positions.
omit [IsCharP F 2] [DecidableEq F] in
theorem exclusionCost (e : Experiment F) {n : Nat} (g : Fin n → Guess F) (pos : 0 < n) :
    2^128 * count e.draws (fun d => ∃ i, matchesGuess (g i) d) ≤ n * e.draws.length := by
  have h := Coverage.union e.draws (fun d => ∃ i, matchesGuess (g i) d)
    (fun k d => matchesGuess (g ⟨k%n,Nat.mod_lt _ pos⟩) d) n (e.draws.length / 2^128)
    (by
      rintro d _ ⟨i,hi⟩
      exact ⟨i.val,i.isLt,by simpa only [Nat.mod_eq_of_lt i.isLt,Fin.eta] using hi⟩)
    (fun _ _ => guessCost _ e)
  apply Nat.le_trans (Nat.mul_le_mul_left (2^128) h)
  rw [Nat.mul_left_comm,Nat.mul_comm (2^128)]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

omit [DecidableEq F] in
theorem aboveSixtyOne (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F) :
    61 * e.draws.length < 2^128 * count e.draws (Coincides bits) := by
  apply Nat.lt_of_mul_lt_mul_left (a := (2:Nat)^128)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,show (2:Nat)^128*2^128 = 2^256 by decide,
    coincidenceMass bits enc e]
  exact Nat.mul_lt_mul_of_pos_right (by decide) e.positive

theorem uncovered (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F)
    {n : Nat} (g : Fin n → Guess F) (pos : 0 < n) (small : n ≤ 61) :
    ∃ d ∈ e.draws, (∀ i, ¬matchesGuess (g i) d) ∧ Coincides bits d ∧
      ∀ u, independentTest (scheduleAt bits (along d u 0)) = false := by
  classical
  have h := aboveSixtyOne bits enc e
  have cost := Nat.le_trans (exclusionCost e g pos) (Nat.mul_le_mul_right e.draws.length small)
  apply Classical.byContradiction
  intro no
  have sub : ∀ d, Coincides bits d → ∃ i, matchesGuess (g i) d := by
    intro d hit
    apply Classical.byContradiction
    intro clean
    refine no ⟨d,e.exhaustive d,fun i m => clean ⟨i,m⟩,hit,fun u => ?_⟩
    exact Bool.eq_false_iff.mpr fun pass =>
      noReference bits d hit ⟨u,(concreteIndependence _ _).1 pass⟩
  exact Nat.not_lt_of_ge (Nat.le_trans
    (Nat.mul_le_mul_left _ (monotoneCount e.draws _ _ sub)) cost) h

theorem noPassingReference (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F)
    (g : Fin 47 → Guess F) :
    ¬(∀ d, (∀ j, ¬matchesGuess (g j) d) →
      ∃ u, independentTest (scheduleAt bits (along d u 0)) = true) := by
  intro ref
  obtain ⟨d,_,clean,_,bad⟩ := uncovered bits enc e g (by decide) (by decide)
  obtain ⟨u,ok⟩ := ref d clean
  exact Bool.false_ne_true ((bad u).symm.trans ok)

theorem noResponseReference (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F)
    (g : Fin 47 → Guess F) :
    ¬(∀ d, (∀ j, ¬matchesGuess (g j) d) →
      ∃ u, ResponseRank bits (along d u 0)) := by
  intro ref
  apply noPassingReference bits enc e g
  intro d clean
  obtain ⟨u,h⟩ := ref d clean
  exact ⟨u,(concreteIndependence _ _).2 ((responseIff _ _).1 h)⟩

#print axioms uncovered
#print axioms noPassingReference
#print axioms noResponseReference
end Layer.BatchLine
