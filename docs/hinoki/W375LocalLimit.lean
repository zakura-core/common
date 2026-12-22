/- After W375FirstFold. The original local condition cannot
   cover the independent experiment. This result concerns Stops at
   round zero only. It does not rule out independentAt or Moves. -/
import W375FirstFold
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def foldGuess (i : Fin 2) : Guess F :=
  ⟨.fold 0,fun d => d.pins i * (1+d.pins i)⁻¹⟩

omit [DecidableEq F] in
theorem forcedFold (d : Draws F) (i : Fin 2) (eq : gate (d.fold 0) (d.pins i) = 0) :
    matchesGuess (foldGuess i) d := by
  change d.fold 0 = d.pins i * (1+d.pins i)⁻¹
  unfold gate at eq
  have nz : 1+d.pins i ≠ 0 := by intro h; grind
  have := Field.inv_mul_cancel nz
  grind

-- Allow arbitrary new batch coefficients, even chosen after seeing
-- the entire draw, and ask only for the first of the eight witnesses.
def firstPossible (bits : Nat → F) (d : Draws F) :=
  ∃ u z, Stops bits (along d u 0) 0 z ∧ dot z (coeff bits (along d u 0) 0 true) ≠ 0

theorem twoValues (bits : Nat → F) (d : Draws F) (ok : firstPossible bits d) :
    matchesGuess (foldGuess 0) d ∨ matchesGuess (foldGuess 1) d := by
  obtain ⟨u,z,h,nz⟩ := ok
  rcases firstNecessary bits (along d u 0) z h nz with a|b
  · exact .inl (forcedFold d 0 a)
  · exact .inr (forcedFold d 1 b)

theorem firstCost (bits : Nat → F) (e : Experiment F) :
    2^128 * count e.draws (firstPossible bits) ≤ 2 * e.draws.length := by
  have h := eitherCount e.draws _ _ _ (twoValues bits)
  have a := guessCost (foldGuess 0) e
  have b := guessCost (foldGuess 1) e
  omega

theorem outside (bits : Nat → F) (e : Experiment F) {n : Nat} (g : Fin n → Guess F)
    (small : n+2 < 2^128) :
    ∃ d ∈ e.draws, (∀ i, ¬matchesGuess (g i) d) ∧ ¬firstPossible bits d := by
  classical
  let hit := fun d => ∃ i, matchesGuess (g i) d
  have lim : 2^128 * count e.draws hit ≤ n * e.draws.length := by
    cases n with
    | zero =>
      have no (d : Draws F) : ¬hit d := by rintro ⟨i,_⟩; exact Fin.elim0 i
      have empty : (e.draws.filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
      simp [count,no,empty]
    | succ k =>
      have h := Coverage.union e.draws hit
        (fun j d => matchesGuess (g ⟨j%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩) d) (k+1) (e.draws.length / 2^128)
        (by
          rintro d _ ⟨i,hi⟩
          exact ⟨i.val,i.isLt,by simpa only [Nat.mod_eq_of_lt i.isLt,Fin.eta] using hi⟩)
        (fun _ _ => guessCost _ e)
      apply Nat.le_trans (Nat.mul_le_mul_left (2^128) h)
      rw [Nat.mul_left_comm,Nat.mul_comm (2^128)]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  apply Classical.byContradiction
  intro no
  have h := eitherCount e.draws hit (firstPossible bits) (fun d => d ∈ e.draws) (by
    intro d hd
    by_cases bad : hit d
    · exact .inl bad
    exact .inr (Classical.byContradiction fun fail =>
      no ⟨d,hd,fun i hi => bad ⟨i,hi⟩,fail⟩))
  have all : count e.draws (fun d => d ∈ e.draws) = e.draws.length :=
    congrArg List.length (List.filter_eq_self.mpr (fun _ hd => @_root_.decide_eq_true _ (Classical.propDecidable _) hd))
  rw [all] at h
  have less := Nat.mul_lt_mul_of_pos_right small e.positive
  rw [Nat.add_mul] at less
  have b := firstCost bits e
  omega

theorem noLocalReference (bits : Nat → F) (e : Experiment F) (g : Fin 47 → Guess F) :
    ¬(∀ d, (∀ j, ¬matchesGuess (g j) d) → ∃ u, LocalRank bits (along d u 0)) := by
  intro ref
  obtain ⟨d,_,clean,fail⟩ := outside bits e g (by decide)
  obtain ⟨u,h⟩ := ref d clean
  exact fail ⟨u,h.1⟩

#print axioms firstCost
#print axioms noLocalReference
end Layer.BatchLine
