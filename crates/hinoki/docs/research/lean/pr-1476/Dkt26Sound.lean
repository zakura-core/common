import Dkt26Trace

namespace Dkt26Sound

open Dkt26Fold Dkt26Policy OracleRounds OracleSides

def payment5x5 : List Export := schedules.filter (fun e => e.profile == "payment_5x5")

/-- The measured payment profile has two four-fold levels at the new
    work budgets. Each fold uses three DEEP draws. -/
theorem payment5x5Profile :
    payment5x5.map (fun e => (e.stage.foldWork, e.stage.batchWork, e.stage.queries,
      e.stage.queryWork, e.deep.map Prod.snd)) =
    [(14, 13, 35, 18, [3, 3, 3, 3]), (12, 9, 27, 18, [3, 3, 3, 3])] ∧
    payment5x5.all Export.valid = true ∧ payment5x5.all Export.pairwiseJohnson = true := by
  decide

private theorem countUnion {A : Type} (xs : List A) (p q ok : A → Bool)
    (inside : ∀ a, ok a = true → (p a || q a) = true) :
    (xs.filter ok).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := inside a
    cases hp : p a <;> cases hq : q a <;> cases hok : ok a <;>
      simp [hp, hq, hok] at ha ⊢ <;> omega

/-- The conditional opening bound with the same digest term as
    `BeepSound.beepOpeningSound`. The two remaining links are explicit:
    the concrete opening refinement and the digest-oracle bound on the same
    tapes. The per-point budgets come from `openingOracleBound`. -/
theorem openingWithHash {P A : Type} [DecidableEq P]
    (ans : List A) (gated : P → Bool) (pass err : P → A → Bool)
    (points : ∀ p, PointBudget (ans.filter (pass p)).length (ans.filter (err p)).length
      ans.length (gated p))
    (strategy : Strat (P × Bool) A) (T : Nat) (within : Within strategy T) (n H mu : Nat)
    (accepts digestError : List A → Bool)
    (refinement : ∀ tape, accepts tape = true →
      (errL gated pass err (run strategy [] tape) || digestError tape) = true)
    (hashBound : H * ((seqs ans n).filter digestError).length ≤
      T * (mu + (mu + 1) * T) * (seqs ans n).length) :
    fieldSize * H * ((seqs ans n).filter accepts).length ≤
      (T * H + fieldSize * (T * (mu + (mu + 1) * T))) * (seqs ans n).length := by
  let tapes := seqs ans n
  let error := fun tape => errL gated pass err (run strategy [] tape)
  have hProtocol := openingOracleBound ans gated pass err points strategy T within n
  calc
    fieldSize * H * (tapes.filter accepts).length ≤
        fieldSize * H * ((tapes.filter error).length + (tapes.filter digestError).length) :=
      Nat.mul_le_mul_left _ (countUnion tapes error digestError accepts refinement)
    _ = H * (fieldSize * (tapes.filter error).length) +
        fieldSize * (H * (tapes.filter digestError).length) := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    _ ≤ H * (T * tapes.length) + fieldSize * (T * (mu + (mu + 1) * T) * tapes.length) :=
      Nat.add_le_add (Nat.mul_le_mul_left H hProtocol) (Nat.mul_le_mul_left _ hashBound)
    _ = (T * H) * tapes.length + (fieldSize * (T * (mu + (mu + 1) * T))) * tapes.length := by
      congr 1 <;> ac_rfl
    _ = _ := (Nat.add_mul _ _ _).symm

#print axioms openingWithHash
#print axioms payment5x5Profile

end Dkt26Sound
