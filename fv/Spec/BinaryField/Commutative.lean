import Spec.BinaryField.Product

/-! Exchange operands of a carry-less limb product. -/
namespace Spec.F128

theorem addCoefficient (a n : Nat) : a % 2^(n+1) =
    a % 2^n ^^^ (if a.testBit n then 2^n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases eq : i = n
  · subst i; cases a.testBit n <;> simp
  · simp only [show (i < n + 1) ↔ (i < n) by omega]
    cases a.testBit n <;> simp [Ne.symm eq]

theorem polynomial_monomial (a i n : Nat) :
    polynomial (2^i) a n = (a % 2^n) <<< i := by
  induction n with
  | zero => simp [polynomial, Nat.mod_one]
  | succ n ih =>
    rw [polynomial, ih, addCoefficient, Nat.shiftLeft_xor_distrib, Nat.shiftLeft_eq (2^i),
      Nat.mul_comm]
    cases a.testBit n <;> simp [Nat.shiftLeft_eq]

private theorem symm (a b n : Nat) :
    polynomial (a % 2^n) b n = polynomial (b % 2^n) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polynomial, polynomial, addCoefficient, addCoefficient, polynomial_xor, polynomial_xor, ih]
    have nil (x k : Nat) : polynomial 0 x k = 0 := by
      induction k with
      | zero => rfl
      | succ k h => simp [polynomial, h]
    cases a.testBit n <;> cases b.testBit n <;>
      simp [nil, polynomial_monomial, Nat.shiftLeft_xor_distrib] <;> ac_rfl

theorem times_comm (a b : Limb) : times a b = times b a := by
  have h := symm a.toNat b.toNat 64
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  simp only [times, h]

end Spec.F128
