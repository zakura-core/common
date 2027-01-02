import Std

/-! Bit i of each limb is the coefficient of X^i over GF(2). -/
namespace Spec.F128

abbrev Limb := BitVec 64

/-- Each set coefficient of b contributes a shifted copy of a. -/
def polynomial (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => polynomial a b n ^^^ (if b.testBit n then a <<< n else 0)

theorem degree (a : Limb) (b n : Nat) : polynomial a.toNat b n < 2^(64+n) := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [polynomial]
    apply Nat.xor_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · split
      · rw [Nat.shiftLeft_eq, Nat.pow_add]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a.isLt (Nat.pow_pos (by decide)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact Nat.pow_pos (by decide)

/-- The degree bound ensures that the two output words contain the
entire product of any pair of 64-bit inputs. -/
def times (a b : Limb) : Limb × Limb :=
  let p := polynomial a.toNat b.toNat 64
  (BitVec.ofNat 64 p, BitVec.ofNat 64 (p >>> 64))

end Spec.F128
