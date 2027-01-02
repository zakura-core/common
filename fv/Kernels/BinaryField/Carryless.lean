import Spec.BinaryField.Product
import Isa.Word

/-! The processor model scans multiplier bits from the low end. Relate
that recursion to the mathematical sum of shifted terms. -/
namespace Kernels.BinaryField.Carryless
open Isa Spec.F128

private theorem lowBit (a b n : Nat) :
    polynomial a b (n+1) =
      (if b.testBit 0 then a else 0) ^^^ (polynomial a (b >>> 1) n <<< 1) := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [polynomial, ih, polynomial, Nat.shiftLeft_xor_distrib,
      Nat.testBit_shiftRight, Nat.add_comm 1 n, Nat.xor_assoc, Nat.shiftLeft_add]
    cases b.testBit (n+1) <;> simp

theorem polynomial_eq (a b n : Nat) : clmulAux n a b = polynomial a b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [clmulAux, lowBit, ih, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mul_comm 2]
    simp only [Nat.mod_two_eq_one_iff_testBit_zero]

theorem low (x y : W) : Op.clmulLo.eval x y 0 = (times x y).1 := by
  rw [Op.eval, polynomial_eq]; rfl

theorem high (x y : W) : Op.clmulHi.eval x y 0 = (times x y).2 := by
  rw [Op.eval, polynomial_eq]; rfl

end Kernels.BinaryField.Carryless
