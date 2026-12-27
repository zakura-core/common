import Spec.Product
import Isa.Word

/-! The processor model scans multiplier bits from the low end. Relate
that recursion to the mathematical sum of shifted terms, then derive
the cross term of a two-limb Karatsuba multiplication. -/
namespace Hinoki.Carryless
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

private theorem left (a b c n : Nat) :
    polynomial (a ^^^ b) c n = polynomial a c n ^^^ polynomial b c n := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    simp only [polynomial, ih, Nat.shiftLeft_xor_distrib]
    cases c.testBit n <;> simp <;> ac_rfl

private theorem right (a b c n : Nat) :
    polynomial a (b ^^^ c) n = polynomial a b n ^^^ polynomial a c n := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    simp only [polynomial, ih, Nat.testBit_xor]
    cases b.testBit n <;> cases c.testBit n <;> simp
    · ac_rfl
    · ac_rfl
    · rw [show ∀ x y z : Nat, x ^^^ z ^^^ (y ^^^ z) = x ^^^ y ^^^ (z ^^^ z)
        from fun _ _ _ => by ac_rfl, Nat.xor_self, Nat.xor_zero]

private theorem cross (a b c d : W) :
    polynomial (b ^^^ a).toNat (d ^^^ c).toNat 64 =
      polynomial a.toNat c.toNat 64 ^^^ polynomial b.toNat d.toNat 64 ^^^
        (polynomial a.toNat d.toNat 64 ^^^ polynomial b.toNat c.toNat 64) := by
  rw [BitVec.toNat_xor, BitVec.toNat_xor, left, right, right]
  ac_rfl

private theorem cancel (x y z : W) : x ^^^ y ^^^ z ^^^ x ^^^ y = z := by
  rw [show x ^^^ y ^^^ z ^^^ x ^^^ y = (x ^^^ x) ^^^ (y ^^^ y) ^^^ z by ac_rfl]
  simp

theorem crossLow (a b c d : W) :
    (times (b ^^^ a) (d ^^^ c)).1 ^^^ (times a c).1 ^^^ (times b d).1 =
      (times a d).1 ^^^ (times b c).1 := by
  simp only [times, cross, BitVec.ofNat_xor]
  exact cancel _ _ _

theorem crossHigh (a b c d : W) :
    (times (b ^^^ a) (d ^^^ c)).2 ^^^ (times a c).2 ^^^ (times b d).2 =
      (times a d).2 ^^^ (times b c).2 := by
  simp only [times, cross, Nat.shiftRight_xor_distrib, BitVec.ofNat_xor]
  exact cancel _ _ _

end Hinoki.Carryless
