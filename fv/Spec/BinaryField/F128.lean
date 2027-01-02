import Std

/-! Polynomial basis for Hinoki's binary field. Every 128-bit pattern is canonical.
Bit i is the coefficient of X^i, with coefficients in GF(2). -/
namespace Spec.F128

abbrev Element := BitVec 128

def add (a b : Element) : Element := a ^^^ b

/-- X^128 = X^7 + X^2 + X + 1 in the quotient. -/
def residue : Element := (1 <<< 7) ^^^ (1 <<< 2) ^^^ (1 <<< 1) ^^^ 1

/-- Multiplication by the indeterminate. The only possible overflow is degree 128. -/
def mulByX (a : Element) : Element := add (a <<< 1) (if a.msb then residue else 0)

/-- Equivalent to one polynomial long-division step on the untruncated product. -/
theorem mulByX_reduce (a : Element) :
    let p : BitVec 129 := a ++ 0#1
    let modulus := 1#1 ++ residue
    0#1 ++ mulByX a = if p.msb then p ^^^ modulus else p := by
  have split : a ++ 0#1 = BitVec.ofBool a.msb ++ (a <<< 1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h : i < 128
    · rw [ite_eq_left h, BitVec.getLsbD_shiftLeft, decide_eq_true h]
      by_cases z : i < 1
      · have : i = 0 := by omega
        subst i
        rfl
      · rw [ite_eq_right z, decide_eq_false z]; rfl
    · have : i = 128 := by omega
      subst i
      rw [ite_eq_right (by decide), ite_eq_right (by decide), BitVec.getLsbD_ofBool,
        BitVec.msb_eq_getLsbD_last]; rfl
  dsimp only [mulByX, add]
  rw [split, BitVec.msb_append]
  cases a.msb
  · change 0#1 ++ ((a <<< 1) ^^^ 0#128) = 0#1 ++ (a <<< 1)
    rw [BitVec.xor_zero]
  · change 0#1 ++ ((a <<< 1) ^^^ residue) =
      (1#1 ++ (a <<< 1)) ^^^ (1#1 ++ residue)
    rw [BitVec.xor_append, BitVec.xor_self]

example : mulByX 0 = 0 := by decide
example : mulByX 1 = 2 := by decide
example : mulByX (1 <<< 63) = 1 <<< 64 := by decide
example : mulByX (1 <<< 127) = 0x87 := by decide
example : mulByX 0xffffffffffffffffffffffffffffffff = 0xffffffffffffffffffffffffffffff79 := by decide

end Spec.F128
