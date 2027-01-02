import Spec.BinaryField.F128

/-! Schoolbook multiplication in the same polynomial basis as mulByX.
No ISA, vector lane layout or machine operations enter the specification. -/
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

theorem polynomial_xor (a b c n : Nat) :
    polynomial (a ^^^ b) c n = polynomial a c n ^^^ polynomial b c n := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [polynomial, ih, polynomial, polynomial, Nat.shiftLeft_xor_distrib]
    cases c.testBit n <;> simp <;> ac_rfl

theorem times_xor (a b c : Limb) :
    times (a ^^^ b) c = ((times a c).1 ^^^ (times b c).1,
                          (times a c).2 ^^^ (times b c).2) := by
  simp only [times, BitVec.toNat_xor, polynomial_xor, Nat.shiftRight_xor_distrib, BitVec.ofNat_xor]

/-- A polynomial written in four consecutive blocks of 64 coefficients. -/
structure Wide where
  w0 : Limb
  w1 : Limb
  w2 : Limb
  w3 : Limb

def expand (a b : Element) : Wide :=
  let a0 := a.extractLsb' 0 64
  let a1 := a.extractLsb' 64 64
  let b0 := b.extractLsb' 0 64
  let b1 := b.extractLsb' 64 64
  let l := times a0 b0
  let m := times a0 b1
  let n := times a1 b0
  let h := times a1 b1
  ⟨l.1, l.2 ^^^ m.1 ^^^ n.1, h.1 ^^^ m.2 ^^^ n.2, h.2⟩

/-- Substitute X^128 = residue twice. First fold the coefficient of
X^192 into blocks 1 and 2, then fold block 2 into blocks 0 and 1. -/
def reduce (p : Wide) : Element :=
  let r := residue.extractLsb' 0 64
  let upper := times p.w3 r
  let lower := times (p.w2 ^^^ upper.2) r
  (p.w1 ^^^ upper.1 ^^^ lower.2) ++ (p.w0 ^^^ lower.1)

def mul (a b : Element) : Element := reduce (expand a b)

theorem vectors :
    mul (1 <<< 127) 2 = residue ∧
    mul (1 <<< 64) (1 <<< 64) = residue ∧
    mul (1 <<< 127) (1 <<< 127) = 0xc0000000000000000000000000001067 ∧
    mul 0x0123456789abcdeffedcba9876543210 0xfedcba98765432100123456789abcdef =
      0x2709abb0624ceeffd3fd5f4496b81a0b := by decide +kernel

end Spec.F128
