import Spec.BinaryField.Algebra
import Kernels.BinaryField.Carryless

/-! Arithmetic of Hinoki's shifted-scalar multiplication. A pair of words
is ordered low then high. The instruction model returns those words
separately, while field elements are written as high ++ low. -/
namespace Kernels.BinaryField.ShiftedScalar
open Isa Spec.F128

def cl (a b : W) : W × W := (Op.clmulLo.eval a b 0, Op.clmulHi.eval a b 0)

theorem cl_eq (a b : W) : cl a b = times a b :=
  Prod.ext (Carryless.low a b) (Carryless.high a b)

def c0 (b1 : W) := (cl b1 0x87).1
def c1 (b0 b1 : W) := b0 ^^^ (cl b1 0x87).2

private theorem times_one (a : W) : times a 1#64 = (a, 0#64) := by
  rw [times_comm, times]
  have h : (1#64).toNat = 2^0 := rfl
  simp only [h, polynomial_monomial, Nat.mod_eq_of_lt a.isLt, Nat.shiftLeft_zero,
    Nat.shiftRight_eq_zero _ _ a.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The high limb is reduced once by X^128 = 0x87. -/
theorem shifted (b0 b1 : W) : c1 b0 b1 ++ c0 b1 = shift 64 (b1 ++ b0) := by
  rw [← mul_highBit _ (j := 0) (by decide)]
  change _ = mul (b1 ++ b0) (1#64 ++ 0#64)
  simp only [c1, c0, cl_eq, mul, expand, reduce, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right, times_nil, times_one, nil_times,
    BitVec.zero_xor, BitVec.xor_zero]
  rw [show residue.extractLsb' 0 64 = 0x87 by decide]

/-- The five carry-less products on one lane, with the two precomputed
vectors supplied as consecutive pairs of words. -/
def value (a0 a1 b0 s0 b1 s1 r : W) : Element :=
  let p := cl a0 b0
  let q := cl a1 s0
  let l := (p.1 ^^^ q.1, p.2 ^^^ q.2)
  let u := cl a0 b1
  let v := cl a1 s1
  let h := (u.1 ^^^ v.1, u.2 ^^^ v.2)
  let z := cl h.2 r
  (l.2 ^^^ z.2 ^^^ h.1) ++ (l.1 ^^^ z.1 ^^^ 0#64)

private def product (x y : W) : Element := (cl x y).2 ++ (cl x y).1

/-- A low-limb multiplier needs only two products and one fold. -/
private theorem partial_mul (a b0 b1 : W) :
    mul (0#64 ++ a) (b1 ++ b0) = product a b0 ^^^ shift 64 (product a b1) := by
  unfold product
  rw [← shifted, BitVec.xor_append]
  simp only [c0, c1, cl_eq, mul, expand, reduce, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right, nil_times, BitVec.zero_xor, BitVec.xor_zero,
    BitVec.xor_assoc]
  rw [show residue.extractLsb' 0 64 = 0x87 by decide]

private theorem combine (a0 a1 b0 s0 b1 s1 : W) :
    value a0 a1 b0 s0 b1 s1 0x87 =
      mul (0#64 ++ a0) (b1 ++ b0) ^^^ mul (0#64 ++ a1) (s1 ++ s0) := by
  have swap (x y z t : Element) : x ^^^ y ^^^ (z ^^^ t) = x ^^^ z ^^^ (y ^^^ t) := by ac_rfl
  rw [partial_mul, partial_mul, swap, ← shift_xor]
  unfold product
  rw [BitVec.xor_append, BitVec.xor_append, ← shifted, BitVec.xor_append]
  simp only [value, c0, c1, BitVec.xor_zero]
  congr 1 <;> ac_rfl

theorem value_eq (a0 a1 b0 b1 : W) :
    value a0 a1 b0 (c0 b1) b1 (c1 b0 b1) 0x87 = mul (a1 ++ a0) (b1 ++ b0) := by
  have high : shift 64 (0#64 ++ a1) = a1 ++ 0#64 := by
    rw [← shifted]
    simp only [c1, c0, cl_eq, nil_times, BitVec.xor_zero]
  rw [combine, shifted, mul_shift, mul_comm (0#64 ++ a1), ← mul_shift, high,
    mul_comm (b1 ++ b0), ← xor_mul, BitVec.xor_append, BitVec.zero_xor, BitVec.xor_zero]

end Kernels.BinaryField.ShiftedScalar
