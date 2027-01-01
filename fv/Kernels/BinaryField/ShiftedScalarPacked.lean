import Kernels.BinaryField.ShiftedScalar

/-! Packed operands for precompute_rf and mul_const in binary_field_x86.rs.
The 256-bit operations act independently within each 128-bit lane. -/
namespace Kernels.BinaryField.ShiftedScalar
open Isa Spec.F128

private def lo (x : Element) : W := x.extractLsb' 0 64
private def hi (x : Element) : W := x.extractLsb' 64 64
private def left8 (x : Element) : Element := lo x ++ 0#64
private def pcl (imm : Nat) (x y : Element) : Element :=
  let p := cl (if imm % 2 = 0 then lo x else hi x)
    (if imm / 16 % 2 = 0 then lo y else hi y)
  p.2 ++ p.1

def poly : Element := 0#64 ++ 0x87#64

def precompute128 (b : Element) : Element × Element :=
  let c := left8 b ^^^ pcl 0x01 b poly
  (lo c ++ lo b, hi c ++ hi b)

def mulConst128 (a bc0 bc1 : Element) : Element :=
  let l := pcl 0x00 a bc0 ^^^ pcl 0x11 a bc0
  let h := pcl 0x00 a bc1 ^^^ pcl 0x11 a bc1
  l ^^^ pcl 0x01 h poly ^^^ left8 h

theorem precompute128_eq (b0 b1 : W) :
    precompute128 (b1 ++ b0) = (c0 b1 ++ b0, c1 b0 b1 ++ b1) := by
  simp only [precompute128, left8, pcl, poly, lo, hi,
    BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
  rw [BitVec.xor_append]
  simp only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right, BitVec.zero_xor]
  rfl

theorem short (b0 : W) : (precompute128 (0#64 ++ b0)).1 = 0#64 ++ b0 := by
  simp only [precompute128_eq, c0, cl_eq, nil_times]

private theorem lane (a0 a1 b0 b1 : W) :
    let p := precompute128 (b1 ++ b0)
    mulConst128 (a1 ++ a0) p.1 p.2 = mul (a1 ++ a0) (b1 ++ b0) := by
  rw [precompute128_eq, ← value_eq]
  simp only [mulConst128, left8, pcl, poly, lo, hi,
    BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
  rw [BitVec.xor_append, BitVec.xor_append]
  rw [BitVec.xor_append, BitVec.xor_append]
  simp only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
  rfl

theorem mulConst128_eq (a b : Element) :
    let p := precompute128 b
    mulConst128 a p.1 p.2 = mul a b := by
  have split (x : Element) : hi x ++ lo x = x := BitVec.extractLsb'_append_extractLsb'
  rw [← split a, ← split b]
  exact lane _ _ _ _

private def lower (x : BitVec 256) : Element := x.extractLsb' 0 128
private def upper (x : BitVec 256) : Element := x.extractLsb' 128 128

def precompute256 (b : BitVec 256) : BitVec 256 × BitVec 256 :=
  let l := precompute128 (lower b)
  let h := precompute128 (upper b)
  (h.1 ++ l.1, h.2 ++ l.2)

def mulConst256 (a bc0 bc1 : BitVec 256) : BitVec 256 :=
  mulConst128 (upper a) (upper bc0) (upper bc1) ++
  mulConst128 (lower a) (lower bc0) (lower bc1)

/-- Distinct scalars in the two lanes are allowed, including the broadcast case. -/
theorem mulConst256_eq (a0 a1 b0 b1 : Element) :
    let p := precompute256 (b1 ++ b0)
    mulConst256 (a1 ++ a0) p.1 p.2 = mul a1 b1 ++ mul a0 b0 := by
  simp only [precompute256, mulConst256, lower, upper,
    BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
  congr 1 <;> exact mulConst128_eq _ _

/-- Casting the wide setup to XMM preserves the low lane for an odd tail. -/
theorem tail (a b : Element) :
    let p := precompute256 (b ++ b)
    mulConst128 a (p.1.extractLsb' 0 128) (p.2.extractLsb' 0 128) = mul a b := by
  simp only [precompute256, lower, BitVec.extractLsb'_append_eq_right]
  exact mulConst128_eq _ _

end Kernels.BinaryField.ShiftedScalar
