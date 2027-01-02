import Spec.BinaryField.Product

/-! Multiplying by the coefficient vector 2, i.e. the polynomial X, is
the same operation as the single-step shift used to advance the weights. -/
namespace Spec.F128

private theorem polynomial_zero (a n : Nat) : polynomial a 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polynomial, ih]

private theorem polynomial_two (a n : Nat) : polynomial a 2 (n+2) = a <<< 1 := by
  induction n with
  | zero =>
    change (0 ^^^ 0) ^^^ (a <<< 1) = _
    rw [Nat.xor_zero, Nat.zero_xor]
  | succ n ih =>
    have h : 2 < 2^(n+2) := Nat.lt_of_lt_of_le (by decide : 2 < 2^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [polynomial, ih, Nat.testBit_lt_two_pow h, ite_eq_right (by decide), Nat.xor_zero]

private theorem times_zero (a : Limb) : times a 0 = (0, 0) := by
  change (BitVec.ofNat 64 (polynomial a.toNat 0 64),
    BitVec.ofNat 64 (polynomial a.toNat 0 64 >>> 64)) = _
  rw [polynomial_zero]; rfl

/-- The result of a one-bit shift spans two limbs. -/
private theorem times_two (a : Limb) : times a 2 = (a <<< 1, a >>> 63) := by
  change (BitVec.ofNat 64 (polynomial a.toNat 2 64),
    BitVec.ofNat 64 (polynomial a.toNat 2 64 >>> 64)) = _
  rw [polynomial_two _ 62]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    exact (BitVec.toNat_shiftLeft).symm
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    omega

private theorem shift (lo hi : Limb) :
    (hi ++ lo) <<< 1 = ((lo >>> 63) ^^^ (hi <<< 1)) ++ (lo <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases low : i < 64
  · rw [ite_eq_left low, ite_eq_left (by omega), BitVec.getLsbD_shiftLeft,
      decide_eq_true h, decide_eq_true low]
  rw [ite_eq_right low, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    decide_eq_true h, decide_eq_false (show ¬i < 1 by omega)]
  by_cases edge : i = 64
  · subst i
    simp
  rw [ite_eq_right (by omega), decide_eq_true (show i-64 < 64 by omega),
    decide_eq_false (show ¬i-64 < 1 by omega), BitVec.getLsbD_of_ge lo _ (by omega),
    show i-1-64 = i-64-1 by omega, Bool.false_xor]

private theorem overflow (hi : Limb) : hi >>> 63 = if hi.msb then 1 else 0 := by
  rw [BitVec.msb_eq_decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  split <;> simp_all <;> omega

private theorem expand_two (lo hi : Limb) :
    expand (hi ++ lo) 2 =
      ⟨lo <<< 1, (lo >>> 63) ^^^ (hi <<< 1), hi >>> 63, 0⟩ := by
  simp only [expand, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right,
    show (2 : Element).extractLsb' 0 64 = (2 : Limb) by rfl,
    show (2 : Element).extractLsb' 64 64 = (0 : Limb) by rfl,
    times_two, times_zero]
  simp

private theorem reduce_two (lo hi : Limb) : mul (hi ++ lo) 2 = mulByX (hi ++ lo) := by
  have zero : times 0 (residue.extractLsb' 0 64) = (0, 0) := by decide +kernel
  have one : times 1 (residue.extractLsb' 0 64) = (0x87, 0) := by decide +kernel
  rw [mul, expand_two, mulByX, add, shift, BitVec.msb_append, ite_eq_right (show ¬64 = 0 by decide)]
  simp only [reduce, zero]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  rw [overflow hi]
  cases hi.msb
  · simp only [Bool.false_eq_true, ite_false, zero]
    simp
  · simp only [ite_true, one]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
    rw [show residue = 0#64 ++ 0x87#64 by rfl, BitVec.xor_append, BitVec.xor_zero]

theorem mul_two (a : Element) : mul a 2 = mulByX a := by
  have split : a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = a :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← split, reduce_two]

end Spec.F128
