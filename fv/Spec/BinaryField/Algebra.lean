import Spec.BinaryField.PowersOfX

/-! Prove associativity by checking the action of multiplication by each
basis vector. On the basis it is a power of one linear map. -/
namespace Spec.F128

private theorem ll {i j : Nat} (hi : i < 64) (hj : j < 64) :
    mul (lowBit i) (lowBit j) = shift (i+j) 1 := by
  simp only [mul,expand,lowBit,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,times_unit hi hj,nil_times,times_nil,
    BitVec.xor_zero]
  exact (reducedColumns ⟨i+j,by omega⟩).1

private theorem lh {i j : Nat} (hi : i < 64) (hj : j < 64) :
    mul (lowBit i) (highBit j) = shift (i+j+64) 1 := by
  simp only [mul,expand,lowBit,highBit,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,times_unit hi hj,nil_times,times_nil,
    BitVec.xor_zero,BitVec.zero_xor]
  exact (reducedColumns ⟨i+j,by omega⟩).2.1

private theorem hh {i j : Nat} (hi : i < 64) (hj : j < 64) :
    mul (highBit i) (highBit j) = shift (i+j+128) 1 := by
  simp only [mul,expand,highBit,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,times_unit hi hj,nil_times,times_nil,
    BitVec.xor_zero]
  exact (reducedColumns ⟨i+j,by omega⟩).2.2

theorem mul_lowBit (a : Element) {j : Nat} (hj : j < 64) :
    mul a (lowBit j) = shift j a := by
  induction a using basisInduction with
  | zero => rw [zero_mul,shift_zero]
  | add a b ha hb => rw [xor_mul,ha,hb,shift_xor]
  | lo i hi => rw [ll hi hj,show lowBit i = shift i 1 from basis_low ⟨i,hi⟩,shift_add]
  | hi i hi =>
    rw [mul_comm,lh hj hi,show highBit i = shift (i+64) 1 from basis_high ⟨i,hi⟩,
      show j+i+64 = i+64+j by omega,shift_add (i+64)]

theorem mul_highBit (a : Element) {j : Nat} (hj : j < 64) :
    mul a (highBit j) = shift (j+64) a := by
  induction a using basisInduction with
  | zero => rw [zero_mul,shift_zero]
  | add a b ha hb => rw [xor_mul,ha,hb,shift_xor]
  | lo i hi =>
    rw [lh hi hj,show lowBit i = shift i 1 from basis_low ⟨i,hi⟩,Nat.add_assoc,shift_add i]
  | hi i hi =>
    rw [hh hi hj,show highBit i = shift (i+64) 1 from basis_high ⟨i,hi⟩,
      show i+j+128 = i+64+(j+64) by omega,shift_add (i+64)]

theorem mul_one (a : Element) : mul a 1 = a := mul_lowBit a (j := 0) (by decide)
theorem one_mul (a : Element) : mul 1 a = a := by rw [mul_comm,mul_one]

theorem mul_shift (a b : Element) (n : Nat) : mul a (shift n b) = shift n (mul a b) := by
  induction a using basisInduction with
  | zero => rw [zero_mul,zero_mul,shift_zero]
  | add x y hx hy => rw [xor_mul,hx,hy,xor_mul,shift_xor]
  | lo i hi =>
    rw [mul_comm,mul_comm (lowBit i),mul_lowBit _ hi,mul_lowBit _ hi,
      ← shift_add,← shift_add,Nat.add_comm]
  | hi i hi =>
    rw [mul_comm,mul_comm (highBit i),mul_highBit _ hi,mul_highBit _ hi,
      ← shift_add,← shift_add,Nat.add_comm n]

theorem mul_assoc (a b c : Element) : mul (mul a b) c = mul a (mul b c) := by
  induction c using basisInduction with
  | zero => rw [mul_zero,mul_zero,mul_zero]
  | add x y hx hy => rw [mul_xor,hx,hy,mul_xor b,mul_xor]
  | lo i hi => rw [mul_lowBit _ hi,mul_lowBit _ hi,mul_shift]
  | hi i hi => rw [mul_highBit _ hi,mul_highBit _ hi,mul_shift]

theorem square_xor (a b : Element) :
    mul (a ^^^ b) (a ^^^ b) = mul a a ^^^ mul b b := by
  rw [xor_mul,mul_xor,mul_xor,mul_comm b a,← BitVec.xor_assoc,BitVec.xor_assoc (mul a a),
    BitVec.xor_self,BitVec.xor_zero]

end Spec.F128
