import Spec.BinaryField.Linear

/-! A single unreduced monomial contributes the same coefficient as
repeated multiplication by X with one reduction at each step. Only
the sum of the two bit positions matters. -/
namespace Spec.F128

def shift : Nat → Element → Element
  | 0, a => a
  | n+1, a => mulByX (shift n a)

theorem shift_add (n m : Nat) (a : Element) : shift (n+m) a = shift m (shift n a) := by
  induction m with
  | zero => rfl
  | succ m h => rw [Nat.add_succ,shift,h,shift]

theorem shift_zero (n : Nat) : shift n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [shift,h];rfl

theorem shift_xor (n : Nat) (a b : Element) : shift n (a ^^^ b) = shift n a ^^^ shift n b := by
  induction n with
  | zero => rfl
  | succ n h => rw [shift,h,shift,shift,← mul_two,xor_mul,mul_two,mul_two]

def column (k : Nat) := (BitVec.ofNat 64 (2^k),BitVec.ofNat 64 (2^k >>> 64))

theorem times_unit {i j : Nat} (hi : i < 64) (hj : j < 64) :
    times (unitBit i) (unitBit j) = column (i+j) := by
  have h (n : Nat) (hn : n < 64) : (unitBit n).toNat = 2^n := by
    rw [unitBit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]
  simp only [times,h i hi,h j hj,polynomial_monomial,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hj),
    Nat.shiftLeft_eq,← Nat.pow_add,Nat.add_comm j i,column]

def columns (k : Nat) : Prop :=
  let (l,h) := column k
  reduce ⟨l,h,0,0⟩ = shift k 1 ∧
  reduce ⟨0,l,h,0⟩ = shift (k+64) 1 ∧
  reduce ⟨0,0,l,h⟩ = shift (k+128) 1

instance (k : Nat) : Decidable (columns k) := by unfold columns; dsimp only; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem reducedColumns : ∀ k : Fin 127, columns k := by decide +kernel

theorem basis_low (i : Fin 64) : lowBit i = shift i 1 := by
  have h : ∀ k : Fin 64, lowBit k = shift k 1 := by decide +kernel
  exact h i

theorem basis_high (i : Fin 64) : highBit i = shift (i.val+64) 1 := by
  have h : ∀ k : Fin 64, highBit k = shift (k.val+64) 1 := by decide +kernel
  exact h i

end Spec.F128
