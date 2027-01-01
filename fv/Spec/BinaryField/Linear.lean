import Spec.BinaryField.Commutative
import Spec.BinaryField.ProductByX

/-! Bilinearity and a proof principle for the polynomial basis. The
arithmetic stays in the two-limb specification throughout. -/
namespace Spec.F128

theorem mul_comm (x y : Element) : mul x y = mul y x := by
  have h (a b c d : Limb) : expand (b ++ a) (d ++ c) = expand (d ++ c) (b ++ a) := by
    simp only [expand, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
    rw [times_comm a c,times_comm a d,times_comm b c,times_comm b d]
    congr 1 <;> ac_rfl
  have split (v : Element) : v.extractLsb' 64 64 ++ v.extractLsb' 0 64 = v :=
    BitVec.extractLsb'_append_extractLsb'
  rw [← split x,← split y,mul,mul,h]

theorem xor_mul (a b c : Element) : mul (a ^^^ b) c = mul a c ^^^ mul b c := by
  simp only [mul,expand,reduce,BitVec.extractLsb'_xor,times_xor]
  rw [BitVec.xor_append]
  congr 1 <;> ac_rfl

theorem mul_xor (a b c : Element) : mul a (b ^^^ c) = mul a b ^^^ mul a c := by
  rw [mul_comm,xor_mul,mul_comm b,mul_comm c]

theorem mul_zero (a : Element) : mul a 0 = 0 := by
  have h := mul_xor a 0 0
  rw [BitVec.xor_self,BitVec.xor_self] at h
  exact h

theorem zero_mul (a : Element) : mul 0 a = 0 := by rw [mul_comm,mul_zero]

theorem times_nil (a : Limb) : times a (0#64) = (0#64,0#64) := by
  have h := times_xor 0 0 a
  rw [times_comm]
  rw [BitVec.xor_self,BitVec.xor_self,BitVec.xor_self] at h
  exact h

theorem nil_times (a : Limb) : times (0#64) a = (0#64,0#64) := by rw [times_comm,times_nil]

def unitBit (i : Nat) : Limb := BitVec.ofNat 64 (2^i)
def lowBit (i : Nat) : Element := 0#64 ++ unitBit i
def highBit (i : Nat) : Element := unitBit i ++ 0#64

private theorem limbInduction (P : Limb → Prop) (zero : P 0)
    (step : ∀ x i, i < 64 → P x → P (x ^^^ unitBit i)) (x : Limb) : P x := by
  have h (n : Nat) (lt : n ≤ 64) : P (BitVec.ofNat 64 (x.toNat % 2^n)) := by
    induction n with
    | zero => simp only [Nat.pow_zero,Nat.mod_one];exact zero
    | succ n ih =>
      rw [addCoefficient,BitVec.ofNat_xor]
      split
      · exact step _ _ (by omega) (ih (by omega))
      · simpa using ih (by omega)
  simpa [Nat.mod_eq_of_lt x.isLt] using h 64 (by decide)

theorem basisInduction (P : Element → Prop) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a ^^^ b))
    (lo : ∀ i, i < 64 → P (lowBit i)) (hi : ∀ i, i < 64 → P (highBit i))
    (x : Element) : P x := by
  have l (a : Limb) : P (0#64 ++ a) := by
    apply limbInduction (fun v => P (0#64 ++ v)) zero _ a
    intro v i lt pv
    have h := add _ _ pv (lo i lt)
    rw [lowBit,BitVec.xor_append,BitVec.xor_self] at h
    exact h
  have h (a : Limb) : P (a ++ 0#64) := by
    apply limbInduction (fun v => P (v ++ 0#64)) zero _ a
    intro v i lt pv
    have h := add _ _ pv (hi i lt)
    rw [highBit,BitVec.xor_append,BitVec.xor_self] at h
    exact h
  have split : x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x :=
    BitVec.extractLsb'_append_extractLsb'
  have sum := add _ _ (h (x.extractLsb' 64 64)) (l (x.extractLsb' 0 64))
  rw [BitVec.xor_append,BitVec.xor_zero,BitVec.zero_xor,split] at sum
  exact sum

end Spec.F128
