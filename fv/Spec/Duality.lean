import Spec.BasisData

/-! Check that multiplying each stored element by a polynomial basis vector
and applying the trace mask picks out exactly its own index. -/
namespace Spec.Basis
open F128

/-- Multiplication by X^i, using one reduction step per factor of X. -/
def power : Nat → Element → Element
  | 0, x => x
  | i+1, x => power i (mulByX x)

/-- The generated trace mask has just two set bits. Read them directly
during the finite check, then recover the population count used by Rust. -/
theorem odd (x : Element) :
    (x &&& traceMask).cpop.toNat % 2 = 1 ↔ (x.toNat.testBit 121 ^^ x.toNat.testBit 127) = true := by
  rw [show traceMask = BitVec.twoPow 128 121 ||| BitVec.twoPow 128 127 by decide,
    BitVec.and_or_distrib_left, BitVec.and_twoPow, BitVec.and_twoPow]
  change _ ↔ (x.getLsbD 121 ^^ x.getLsbD 127) = true
  cases x.getLsbD 121 <;> cases x.getLsbD 127 <;> decide +kernel

/-- Keep the running product as a natural number for kernel reduction. -/
private def next (x : Nat) : Nat :=
  ((x <<< 1) % 2^128) ^^^ (if x.testBit 127 then 0x87 else 0)

private theorem next_eq (x : Element) : next x.toNat = (mulByX x).toNat := by
  rw [next, mulByX, add, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.msb_eq_getLsbD_last]
  change _ = _ ^^^ (if x.toNat.testBit 127 then residue else 0).toNat
  split <;> rfl

/-- Walk one column of the pairing matrix, reusing each product to
construct the next. Require an odd count exactly on the diagonal. -/
private def check (j k x : Nat) : Nat → Bool
  | 0 => true
  | n+1 => ((x.testBit 121 ^^ x.testBit 127) == (k == j)) && check j (k+1) (next x) n

private theorem checked {j k n : Nat} {x : Element} (h : check j k x.toNat n = true)
    (i : Nat) (hi : i < n) :
    (power i x &&& traceMask).cpop.toNat % 2 = 1 ↔ k+i = j := by
  induction n generalizing i k x with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, beq_iff_eq, next_eq] at h
    cases i with
    | zero => rw [power, odd, h.1, beq_iff_eq, Nat.add_zero]
    | succ i =>
      rw [power, ih h.2 i (by omega), Nat.add_right_comm k 1 i, Nat.add_assoc]

private theorem columns : ∀ j : Fin 128, check j.val 0 (dual j).toNat 128 = true := by
  decide +kernel

/-- Every pair of polynomial and dual basis vectors has trace one
precisely on the diagonal. All 128 × 128 pairs are checked by the kernel. -/
theorem duality (i j : Fin 128) :
    (power i.val (dual j) &&& traceMask).cpop.toNat % 2 = 1 ↔ i = j := by
  rw [checked (columns j) i.val i.isLt, Nat.zero_add, Fin.ext_iff]

end Spec.Basis
