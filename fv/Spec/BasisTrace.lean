import Spec.Duality

/-! Check the trace mask against 128 successive Frobenius powers of each
polynomial basis vector. The specification uses field multiplication.
A linear squaring implementation keeps the closed checks small. -/
namespace Spec.Basis
open F128

/-- Sum x + x² + x⁴ + ... with the first term followed by n squarings. -/
def traceSum (x : Element) : Nat → Element
  | 0 => x
  | n + 1 => x ^^^ traceSum (mul x x) n

def absoluteTrace (x : Element) := traceSum x 127

private theorem addCoefficient (a n : Nat) : a % 2^(n+1) =
    a % 2^n ^^^ (if a.testBit n then 2^n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases eq : i = n
  · subst i; cases a.testBit n <;> simp
  · simp only [show (i < n + 1) ↔ (i < n) by omega]
    cases a.testBit n <;> simp [Ne.symm eq]

private theorem left (a b c n : Nat) :
    polynomial (a ^^^ b) c n = polynomial a c n ^^^ polynomial b c n := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [polynomial, ih, polynomial, polynomial, Nat.shiftLeft_xor_distrib]
    cases c.testBit n <;> simp <;> ac_rfl

private theorem monomial (a i n : Nat) :
    polynomial (2^i) a n = (a % 2^n) <<< i := by
  induction n with
  | zero => simp [polynomial, Nat.mod_one]
  | succ n ih =>
    rw [polynomial, ih, addCoefficient, Nat.shiftLeft_xor_distrib, Nat.shiftLeft_eq (2^i),
      Nat.mul_comm]
    cases a.testBit n <;> simp [Nat.shiftLeft_eq]

private theorem symm (a b n : Nat) :
    polynomial (a % 2^n) b n = polynomial (b % 2^n) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polynomial, polynomial, addCoefficient, addCoefficient, left, left, ih]
    have nil (x k : Nat) : polynomial 0 x k = 0 := by
      induction k with
      | zero => rfl
      | succ k h => simp [polynomial, h]
    cases a.testBit n <;> cases b.testBit n <;>
      simp [nil, monomial, Nat.shiftLeft_xor_distrib] <;> ac_rfl

private theorem times_comm (a b : Limb) : times a b = times b a := by
  have h := symm a.toNat b.toNat 64
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  simp only [times, h]

private theorem times_xor (a b c : Limb) :
    times (a ^^^ b) c = ((times a c).1 ^^^ (times b c).1,
                          (times a c).2 ^^^ (times b c).2) := by
  simp only [times, BitVec.toNat_xor, left, Nat.shiftRight_xor_distrib, BitVec.ofNat_xor]

private theorem times_right (a b c : Limb) :
    times a (b ^^^ c) = ((times a b).1 ^^^ (times a c).1,
                          (times a b).2 ^^^ (times a c).2) := by
  rw [times_comm, times_xor, times_comm b, times_comm c]

private theorem times_sq (a b : Limb) :
    times (a ^^^ b) (a ^^^ b) =
      ((times a a).1 ^^^ (times b b).1, (times a a).2 ^^^ (times b b).2) := by
  rw [times_xor, times_right, times_right, times_comm b a]
  simp [BitVec.xor_assoc]
  rw [← BitVec.xor_assoc, ← BitVec.xor_assoc]; simp

private theorem expand_sq (a : Element) :
    let l := a.extractLsb' 0 64
    let h := a.extractLsb' 64 64
    expand a a = ⟨(times l l).1, (times l l).2, (times h h).1, (times h h).2⟩ := by
  simp only [expand, times_comm (a.extractLsb' 64 64) (a.extractLsb' 0 64)]
  simp [BitVec.xor_assoc]

private theorem mul_sq (a b : Element) :
    mul (a ^^^ b) (a ^^^ b) = mul a a ^^^ mul b b := by
  simp only [mul, expand_sq, BitVec.extractLsb'_xor, times_sq]
  simp only [reduce, times_xor]
  rw [BitVec.xor_append]
  congr 1 <;> ac_rfl

/- Insert zeros between polynomial coefficients. One pass moves alternating
blocks up by k and keeps the positions selected by the mask. -/
private def gap (k mask x : Nat) := (x ^^^ (x <<< k)) &&& mask

private theorem gap_xor (k mask a b : Nat) :
    gap k mask (a ^^^ b) = gap k mask a ^^^ gap k mask b := by
  unfold gap
  rw [Nat.shiftLeft_xor_distrib, ← Nat.and_xor_distrib_right]
  congr 1
  ac_rfl

private def spread (x : Nat) :=
  let x := gap 64 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff x
  let x := gap 32 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff x
  let x := gap 16 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff x
  let x := gap  8 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff x
  let x := gap  4 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f x
  let x := gap  2 0x3333333333333333333333333333333333333333333333333333333333333333 x
  gap  1 0x5555555555555555555555555555555555555555555555555555555555555555 x

/-- Replace the high block times X¹²⁸ by the high block times the residue. -/
private def fold (n : Nat) :=
  let hi := n >>> 128
  (n % 2^128) ^^^ hi ^^^ (hi <<< 1) ^^^ (hi <<< 2) ^^^ (hi <<< 7)

private theorem fold_xor (a b : Nat) : fold (a ^^^ b) = fold a ^^^ fold b := by
  simp only [fold, Nat.xor_mod_two_pow, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib]
  ac_rfl

private def square (x : Element) : Element :=
  BitVec.ofNat 128 (fold (fold (spread x.toNat)))

private theorem square_xor (a b : Element) :
    square (a ^^^ b) = square a ^^^ square b := by
  simp only [square, BitVec.toNat_xor, spread, gap_xor, fold_xor, BitVec.ofNat_xor]

/-- Equality of two GF(2)-linear maps follows by splitting off the top
coefficient of each successive prefix of the input polynomial. -/
private theorem agree (f g : Element → Element)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (basis : ∀ i : Fin 128, f (1 <<< i.val) = g (1 <<< i.val))
    (x : Element) : f x = g x := by
  have zero : f 0 = g 0 := by
    have zf := hf 0 0
    have zg := hg 0 0
    simp only [BitVec.xor_self] at zf zg
    exact zf.trans zg.symm
  have partialEq (n : Nat) (h : n ≤ 128) :
      let a := BitVec.ofNat 128 (x.toNat % 2^n)
      f a = g a := by
    induction n with
    | zero =>
      simp only [Nat.pow_zero, Nat.mod_one]
      exact zero
    | succ n ih =>
      specialize ih (by omega)
      dsimp only at ih ⊢
      rw [addCoefficient, BitVec.ofNat_xor, hf, hg, ih]
      cases x.toNat.testBit n
      · exact congrArg (_ ^^^ ·) zero
      · have eq : BitVec.ofNat 128 (2^n) = (1 : Element) <<< n := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, show (1 : Element).toNat = 1 by rfl,
            Nat.one_shiftLeft]
        simp only [ite_true, eq]
        exact congrArg (_ ^^^ ·) (basis ⟨n,h⟩)
  have r := partialEq 128 (by decide)
  rw [Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat] at r
  exact r

private theorem basis_square : ∀ i : Fin 128,
    let x : Element := 1 <<< i.val
    square x = mul x x := by decide +kernel

private theorem square_correct (x : Element) : square x = mul x x :=
  agree square (fun a => mul a a) square_xor mul_sq basis_square x

private def fastSum (x : Element) : Nat → Element
  | 0 => x
  | n + 1 => x ^^^ fastSum (square x) n

private theorem sum_correct (x : Element) (n : Nat) :
    traceSum x n = fastSum x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [traceSum, fastSum, square_correct, ih]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem certificate : ∀ i : Fin 128,
    fastSum (1 <<< i.val) 127 = if traceMask.getLsbD i.val then 1 else 0 := by decide +kernel

theorem trace_correct (i : Fin 128) :
    absoluteTrace (1 <<< i.val) = if traceMask.getLsbD i.val then 1 else 0 := by
  rw [absoluteTrace, sum_correct]
  exact certificate i

private theorem traceSum_xor (a b : Element) (n : Nat) :
    traceSum (a ^^^ b) n = traceSum a n ^^^ traceSum b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [traceSum, mul_sq, ih, traceSum, traceSum]
    ac_rfl

private def masked (x : Element) : Element :=
  if (x &&& traceMask).cpop.toNat % 2 = 1 then 1 else 0

private theorem masked_xor (a b : Element) : masked (a ^^^ b) = masked a ^^^ masked b := by
  simp only [masked, odd, BitVec.toNat_xor, Nat.testBit_xor]
  cases a.toNat.testBit 121 <;> cases b.toNat.testBit 121 <;>
    cases a.toNat.testBit 127 <;> cases b.toNat.testBit 127 <;> rfl

private theorem masked_basis : ∀ i : Fin 128,
    masked (1 <<< i.val) = if traceMask.getLsbD i.val then 1 else 0 := by
  simp only [masked, odd]
  decide +kernel

/-- The parity computation used by Rust computes the absolute trace
for every field element, including all products in the duality check. -/
theorem absolute_eq (x : Element) :
    absoluteTrace x = if (x &&& traceMask).cpop.toNat % 2 = 1 then 1 else 0 := by
  apply agree absoluteTrace masked (fun a b => traceSum_xor a b 127) masked_xor _ x
  intro i
  exact (trace_correct i).trans (masked_basis i).symm

end Spec.Basis
