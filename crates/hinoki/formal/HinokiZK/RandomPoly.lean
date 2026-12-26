/-
# RandomPoly: evaluations of a polynomial with uniformly random free coefficients

Standalone file (imports Mathlib only).  It formalises the "owner's intuition" and the
single-lane core of Lemma **L10** of the synthesis note (Zook Lemma 3.29 / B.1 style):

  a polynomial that carries `t` uniformly random free coefficients hides itself at any `t`
  points; with `t + 1` random coefficients one further point stays uniform; with exactly `t`
  a further point is determined.

## Setting

* `F` is a finite field.
* `polyOf c = ∑ i, C (c i) * X ^ i` is the polynomial of degree `< n` with coefficient vector
  `c : Fin n → F`.  The vector `c` is the prover's randomness; "uniformly random" means that
  probabilities are counts of coefficient vectors `c` divided by `|F| ^ n`.
* `masked m Z c = m + Z * polyOf c` is the masked polynomial: `m` (the "message") and `Z` are
  arbitrary fixed polynomials.  `Z = 1` is "the lowest `n` coefficients are random, the rest is
  fixed"; `Z = X ^ k` moves the random block to coefficients `k .. k+n-1`; `Z = ∏ (X - s)` is the
  vanishing polynomial of a set `S`.  The only hypothesis on `Z` is that it does not vanish at
  the evaluation points considered (for a vanishing polynomial: the points lie outside `S`).

## What is proved (no `sorry`, no extra axioms)

1. `evalMap_bijective`, `card_coeffs_of_evals` (joint uniformity, `t` coefficients, `t` points):
   for every `m`, the map `c ↦ (masked m Z c)(v i)_{i < t}` is a bijection of `F ^ t`, i.e. every
   vector of `t` values has exactly one preimage.
   `card_coeffs_of_evals_add` (more randomness than openings): with `k + d` random coefficients,
   every vector of `k` opened values has exactly `|F| ^ d` preimages, for every `m`.
   So the opened values are exactly uniform and independent of `m`.
2. `card_coeffs_of_evals_succ` and `card_coeffs_of_evals_and_new` (residual entropy, `t + 1`
   coefficients): for every `m`, every `t` opened values `y` and every value `z` at a new point
   `x`, exactly `|F|` coefficient vectors are consistent with `y` and exactly one of them also
   gives `z` at `x`.  `residual_uniform` packages this as
   `#{c | opened = y ∧ new = z} * |F| = #{c | opened = y}`: conditioned on the opened values the
   new value is exactly uniform on `F`.
3. Sharpness, exactly `t` coefficients: `new_eval_eq_lagrange` gives the explicit Lagrange
   formula for the value at any further point `x` in terms of the `t` opened values, `m`, `Z`;
   `new_eval_determined` and `card_new_values_eq_one` restate this as "two consistent coefficient
   vectors agree at `x`" and "exactly one value at `x` is consistent with the opened values".

## What is NOT proved here

* This is a statement about ONE polynomial (one lane) whose random coefficients are dedicated
  to it.  The multi-lane part of L10 ("K lanes, one linear combination revealed downstream,
  every unopened column uniform on a coset of dimension K - 1") is not formalised here.
* Nothing here is about the Hinoki protocol as implemented: Hinoki's pads are reused across
  lanes and levels through the compact mixer, and level 1 has fewer dedicated random
  coefficients (16) than queries (28).  Hypotheses A4 and A5 of the synthesis remain open; this
  file does not address them.
* No hash function / random-oracle statement is made (that is L5).
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open Polynomial Finset

namespace HinokiZK

variable {F : Type*} [Field F]

/-- The polynomial `∑ i < n, c i * X ^ i` with coefficient vector `c`. -/
noncomputable def polyOf {n : ℕ} (c : Fin n → F) : F[X] :=
  ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- The masked polynomial `m + Z * r_c`, where `r_c = polyOf c` carries the random
coefficients, `m` is the fixed message polynomial and `Z` a fixed multiplier
(`1`, a power of `X`, or a vanishing polynomial). -/
noncomputable def masked {n : ℕ} (m Z : F[X]) (c : Fin n → F) : F[X] :=
  m + Z * polyOf c

/-- The vector of evaluations of the masked polynomial at the points `v i`. -/
noncomputable def evalMap {n k : ℕ} (m Z : F[X]) (v : Fin k → F) (c : Fin n → F) : Fin k → F :=
  fun i => (masked m Z c).eval (v i)

lemma eval_polyOf {n : ℕ} (c : Fin n → F) (x : F) :
    (polyOf c).eval x = ∑ i : Fin n, c i * x ^ (i : ℕ) := by
  simp [polyOf, eval_finsetSum]

/-- Evaluating `polyOf c` at the points `v` is multiplication of `c` by the Vandermonde
matrix of `v`. -/
lemma eval_polyOf_eq_vandermonde_mulVec {n : ℕ} (v : Fin n → F) (c : Fin n → F) (i : Fin n) :
    (polyOf c).eval (v i) = (Matrix.vandermonde v).mulVec c i := by
  simp [eval_polyOf, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm]

lemma degree_polyOf_lt {n : ℕ} (c : Fin n → F) : (polyOf c).degree < n :=
  degree_sum_fin_lt c

lemma coeff_polyOf {n : ℕ} (c : Fin n → F) (j : Fin n) : (polyOf c).coeff j = c j := by
  simp [polyOf, coeff_C_mul, coeff_X_pow, Fin.val_inj]

lemma polyOf_injective {n : ℕ} : Function.Injective (polyOf : (Fin n → F) → F[X]) := by
  intro c c' h
  funext j
  rw [← coeff_polyOf c j, ← coeff_polyOf c' j, h]

lemma eval_masked {n : ℕ} (m Z : F[X]) (c : Fin n → F) (x : F) :
    (masked m Z c).eval x = m.eval x + Z.eval x * (polyOf c).eval x := by
  simp [masked]

/-- Splitting the coefficient vector into a low block of length `k` and a high block of
length `d`. -/
lemma polyOf_add {k d : ℕ} (c : Fin (k + d) → F) :
    polyOf c = polyOf (fun i : Fin k => c (Fin.castAdd d i))
      + X ^ k * polyOf (fun j : Fin d => c (Fin.natAdd k j)) := by
  simp only [polyOf, Fin.sum_univ_add, Finset.mul_sum, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

/-- A polynomial of degree `< t` with given values at `t` distinct points is the Lagrange
interpolant of these values. -/
lemma polyOf_eq_interpolate {t : ℕ} (v : Fin t → F) (hv : Function.Injective v)
    (c : Fin t → F) :
    polyOf c = Lagrange.interpolate Finset.univ v (fun i => (polyOf c).eval (v i)) :=
  Lagrange.eq_interpolate_of_eval_eq _ hv.injOn (by simpa using degree_polyOf_lt c)
    (fun _ _ => rfl)

/-- Injectivity of the evaluation map: `t` random coefficients, `t` distinct points at which
`Z` does not vanish. -/
lemma evalMap_injective {t : ℕ} (m Z : F[X]) (v : Fin t → F) (hv : Function.Injective v)
    (hZ : ∀ i, Z.eval (v i) ≠ 0) : Function.Injective (evalMap m Z v : (Fin t → F) → _) := by
  intro c c' h
  have hpt : ∀ i, (polyOf c).eval (v i) = (polyOf c').eval (v i) := by
    intro i
    have := congrFun h i
    simp only [evalMap, eval_masked] at this
    exact mul_left_cancel₀ (hZ i) (add_left_cancel this)
  apply polyOf_injective
  rw [polyOf_eq_interpolate v hv c, polyOf_eq_interpolate v hv c']
  congr 1
  funext i
  exact hpt i

section Finite

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- **(1) Joint uniformity, bijection form (synthesis L10, owner's intuition).**
Let `p_c = m + Z * r_c` where `r_c` has `t` free coefficients `c`.  For every fixed message
`m`, every multiplier `Z`, and `t` distinct points `v` at which `Z` does not vanish, the map
from the `t` coefficients to the `t` evaluations `(p_c (v i))_i` is a bijection of `F ^ t`
(Vandermonde / Lagrange).  Hence if `c` is uniform, the `t` evaluations are jointly uniform,
whatever `m` is. -/
theorem evalMap_bijective {t : ℕ} (m Z : F[X]) (v : Fin t → F) (hv : Function.Injective v)
    (hZ : ∀ i, Z.eval (v i) ≠ 0) :
    Function.Bijective (evalMap m Z v : (Fin t → F) → (Fin t → F)) :=
  (Finite.injective_iff_bijective).1 (evalMap_injective m Z v hv hZ)

/-- **(1) Joint uniformity, counting form (synthesis L10).**
With `t` random coefficients and `t` distinct opening points (where `Z` is nonzero), for every
message `m` and every vector `y` of `t` claimed values, exactly one coefficient vector `c`
out of `|F| ^ t` gives `p_c (v i) = y i` for all `i`.  So each `y` has probability exactly
`1 / |F| ^ t`, independently of `m`. -/
theorem card_coeffs_of_evals {t : ℕ} (m Z : F[X]) (v : Fin t → F) (hv : Function.Injective v)
    (hZ : ∀ i, Z.eval (v i) ≠ 0) (y : Fin t → F) :
    #{c : Fin t → F | ∀ i, (masked m Z c).eval (v i) = y i} = 1 := by
  obtain ⟨c₀, hc₀, huniq⟩ := (evalMap_bijective m Z v hv hZ).existsUnique y
  rw [Finset.card_eq_one]
  refine ⟨c₀, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    exact huniq c (funext h)
  · rintro rfl i
    exact congrFun hc₀ i

omit [DecidableEq F] in
/-- Auxiliary bijection for `k + d` random coefficients: the map
`c ↦ (evaluations at the k points, the d high coefficients)` is a bijection. -/
lemma evalMap_prod_high_bijective {k d : ℕ} (m Z : F[X]) (v : Fin k → F)
    (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0) :
    Function.Bijective (fun c : Fin (k + d) → F =>
      (evalMap m Z v c, fun j : Fin d => c (Fin.natAdd k j))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro c c' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    -- the high blocks agree; absorb them into the message and use injectivity on the low block
    set b : Fin d → F := fun j => c (Fin.natAdd k j) with hb
    have key : ∀ c'' : Fin (k + d) → F, (fun j => c'' (Fin.natAdd k j)) = b →
        evalMap m Z v c'' =
          evalMap (m + Z * (X ^ k * polyOf b)) Z v (fun i : Fin k => c'' (Fin.castAdd d i)) := by
      intro c'' hc''
      funext i
      simp only [evalMap, masked]
      rw [polyOf_add c'', hc'']
      ring_nf
    have hlow := evalMap_injective (m + Z * (X ^ k * polyOf b)) Z v hv hZ
      ((key c rfl).symm.trans (h1.trans (key c' h2.symm)))
    funext i
    induction i using Fin.addCases with
    | left i => exact congrFun hlow i
    | right j => exact congrFun h2 j
  · simp [pow_add]

/-- **(1') Joint uniformity with surplus randomness (synthesis L10; Hinoki level 0 has more
dedicated coefficients than queries).**
With `k + d` random coefficients and `k` distinct opening points (where `Z` is nonzero), for
every message `m` and every vector `y` of `k` claimed values, exactly `|F| ^ d` of the
`|F| ^ (k + d)` coefficient vectors give `p_c (v i) = y i` for all `i`.  So the `k` opened
values are exactly uniform on `F ^ k` and independent of `m`. -/
theorem card_coeffs_of_evals_add {k d : ℕ} (m Z : F[X]) (v : Fin k → F)
    (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0) (y : Fin k → F) :
    #{c : Fin (k + d) → F | ∀ i, (masked m Z c).eval (v i) = y i} = Fintype.card F ^ d := by
  have hbij := evalMap_prod_high_bijective (d := d) m Z v hv hZ
  have hcard : #{c : Fin (k + d) → F | ∀ i, (masked m Z c).eval (v i) = y i}
      = #(Finset.univ : Finset (Fin d → F)) := by
    refine Finset.card_bij (fun c _ => fun j : Fin d => c (Fin.natAdd k j))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c hc c' hc' h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
      apply hbij.1
      simp only [Prod.mk.injEq]
      exact ⟨(funext hc : evalMap m Z v c = y).trans (funext hc' : evalMap m Z v c' = y).symm, h⟩
    · intro b _
      obtain ⟨c, hc⟩ := hbij.2 (y, b)
      simp only [Prod.mk.injEq] at hc
      refine ⟨c, ?_, hc.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i => congrFun hc.1 i
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **(2a) `t + 1` random coefficients, `t` openings (synthesis L10).**
Exactly `|F|` coefficient vectors are consistent with any given `t` opened values:
one field element of entropy is left. -/
theorem card_coeffs_of_evals_succ {t : ℕ} (m Z : F[X]) (v : Fin t → F)
    (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0) (y : Fin t → F) :
    #{c : Fin (t + 1) → F | ∀ i, (masked m Z c).eval (v i) = y i} = Fintype.card F := by
  simpa using card_coeffs_of_evals_add (d := 1) m Z v hv hZ y

/-- **(2b) `t + 1` random coefficients: opened values and one new value (synthesis L10).**
For `t` distinct opened points `v`, a further point `x` different from all of them (`Z`
nonzero at all `t + 1` points), every message `m`, every opened values `y` and every candidate
value `z` at `x`: exactly one coefficient vector is consistent with both. -/
theorem card_coeffs_of_evals_and_new {t : ℕ} (m Z : F[X]) (v : Fin t → F)
    (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0)
    (x : F) (hx : ∀ i, v i ≠ x) (hZx : Z.eval x ≠ 0) (y : Fin t → F) (z : F) :
    #{c : Fin (t + 1) → F |
        (∀ i, (masked m Z c).eval (v i) = y i) ∧ (masked m Z c).eval x = z} = 1 := by
  have hinj : Function.Injective (Fin.cons x v : Fin (t + 1) → F) := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨i, hi⟩ => hx i hi, hv⟩
  have hZ' : ∀ i, Z.eval ((Fin.cons x v : Fin (t + 1) → F) i) ≠ 0 := by
    rw [Fin.forall_fin_succ]
    exact ⟨by simpa using hZx, by simpa using hZ⟩
  have h := card_coeffs_of_evals m Z (Fin.cons x v : Fin (t + 1) → F) hinj hZ'
    (Fin.cons z y : Fin (t + 1) → F)
  refine Eq.trans (congrArg Finset.card ?_) h
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact and_comm

/-- **(2) Residual entropy with `t + 1` random coefficients (synthesis L10, the "`t + 1`"
threshold of Zook Lemma B.1, single lane).**
Conditioned on any `t` opened values `y`, the value at a new point `x` is exactly uniform:
for every message `m` and every `z`,
`#{c | opened = y ∧ value at x = z} * |F| = #{c | opened = y}`,
i.e. `Pr[p(x) = z | opened = y] = 1 / |F|`, and the conditioning event is nonempty
(it has exactly `|F|` elements). -/
theorem residual_uniform {t : ℕ} (m Z : F[X]) (v : Fin t → F)
    (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0)
    (x : F) (hx : ∀ i, v i ≠ x) (hZx : Z.eval x ≠ 0) (y : Fin t → F) (z : F) :
    #{c : Fin (t + 1) → F |
        (∀ i, (masked m Z c).eval (v i) = y i) ∧ (masked m Z c).eval x = z} * Fintype.card F
      = #{c : Fin (t + 1) → F | ∀ i, (masked m Z c).eval (v i) = y i}
    ∧ #{c : Fin (t + 1) → F | ∀ i, (masked m Z c).eval (v i) = y i} = Fintype.card F := by
  rw [card_coeffs_of_evals_and_new m Z v hv hZ x hx hZx y z,
    card_coeffs_of_evals_succ m Z v hv hZ y]
  simp

end Finite

/-- **(3) Sharpness, explicit formula (synthesis L10: "with exactly `t` random coefficients an
unopened symbol is a deterministic function of (opened symbols, message)").**
With exactly `t` random coefficients and `t` distinct opened points where `Z` is nonzero, the
value of the masked polynomial at ANY point `x` is given by a formula in the opened values
`y i = p_c (v i)`, the message `m` and `Z` only: unmask the opened values, Lagrange-interpolate,
re-mask.  The coefficients `c` do not appear on the right-hand side.  (No finiteness of `F`
is needed.) -/
theorem new_eval_eq_lagrange {t : ℕ} (m Z : F[X]) (v : Fin t → F) (hv : Function.Injective v)
    (hZ : ∀ i, Z.eval (v i) ≠ 0) (c : Fin t → F) (y : Fin t → F)
    (hy : ∀ i, (masked m Z c).eval (v i) = y i) (x : F) :
    (masked m Z c).eval x =
      m.eval x + Z.eval x *
        (Lagrange.interpolate Finset.univ v
          (fun i => (y i - m.eval (v i)) / Z.eval (v i))).eval x := by
  have hval : (fun i => (polyOf c).eval (v i)) = fun i => (y i - m.eval (v i)) / Z.eval (v i) := by
    funext i
    rw [← hy i, eval_masked]
    field_simp [hZ i]
    ring
  rw [eval_masked, polyOf_eq_interpolate v hv c, hval]

/-- **(3) Sharpness, uniqueness form.**  With exactly `t` random coefficients, two coefficient
vectors that agree on the `t` opened evaluations (same message) give the same value at every
further point `x`. -/
theorem new_eval_determined {t : ℕ} (m Z : F[X]) (v : Fin t → F) (hv : Function.Injective v)
    (hZ : ∀ i, Z.eval (v i) ≠ 0) (c c' : Fin t → F)
    (h : ∀ i, (masked m Z c).eval (v i) = (masked m Z c').eval (v i)) (x : F) :
    (masked m Z c).eval x = (masked m Z c').eval x := by
  rw [new_eval_eq_lagrange m Z v hv hZ c _ h x,
    new_eval_eq_lagrange m Z v hv hZ c' _ (fun _ => rfl) x]

/-- **(3) Sharpness, counting form (contrast with `residual_uniform`).**
With exactly `t` random coefficients, for every message `m`, opened values `y` and point `x`,
exactly ONE field element `z` is a possible value at `x` (out of `|F|`): the conditional
distribution of the new value is a point mass. -/
theorem card_new_values_eq_one [Fintype F] [DecidableEq F] {t : ℕ} (m Z : F[X]) (v : Fin t → F)
    (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0) (y : Fin t → F) (x : F) :
    #{z : F | ∃ c : Fin t → F, (∀ i, (masked m Z c).eval (v i) = y i) ∧
        (masked m Z c).eval x = z} = 1 := by
  obtain ⟨c₀, hc₀, -⟩ := (evalMap_bijective m Z v hv hZ).existsUnique y
  have hc₀' : ∀ i, (masked m Z c₀).eval (v i) = y i := fun i => congrFun hc₀ i
  rw [Finset.card_eq_one]
  refine ⟨(masked m Z c₀).eval x, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact new_eval_determined m Z v hv hZ c c₀ (fun i => (hc i).trans (hc₀' i).symm) x
  · rintro rfl
    exact ⟨c₀, hc₀', rfl⟩

/-- Instance of (1) for a vanishing polynomial: `p = m + Z_S * r` with `Z_S = ∏_{s ∈ S} (X - s)`,
`r` of degree `< t` with uniform coefficients, and `t` distinct points outside `S`.  Every
vector of `t` values has exactly one preimage. -/
theorem card_coeffs_of_evals_vanishing [Fintype F] [DecidableEq F] {t : ℕ} (m : F[X])
    (S : Finset F) (v : Fin t → F) (hv : Function.Injective v) (hS : ∀ i, v i ∉ S)
    (y : Fin t → F) :
    #{c : Fin t → F | ∀ i, (masked m (∏ s ∈ S, (X - C s)) c).eval (v i) = y i} = 1 := by
  refine card_coeffs_of_evals m _ v hv (fun i => ?_) y
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro s hs
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (fun h => hS i (h ▸ hs))

end HinokiZK

#print axioms HinokiZK.evalMap_bijective
#print axioms HinokiZK.card_coeffs_of_evals
#print axioms HinokiZK.card_coeffs_of_evals_add
#print axioms HinokiZK.card_coeffs_of_evals_succ
#print axioms HinokiZK.card_coeffs_of_evals_and_new
#print axioms HinokiZK.residual_uniform
#print axioms HinokiZK.new_eval_eq_lagrange
#print axioms HinokiZK.new_eval_determined
#print axioms HinokiZK.card_new_values_eq_one
#print axioms HinokiZK.card_coeffs_of_evals_vanishing
#print axioms HinokiZK.eval_polyOf_eq_vandermonde_mulVec
