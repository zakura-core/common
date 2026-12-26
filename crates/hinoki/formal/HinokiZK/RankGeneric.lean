import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Generic rank via Schwartz-Zippel (abstract part of lemma L8 of the synthesis)

This file formalizes ONLY the abstract algebraic core of L8 ("Schwartz-Zippel, conditional on a
certificate").  Nothing here is specific to Hinoki.

## What is proved (no `sorry`, no extra axioms)

* `totalDegree_det_le`: if every entry of row `i` of a square matrix of multivariate polynomials
  has total degree `≤ deg i`, then the determinant has total degree `≤ ∑ i, deg i`.
* `card_eval_eq_zero_le`: counting form of Schwartz-Zippel over a finite field `F` and an arbitrary
  finite variable type `σ`: a nonzero `p` has at most `p.totalDegree * |F|^(|σ|-1)` zeros in
  `σ → F` (transport of Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`).
* `card_det_eval_eq_zero_le`: if `det M` evaluated at ONE point `θ⋆` is nonzero, then
  `#{θ | det (M evaluated at θ) = 0} ≤ (∑ i, deg i) * |F|^(|σ|-1)`.
* `card_rank_lt_le`: rank form.  For a rectangular polynomial matrix, if at one point `θ⋆` the
  `r × r` minor selected by `f`, `g` is nonzero, then
  `#{θ | rank (M evaluated at θ) < r} ≤ (∑ k, deg (f k)) * |F|^(|σ|-1)`.
* `card_rank_ge_ge`: the same, stated as a lower bound on the number of good `θ`.

Dividing by `|F|^|σ|` (the number of all `θ`), the bad fraction is at most `(∑ deg) / |F|`.
All statements are cardinality inequalities in `ℕ` (the exponent `|σ| - 1` is truncated
subtraction; when `σ` is empty the bound still holds, see the proof).

## What is NOT proved here

* That the concrete Hinoki view matrix has polynomial entries in the challenges with row-degree
  sum about `9.07e5`; that a certificate point `θ⋆` exists for a given combinatorial datum `Π`;
  any bound on `β` (hypothesis A5); the union bound over rows.  Those remain paper/computational
  claims or open hypotheses exactly as in the synthesis.
* `θ` is uniform over ALL of `σ → F`.  Challenges sampled from a proper subset (e.g. nonzero
  elements, or a subfield) are not covered by these statements.
-/

namespace HinokiZK

open MvPolynomial Finset

variable {F : Type*} [Field F] {σ : Type*}

/-- Total degree of a finite product is at most the sum of the total degrees. -/
theorem totalDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Degree of a determinant (L8, step 1).** If every entry of row `i` of the square polynomial
matrix `M` has total degree at most `deg i`, then `det M` has total degree at most `∑ i, deg i`. -/
theorem totalDegree_det_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ F)) (deg : n → ℕ)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ deg i) :
    (M.det).totalDegree ≤ ∑ i, deg i := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ => ?_
  have hprod : (∏ i, M (τ i) i).totalDegree ≤ ∑ i, deg i :=
    calc (∏ i, M (τ i) i).totalDegree
        ≤ ∑ i, (M (τ i) i).totalDegree := totalDegree_finset_prod_le _ _
      _ ≤ ∑ i, deg (τ i) := Finset.sum_le_sum fun i _ => hdeg _ _
      _ = ∑ i, deg i := Equiv.sum_comp τ deg
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · simpa [h] using hprod
  · simpa [h] using hprod

/-- **Schwartz-Zippel, counting form.** Over a finite field `F`, a nonzero polynomial `p` in the
finitely many variables `σ` vanishes at no more than `p.totalDegree * |F|^(|σ|-1)` of the
`|F|^|σ|` points of `σ → F`. (Mathlib's `schwartz_zippel_totalDegree`, transported from `Fin n`
to `σ` and cleared of denominators.) -/
theorem card_eval_eq_zero_le [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    (p : MvPolynomial σ F) (hp : p ≠ 0) :
    (univ.filter fun θ : σ → F => eval θ p = 0).card
      ≤ p.totalDegree * Fintype.card F ^ (Fintype.card σ - 1) := by
  classical
  set n := Fintype.card σ with hn
  set q := Fintype.card F with hq
  have hqpos : 0 < q := Fintype.card_pos
  let e : σ ≃ Fin n := Fintype.equivFin σ
  have hp' : rename e p ≠ 0 := by
    intro h
    exact hp (rename_injective e e.injective (by simpa using h))
  have hsz := schwartz_zippel_totalDegree hp' (Finset.univ : Finset F)
  have hdeg : (rename e p).totalDegree = p.totalDegree := by
    simpa using totalDegree_renameEquiv e p
  -- transport the zero set
  have hcard : (univ.filter fun θ : σ → F => eval θ p = 0).card
      = (({f ∈ Fintype.piFinset fun _ : Fin n => (univ : Finset F) |
            eval f (rename e p) = 0} : Finset (Fin n → F))).card := by
    refine Finset.card_bij' (fun θ _ => θ ∘ e.symm) (fun f _ => f ∘ e) ?_ ?_ ?_ ?_
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and, eval_rename]
      have : (θ ∘ e.symm) ∘ e = θ := by ext i; simp
      rw [this]; exact hθ
    · intro f hf
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and,
        eval_rename] at hf
      simpa using hf
    · intro θ _; ext i; simp
    · intro f _; ext i; simp
  rw [hcard]
  set c := (({f ∈ Fintype.piFinset fun _ : Fin n => (univ : Finset F) |
            eval f (rename e p) = 0} : Finset (Fin n → F))).card with hc
  rw [hdeg] at hsz
  simp only [card_univ] at hsz
  rw [← hq] at hsz
  -- hsz : (c : ℚ≥0) / q ^ n ≤ p.totalDegree / q
  have hq0 : (q : NNRat) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hmul : (c : NNRat) * q ≤ p.totalDegree * q ^ n := by
    have h1 := (div_le_div_iff₀ (by positivity) (by positivity)).mp hsz
    exact h1
  have hmulN : c * q ≤ p.totalDegree * q ^ n := by exact_mod_cast hmul
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- no variables: totalDegree is 0, so `c * q ≤ 0`
    have : p.totalDegree = 0 := by
      have : IsEmpty σ := Fintype.card_eq_zero_iff.mp (hn ▸ h0)
      rw [p.eq_C_of_isEmpty]; simp
    rw [this, zero_mul] at hmulN
    have : c = 0 := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact h
      · exact absurd (Nat.mul_pos h hqpos) (by omega)
    simp [this]
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk, pow_succ, ← mul_assoc] at hmulN
    rw [hk, Nat.add_sub_cancel]
    exact Nat.le_of_mul_le_mul_right hmulN hqpos

/-- **Determinant vanishing set (L8, abstract core).** Let `M` be a square matrix of polynomials
in the variables `σ` over a finite field `F`, with all entries of row `i` of total degree
`≤ deg i`. If the determinant of `M` evaluated at ONE point `θ⋆` is nonzero (the "certificate"),
then the number of `θ : σ → F` at which the evaluated matrix is singular is at most
`(∑ i, deg i) * |F|^(|σ|-1)`, i.e. a fraction at most `(∑ i, deg i)/|F|` of all `θ`. -/
theorem card_det_eval_eq_zero_le [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ F)) (deg : n → ℕ)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ deg i)
    (θs : σ → F) (hθs : (M.map (eval θs)).det ≠ 0) :
    (univ.filter fun θ : σ → F => (M.map (eval θ)).det = 0).card
      ≤ (∑ i, deg i) * Fintype.card F ^ (Fintype.card σ - 1) := by
  have hmap : ∀ θ : σ → F, (M.map (eval θ)).det = eval θ M.det := fun θ =>
    (RingHom.map_det (eval θ) M).symm
  have hne : M.det ≠ 0 := by
    intro h
    exact hθs (by rw [hmap, h, map_zero])
  simp only [hmap]
  exact (card_eval_eq_zero_le M.det hne).trans
    (Nat.mul_le_mul_right _ (totalDegree_det_le M deg hdeg))

/-- **Rank form (L8, abstract core).** Let `M` be an `m × n` matrix of polynomials in the
variables `σ` over a finite field `F`, with all entries of row `i` of total degree `≤ deg i`.
Suppose that at ONE point `θ⋆` the `r × r` minor with rows `f` and columns `g` of the evaluated
matrix is nonzero. Then the number of `θ : σ → F` at which the evaluated matrix has rank `< r` is
at most `(∑ k, deg (f k)) * |F|^(|σ|-1)`, i.e. a fraction at most `(∑ k, deg (f k))/|F|`. -/
theorem card_rank_lt_le [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (M : Matrix m n (MvPolynomial σ F)) (deg : m → ℕ)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ deg i)
    (f : Fin r → m) (g : Fin r → n)
    (θs : σ → F) (hθs : ((M.map (eval θs)).submatrix f g).det ≠ 0) :
    (univ.filter fun θ : σ → F => (M.map (eval θ)).rank < r).card
      ≤ (∑ k, deg (f k)) * Fintype.card F ^ (Fintype.card σ - 1) := by
  have key := card_det_eval_eq_zero_le (M.submatrix f g) (fun k => deg (f k))
    (fun i j => hdeg _ _) θs (by rwa [Matrix.submatrix_map] at hθs)
  refine (Finset.card_le_card ?_).trans key
  intro θ hθ
  simp only [mem_filter, mem_univ, true_and] at hθ ⊢
  by_contra hdet
  have hunit : IsUnit ((M.map (eval θ)).submatrix f g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (by rwa [Matrix.submatrix_map]))
  have h1 : ((M.map (eval θ)).submatrix f g).rank = r := by
    simpa using Matrix.rank_of_isUnit _ hunit
  have h2 := Matrix.rank_submatrix_le (M.map (eval θ)) f g
  omega

/-- **Rank form, lower bound on good points.** Same hypotheses as `card_rank_lt_le`: at least
`|F|^|σ| - (∑ k, deg (f k)) * |F|^(|σ|-1)` (truncated subtraction) of the `|F|^|σ|` points `θ`
give an evaluated matrix of rank `≥ r`. -/
theorem card_rank_ge_ge [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (M : Matrix m n (MvPolynomial σ F)) (deg : m → ℕ)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ deg i)
    (f : Fin r → m) (g : Fin r → n)
    (θs : σ → F) (hθs : ((M.map (eval θs)).submatrix f g).det ≠ 0) :
    Fintype.card F ^ Fintype.card σ
        - (∑ k, deg (f k)) * Fintype.card F ^ (Fintype.card σ - 1)
      ≤ (univ.filter fun θ : σ → F => r ≤ (M.map (eval θ)).rank).card := by
  classical
  have hbad := card_rank_lt_le M deg hdeg f g θs hθs
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (σ → F))) (fun θ : σ → F => r ≤ (M.map (eval θ)).rank)
  simp only [not_le] at hsplit
  have htot : (univ : Finset (σ → F)).card = Fintype.card F ^ Fintype.card σ := by
    simp [Finset.card_univ]
  omega

end HinokiZK

#print axioms HinokiZK.totalDegree_det_le
#print axioms HinokiZK.card_eval_eq_zero_le
#print axioms HinokiZK.card_det_eval_eq_zero_le
#print axioms HinokiZK.card_rank_lt_le
#print axioms HinokiZK.card_rank_ge_ge
