import HinokiZK.RankGeneric
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Generic rank in the mixer scales (abstract cores of Theorems R and T of `notes/beta-research.md`)

Nothing in this file is specific to Hinoki: there is no encoder, no fold, no Merkle tree and no
probability over pad selections.  The file checks the three pieces of linear algebra on which
Theorem R (Schwartz-Zippel in the scales alone) and step (ii) of Theorem T (transversal lower
bound) rest.

Model.  `σ` is the set of mixed positions (one scale variable `X p` per position), `n` the set of
pads, `π : σ → n` the pad selection.  A view with scale-free functionals has pad matrix

  `padMatrix ΦP ΦM π i j = C (ΦP i j) + ∑_{p : π p = j} X p * C (ΦM i p)`,

where `ΦP` holds the coefficients of the functionals on the pad coordinates and `ΦM` on the mixed
coordinates.  (This is `Phi G` of the note: pad `j` enters its own coordinate with coefficient 1
and each mixed position of its cluster with the scale of that position.)

## What is proved (no `sorry`, no extra axioms)

(a) Transversal lower bound, step (ii) of Theorem T / Lemma L.
* `det_add_smul_columns`: for square `A`, `B` over a commutative ring and arbitrary column
  multipliers `u j`, `det [A_j + u_j B_j] = ∑_T (∏_{j ∈ T} u_j) * det [B_j if j ∈ T else A_j]`.
* `coeff_det_optionX`: if column `j` is `A_j + X (t j) B_j` when `t j = some p` and `A_j` when
  `t j = none`, with `t` injective on its `some` values, then the coefficient of the multilinear
  monomial `∏_{j : t j ≠ none} X (t j)` in the determinant is the determinant of the matrix with
  columns `B_j` (`t j ≠ none`) or `A_j` (`t j = none`).
* `transversal_minor_ne_zero`: for a partial transversal (rows `f`, distinct pads `g c`, and for
  each `c` either the pad coordinate itself or one mixed position of the cluster of `g c`), if
  the scale-free `k × k` matrix restricted to the transversal has nonzero determinant, then the
  minor of `padMatrix` on rows `f` and columns `g` is a nonzero polynomial in the scales.
* `transversal_le_genericRank`: hence the rank over the fraction field is at least `k`.

(b) Counting core of Theorem R.
* `card_eval_eq_zero_grid_le`: Schwartz-Zippel on a grid `S^σ`, `S` any finite subset of the
  field: a nonzero `p` has at most `p.totalDegree * |S|^(|σ|-1)` zeros there.
* `card_rank_lt_grid_le`: if all entries of `M` have total degree `≤ 1` and some `k × k` minor is
  a nonzero polynomial, then at most `k * |S|^(|σ|-1)` points of `S^σ` give evaluated rank `< k`.
  Instances: `card_rank_lt_univ_le` (`S = F`, bound `k * |F|^(|σ|-1)`), `card_rank_lt_units_le`
  (`S = F \ {0}`, bound `k * (|F|-1)^(|σ|-1)`, i.e. a fraction `k/(|F|-1)` of `(F*)^σ`), and the
  cruder `card_rank_lt_units_le'` (bound `k * |F|^(|σ|-1)`).
* `card_rank_lt_genericRank_le`: with `k` the generic rank (no minor has to be supplied).
* `transversal_card_rank_lt_le`: (a) and (b) combined for `padMatrix`.
* `card_excess_lt_le`: Theorem R's conclusion for one row: outside at most
  `genericRank V' * |S|^(|σ|-1)` points, `rank V'(θ) - rank V(θ) ≥ genericRank V' - genericRank V`.
* `rank_eval_ext_le_of_generic_eq`: the gen-S step (if `genericRank V' = genericRank V` and the
  view has its generic rank at `θ`, the extension adds no rank at `θ`).

(c) Specialisation never increases rank.
* `exists_minor_ne_zero`: over a field, a matrix of rank `≥ r` has a nonzero `r × r` minor.
* `rank_map_eval_le_genericRank`: `rank (M evaluated at θ) ≤ genericRank M` for every `θ`, where
  `genericRank M` is the rank over the fraction field of `MvPolynomial σ F`.

## What is NOT proved here

* Anything about `Pr_ω[not Hall(ω)]`, i.e. hypothesis A5 / the row condition.  `beta` does not
  appear.  The hypothesis of `transversal_minor_ne_zero` (a transversal on which the scale-free
  matrix is nonsingular) is exactly what is open for Hinoki's view.
* Steps (i), (iii) (Rado's theorem) and (iv) of Theorem T, the tight-set lemma, Theorem C,
  Proposition F.  Only the lower bound `a_gen ≥ rank on a transversal` is here.
* That Hinoki's pad matrix has the form `padMatrix` (scale-free functionals, one scale per mixed
  position, degree `≤ 1` entries, at most 2048 pads), and the union bound over rows of Theorem R
  (a finite sum of the bounds proved here; its arithmetic is `Numbers.scale_sz_union`).
* The fold-coefficient rows of the real view depend on the scales through `gamma_0 q`; they are
  not of the form `padMatrix`.  `card_rank_lt_grid_le` and `card_excess_lt_le` do apply to them
  (any entries of degree `≤ 1`), `transversal_minor_ne_zero` does not.
-/

namespace HinokiZK

open MvPolynomial Finset Matrix

/-! ## (a) Transversal lower bound -/

section Transversal

variable {R : Type*} [CommRing R] {k : Type*} [Fintype k] [DecidableEq k]

/-- **Column expansion.** `det [A_j + u_j • B_j] = ∑_T (∏_{j ∈ T} u_j) * det [B_j | j ∈ T ; A_j]`. -/
theorem det_add_smul_columns (A B : Matrix k k R) (u : k → R) :
    (Matrix.of fun i j => A i j + u j * B i j).det
      = ∑ T : Finset k, (∏ j ∈ T, u j) *
          (Matrix.of fun i j => if j ∈ T then B i j else A i j).det := by
  classical
  rw [← Matrix.det_transpose]
  have h1 : (Matrix.of fun i j => A i j + u j * B i j)ᵀ
      = (fun j i => u j * B i j) + (fun j i => A i j) := by
    ext j i; simp [Matrix.transpose_apply, add_comm]
  have h2 := (Matrix.detRowAlternating (R := R) (n := k)).toMultilinearMap.map_add_univ
    (fun j i => u j * B i j) (fun j i => A i j)
  have h2' : Matrix.det ((fun j i => u j * B i j) + (fun j i => A i j) : Matrix k k R)
      = ∑ T : Finset k, Matrix.det (T.piecewise (fun j i => u j * B i j) (fun j i => A i j)
          : Matrix k k R) := h2
  rw [h1, h2']
  refine Finset.sum_congr rfl fun T _ => ?_
  have h3 := (Matrix.detRowAlternating (R := R) (n := k)).toMultilinearMap.map_piecewise_smul
    u (fun j i => if j ∈ T then B i j else A i j) T
  have h3' : Matrix.det (T.piecewise (fun j => u j • fun i => if j ∈ T then B i j else A i j)
        (fun j i => if j ∈ T then B i j else A i j) : Matrix k k R)
      = (∏ j ∈ T, u j) • Matrix.det ((fun j i => if j ∈ T then B i j else A i j) : Matrix k k R) :=
    h3
  have h4 : (T.piecewise (fun j i => u j * B i j) (fun j i => A i j) : Matrix k k R)
      = T.piecewise (fun j => u j • fun i => if j ∈ T then B i j else A i j)
        (fun j i => if j ∈ T then B i j else A i j) := by
    ext j i
    by_cases hj : j ∈ T <;> simp [Finset.piecewise, hj]
  rw [h4, h3', smul_eq_mul, ← Matrix.det_transpose]
  rfl

end Transversal

section Coefficient

variable {F : Type*} [CommRing F] {σ : Type*} {k : Type*} [Fintype k] [DecidableEq k]

/-- Exponent vector contributed by column `j`: the indicator of its chosen mixed position. -/
noncomputable def optExp (t : k → Option σ) (j : k) : σ →₀ ℕ :=
  (t j).elim 0 fun p => Finsupp.single p 1

/-- Scale multiplying the extra column `j`: `X p` if a mixed position `p` is chosen, else `0`. -/
noncomputable def optX (F : Type*) [CommRing F] (t : k → Option σ) (j : k) : MvPolynomial σ F :=
  (t j).elim 0 X

omit [Fintype k] [DecidableEq k] in
theorem optExp_sum_subset [DecidableEq σ] (t : k → Option σ)
    (ht : ∀ c c' p, t c = some p → t c' = some p → c = c') (T T' : Finset k)
    (hT : ∀ j ∈ T, (t j).isSome) (hT' : ∀ j ∈ T', (t j).isSome)
    (h : ∑ j ∈ T, optExp t j = ∑ j ∈ T', optExp t j) : T ⊆ T' := by
  intro j hj
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hT j hj)
  have hsum : ∀ U : Finset k, (∑ j' ∈ U, optExp t j') p = ∑ j' ∈ U, optExp t j' p := fun U =>
    map_sum (FunLike.evalAddMonoidHom (σ →₀ ℕ) p) _ U
  have h1 : (∑ j' ∈ T, optExp t j') p ≠ 0 := by
    rw [hsum]
    have : optExp t j p ≤ ∑ j' ∈ T, optExp t j' p :=
      Finset.single_le_sum (f := fun j' => optExp t j' p) (fun _ _ => Nat.zero_le _) hj
    have h0 : optExp t j p = 1 := by simp [optExp, hp]
    omega
  rw [h, hsum] at h1
  obtain ⟨j', hj', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (hT' j' hj')
  have hpp : p' = p := by
    by_contra hcon
    exact hne (by simp [optExp, hp', hcon])
  subst hpp
  rw [ht j j' p' hp hp']
  exact hj'

theorem coeff_prod_optX [DecidableEq σ] (t : k → Option σ)
    (ht : ∀ c c' p, t c = some p → t c' = some p → c = c') (T S : Finset k)
    (hS : ∀ j ∈ S, (t j).isSome) :
    (∏ j ∈ T, optX F t j).coeff (∑ j ∈ S, optExp t j) = if T = S then (1 : F) else 0 := by
  by_cases hT : ∀ j ∈ T, (t j).isSome
  · have hprod : (∏ j ∈ T, optX F t j) = monomial (∑ j ∈ T, optExp t j) (1 : F) := by
      rw [monomial_sum_one]
      refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hT j hj)
      simp [optX, optExp, hp, X]
    rw [hprod, coeff_monomial]
    by_cases hTS : T = S
    · subst hTS; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hTS), ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      intro heq
      exact hTS (Finset.Subset.antisymm (optExp_sum_subset t ht T S hT hS heq.symm)
        (optExp_sum_subset t ht S T hS hT heq))
  · push Not at hT
    obtain ⟨j, hj, hnone⟩ := hT
    have hz : (∏ j ∈ T, optX F t j) = 0 :=
      Finset.prod_eq_zero hj (by
        have : t j = none := by simpa using hnone
        simp [optX, this])
    have hTS : T ≠ S := by
      rintro rfl
      exact hnone (hS j hj)
    simp [hz, hTS]

/-- **Multilinear coefficient extraction (step (ii) of Theorem T).** Let column `j` of a square
matrix be `A_j + X p * B_j` if `t j = some p` and `A_j` if `t j = none`, where distinct columns
choose distinct variables.  The coefficient of the monomial `∏_{j : t j = some p} X p` in the
determinant is the determinant of the scale-free matrix with column `B_j` where `t j` is `some`
and `A_j` where it is `none`. -/
theorem coeff_det_optionX [DecidableEq σ] (A B : Matrix k k F) (t : k → Option σ)
    (ht : ∀ c c' p, t c = some p → t c' = some p → c = c') :
    ((Matrix.of fun i j => C (A i j) + optX F t j * C (B i j)).det).coeff
        (∑ j ∈ univ.filter (fun j => (t j).isSome), optExp t j)
      = (Matrix.of fun i j => if (t j).isSome then B i j else A i j).det := by
  classical
  set S : Finset k := univ.filter (fun j => (t j).isSome) with hSdef
  have hS : ∀ j ∈ S, (t j).isSome := fun j hj => (Finset.mem_filter.mp hj).2
  have hexp := det_add_smul_columns (A.map C) (B.map C) (optX F t)
  simp only [Matrix.map_apply] at hexp
  rw [hexp, coeff_sum]
  have hterm : ∀ T : Finset k,
      ((∏ j ∈ T, optX F t j) *
          (Matrix.of fun i j => if j ∈ T then (C (B i j) : MvPolynomial σ F) else C (A i j)).det).coeff
          (∑ j ∈ S, optExp t j)
        = if T = S then (Matrix.of fun i j => if j ∈ T then B i j else A i j).det else 0 := by
    intro T
    have hC : (Matrix.of fun i j => if j ∈ T then (C (B i j) : MvPolynomial σ F) else C (A i j))
        = (C : F →+* MvPolynomial σ F).mapMatrix
            (Matrix.of fun i j => if j ∈ T then B i j else A i j) := by
      ext i j
      by_cases hj : j ∈ T <;> simp [hj]
    rw [hC, ← RingHom.map_det, mul_comm, coeff_C_mul, coeff_prod_optX t ht T S hS]
    split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_ite_eq' univ S]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  ext i j
  simp [hSdef]

/-- The determinant of the matrix of `coeff_det_optionX` is a nonzero polynomial as soon as the
scale-free matrix on the chosen coordinates is nonsingular. -/
theorem det_optionX_ne_zero [DecidableEq σ] (A B : Matrix k k F) (t : k → Option σ)
    (ht : ∀ c c' p, t c = some p → t c' = some p → c = c')
    (hdet : (Matrix.of fun i j => if (t j).isSome then B i j else A i j).det ≠ 0) :
    (Matrix.of fun i j => C (A i j) + optX F t j * C (B i j)).det ≠ 0 := by
  intro h
  apply hdet
  rw [← coeff_det_optionX A B t ht, h]
  simp

end Coefficient

/-! ## (c) Specialisation never increases rank -/

section Minor

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- Over a field, a matrix of rank `≥ r` has `r` linearly independent rows. -/
theorem exists_linearIndependent_rows (A : Matrix m n K) {r : ℕ} (hr : r ≤ A.rank) :
    ∃ f : Fin r → m, LinearIndependent K (A.submatrix f id).row := by
  obtain ⟨v, hv, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose g hg using hv
  have hr' : r ≤ Module.finrank K (Submodule.span K (Set.range A.row)) := by
    rw [Matrix.finrank_span_range_row]; exact hr
  refine ⟨fun i => g (Fin.castLE hr' i), ?_⟩
  have h1 : (A.submatrix (fun i => g (Fin.castLE hr' i)) id).row = v ∘ Fin.castLE hr' := by
    funext i
    exact hg (Fin.castLE hr' i)
  rw [h1]
  exact hli.comp _ (Fin.castLE_injective hr')

/-- **Nonzero minor.** Over a field, a matrix of rank `≥ r` has a nonzero `r × r` minor. -/
theorem exists_minor_ne_zero (A : Matrix m n K) {r : ℕ} (hr : r ≤ A.rank) :
    ∃ (f : Fin r → m) (g : Fin r → n), (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_rows A hr
  have hrank : (A.submatrix f id).rank = r := by
    simpa using hf.rank_matrix
  have hrankT : r ≤ ((A.submatrix f id)ᵀ).rank := by
    rw [Matrix.rank_transpose, hrank]
  obtain ⟨g, hg⟩ := exists_linearIndependent_rows ((A.submatrix f id)ᵀ) hrankT
  refine ⟨f, g, ?_⟩
  have hunit : IsUnit (((A.submatrix f id)ᵀ).submatrix g id) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hg
  have hdet : (((A.submatrix f id)ᵀ).submatrix g id).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have heq : (((A.submatrix f id)ᵀ).submatrix g id)ᵀ = A.submatrix f g := by
    ext i j; rfl
  rw [← heq, Matrix.det_transpose]
  exact hdet

omit [Fintype m] in
/-- A nonzero `r × r` minor forces rank `≥ r`. -/
theorem le_rank_of_minor_ne_zero (A : Matrix m n K) {r : ℕ} (f : Fin r → m) (g : Fin r → n)
    (h : (A.submatrix f g).det ≠ 0) : r ≤ A.rank := by
  have hunit : IsUnit (A.submatrix f g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ h)
  have h1 : (A.submatrix f g).rank = r := by
    simpa using Matrix.rank_of_isUnit _ hunit
  have h2 := Matrix.rank_submatrix_le A f g
  omega

end Minor

section Generic

variable {F : Type*} [Field F] {σ : Type*} {m n : Type*} [Fintype m] [Fintype n]

/-- The generic rank of a matrix of polynomials: its rank over the fraction field of
`MvPolynomial σ F` (the field of rational functions in the scales). -/
noncomputable def genericRank (M : Matrix m n (MvPolynomial σ F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))).rank

omit [Fintype m] in
/-- A nonzero polynomial `r × r` minor gives generic rank `≥ r`. -/
theorem le_genericRank_of_minor_ne_zero (M : Matrix m n (MvPolynomial σ F)) {r : ℕ}
    (f : Fin r → m) (g : Fin r → n) (h : (M.submatrix f g).det ≠ 0) : r ≤ genericRank M := by
  refine le_rank_of_minor_ne_zero _ f g ?_
  rw [← RingHom.map_det_submatrix]
  exact fun h0 => h ((IsFractionRing.injective (MvPolynomial σ F)
    (FractionRing (MvPolynomial σ F))) (by rw [h0, map_zero]))

/-- Generic rank `≥ r` gives a nonzero polynomial `r × r` minor. -/
theorem exists_minor_ne_zero_of_le_genericRank (M : Matrix m n (MvPolynomial σ F)) {r : ℕ}
    (hr : r ≤ genericRank M) :
    ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, g, h⟩ := exists_minor_ne_zero _ hr
  refine ⟨f, g, fun h0 => h ?_⟩
  rw [← RingHom.map_det_submatrix, h0, map_zero]

/-- **Specialisation never increases rank.** For every point `θ`, the rank of the matrix
evaluated at `θ` is at most the generic rank. -/
theorem rank_map_eval_le_genericRank (M : Matrix m n (MvPolynomial σ F)) (θ : σ → F) :
    (M.map (eval θ)).rank ≤ genericRank M := by
  obtain ⟨f, g, h⟩ := exists_minor_ne_zero (M.map (eval θ)) le_rfl
  refine le_genericRank_of_minor_ne_zero M f g fun h0 => h ?_
  rw [← RingHom.map_det_submatrix, h0, map_zero]

end Generic

/-! ## (b) Counting core of Theorem R -/

section Counting

variable {F : Type*} [Field F] {σ : Type*}

/-- **Schwartz-Zippel on a grid, counting form.** For a finite subset `S` of a field and a
nonzero polynomial `p` in the finitely many variables `σ`, at most
`p.totalDegree * |S|^(|σ|-1)` of the `|S|^|σ|` points of `S^σ` are zeros of `p`. -/
theorem card_eval_eq_zero_grid_le [Fintype σ] [DecidableEq σ] [DecidableEq F] (S : Finset F)
    (p : MvPolynomial σ F) (hp : p ≠ 0) :
    ((Fintype.piFinset fun _ : σ => S).filter fun θ => eval θ p = 0).card
      ≤ p.totalDegree * S.card ^ (Fintype.card σ - 1) := by
  classical
  set n := Fintype.card σ with hn
  set q := S.card with hq
  let e : σ ≃ Fin n := Fintype.equivFin σ
  have hp' : rename e p ≠ 0 := by
    intro h
    exact hp (rename_injective e e.injective (by simpa using h))
  have hsz := schwartz_zippel_totalDegree hp' S
  have hdeg : (rename e p).totalDegree = p.totalDegree := by
    simpa using totalDegree_renameEquiv e p
  have hcard : ((Fintype.piFinset fun _ : σ => S).filter fun θ => eval θ p = 0).card
      = (({f ∈ Fintype.piFinset fun _ : Fin n => S |
            eval f (rename e p) = 0} : Finset (Fin n → F))).card := by
    refine Finset.card_bij' (fun θ _ => θ ∘ e.symm) (fun f _ => f ∘ e) ?_ ?_ ?_ ?_
    · intro θ hθ
      simp only [mem_filter, Fintype.mem_piFinset] at hθ
      simp only [mem_filter, Fintype.mem_piFinset, eval_rename]
      have : (θ ∘ e.symm) ∘ e = θ := by ext i; simp
      rw [this]
      exact ⟨fun i => hθ.1 _, hθ.2⟩
    · intro f hf
      simp only [mem_filter, Fintype.mem_piFinset, eval_rename] at hf
      simp only [mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i => hf.1 _, hf.2⟩
    · intro θ _; ext i; simp
    · intro f _; ext i; simp
  rw [hcard]
  set c := (({f ∈ Fintype.piFinset fun _ : Fin n => S |
            eval f (rename e p) = 0} : Finset (Fin n → F))).card with hc
  rw [hdeg] at hsz
  rw [← hq] at hsz
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- no variables: `p` is a nonzero constant and has no zeros
    have hempty : IsEmpty σ := Fintype.card_eq_zero_iff.mp (hn ▸ h0)
    have hc0 : c = 0 := by
      rw [hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      apply hp
      have hconst := p.eq_C_of_isEmpty
      rw [hconst, eval_rename] at hf
      simp only [eval_C] at hf
      rw [hconst, hf, C_0]
    simp [hc0]
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · -- empty grid
      have hle : c ≤ (Fintype.piFinset fun _ : Fin n => S).card := Finset.card_filter_le _ _
      rw [Fintype.card_piFinset] at hle
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      rw [← hq, hq0, hk, pow_succ, mul_zero] at hle
      omega
    · have hq0 : (q : NNRat) ≠ 0 := by exact_mod_cast hqpos.ne'
      have hmul : (c : NNRat) * q ≤ p.totalDegree * q ^ n :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mp hsz
      have hmulN : c * q ≤ p.totalDegree * q ^ n := by exact_mod_cast hmul
      rw [hk, pow_succ, ← mul_assoc] at hmulN
      exact Nat.le_of_mul_le_mul_right hmulN hqpos

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- **Counting core of Theorem R.** Let `M` be a matrix of polynomials in the variables `σ` all of
whose entries have total degree `≤ 1`.  If the `k × k` minor on rows `f` and columns `g` is a
nonzero polynomial, then for every finite `S ⊆ F` at most `k * |S|^(|σ|-1)` of the `|S|^|σ|`
points `θ ∈ S^σ` give an evaluated matrix of rank `< k`. -/
theorem card_rank_lt_grid_le [Fintype σ] [DecidableEq σ] [DecidableEq F] (S : Finset F)
    (M : Matrix m n (MvPolynomial σ F)) (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) {k : ℕ}
    (f : Fin k → m) (g : Fin k → n) (hdet : (M.submatrix f g).det ≠ 0) :
    ((Fintype.piFinset fun _ : σ => S).filter fun θ => (M.map (eval θ)).rank < k).card
      ≤ k * S.card ^ (Fintype.card σ - 1) := by
  have hd : ((M.submatrix f g).det).totalDegree ≤ k := by
    simpa using totalDegree_det_le (M.submatrix f g) (fun _ => 1) (fun i j => hdeg _ _)
  refine (Finset.card_le_card ?_).trans
    ((card_eval_eq_zero_grid_le S _ hdet).trans (Nat.mul_le_mul_right _ hd))
  intro θ hθ
  simp only [mem_filter] at hθ ⊢
  refine ⟨hθ.1, ?_⟩
  by_contra hne
  have h1 : ((M.map (eval θ)).submatrix f g).det ≠ 0 := by
    rwa [← RingHom.map_det_submatrix]
  have := le_rank_of_minor_ne_zero (M.map (eval θ)) f g h1
  omega

omit [Fintype m] in
/-- `card_rank_lt_grid_le` on all of `F^σ` (finite field): bound `k * |F|^(|σ|-1)`. -/
theorem card_rank_lt_univ_le [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    (M : Matrix m n (MvPolynomial σ F)) (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) {k : ℕ}
    (f : Fin k → m) (g : Fin k → n) (hdet : (M.submatrix f g).det ≠ 0) :
    (univ.filter fun θ : σ → F => (M.map (eval θ)).rank < k).card
      ≤ k * Fintype.card F ^ (Fintype.card σ - 1) := by
  have h := card_rank_lt_grid_le (univ : Finset F) M hdeg f g hdet
  simpa [Fintype.piFinset_univ] using h

omit [Fintype m] in
/-- `card_rank_lt_grid_le` on `(F*)^σ` (all coordinates nonzero, as for mixer scales): at most
`k * (|F|-1)^(|σ|-1)` of the `(|F|-1)^|σ|` points, i.e. a fraction at most `k/(|F|-1)`. -/
theorem card_rank_lt_units_le [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    (M : Matrix m n (MvPolynomial σ F)) (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) {k : ℕ}
    (f : Fin k → m) (g : Fin k → n) (hdet : (M.submatrix f g).det ≠ 0) :
    (univ.filter fun θ : σ → F => (∀ p, θ p ≠ 0) ∧ (M.map (eval θ)).rank < k).card
      ≤ k * (Fintype.card F - 1) ^ (Fintype.card σ - 1) := by
  have h := card_rank_lt_grid_le ((univ : Finset F).erase 0) M hdeg f g hdet
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
  refine (Finset.card_le_card ?_).trans h
  intro θ hθ
  simp only [mem_filter, mem_univ, true_and] at hθ
  simp only [mem_filter, Fintype.mem_piFinset, mem_erase, mem_univ, and_true]
  exact hθ

omit [Fintype m] in
/-- Cruder form of `card_rank_lt_units_le` with the bound `k * |F|^(|σ|-1)`. -/
theorem card_rank_lt_units_le' [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    (M : Matrix m n (MvPolynomial σ F)) (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) {k : ℕ}
    (f : Fin k → m) (g : Fin k → n) (hdet : (M.submatrix f g).det ≠ 0) :
    (univ.filter fun θ : σ → F => (∀ p, θ p ≠ 0) ∧ (M.map (eval θ)).rank < k).card
      ≤ k * Fintype.card F ^ (Fintype.card σ - 1) :=
  (card_rank_lt_units_le M hdeg f g hdet).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

/-- **Theorem R, one event.** With entries of total degree `≤ 1`, the evaluated rank equals the
generic rank outside at most `genericRank M * |S|^(|σ|-1)` points of the grid `S^σ`. -/
theorem card_rank_lt_genericRank_le [Fintype σ] [DecidableEq σ] [DecidableEq F] (S : Finset F)
    (M : Matrix m n (MvPolynomial σ F)) (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) :
    ((Fintype.piFinset fun _ : σ => S).filter
        fun θ => (M.map (eval θ)).rank < genericRank M).card
      ≤ genericRank M * S.card ^ (Fintype.card σ - 1) := by
  obtain ⟨f, g, h⟩ := exists_minor_ne_zero_of_le_genericRank M le_rfl
  exact card_rank_lt_grid_le S M hdeg f g h

/-- **Theorem R, conclusion for one row.** `V` is the view matrix and `V'` the view extended by
the lanes of one unopened row (any two polynomial matrices in the same variables; only `V'` needs
entries of degree `≤ 1`).  Outside at most `genericRank V' * |S|^(|σ|-1)` points of `S^σ`, the
excess `rank V'(θ) - rank V(θ)` is at least its generic value `genericRank V' - genericRank V`
(stated additively to avoid truncated subtraction). -/
theorem card_excess_lt_le [Fintype σ] [DecidableEq σ] [DecidableEq F] (S : Finset F)
    {m' n' : Type*} [Fintype m'] [Fintype n']
    (V : Matrix m n (MvPolynomial σ F)) (V' : Matrix m' n' (MvPolynomial σ F))
    (hdeg : ∀ i j, (V' i j).totalDegree ≤ 1) :
    ((Fintype.piFinset fun _ : σ => S).filter fun θ =>
        (V'.map (eval θ)).rank + genericRank V < genericRank V' + (V.map (eval θ)).rank).card
      ≤ genericRank V' * S.card ^ (Fintype.card σ - 1) := by
  refine (Finset.card_le_card ?_).trans (card_rank_lt_genericRank_le S V' hdeg)
  intro θ hθ
  simp only [mem_filter] at hθ ⊢
  refine ⟨hθ.1, ?_⟩
  have := rank_map_eval_le_genericRank V θ
  omega

omit [Fintype m] [Fintype n] in
/-- **Theorem R, gen-S step.** If the extension has the same generic rank as the view, and the
view attains its generic rank at `θ`, then the extension has rank at most that of the view at `θ`
(so equal, when `V` is a submatrix of `V'`). -/
theorem rank_eval_ext_le_of_generic_eq {m' n' : Type*} [Fintype m'] [Fintype n']
    (V : Matrix m n (MvPolynomial σ F)) (V' : Matrix m' n' (MvPolynomial σ F))
    (hgen : genericRank V' = genericRank V) (θ : σ → F)
    (hθ : (V.map (eval θ)).rank = genericRank V) :
    (V'.map (eval θ)).rank ≤ (V.map (eval θ)).rank := by
  have := rank_map_eval_le_genericRank V' θ
  omega

end Counting

/-! ## (a), continued: the pad matrix and partial transversals -/

section Pad

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] {m n : Type*} [DecidableEq n]

/-- Pad matrix of a family of scale-free functionals: `ΦP` are their coefficients on the pad
coordinates, `ΦM` on the mixed coordinates, `π p` is the pad mixed into position `p` with scale
`X p`. -/
noncomputable def padMatrix (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) :
    Matrix m n (MvPolynomial σ F) :=
  Matrix.of fun i j => C (ΦP i j) + ∑ p ∈ univ.filter (fun p => π p = j), X p * C (ΦM i p)

/-- Entries of the pad matrix have total degree at most 1 in the scales. -/
theorem totalDegree_padMatrix_le (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) (i : m)
    (j : n) : (padMatrix ΦP ΦM π i j).totalDegree ≤ 1 := by
  unfold padMatrix
  simp only [Matrix.of_apply]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun p _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  simp

/-- The scale-free matrix restricted to a transversal: rows `f`, and for column `c` either the
pad coordinate `g c` (`t c = none`) or the mixed position `p` (`t c = some p`). -/
def transversalMatrix {k : Type*} (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (f : k → m) (g : k → n)
    (t : k → Option σ) : Matrix k k F :=
  Matrix.of fun i c => (t c).elim (ΦP (f i) (g c)) fun p => ΦM (f i) p

/-- **Transversal lower bound (step (ii) of Theorem T, Lemma L).** Take rows `f`, pairwise
distinct pads `g c`, and for each `c` one coordinate of the cluster of `g c`: the pad coordinate
itself or a mixed position `p` with `π p = g c`.  If the scale-free functionals restricted to
these `k` coordinates have nonzero determinant, then the `k × k` minor of the pad matrix on rows
`f` and pads `g` is a nonzero polynomial in the scales. -/
theorem transversal_minor_ne_zero {k : Type*} [Fintype k] [DecidableEq k] [DecidableEq σ]
    (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) (f : k → m) (g : k → n)
    (hg : Function.Injective g) (t : k → Option σ) (ht : ∀ c p, t c = some p → π p = g c)
    (hdet : (transversalMatrix ΦP ΦM f g t).det ≠ 0) :
    ((padMatrix ΦP ΦM π).submatrix f g).det ≠ 0 := by
  classical
  have hinj : ∀ c c' p, t c = some p → t c' = some p → c = c' := fun c c' p h h' =>
    hg ((ht c p h).symm.trans (ht c' p h'))
  -- set to zero every scale that is not chosen by the transversal
  let φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
    aeval fun p => if ∃ c, t c = some p then (X p : MvPolynomial σ F) else 0
  let A : Matrix k k F := Matrix.of fun i c => ΦP (f i) (g c)
  let B : Matrix k k F := Matrix.of fun i c => (t c).elim 0 fun p => ΦM (f i) p
  have hmap : φ.mapMatrix ((padMatrix ΦP ΦM π).submatrix f g)
      = Matrix.of fun i c => C (A i c) + optX F t c * C (B i c) := by
    refine Matrix.ext fun i c => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, padMatrix,
      Matrix.of_apply, map_add, map_sum, map_mul, φ, aeval_X, algHom_C, algebraMap_eq, A, B]
    congr 1
    cases htc : t c with
    | none =>
      simp only [optX, htc, Option.elim_none, zero_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hπ : π p = g c := (Finset.mem_filter.mp hp).2
      have hno : ¬ ∃ c', t c' = some p := by
        rintro ⟨c', hc'⟩
        have : c' = c := hg ((ht c' p hc').symm.trans hπ)
        rw [this, htc] at hc'
        exact absurd hc' (by simp)
      simp [hno]
    | some p0 =>
      simp only [optX, htc, Option.elim_some]
      rw [Finset.sum_eq_single p0]
      · have hyes : ∃ c', t c' = some p0 := ⟨c, htc⟩
        simp [hyes]
      · intro p hp hne
        have hπ : π p = g c := (Finset.mem_filter.mp hp).2
        have hno : ¬ ∃ c', t c' = some p := by
          rintro ⟨c', hc'⟩
          have : c' = c := hg ((ht c' p hc').symm.trans hπ)
          rw [this, htc] at hc'
          exact hne (Option.some.inj hc').symm
        simp [hno]
      · intro hp
        exact (hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p0, ht c p0 htc⟩)).elim
  have hAB : (Matrix.of fun i j => if (t j).isSome then B i j else A i j)
      = transversalMatrix ΦP ΦM f g t := by
    ext i c
    cases htc : t c <;> simp [transversalMatrix, A, B, htc]
  have hne := det_optionX_ne_zero A B t hinj (by rw [hAB]; exact hdet)
  intro h0
  apply hne
  rw [← hmap, ← AlgHom.map_det, h0, map_zero]

/-- The generic pad rank is at least the rank on any partial transversal (`a_gen ≥ k`). -/
theorem transversal_le_genericRank [Fintype m] [Fintype n] [DecidableEq σ] {k : ℕ}
    (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) (f : Fin k → m) (g : Fin k → n)
    (hg : Function.Injective g) (t : Fin k → Option σ) (ht : ∀ c p, t c = some p → π p = g c)
    (hdet : (transversalMatrix ΦP ΦM f g t).det ≠ 0) :
    k ≤ genericRank (padMatrix ΦP ΦM π) :=
  le_genericRank_of_minor_ne_zero _ f g (transversal_minor_ne_zero ΦP ΦM π f g hg t ht hdet)

/-- **(a) and (b) combined.** If the scale-free functionals have rank `k` on a partial
transversal, then at most `k * |S|^(|σ|-1)` of the scale vectors in `S^σ` give pad rank `< k`.
With `S = F \ {0}` this is a fraction at most `k/(|F|-1)` of the nonzero scale vectors. -/
theorem transversal_card_rank_lt_le [Fintype m] [Fintype n] [DecidableEq σ] [DecidableEq F]
    (S : Finset F) {k : ℕ}
    (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) (f : Fin k → m) (g : Fin k → n)
    (hg : Function.Injective g) (t : Fin k → Option σ) (ht : ∀ c p, t c = some p → π p = g c)
    (hdet : (transversalMatrix ΦP ΦM f g t).det ≠ 0) :
    ((Fintype.piFinset fun _ : σ => S).filter
        fun θ => ((padMatrix ΦP ΦM π).map (eval θ)).rank < k).card
      ≤ k * S.card ^ (Fintype.card σ - 1) :=
  card_rank_lt_grid_le S _ (totalDegree_padMatrix_le ΦP ΦM π) f g
    (transversal_minor_ne_zero ΦP ΦM π f g hg t ht hdet)

end Pad

end HinokiZK

#print axioms HinokiZK.det_add_smul_columns
#print axioms HinokiZK.coeff_det_optionX
#print axioms HinokiZK.transversal_minor_ne_zero
#print axioms HinokiZK.transversal_le_genericRank
#print axioms HinokiZK.exists_minor_ne_zero
#print axioms HinokiZK.rank_map_eval_le_genericRank
#print axioms HinokiZK.card_eval_eq_zero_grid_le
#print axioms HinokiZK.card_rank_lt_grid_le
#print axioms HinokiZK.card_rank_lt_univ_le
#print axioms HinokiZK.card_rank_lt_units_le
#print axioms HinokiZK.card_rank_lt_units_le'
#print axioms HinokiZK.card_rank_lt_genericRank_le
#print axioms HinokiZK.card_excess_lt_le
#print axioms HinokiZK.rank_eval_ext_le_of_generic_eq
#print axioms HinokiZK.transversal_card_rank_lt_le
