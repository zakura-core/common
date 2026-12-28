/-
# HinokiZK.RuleP: from a matching to the rank statement to (CV)

The algebraic chain that the paper proofs of Corollaries P / P16 / P17 of `notes/rs-mixer.md`
(section 5; consolidated in `notes/rankstmt.md` 3.4) use AFTER the matching of Theorem P exists.
Rule P ("private reserve": mixed positions never select pads below 1,280) is NOT in the code.

Nothing in this file is specific to Hinoki.  There is no encoder, no fold, no Merkle tree, no
`Layout::visit`, no law of the pad selection and no GF(2^128).  The file checks

1. `lemma2_transversal` (Lemma 2 of `rs-mixer.md`, deficiency 0): a requirement system together
   with a saturating matching gives a partial transversal on which the scale-free functionals have
   full rank, i.e. an `r × r` minor of the pad matrix that is a nonzero polynomial in the scales
   (of total degree `≤ r`); and `matching_card_rank_lt_le` (Lemma 1 (a) with `d = 1`): hence at
   most `r * (|F|-1)^(|σ|-1)` of the `(|F|-1)^|σ|` nonzero scale vectors give pad rank `< r`
   (a fraction `r/(|F|-1) = r ρ`).
2. `rank_add_one_le`, `rowCV_of_rank_eq`, `lemmaU_rank_le`, `lemmaU_rowCV` (Lemma U of
   `rankstmt.md` section 2): `rank(V G) ≤ rank_M(nc) + (b-1) ≤ rank_U(nc) + (b-1)` always, and
   equality with `rank_M(nc) + (b-1)` implies the row form of (CV); `rowCV_imp_CV`: the row form
   implies the compensation form `ClearView.CV` (whose consequence, identical view distributions,
   is `ClearView.CV.card_fibre_eq`).
3. `eps_cv_le` (the composition): in a finite experiment with an arbitrary joint law of everything
   except the scales and independent uniform nonzero scales, the probability that the rank
   statement fails, or that (CV) fails, is at most `p_ch + p_m + k/(|F|-1) + p_d`, from named
   hypotheses.
4. `headline_*`: the arithmetic of the eight headline numbers.

## What is NOT proved here (every item is a HYPOTHESIS of `eps_cv_le`, or outside it)

* That Hinoki's view has the structure assumed (scale-free generators of `T`, the claim relation,
  nc rows factoring through `F^U`).
* Theorem P (the matching exists outside probability `p_priv`), Theorem F / system (W) (the
  requirement-system property), Lemma 5.1 / H51 (`rank_U(T) ≥ rank_U(nc) + 13`), Proposition C
  (`rank(V G) ≥ rank(T G)` outside an event), the challenge event and its degree count, the
  numbers `c_P`, `p_priv`, and Proposition IND (that the real experiment is close to the product
  experiment).
* The rank-deficit form `C(r,d) ρ^d` of Lemma 1 (a) for `d ≥ 2` and Lemma 2 with positive
  deficiency.  Corollaries P / P16 / P17 use only `d = 1` and deficiency 0.
* The junction with `HinokiZK/PrivateReserve.lean`: no Lean lemma derives `IsSatMatching` from
  "not `PrivateReserve.Bad`" (different types), and the hypotheses `p ≤ 1/2^310`, `1/2^311`,
  `1/2^319` of `headline_*` are met by `PrivateReserve.table_*` times the sampler factor
  `1 + 2^-36` only by a paper remark (`formal/notes/rulep.md` section 3).
* `headline_3692` is arithmetic for a figure that is CONDITIONAL in the notes: at `N = 2^13` the
  hypothesis `h51` of `eps_cv_le` is false for explicit position sets (`formal/notes/rp-ks13.md`),
  so no bound on `eps_CV` follows for that circuit.
-/
import HinokiZK.GenericRank
import HinokiZK.ClearView
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace HinokiZK
namespace RuleP

open MvPolynomial Finset Matrix

/-! ## 1. Lemma 2 (deficiency 0) and Lemma 1 (a) (`d = 1`) -/

section Lemma2

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The representative of a coordinate of `U = pads ⊕ mixed positions`: a pad represents itself,
a mixed position `p` is represented by the pad `π p` mixed into it. -/
def rep (π : σ → n) : n ⊕ σ → n := Sum.elim id π

/-- `Σ* = R ∪ {c g : g ∈ Gr}`: the reserve pads and one chosen coordinate per group. -/
def sigmaStar (R : Finset n) (Gr : Finset (Finset (n ⊕ σ))) (c : Finset (n ⊕ σ) → n ⊕ σ) :
    Finset (n ⊕ σ) :=
  R.image Sum.inl ∪ Gr.image c

/-- **Requirement system** (`rs-mixer.md` section 1) for the functionals with coefficient matrix
`Φ` on `U`, with target rank `r`: for EVERY choice of one coordinate in each group, `Φ` restricted
to the columns `Σ*` has rank at least `r`.  (In the note `r = r_T(U)`; groups are pad words, mixed
words or mixed blocks, pairwise disjoint and outside the reserve: none of that is needed for the
algebra and none of it is assumed here.) -/
def IsReqSystem (Φ : Matrix m (n ⊕ σ) F) (R : Finset n) (Gr : Finset (Finset (n ⊕ σ)))
    (r : ℕ) : Prop :=
  ∀ c : Finset (n ⊕ σ) → n ⊕ σ, (∀ g ∈ Gr, c g ∈ g) →
    r ≤ (Φ.submatrix id (Subtype.val : {x // x ∈ sigmaStar R Gr c} → n ⊕ σ)).rank

/-- **Saturating matching** of the graph `H(π; R, Gr)`: `c` chooses in every group a coordinate
whose representative pad lies outside the reserve, with pairwise distinct representatives. -/
def IsSatMatching (π : σ → n) (R : Finset n) (Gr : Finset (Finset (n ⊕ σ)))
    (c : Finset (n ⊕ σ) → n ⊕ σ) : Prop :=
  (∀ g ∈ Gr, c g ∈ g) ∧ Set.InjOn (fun g => rep π (c g)) (Gr : Set (Finset (n ⊕ σ))) ∧
    ∀ g ∈ Gr, rep π (c g) ∉ R

omit [Fintype σ] [Fintype n] in
/-- With a saturating matching, `Σ*` is a partial transversal: `rep` is injective on it. -/
theorem rep_injOn_sigmaStar (π : σ → n) (R : Finset n) (Gr : Finset (Finset (n ⊕ σ)))
    (c : Finset (n ⊕ σ) → n ⊕ σ) (hc : IsSatMatching π R Gr c) :
    Set.InjOn (rep π) (sigmaStar R Gr c : Set (n ⊕ σ)) := by
  classical
  intro x hx y hy hxy
  simp only [sigmaStar, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe] at hx hy
  rcases hx with ⟨a, ha, rfl⟩ | ⟨g, hg, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨g', hg', rfl⟩
  · simp only [rep, Sum.elim_inl, id] at hxy
    rw [hxy]
  · exfalso
    apply hc.2.2 g' hg'
    rw [← hxy]
    simpa [rep] using ha
  · exfalso
    apply hc.2.2 g hg
    rw [hxy]
    simpa [rep] using hb
  · have := hc.2.1 hg hg' hxy
    rw [this]

omit [Fintype σ] [Fintype n] in
/-- **Lemma 2 of `rs-mixer.md`, deficiency 0.**  If `(R, Gr)` is a requirement system with target
rank `r` for the functionals `[ΦP | ΦM]` and the graph `H(π; R, Gr)` has a saturating matching,
then there is a partial transversal of size `r` (rows `f`, pairwise distinct pads `g k`, and for
each `k` either the pad coordinate itself or a mixed position of its cluster) on which the
scale-free matrix has nonzero determinant. -/
theorem lemma2_transversal (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) (R : Finset n)
    (Gr : Finset (Finset (n ⊕ σ))) {r : ℕ} (hreq : IsReqSystem (fromCols ΦP ΦM) R Gr r)
    (c : Finset (n ⊕ σ) → n ⊕ σ) (hc : IsSatMatching π R Gr c) :
    ∃ (f : Fin r → m) (g : Fin r → n) (t : Fin r → Option σ), Function.Injective g ∧
      (∀ k p, t k = some p → π p = g k) ∧ (transversalMatrix ΦP ΦM f g t).det ≠ 0 := by
  classical
  obtain ⟨f, g', hdet⟩ := exists_minor_ne_zero _ (hreq c hc.1)
  have hg'inj : Function.Injective g' := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hab]))
  refine ⟨f, fun k => rep π (g' k).1, fun k => Sum.elim (fun _ => none) some (g' k).1, ?_, ?_, ?_⟩
  · intro a b hab
    apply hg'inj
    exact Subtype.ext (rep_injOn_sigmaStar π R Gr c hc (g' a).2 (g' b).2 hab)
  · intro k p hk
    have hk' : Sum.elim (fun _ => none) some (g' k).1 = some p := hk
    show π p = rep π (g' k).1
    rcases hcol : (g' k).1 with j | p'
    · rw [hcol] at hk'; simp at hk'
    · rw [hcol] at hk'
      simp only [Sum.elim_inr, Option.some.injEq] at hk'
      simp [rep, hk']
  · have hEq : transversalMatrix ΦP ΦM f (fun k => rep π (g' k).1)
        (fun k => Sum.elim (fun _ => none) some (g' k).1)
        = ((fromCols ΦP ΦM).submatrix id
            (Subtype.val : {x // x ∈ sigmaStar R Gr c} → n ⊕ σ)).submatrix f g' := by
      ext i k
      simp only [transversalMatrix, Matrix.of_apply, Matrix.submatrix_apply, id]
      rcases hcol : (g' k).1 with j | p' <;> simp [rep]
    rw [hEq]
    exact hdet

/-- **Lemma 2 + Lemma 1 (a) with `d = 1` (Theorem R+), counting form on the nonzero scales.**
Requirement system with target rank `r` and a saturating matching: at most
`r * (|F|-1)^(|σ|-1)` of the `(|F|-1)^|σ|` scale vectors with all coordinates nonzero give a pad
matrix `T G(s)` of rank `< r`; i.e. `Pr_s[rank(T G(s)) < r] ≤ r/(|F|-1)`. -/
theorem matching_card_rank_lt_le [Fintype F] [DecidableEq F]
    (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) (R : Finset n)
    (Gr : Finset (Finset (n ⊕ σ))) {r : ℕ} (hreq : IsReqSystem (fromCols ΦP ΦM) R Gr r)
    (c : Finset (n ⊕ σ) → n ⊕ σ) (hc : IsSatMatching π R Gr c) :
    ((Fintype.piFinset fun _ : σ => (univ : Finset F).erase 0).filter
        fun θ => ((padMatrix ΦP ΦM π).map (eval θ)).rank < r).card
      ≤ r * (Fintype.card F - 1) ^ (Fintype.card σ - 1) := by
  obtain ⟨f, g, t, hg, ht, hdet⟩ := lemma2_transversal ΦP ΦM π R Gr hreq c hc
  have h := transversal_card_rank_lt_le ((univ : Finset F).erase 0) ΦP ΦM π f g hg t ht hdet
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h

omit [Fintype m] [Fintype n] in
/-- The minor of Lemma 2 as a polynomial in the scales: nonzero, of total degree at most `r`. -/
theorem lemma2_minor (ΦP : Matrix m n F) (ΦM : Matrix m σ F) (π : σ → n) {r : ℕ}
    (f : Fin r → m) (g : Fin r → n) (t : Fin r → Option σ) (hg : Function.Injective g)
    (ht : ∀ k p, t k = some p → π p = g k) (hdet : (transversalMatrix ΦP ΦM f g t).det ≠ 0) :
    ((padMatrix ΦP ΦM π).submatrix f g).det ≠ 0 ∧
      (((padMatrix ΦP ΦM π).submatrix f g).det).totalDegree ≤ r := by
  refine ⟨transversal_minor_ne_zero ΦP ΦM π f g hg t ht hdet, ?_⟩
  simpa using totalDegree_det_le ((padMatrix ΦP ΦM π).submatrix f g) (fun _ => 1)
    (fun i j => totalDegree_padMatrix_le ΦP ΦM π _ _)

end Lemma2

/-! ## 2. Lemma U: the upper bound and "equality implies (CV)" -/

section LemmaU

variable {K : Type*} [Field K] {α β n n' d : Type*} [Fintype α] [Fintype β] [Fintype n]
  [Fintype n'] [Fintype d]

/-- Extension by zero of a combination of the first block of rows (the nc rows). -/
def extRow (K : Type*) [Field K] (α β : Type*) : (α → K) →ₗ[K] (α ⊕ β → K) where
  toFun μ := Sum.elim μ 0
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

omit [Fintype α] [Fintype β] in
theorem extRow_injective : Function.Injective (extRow K α β) := by
  intro x y h
  ext i
  have := congrFun h (Sum.inl i)
  simpa [extRow] using this

omit [Fintype n] in
theorem extRow_vecMul (A : Matrix (α ⊕ β) n K) (μ : α → K) :
    extRow K α β μ ᵥ* A = μ ᵥ* A.submatrix Sum.inl id := by
  ext j
  simp [extRow, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-- Rank-nullity for the left kernel. -/
theorem finrank_ker_vecMulLinear {ι : Type*} [Fintype ι] (A : Matrix ι n K) :
    A.rank + Module.finrank K (LinearMap.ker A.vecMulLinear) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  rw [Module.finrank_pi] at h
  have hr : Module.finrank K (LinearMap.range A.vecMulLinear) = A.rank := by
    rw [← Matrix.rank_transpose A, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_transpose]
  rw [hr] at h
  exact h

/-- Core of Lemma U.  `A` has rows `α ⊕ β`; `B` is any matrix on the rows `α` whose left kernel,
extended by zero, lies in the left kernel of `A`; `lam` is a left-kernel vector of `A` with a
nonzero coefficient on some row of `β`.  Then the left kernel of `A` contains
`ext (leftker B) ⊕ K lam`, and the two have dimension `|α| - rank B + 1` and
`|α| + |β| - rank A`. -/
theorem leftker_core (A : Matrix (α ⊕ β) n K) (B : Matrix α n' K)
    (hAB : ∀ μ : α → K, μ ᵥ* B = 0 → extRow K α β μ ᵥ* A = 0)
    (lam : α ⊕ β → K) (hlam : lam ᵥ* A = 0) (b0 : β) (hb0 : lam (Sum.inr b0) ≠ 0) :
    A.rank + 1 ≤ B.rank + Fintype.card β ∧
      (A.rank + 1 = B.rank + Fintype.card β →
        ∀ v : α ⊕ β → K, v ᵥ* A = 0 → ∃ (μ : α → K) (c : K), μ ᵥ* B = 0 ∧
          v = extRow K α β μ + c • lam) := by
  classical
  set L : Submodule K (α ⊕ β → K) := LinearMap.ker A.vecMulLinear with hL
  set N1 : Submodule K (α ⊕ β → K) := (LinearMap.ker B.vecMulLinear).map (extRow K α β) with hN1
  set N : Submodule K (α ⊕ β → K) := N1 ⊔ Submodule.span K {lam} with hN
  have hlamL : lam ∈ L := by simpa [hL, LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hlam
  have hN1L : N1 ≤ L := by
    rintro _ ⟨μ, hμ, rfl⟩
    have hμ' : μ ᵥ* B = 0 := by
      simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hμ
    simpa [hL, LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hAB μ hμ'
  have hNL : N ≤ L := sup_le hN1L (by
    rw [Submodule.span_singleton_le_iff_mem]; exact hlamL)
  have hlamN1 : lam ∉ N1 := by
    rintro ⟨μ, -, hμ⟩
    apply hb0
    rw [← hμ]
    simp [extRow]
  have hlt : N1 < N := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    apply hlamN1
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self lam)
  have hf1 : Module.finrank K N1 = Module.finrank K (LinearMap.ker B.vecMulLinear) :=
    (Submodule.equivMapOfInjective (extRow K α β) extRow_injective
      (LinearMap.ker B.vecMulLinear)).finrank_eq.symm
  have hfN : Module.finrank K N1 < Module.finrank K N := Submodule.finrank_lt_finrank_of_lt hlt
  have hfNL : Module.finrank K N ≤ Module.finrank K L := Submodule.finrank_mono hNL
  have hA := finrank_ker_vecMulLinear A
  have hB := finrank_ker_vecMulLinear B
  rw [Fintype.card_sum] at hA
  rw [← hL] at hA
  constructor
  · omega
  · intro heq v hv
    have hfin : Module.finrank K N = Module.finrank K L := by omega
    have hNeq : N = L := Submodule.eq_of_le_of_finrank_eq hNL hfin
    have hvL : v ∈ L := by simpa [hL, LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hv
    rw [← hNeq, hN, Submodule.mem_sup] at hvL
    obtain ⟨y, hy, z, hz, hyz⟩ := hvL
    obtain ⟨μ, hμ, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨μ, c, ?_, hyz.symm⟩
    simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hμ

/-- **Lemma U (1), first inequality.**  If the view pad matrix `P = V G` (rows `α ⊕ β`: the nc
rows and the `b = |β|` coefficient rows) has a left-kernel vector with a nonzero coefficient on a
coefficient row (the claim relation), then `rank P + 1 ≤ rank (nc rows of P) + b`, i.e.
`rank(V G) ≤ rank(V_nc G) + (b - 1)`. -/
theorem rank_add_one_le (P : Matrix (α ⊕ β) n K) (lam : α ⊕ β → K) (hlam : lam ᵥ* P = 0)
    (b0 : β) (hb0 : lam (Sum.inr b0) ≠ 0) :
    P.rank + 1 ≤ (P.submatrix Sum.inl id).rank + Fintype.card β :=
  (leftker_core P (P.submatrix Sum.inl id)
    (fun μ hμ => by rw [extRow_vecMul]; exact hμ) lam hlam b0 hb0).1

/-- Row form of the clear-view condition for a view with pad matrix `P = V G` and data matrix
`D = V ι`: every combination of view rows that vanishes on the pads has data part proportional to
the claim vector `q`. -/
def RowCV {ι : Type*} [Fintype ι] (P : Matrix ι n K) (D : Matrix ι d K) (q : d → K) : Prop :=
  ∀ v : ι → K, v ᵥ* P = 0 → ∃ c : K, v ᵥ* D = c • q

/-- `rank_M(nc)`: the rank of the nc rows on the span `M` of honest messages, i.e. of the matrix
`[V_nc G | V_nc ι]`. -/
noncomputable def rankM (P : Matrix (α ⊕ β) n K) (D : Matrix (α ⊕ β) d K) : ℕ :=
  ((fromCols P D).submatrix Sum.inl id).rank

/-- **Lemma U (1).**  `rank(V G) + 1 ≤ rank_M(nc) + b`. -/
theorem lemmaU_rank_le (P : Matrix (α ⊕ β) n K) (D : Matrix (α ⊕ β) d K)
    (lam : α ⊕ β → K) (hlam : lam ᵥ* P = 0) (b0 : β) (hb0 : lam (Sum.inr b0) ≠ 0) :
    P.rank + 1 ≤ rankM P D + Fintype.card β := by
  refine (leftker_core P ((fromCols P D).submatrix Sum.inl id) ?_ lam hlam b0 hb0).1
  intro μ hμ
  rw [← extRow_vecMul, Matrix.vecMul_fromCols] at hμ
  ext j
  have := congrFun hμ (Sum.inl j)
  simpa using this

/-- **Lemma U (2).**  Claim relation: `lam P = 0`, `lam D = c_ext • q`, `lam` has a nonzero
coefficient on a coefficient row.  If `rank(V G) + 1 = rank_M(nc) + b` then (CV) holds in row
form. -/
theorem lemmaU_rowCV (P : Matrix (α ⊕ β) n K) (D : Matrix (α ⊕ β) d K) (q : d → K)
    (lam : α ⊕ β → K) (hlam : lam ᵥ* P = 0) (cext : K) (hlamD : lam ᵥ* D = cext • q)
    (b0 : β) (hb0 : lam (Sum.inr b0) ≠ 0)
    (heq : P.rank + 1 = rankM P D + Fintype.card β) : RowCV P D q := by
  have hAB : ∀ μ : α → K, μ ᵥ* (fromCols P D).submatrix Sum.inl id = 0 →
      extRow K α β μ ᵥ* P = 0 ∧ extRow K α β μ ᵥ* D = 0 := by
    intro μ hμ
    rw [← extRow_vecMul, Matrix.vecMul_fromCols] at hμ
    constructor
    · ext j
      have := congrFun hμ (Sum.inl j)
      simpa using this
    · ext j
      have := congrFun hμ (Sum.inr j)
      simpa using this
  have core := (leftker_core P ((fromCols P D).submatrix Sum.inl id)
    (fun μ hμ => (hAB μ hμ).1) lam hlam b0 hb0).2 heq
  intro v hv
  obtain ⟨μ, c, hμ, rfl⟩ := core v hv
  refine ⟨c * cext, ?_⟩
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, (hAB μ hμ).2, hlamD, zero_add, smul_smul]

omit [Fintype α] [Fintype β] in
/-- `rank_M(nc) ≤ rank_U(nc)`: if the nc rows of `[V G | V ι]` factor through the coordinates
`u` of `U` (`= ncU * E`, `E = [G | ι]` restricted to `U`), their rank is at most the rank of
`ncU`. -/
theorem rankM_le_rankU {u : Type*} [Fintype u] (P : Matrix (α ⊕ β) n K)
    (D : Matrix (α ⊕ β) d K) (ncU : Matrix α u K) (E : Matrix u (n ⊕ d) K)
    (hfac : (fromCols P D).submatrix Sum.inl id = ncU * E) : rankM P D ≤ ncU.rank := by
  unfold rankM
  rw [hfac]
  exact Matrix.rank_mul_le_left _ _

/-- **Lemma U, as used by the rank statement.**  With the claim relation and the factorisation
through `U`: `rank(V G) + 1 ≤ rank_U(nc) + b` always, and equality implies (CV) in row form. -/
theorem lemmaU {u : Type*} [Fintype u] (P : Matrix (α ⊕ β) n K) (D : Matrix (α ⊕ β) d K)
    (q : d → K) (ncU : Matrix α u K) (E : Matrix u (n ⊕ d) K)
    (hfac : (fromCols P D).submatrix Sum.inl id = ncU * E)
    (lam : α ⊕ β → K) (hlam : lam ᵥ* P = 0) (cext : K) (hlamD : lam ᵥ* D = cext • q)
    (b0 : β) (hb0 : lam (Sum.inr b0) ≠ 0) :
    P.rank + 1 ≤ ncU.rank + Fintype.card β ∧
      (P.rank + 1 = ncU.rank + Fintype.card β → RowCV P D q) := by
  have h1 := lemmaU_rank_le P D lam hlam b0 hb0
  have h2 := rankM_le_rankU P D ncU E hfac
  refine ⟨by omega, fun heq => ?_⟩
  exact lemmaU_rowCV P D q lam hlam cext hlamD b0 hb0 (by omega)

/-- **Row form implies the compensation form.**  For the view `y ↦ y` on `Y = ι → K` with pads
entering through `P` and data through `D` (this is general: `ClearView.CV V G ι q` only involves
`V ∘ G` and `V ∘ ι`), `RowCV P D q` implies `ClearView.CV`, the condition under which
`ClearView.CV.card_fibre_eq` gives identical view distributions for data with equal claim. -/
theorem rowCV_imp_CV {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι n K)
    (D : Matrix ι d K) (q : d → K) (h : RowCV P D q) :
    ClearView.CV (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) P.mulVecLin D.mulVecLin
      ((LinearMap.proj (R := K) (φ := fun _ : Unit => K) ()).comp
        (Matrix.mulVecLin (Matrix.of fun (_ : Unit) j => q j))) := by
  classical
  intro δ hδ
  have hq : q ⬝ᵥ δ = 0 := by
    simpa [Matrix.mulVec, dotProduct] using hδ
  by_contra hne
  have hnot : D.mulVecLin δ ∉ LinearMap.range P.mulVecLin := by
    rintro ⟨ρ, hρ⟩
    exact hne ⟨ρ, by simpa using hρ.symm⟩
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hnot
  let v : ι → K := fun i => f (Pi.single i 1)
  have hfv : ∀ y : ι → K, f y = v ⬝ᵥ y := by
    intro y
    have hs : ∀ i : ι, (fun j => if i = j then (1 : K) else 0) = Pi.single i 1 := by
      intro i; ext j; simp [Pi.single_apply, eq_comm]
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    simp only [hs]
    simp [v, dotProduct, mul_comm]
  have hvP : v ᵥ* P = 0 := by
    ext j
    have h0 : f (P *ᵥ Pi.single j 1) = 0 := hle ⟨Pi.single j 1, rfl⟩
    rw [Matrix.mulVec_single_one, hfv] at h0
    simpa [Matrix.vecMul, dotProduct] using h0
  obtain ⟨c, hc⟩ := h v hvP
  apply hf
  rw [hfv, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hc]
  simp [hq]

end LemmaU

/-! ## 3. The experiment and the composition -/

section Prob

variable {Ω : Type*} [Fintype Ω] {F : Type*} [DecidableEq F] {σ : Type*} [Fintype σ]
  [DecidableEq σ]

open Classical in
/-- Probability of the event `A` in the experiment: `ω` has weight `w ω` (an arbitrary law on the
finite set `Ω`: pad selection, positions, challenges, jointly) and, independently, the scale
vector `θ` is uniform on the grid `S^σ`. -/
noncomputable def prob (w : Ω → ℝ) (S : Finset F) (A : Ω → (σ → F) → Prop) : ℝ :=
  ∑ ω, w ω * ((((Fintype.piFinset fun _ : σ => S).filter (A ω)).card : ℝ)
    / (S.card : ℝ) ^ Fintype.card σ)

omit [DecidableEq F] in
theorem prob_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Finset F) (A B : Ω → (σ → F) → Prop)
    (h : ∀ ω θ, θ ∈ Fintype.piFinset (fun _ : σ => S) → A ω θ → B ω θ) :
    prob w S A ≤ prob w S B := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun θ hθ => by
    simp only [Finset.mem_filter] at hθ ⊢
    exact ⟨hθ.1, h ω θ hθ.1 hθ.2⟩)

theorem prob_or_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Finset F) (A B : Ω → (σ → F) → Prop) :
    prob w S (fun ω θ => A ω θ ∨ B ω θ) ≤ prob w S A + prob w S B := by
  classical
  simp only [prob]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← mul_add, ← add_div]
  refine mul_le_mul_of_nonneg_left ?_ (hw ω)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcard : ((Fintype.piFinset fun _ : σ => S).filter fun θ => A ω θ ∨ B ω θ).card
      ≤ ((Fintype.piFinset fun _ : σ => S).filter (A ω)).card
        + ((Fintype.piFinset fun _ : σ => S).filter (B ω)).card := by
    rw [Finset.filter_or]
    exact Finset.card_union_le _ _
  exact_mod_cast hcard

omit [DecidableEq F] in
/-- An event that does not depend on the scales has the probability of its `ω`-marginal. -/
theorem prob_const (w : Ω → ℝ) (S : Finset F) (hS : 0 < S.card) (E : Ω → Prop)
    [DecidablePred E] :
    prob w S (fun ω (_ : σ → F) => E ω) = ∑ ω ∈ univ.filter E, w ω := by
  classical
  simp only [prob]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω
  · have hc : ((Fintype.piFinset fun _ : σ => S).filter fun _ => E ω).card
        = S.card ^ Fintype.card σ := by
      rw [Finset.filter_true_of_mem (fun _ _ => hE), Fintype.card_piFinset]
      simp
    have hpos : (0 : ℝ) < (S.card : ℝ) ^ Fintype.card σ := by positivity
    rw [hc]
    simp only [hE, ↓reduceIte]
    push_cast
    rw [div_self hpos.ne', mul_one]
  · rw [Finset.filter_false_of_mem (fun _ _ => hE)]
    simp [hE]

omit [DecidableEq F] in
open Classical in
/-- Fubini step: if for every `ω` at most `k * |S|^(|σ|-1)` scale vectors of the grid are bad,
the probability of the bad event is at most `k/|S|`. -/
theorem prob_slice_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω ≤ 1) (S : Finset F)
    (hS : 0 < S.card) (hσ : 0 < Fintype.card σ) (A : Ω → (σ → F) → Prop) (k : ℕ)
    (h : ∀ ω, ((Fintype.piFinset fun _ : σ => S).filter (A ω)).card
      ≤ k * S.card ^ (Fintype.card σ - 1)) :
    prob w S A ≤ (k : ℝ) / S.card := by
  classical
  unfold prob
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hterm : ∀ ω, w ω * ((((Fintype.piFinset fun _ : σ => S).filter (A ω)).card : ℝ)
      / (S.card : ℝ) ^ Fintype.card σ) ≤ w ω * ((k : ℝ) / S.card) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (hw ω)
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card σ = j + 1 := ⟨Fintype.card σ - 1, by omega⟩
    have h' := h ω
    rw [hj, Nat.add_sub_cancel] at h'
    rw [hj, pow_succ, div_le_div_iff₀ (by positivity) hSpos]
    have hc : (((Fintype.piFinset fun _ : σ => S).filter (A ω)).card : ℝ)
        ≤ (k : ℝ) * (S.card : ℝ) ^ j := by exact_mod_cast h'
    calc (((Fintype.piFinset fun _ : σ => S).filter (A ω)).card : ℝ) * (S.card : ℝ)
        ≤ ((k : ℝ) * (S.card : ℝ) ^ j) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc hSpos.le
      _ = (k : ℝ) * ((S.card : ℝ) ^ j * (S.card : ℝ)) := by ring
  calc ∑ ω, w ω * ((((Fintype.piFinset fun _ : σ => S).filter (A ω)).card : ℝ)
        / (S.card : ℝ) ^ Fintype.card σ)
      ≤ ∑ ω, w ω * ((k : ℝ) / S.card) := Finset.sum_le_sum fun ω _ => hterm ω
    _ = (∑ ω, w ω) * ((k : ℝ) / S.card) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((k : ℝ) / S.card) := mul_le_mul_of_nonneg_right hw1 (by positivity)
    _ = (k : ℝ) / S.card := one_mul _

end Prob

section Composition

variable {Ω : Type*} [Fintype Ω] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {α β d u : Type*} [Fintype α] [Fintype β] [Fintype d] [Fintype u]

/-- **The composition (logical skeleton of Corollaries P / P16 / P17 and of Theorem S / U).**

Experiment: `ω : Ω` (pad selection, positions, challenges, anything else that is public) has an
arbitrary law `w`; independently the scales `θ` are uniform on `(F \ {0})^σ`.

Objects, all functions of `ω` (and of `θ` where indicated):
* `π ω` the pad selection; `ΦP ω`, `ΦM ω` the coefficients on the pads and on the mixed positions
  of generators of the scale-free space `T`, so that `T G(θ)` is `padMatrix` evaluated at `θ`;
* `Pd ω θ = V_q G` and `Dt ω θ = V_q ι`, with rows `α ⊕ β` (`α`: nc rows, `β`: coefficient rows);
* `ncU ω` the nc rows on the coordinates of `U`, `E ω θ` the map `[G | ι]` into `F^U`;
* `lam ω θ` the claim relation; `(R ω, Gr ω)` the requirement system;
* bad events `Ech`, `Em` (functions of `ω` only) and `Ed`.

Conclusion: outside probability `p_ch + p_m + k/(|F|-1) + p_d`, both
`rank(V G) + 1 = rank_U(nc) + |β|` and (CV) in row form hold. -/
theorem eps_cv_le
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω ≤ 1)
    (hF2 : 2 ≤ Fintype.card F) (hσ : 0 < Fintype.card σ)
    (π : Ω → σ → n) (ΦP : Ω → Matrix m n F) (ΦM : Ω → Matrix m σ F)
    (R : Ω → Finset n) (Gr : Ω → Finset (Finset (n ⊕ σ)))
    (Pd : Ω → (σ → F) → Matrix (α ⊕ β) n F) (Dt : Ω → (σ → F) → Matrix (α ⊕ β) d F)
    (q : d → F) (ncU : Ω → Matrix α u F) (E : Ω → (σ → F) → Matrix u (n ⊕ d) F)
    (lam : Ω → (σ → F) → α ⊕ β → F) (cext : Ω → (σ → F) → F)
    (Ech Em : Ω → Prop) (Ed : Ω → (σ → F) → Prop) (k : ℕ) (pch pm pd : ℝ)
    -- structure of the view (S1: nc rows factor through F^U; S2: the claim relation)
    (hfac : ∀ ω θ, (fromCols (Pd ω θ) (Dt ω θ)).submatrix Sum.inl id = ncU ω * E ω θ)
    (hclaim : ∀ ω θ, lam ω θ ᵥ* Pd ω θ = 0 ∧ lam ω θ ᵥ* Dt ω θ = cext ω θ • q ∧
      ∃ b0 : β, lam ω θ (Sum.inr b0) ≠ 0)
    -- H_F (Theorem F / system (W)): a requirement system outside the challenge event
    (hF : ∀ ω, ¬ Ech ω →
      IsReqSystem (fromCols (ΦP ω) (ΦM ω)) (R ω) (Gr ω) (fromCols (ΦP ω) (ΦM ω)).rank)
    -- H_51 (Lemma 5.1 / H51): rank_U(T) ≥ rank_U(nc) + (|β| - 1) outside the challenge event
    (h51 : ∀ ω, ¬ Ech ω →
      (ncU ω).rank + Fintype.card β ≤ (fromCols (ΦP ω) (ΦM ω)).rank + 1)
    -- H_P (Theorem P): a saturating matching outside the mixer event
    (hP : ∀ ω, ¬ Em ω → ∃ c, IsSatMatching (π ω) (R ω) (Gr ω) c)
    -- H_C (Proposition C): rank(V G) ≥ rank(T G) outside the event E_d
    (hC : ∀ ω θ, (∀ p, θ p ≠ 0) → ¬ Ed ω θ →
      ((padMatrix (ΦP ω) (ΦM ω) (π ω)).map (eval θ)).rank ≤ (Pd ω θ).rank)
    -- k bounds the rank of T on U (the number of generators of T does)
    (hk : ∀ ω, (fromCols (ΦP ω) (ΦM ω)).rank ≤ k)
    -- the probabilities of the three bad events
    (hpch : prob w ((univ : Finset F).erase 0) (fun ω (_ : σ → F) => Ech ω) ≤ pch)
    (hpm : prob w ((univ : Finset F).erase 0) (fun ω (_ : σ → F) => Em ω) ≤ pm)
    (hpd : prob w ((univ : Finset F).erase 0) Ed ≤ pd) :
    prob w ((univ : Finset F).erase 0)
        (fun ω θ => (Pd ω θ).rank + 1 ≠ (ncU ω).rank + Fintype.card β
          ∨ ¬ RowCV (Pd ω θ) (Dt ω θ) q)
      ≤ pch + pm + (k : ℝ) / ((Fintype.card F : ℝ) - 1) + pd := by
  classical
  set S : Finset F := (univ : Finset F).erase 0 with hSdef
  have hScard : S.card = Fintype.card F - 1 := by
    rw [hSdef, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hSpos : 0 < S.card := by omega
  -- the scale event: T G(θ) has rank below r_T(U), on the good ω
  let Es : Ω → (σ → F) → Prop := fun ω θ => ¬ Ech ω ∧ ¬ Em ω ∧
    ((padMatrix (ΦP ω) (ΦM ω) (π ω)).map (eval θ)).rank < (fromCols (ΦP ω) (ΦM ω)).rank
  have hEs : prob w S Es ≤ (k : ℝ) / S.card := by
    refine prob_slice_le w hw hw1 S hSpos hσ Es k fun ω => ?_
    by_cases hgood : ¬ Ech ω ∧ ¬ Em ω
    · obtain ⟨c, hc⟩ := hP ω hgood.2
      have hcount := matching_card_rank_lt_le (ΦP ω) (ΦM ω) (π ω) (R ω) (Gr ω)
        (hF ω hgood.1) c hc
      rw [← hScard] at hcount
      refine (Finset.card_le_card ?_).trans (hcount.trans (Nat.mul_le_mul_right _ (hk ω)))
      intro θ hθ
      simp only [Finset.mem_filter, Es] at hθ ⊢
      exact ⟨hθ.1, hθ.2.2.2⟩
    · refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro θ hθ
      simp only [Finset.mem_filter] at hθ
      exact absurd ⟨hθ.2.1, hθ.2.2.1⟩ hgood
  have hmain : prob w S (fun ω θ => (Pd ω θ).rank + 1 ≠ (ncU ω).rank + Fintype.card β
        ∨ ¬ RowCV (Pd ω θ) (Dt ω θ) q)
      ≤ prob w S (fun ω θ => ((Ech ω ∨ Em ω) ∨ Es ω θ) ∨ Ed ω θ) := by
    refine prob_mono w hw S _ _ fun ω θ hθ hbad => ?_
    by_contra hnot
    simp only [not_or] at hnot
    obtain ⟨⟨⟨hch, hm⟩, hs⟩, hd⟩ := hnot
    have hθ0 : ∀ p, θ p ≠ 0 := by
      intro p
      have := (Fintype.mem_piFinset.mp hθ) p
      simpa [hSdef] using this
    have h1 : (fromCols (ΦP ω) (ΦM ω)).rank
        ≤ ((padMatrix (ΦP ω) (ΦM ω) (π ω)).map (eval θ)).rank := by
      by_contra hlt
      exact hs ⟨hch, hm, not_le.mp hlt⟩
    have h2 := hC ω θ hθ0 hd
    have h3 := h51 ω hch
    obtain ⟨hl1, hl2, b0, hb0⟩ := hclaim ω θ
    have hU := lemmaU (Pd ω θ) (Dt ω θ) q (ncU ω) (E ω θ) (hfac ω θ) (lam ω θ) hl1
      (cext ω θ) hl2 b0 hb0
    have heq : (Pd ω θ).rank + 1 = (ncU ω).rank + Fintype.card β := by
      have := hU.1
      omega
    rcases hbad with hne | hcv
    · exact hne heq
    · exact hcv (hU.2 heq)
  have hunion : prob w S (fun ω θ => ((Ech ω ∨ Em ω) ∨ Es ω θ) ∨ Ed ω θ)
      ≤ pch + pm + (k : ℝ) / S.card + pd := by
    have a1 := prob_or_le w hw S (fun ω θ => (Ech ω ∨ Em ω) ∨ Es ω θ) Ed
    have a2 := prob_or_le w hw S (fun ω (_ : σ → F) => Ech ω ∨ Em ω) Es
    have a3 := prob_or_le w hw S (fun ω (_ : σ → F) => Ech ω) (fun ω (_ : σ → F) => Em ω)
    linarith
  have hcast : (S.card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [hScard, Nat.cast_sub (by omega)]
    simp
  rw [← hcast]
  exact hmain.trans hunion

/-- **The composition with the constants in the form of the notes.**  `|F| = 2^128`,
`ρ = 1/(2^128 - 1)`.  If the challenge event has probability at most `c_ch ρ`, the event of
Proposition C at most `c_d ρ`, and the mixer event at most `p`, then the rank statement and (CV)
fail with probability at most `(c_ch + k + c_d) ρ + p`. -/
theorem eps_cv_le_rho
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω ≤ 1)
    (hF128 : Fintype.card F = 2 ^ 128) (hσ : 0 < Fintype.card σ)
    (π : Ω → σ → n) (ΦP : Ω → Matrix m n F) (ΦM : Ω → Matrix m σ F)
    (R : Ω → Finset n) (Gr : Ω → Finset (Finset (n ⊕ σ)))
    (Pd : Ω → (σ → F) → Matrix (α ⊕ β) n F) (Dt : Ω → (σ → F) → Matrix (α ⊕ β) d F)
    (q : d → F) (ncU : Ω → Matrix α u F) (E : Ω → (σ → F) → Matrix u (n ⊕ d) F)
    (lam : Ω → (σ → F) → α ⊕ β → F) (cext : Ω → (σ → F) → F)
    (Ech Em : Ω → Prop) (Ed : Ω → (σ → F) → Prop) (k cch cd : ℕ) (p : ℝ)
    (hfac : ∀ ω θ, (fromCols (Pd ω θ) (Dt ω θ)).submatrix Sum.inl id = ncU ω * E ω θ)
    (hclaim : ∀ ω θ, lam ω θ ᵥ* Pd ω θ = 0 ∧ lam ω θ ᵥ* Dt ω θ = cext ω θ • q ∧
      ∃ b0 : β, lam ω θ (Sum.inr b0) ≠ 0)
    (hF : ∀ ω, ¬ Ech ω →
      IsReqSystem (fromCols (ΦP ω) (ΦM ω)) (R ω) (Gr ω) (fromCols (ΦP ω) (ΦM ω)).rank)
    (h51 : ∀ ω, ¬ Ech ω →
      (ncU ω).rank + Fintype.card β ≤ (fromCols (ΦP ω) (ΦM ω)).rank + 1)
    (hP : ∀ ω, ¬ Em ω → ∃ c, IsSatMatching (π ω) (R ω) (Gr ω) c)
    (hC : ∀ ω θ, (∀ p, θ p ≠ 0) → ¬ Ed ω θ →
      ((padMatrix (ΦP ω) (ΦM ω) (π ω)).map (eval θ)).rank ≤ (Pd ω θ).rank)
    (hk : ∀ ω, (fromCols (ΦP ω) (ΦM ω)).rank ≤ k)
    (hpch : prob w ((univ : Finset F).erase 0) (fun ω (_ : σ → F) => Ech ω)
      ≤ (cch : ℝ) / (2 ^ 128 - 1))
    (hpm : prob w ((univ : Finset F).erase 0) (fun ω (_ : σ → F) => Em ω) ≤ p)
    (hpd : prob w ((univ : Finset F).erase 0) Ed ≤ (cd : ℝ) / (2 ^ 128 - 1)) :
    prob w ((univ : Finset F).erase 0)
        (fun ω θ => (Pd ω θ).rank + 1 ≠ (ncU ω).rank + Fintype.card β
          ∨ ¬ RowCV (Pd ω θ) (Dt ω θ) q)
      ≤ ((cch + k + cd : ℕ) : ℝ) / (2 ^ 128 - 1) + p := by
  have hF2 : 2 ≤ Fintype.card F := by
    rw [hF128]
    exact (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have h := eps_cv_le w hw hw1 hF2 hσ π ΦP ΦM R Gr Pd Dt q ncU E lam cext Ech Em Ed k
    _ _ _ hfac hclaim hF h51 hP hC hk hpch hpm hpd
  have hcard : (Fintype.card F : ℝ) = 2 ^ 128 := by rw [hF128]; norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end Composition

/-! ## 4. Arithmetic of the eight headline numbers

`ρ = 1/(2^128 - 1)`.  Each statement: for any `p` (the matching term `(1 + 2^-36) p_priv`) below
the stated power of two, `c ρ + p ≤ 2^(-t/100)` (a real power), where `c` is the sum of the
degree constants.  The constants `c` and the bounds on `p_priv` are INPUTS taken from the notes;
`p_priv` (a sum over about 10^8 index triples) is not computed here. -/

section Numbers

set_option exponentiation.threshold 20000

/-- If `x ≥ 0` and `x^100 ≤ 2^-t` then `x ≤ 2^(-t/100)` (real exponent). -/
theorem le_rpow_of_pow_hundred_le (x : ℝ) (hx : 0 ≤ x) (t : ℕ)
    (h : x ^ 100 ≤ 1 / 2 ^ t) : x ≤ (2 : ℝ) ^ (-(t : ℝ) / 100) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hy : (0 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℝ) / 100) := (Real.rpow_pos_of_pos h2 _).le
  have hpow : ((2 : ℝ) ^ (-(t : ℝ) / 100)) ^ 100 = 1 / 2 ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    have : -(t : ℝ) / 100 * ((100 : ℕ) : ℝ) = -(t : ℝ) := by push_cast; ring
    rw [this, Real.rpow_neg h2.le, Real.rpow_natCast, one_div]
  have h100 : (100 : ℕ) ≠ 0 := by decide
  exact (pow_le_pow_iff_left₀ hx hy h100).mp (by rw [hpow]; exact h)

/-- `c/(Q-1) + p ≤ (c+1)/Q` when `2(c+1) ≤ Q` and `p ≤ 1/(2Q)`. -/
theorem rho_step (Q c p : ℝ) (hc0 : 0 ≤ c) (hQ : 2 * (c + 1) ≤ Q) (hp : p ≤ 1 / (2 * Q)) :
    c / (Q - 1) + p ≤ (c + 1) / Q := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q - 1 := by linarith
  have h1 : c / (Q - 1) ≤ c / Q + 1 / (2 * Q) := by
    rw [div_add_div _ _ hQ0.ne' (by positivity), div_le_div_iff₀ hQ1 (by positivity)]
    nlinarith [mul_nonneg hQ0.le (by linarith : (0 : ℝ) ≤ Q - 1 - 2 * c)]
  have h3 : (c + 1) / Q = c / Q + 1 / (2 * Q) + 1 / (2 * Q) := by
    field_simp
    ring
  linarith

/-- The common shape: `c/(2^128-1) + p ≤ (c+1)/2^128` when `c < 2^64` and `p ≤ 2^-300`, and then
`(c+1)^100 ≤ 2^(12800 - t)` gives the bound `2^(-t/100)`. -/
theorem headline_core (c t : ℕ) (p : ℝ) (hp : p ≤ 1 / 2 ^ 300)
    (hc : c < 2 ^ 64) (ht : t ≤ 12800) (hpow : (c + 1) ^ 100 ≤ 2 ^ (12800 - t)) :
    (c : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-(t : ℝ) / 100) := by
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hcR : (c : ℝ) + 1 ≤ 2 ^ 64 := by exact_mod_cast hc
  have hQ : 2 * ((c : ℝ) + 1) ≤ 2 ^ 128 := by
    have h65 : (2 : ℝ) * 2 ^ 64 ≤ 2 ^ 128 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    linarith
  have hp' : p ≤ 1 / (2 * (2 : ℝ) ^ 128) := by
    rw [← pow_succ']
    exact hp.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num)))
  have hstep := rho_step ((2 : ℝ) ^ 128) c p hc0 hQ hp'
  refine hstep.trans (le_rpow_of_pow_hundred_le _ (by positivity) t ?_)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hN : (c + 1) ^ 100 * 2 ^ t ≤ (2 ^ 128) ^ 100 := by
    calc (c + 1) ^ 100 * 2 ^ t ≤ 2 ^ (12800 - t) * 2 ^ t := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ 12800 := by rw [← pow_add, Nat.sub_add_cancel ht]
      _ = (2 ^ 128) ^ 100 := by rw [← pow_mul]
  exact_mod_cast hN

/-- `2^-a ≤ 2^-300` for `a ≥ 300`. -/
theorem tail_le (p : ℝ) (a : ℕ) (ha : 300 ≤ a) (hp : p ≤ 1 / 2 ^ a) : p ≤ 1 / 2 ^ 300 :=
  hp.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two ha))

/-- Sums of the degree constants: `c_P + k + 13` with `k = 1,437` (N = 2^16) or `1,953`
(N = 2^17); `7,469 + c_T` at N = 2^13. -/
theorem headline_constants :
    28769 + 1437 + 13 = 30219 ∧ 27089 + 1437 + 13 = 28539 ∧ 18929 + 1437 + 13 = 20379 ∧
    14069 + 1437 + 13 = 15519 ∧ 41793 + 1953 + 13 = 43759 ∧ 27093 + 1953 + 13 = 29059 ∧
    20553 + 1953 + 13 = 22519 ∧ 7469 + 132780 = 140249 := by norm_num

/-- N = 2^16, 30,916 data words: `30,219 ρ + p ≤ 2^-113.11`. -/
theorem headline_30916 (p : ℝ) (hp : p ≤ 1 / 2 ^ 311) :
    ((30219 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11311 : ℕ) : ℝ) / 100) :=
  headline_core 30219 11311 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^16, 34,525 data words: `28,539 ρ + p ≤ 2^-113.19`. -/
theorem headline_34525 (p : ℝ) (hp : p ≤ 1 / 2 ^ 311) :
    ((28539 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11319 : ℕ) : ℝ) / 100) :=
  headline_core 28539 11319 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^16, 51,931 data words: `20,379 ρ + p ≤ 2^-113.68`. -/
theorem headline_51931 (p : ℝ) (hp : p ≤ 1 / 2 ^ 311) :
    ((20379 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11368 : ℕ) : ℝ) / 100) :=
  headline_core 20379 11368 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^16, 62,280 data words: `15,519 ρ + p ≤ 2^-114.07`. -/
theorem headline_62280 (p : ℝ) (hp : p ≤ 1 / 2 ^ 311) :
    ((15519 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11407 : ℕ) : ℝ) / 100) :=
  headline_core 15519 11407 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^17, 69,332 data words: `43,759 ρ + p ≤ 2^-112.58`. -/
theorem headline_69332 (p : ℝ) (hp : p ≤ 1 / 2 ^ 310) :
    ((43759 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11258 : ℕ) : ℝ) / 100) :=
  headline_core 43759 11258 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^17, 100,656 data words: `29,059 ρ + p ≤ 2^-113.17`. -/
theorem headline_100656 (p : ℝ) (hp : p ≤ 1 / 2 ^ 310) :
    ((29059 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11317 : ℕ) : ℝ) / 100) :=
  headline_core 29059 11317 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^17, 114,581 data words: `22,519 ρ + p ≤ 2^-113.54`. -/
theorem headline_114581 (p : ℝ) (hp : p ≤ 1 / 2 ^ 310) :
    ((22519 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11354 : ℕ) : ℝ) / 100) :=
  headline_core 22519 11354 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- N = 2^13, 3,692 data words (CONDITIONAL on H51 in the notes): `140,249 ρ + p ≤ 2^-110.90`. -/
theorem headline_3692 (p : ℝ) (hp : p ≤ 1 / 2 ^ 319) :
    ((140249 : ℕ) : ℝ) / (2 ^ 128 - 1) + p ≤ (2 : ℝ) ^ (-((11090 : ℕ) : ℝ) / 100) :=
  headline_core 140249 11090 p (tail_le p _ (by norm_num) hp) (by norm_num) (by norm_num)
    (by norm_num)

/-- All eight are below `2^-110.9`, the seven of N = 2^16 / 2^17 below `2^-112.5`:
`43,760^2 ≤ 2^31` is the worst case (`(c+1)/2^128 ≤ 2^-112.5`). -/
theorem headline_worst : (43759 + 1) ^ 2 ≤ 2 ^ 31 ∧ (140249 + 1) ^ 10 ≤ 2 ^ 171 := by norm_num

end Numbers

end RuleP
end HinokiZK

#print axioms HinokiZK.RuleP.lemma2_transversal
#print axioms HinokiZK.RuleP.matching_card_rank_lt_le
#print axioms HinokiZK.RuleP.lemmaU
#print axioms HinokiZK.RuleP.rowCV_imp_CV
#print axioms HinokiZK.RuleP.eps_cv_le
#print axioms HinokiZK.RuleP.eps_cv_le_rho
#print axioms HinokiZK.RuleP.headline_30916
#print axioms HinokiZK.RuleP.headline_3692
