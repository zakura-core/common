/-
# HinokiZK.Coset — linear algebra behind the "row condition" (synthesis lemmas L1, L2, L3, L4)

Reference: `synthesis.md`, section 5.1 ("Linear algebra"), lemmas L1-L4, and section 2 (row classes H/S/B).

## Setting

`F` is a finite field.  `E` is the (finite) space of prover pads `r`; in L1 `r` is uniform on `E`, so
all probabilities are ratios of cardinalities of subsets of `E`.  `V : E →ₗ[F] W` is the pad part of
the clear view, `A : E →ₗ[F] K` the pad part of one unopened Merkle row (in the notes: `V G` and
`R_x G`).  The spaces `W`, `K` are arbitrary `F`-vector spaces (in the application `Fin s → F`,
`Fin k → F`).  Affine shifts by the data are absorbed in the targets `c`, `σ`, which are arbitrary.

`excess V A := finrank (range (V.prod A)) - finrank (range V)` is the number `d` (`d_x`) of the notes.

## What is proved here (all machine-checked, no `sorry`, no extra axioms)

* **L1** (conditional law, counting form)
  * `card_fiber_eq_zero_or`      : `#{r | V r = c ∧ A r = σ}` is `0` or `|ker (V × A)|`;
  * `card_fiber_of_mem`          : it is `|ker (V × A)|` as soon as the fiber is nonempty;
  * `card_view_fiber`            : if `c ∈ range V`, `#{r | V r = c} = |ker (V × A)| * |F|^d`;
  * `card_ker_eq`                : `|ker V| = |ker (V × A)| * |F|^d`;
  * `card_fiber_mul_le`          : `#{r | V r = c ∧ A r = σ} * |F|^d ≤ #{r | V r = c}` for all `c, σ`
                                   (this is `Pr[A r = σ | V r = c] ≤ |F|^(-d)` with denominators cleared);
  * `card_fiber_mul_eq`          : equality when the joint fiber is nonempty ("equality on a coset");
  * `card_reachable`             : if `c ∈ range V`, exactly `|F|^d` values `σ` are compatible with
                                   `c`; together with the previous items the conditional law of `A r`
                                   given `V r = c` is uniform on a set of size `|F|^d`.
* **L2** (factorisation and trichotomy)
  * `excess_eq_zero_iff`         : `d = 0 ↔ ker V ≤ ker A`;
  * `ker_le_ker_iff_exists_comp` : `ker V ≤ ker A ↔ ∃ Λ, A = Λ ∘ V`;
  * `excess_eq_zero_iff_exists_comp` : `d = 0 ↔ ∃ Λ, A = Λ ∘ V`;
  * `trichotomy`                 : for a leaf given on the whole unknown space `U` with pad embedding
                                   `G : E → U`, exactly one of the classes `IsHidden`, `IsViewComputable`,
                                   `IsBad` holds;
  * `isBad_iff`                  : class B means `Aᵤ = Λ ∘ Vᵤ + ψ` with `ψ ∘ G = 0` and `ψ ≠ 0`.
* **L4** (robustness)
  * `excess_prod_le`, `excess_le_excess_prod_add`, `excess_le_excess_prod_add_card`:
    adjoining view rows `Wm` never increases `d` and decreases it by at most `rank Wm`
    (at most `k` if `Wm` has `k` scalar rows).  Read from right to left this is the deletion statement.
* **L3** ("queries + 1" criterion, as a statement about submodules of the dual)
  * `le_of_sup_inf_le`           : abstract form in `Module.Dual F U`;
  * `le_of_inf_eq_claim`         : the form with a "claim" subspace `C` as in the notes;
  * `ker_le_ker_iff_range_dualMap_le` : dictionary between the map language and the dual language;
  * `not_isBad_of_queries_plus_one`   : in the map language, the criterion excludes class B.

## What is NOT proved here

* Nothing about Hinoki's concrete matrices: no rank of any actual `V G`, `R_x G` is computed, so the
  row condition (hypothesis A5, probability `beta` of a class-B row) stays OPEN.  These are statements
  about arbitrary linear maps.
* Nothing about hashing / random oracles (L5-L7), Schwartz-Zippel (L8), counting (L9), or the
  conditional main theorem.  Hypothesis A4 (clear-view ZK) is untouched.
* L1 is a statement for *fixed* linear maps `V`, `A` and uniform `r`.  The independence hypotheses of the
  notes (`r` independent of everything defining `V` and the shifts; `V` may depend adaptively on
  earlier challenges) are modelling facts about the protocol and are not formalised: applying L1 to
  the protocol requires conditioning on those quantities first.
* The pair bound (L1 applied to `A = (R_x - R_y) G`) is just an instance of `card_fiber_mul_le`; it is
  not stated separately.  L4' (pad-only rows) is not formalised.
* In `trichotomy` the unknown space `U` is modelled as a vector space and the leaf/view as linear maps
  on it (the notes' affine data shift `psi(D)` is the linear map `ψ` evaluated on the data part).
  That the class "depends only on public data" is true by construction (the classes are predicates of
  the maps `G, Vᵤ, Aᵤ` only) but is not a separate theorem.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace HinokiZK

open Module LinearMap Finset

variable {F E W K : Type*} [Field F]
  [AddCommGroup E] [Module F E] [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]

/-- The number `d` of the notes: `rank (V × A) - rank V`, the number of dimensions of the leaf row
`A r` that are *not* determined by the view `V r`. (Natural subtraction; it never truncates, see
`finrank_range_le_finrank_range_prod`.) -/
noncomputable def excess (V : E →ₗ[F] W) (A : E →ₗ[F] K) : ℕ :=
  finrank F (range (V.prod A)) - finrank F (range V)

section Rank

variable [Module.Finite F E] (V : E →ₗ[F] W) (A : E →ₗ[F] K)

/-- `rank V ≤ rank (V × A)`, so the subtraction in `excess` is a genuine difference. -/
theorem finrank_range_le_finrank_range_prod :
    finrank F (range V) ≤ finrank F (range (V.prod A)) := by
  have h : range V = (range (V.prod A)).map (LinearMap.fst F W K) := by
    rw [← LinearMap.range_comp]; rfl
  rw [h]
  exact Submodule.finrank_map_le _ _

/-- `rank V + d = rank (V × A)`. -/
theorem finrank_range_add_excess :
    finrank F (range V) + excess V A = finrank F (range (V.prod A)) := by
  have := finrank_range_le_finrank_range_prod V A
  unfold excess; omega

/-- Kernel form of `d`: `dim ker V = dim (ker V ⊓ ker A) + d`. -/
theorem finrank_ker_eq_add_excess :
    finrank F (ker V) = finrank F (ker V ⊓ ker A : Submodule F E) + excess V A := by
  have h1 := LinearMap.finrank_range_add_finrank_ker V
  have h2 := LinearMap.finrank_range_add_finrank_ker (V.prod A)
  have h3 := finrank_range_add_excess V A
  rw [LinearMap.ker_prod] at h2
  omega

/-- **L2, first half.** `d = 0` iff the view determines the leaf row on the pad space, i.e.
`ker V ≤ ker A`. -/
theorem excess_eq_zero_iff : excess V A = 0 ↔ ker V ≤ ker A := by
  have h := finrank_ker_eq_add_excess V A
  constructor
  · intro h0
    have : (ker V ⊓ ker A : Submodule F E) = ker V :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    rw [← this]; exact inf_le_right
  · intro hle
    rw [inf_eq_left.mpr hle] at h
    omega

end Rank

section Factor

/-- **L2 (factorisation).** Over a field, `ker V ≤ ker A` iff the leaf map factors through the view:
`A = Λ ∘ V` for some linear `Λ`. No finiteness is needed. -/
theorem ker_le_ker_iff_exists_comp (V : E →ₗ[F] W) (A : E →ₗ[F] K) :
    ker V ≤ ker A ↔ ∃ Λ : W →ₗ[F] K, A = Λ ∘ₗ V := by
  constructor
  · intro h
    -- define Λ on `range V` through the quotient `E ⧸ ker V`, then extend to `W`
    let A₀ : range V →ₗ[F] K :=
      ((ker V).liftQ A h) ∘ₗ (V.quotKerEquivRange.symm : range V →ₗ[F] E ⧸ ker V)
    obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend A₀
    refine ⟨Λ, ?_⟩
    ext x
    have hx : Λ (V x) = A₀ ⟨V x, LinearMap.mem_range_self V x⟩ := by
      rw [← hΛ]; rfl
    have hsymm : V.quotKerEquivRange.symm ⟨V x, LinearMap.mem_range_self V x⟩
        = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [LinearMap.comp_apply, hx, A₀, LinearEquiv.coe_toLinearMap, hsymm, Submodule.liftQ_apply]
  · rintro ⟨Λ, rfl⟩ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simp [hx]

/-- **L2.** `d = 0` iff `A = Λ ∘ V` for some linear `Λ`: a leaf row with no residual entropy is a
fixed linear function of the view. -/
theorem excess_eq_zero_iff_exists_comp [Module.Finite F E] (V : E →ₗ[F] W) (A : E →ₗ[F] K) :
    excess V A = 0 ↔ ∃ Λ : W →ₗ[F] K, A = Λ ∘ₗ V :=
  (excess_eq_zero_iff V A).trans (ker_le_ker_iff_exists_comp V A)

end Factor

/-! ## L1: the conditional law, as cardinalities -/

section Count

variable [Fintype F] [Fintype E]

omit [Fintype F] in
/-- A nonempty fiber of a linear map is a coset of its kernel, hence has `|ker f|` elements. -/
theorem card_filter_eq_of_mem {M : Type*} [AddCommGroup M] [Module F M] [DecidableEq M]
    (f : E →ₗ[F] M) {y : M} {r₀ : E} (h₀ : f r₀ = y) :
    (univ.filter fun r => f r = y).card = Nat.card (ker f) := by
  have h1 : (univ.filter fun r => f r = y).card = (univ.filter fun r => f r = 0).card := by
    refine Finset.card_bij' (fun r _ => r - r₀) (fun r _ => r + r₀) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      rw [map_sub, hr, h₀, sub_self]
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      rw [map_add, hr, h₀, zero_add]
    · intro r _; simp
    · intro r _; simp
  rw [h1, Nat.card_congr (Equiv.subtypeEquivRight (fun _ => LinearMap.mem_ker) :
    ker f ≃ {r // f r = 0}), Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Fintype F] in
/-- An empty fiber. -/
theorem card_filter_eq_zero_of_not_mem {M : Type*} [AddCommGroup M] [Module F M] [DecidableEq M]
    (f : E →ₗ[F] M) {y : M} (h : y ∉ range f) :
    (univ.filter fun r => f r = y).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hr
  exact h ⟨r, hr⟩

variable [DecidableEq W] [DecidableEq K] (V : E →ₗ[F] W) (A : E →ₗ[F] K)

omit [Fintype F] [Fintype E] [DecidableEq W] [DecidableEq K] in
private theorem prod_eq_iff (c : W) (σ : K) (r : E) :
    (V.prod A) r = (c, σ) ↔ V r = c ∧ A r = σ := by
  simp [Prod.ext_iff]

omit [Fintype F] in
/-- **L1.** If some pad `r₀` is consistent with view value `c` and leaf value `σ`, the number of such
pads is exactly `|ker (V × A)|`. -/
theorem card_fiber_of_mem {c : W} {σ : K} {r₀ : E} (hV : V r₀ = c) (hA : A r₀ = σ) :
    (univ.filter fun r => V r = c ∧ A r = σ).card = Nat.card (ker (V.prod A)) := by
  classical
  rw [← card_filter_eq_of_mem (V.prod A) (y := (c, σ)) (r₀ := r₀) (by simp [hV, hA])]
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
  exact (prod_eq_iff V A c σ r).symm

omit [Fintype F] in
/-- **L1.** For every view value `c` and leaf value `σ`, the joint fiber
`{r | V r = c ∧ A r = σ}` has `0` or `|ker (V × A)|` elements. -/
theorem card_fiber_eq_zero_or (c : W) (σ : K) :
    (univ.filter fun r => V r = c ∧ A r = σ).card = 0 ∨
    (univ.filter fun r => V r = c ∧ A r = σ).card = Nat.card (ker (V.prod A)) := by
  by_cases h : ∃ r₀, V r₀ = c ∧ A r₀ = σ
  · obtain ⟨r₀, hV, hA⟩ := h
    exact Or.inr (card_fiber_of_mem V A hV hA)
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    exact h ⟨r, hr⟩

omit [DecidableEq W] [DecidableEq K] in
/-- **L1.** `|ker V| = |ker (V × A)| * |F|^d` with `d = rank (V × A) - rank V`. -/
theorem card_ker_eq :
    Nat.card (ker V) = Nat.card (ker (V.prod A)) * Fintype.card F ^ excess V A := by
  have : Module.Finite F E := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ker V),
    Module.natCard_eq_pow_finrank (K := F) (V := ker (V.prod A)), LinearMap.ker_prod,
    finrank_ker_eq_add_excess V A, pow_add, Nat.card_eq_fintype_card]

omit [DecidableEq K] in
/-- **L1.** If the view value `c` is attainable, the number of pads consistent with it is
`|ker (V × A)| * |F|^d`. -/
theorem card_view_fiber {c : W} (hc : c ∈ range V) :
    (univ.filter fun r => V r = c).card
      = Nat.card (ker (V.prod A)) * Fintype.card F ^ excess V A := by
  obtain ⟨r₀, h₀⟩ := hc
  rw [card_filter_eq_of_mem V h₀, card_ker_eq V A]

/-- **L1, equality case.** If `(c, σ)` is jointly attainable then
`#{r | V r = c ∧ A r = σ} * |F|^d = #{r | V r = c}`, i.e. `Pr[A r = σ | V r = c] = |F|^(-d)` exactly. -/
theorem card_fiber_mul_eq {c : W} {σ : K} {r₀ : E} (hV : V r₀ = c) (hA : A r₀ = σ) :
    (univ.filter fun r => V r = c ∧ A r = σ).card * Fintype.card F ^ excess V A
      = (univ.filter fun r => V r = c).card := by
  rw [card_fiber_of_mem V A hV hA, card_view_fiber V A ⟨r₀, hV⟩]

/-- **L1, the counting bound.** For uniform `r ∈ E`, every view value `c` and every leaf value `σ`:
`#{r | V r = c ∧ A r = σ} * |F|^d ≤ #{r | V r = c}` with `d = rank (V × A) - rank V`.
Dividing by `#{r | V r = c}` (when nonzero) this reads `Pr[A r = σ | V r = c] ≤ |F|^(-d)`:
a leaf row with `d` free dimensions can be guessed with probability at most `|F|^(-d)` given the view. -/
theorem card_fiber_mul_le (c : W) (σ : K) :
    (univ.filter fun r => V r = c ∧ A r = σ).card * Fintype.card F ^ excess V A
      ≤ (univ.filter fun r => V r = c).card := by
  by_cases h : ∃ r₀, V r₀ = c ∧ A r₀ = σ
  · obtain ⟨r₀, hV, hA⟩ := h
    exact (card_fiber_mul_eq V A hV hA).le
  · have : (univ.filter fun r => V r = c ∧ A r = σ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr
      exact h ⟨r, hr⟩
    rw [this, zero_mul]
    exact Nat.zero_le _

/-- **L1, support size.** If the view value `c` is attainable, the leaf values `σ` compatible with it
form a set of exactly `|F|^d` elements (a coset of `A (ker V)`). With `card_fiber_mul_eq` this says
that conditioned on `V r = c` the leaf row `A r` is uniform on `|F|^d` values. -/
theorem card_reachable [Fintype K] {c : W} (hc : c ∈ range V) :
    (univ.filter fun σ : K => ∃ r, V r = c ∧ A r = σ).card = Fintype.card F ^ excess V A := by
  classical
  have hsum : (univ.filter fun r => V r = c).card
      = ∑ σ ∈ univ.filter (fun σ : K => ∃ r, V r = c ∧ A r = σ),
          ((univ.filter fun r => V r = c).filter fun r => A r = σ).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro r hr
    simp only [mem_filter, mem_univ, true_and, Finset.mem_coe] at hr ⊢
    exact ⟨r, hr, rfl⟩
  have hterm : ∀ σ ∈ univ.filter (fun σ : K => ∃ r, V r = c ∧ A r = σ),
      ((univ.filter fun r => V r = c).filter fun r => A r = σ).card
        = Nat.card (ker (V.prod A)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨r₀, hV, hA⟩ := hσ
    rw [Finset.filter_filter]
    exact card_fiber_of_mem V A hV hA
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_view_fiber V A hc,
    mul_comm] at hsum
  have hpos : 0 < Nat.card (ker (V.prod A)) := Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_right hpos hsum).symm

end Count

/-! ## L4: robustness of `d` under adding / deleting view rows -/

section Robust

variable [Module.Finite F E] {W' : Type*} [AddCommGroup W'] [Module F W']
  (V : E →ₗ[F] W) (Wm : E →ₗ[F] W') (A : E →ₗ[F] K)

/-- **L4.** Revealing additional view rows `Wm` cannot increase `d`. -/
theorem excess_prod_le : excess (V.prod Wm) A ≤ excess V A := by
  have h1 := finrank_ker_eq_add_excess V A
  have h2 := finrank_ker_eq_add_excess (V.prod Wm) A
  rw [LinearMap.ker_prod] at h2
  -- K' = ker V ⊓ ker Wm, N = ker A:  dim K' + dim (K ⊓ N) ≤ dim K + dim (K' ⊓ N)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (ker V ⊓ ker Wm) (ker V ⊓ ker A)
  have h4 : finrank F ((ker V ⊓ ker Wm) ⊔ (ker V ⊓ ker A) : Submodule F E) ≤ finrank F (ker V) :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have h5 : (ker V ⊓ ker Wm) ⊓ (ker V ⊓ ker A) = (ker V ⊓ ker Wm) ⊓ ker A := by
    ext x; simp only [Submodule.mem_inf]; tauto
  rw [h5] at h3
  omega

/-- **L4.** Revealing additional view rows `Wm` lowers `d` by at most `rank Wm`. Equivalently,
deleting the rows `Wm` from the view `V × Wm` raises `d` by at most `rank Wm`. -/
theorem excess_le_excess_prod_add :
    excess V A ≤ excess (V.prod Wm) A + finrank F (range Wm) := by
  have h1 := finrank_ker_eq_add_excess V A
  have h2 := finrank_ker_eq_add_excess (V.prod Wm) A
  rw [LinearMap.ker_prod] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (ker V) (ker Wm)
  have h4 : finrank F (ker V ⊔ ker Wm : Submodule F E) ≤ finrank F E := Submodule.finrank_le _
  have h5 := LinearMap.finrank_range_add_finrank_ker Wm
  have h6 : finrank F ((ker V ⊓ ker Wm) ⊓ ker A : Submodule F E)
      ≤ finrank F (ker V ⊓ ker A : Submodule F E) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
  omega

/-- **L4, in the form of the notes.** Adding `k` scalar view rows changes `d` by at most `k`:
`d(V × Wm, A) ≤ d(V, A) ≤ d(V × Wm, A) + k` for `Wm : E → F^k`. -/
theorem excess_le_excess_prod_add_card {k : ℕ} (V : E →ₗ[F] W) (Wm : E →ₗ[F] (Fin k → F))
    (A : E →ₗ[F] K) :
    excess (V.prod Wm) A ≤ excess V A ∧ excess V A ≤ excess (V.prod Wm) A + k := by
  refine ⟨excess_prod_le V Wm A, (excess_le_excess_prod_add V Wm A).trans ?_⟩
  have : finrank F (range Wm) ≤ finrank F (Fin k → F) := Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at this
  omega

end Robust

/-! ## L2: the three row classes -/

section Classes

variable {U : Type*} [AddCommGroup U] [Module F U]

/-- Class **H** (hidden): the leaf row has at least one dimension not determined by the view, on the
pad space. Here `G : E → U` embeds the pads into the space `U` of all unknowns, `Vu` is the view
and `Au` the leaf row, as linear maps on `U`. -/
def IsHidden (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) : Prop :=
  1 ≤ excess (Vu ∘ₗ G) (Au ∘ₗ G)

/-- Class **S** (view-computable): the leaf row is determined by the view on all of `U`
(equivalently `Au = Λ ∘ Vu`, see `isViewComputable_iff`). -/
def IsViewComputable (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) : Prop :=
  ker Vu ≤ ker Au

/-- Class **B** (bad): `d = 0` on the pad space, but the leaf row is not determined by the view on
`U`. -/
def IsBad (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) : Prop :=
  excess (Vu ∘ₗ G) (Au ∘ₗ G) = 0 ∧ ¬ IsViewComputable Vu Au

/-- Class S means the row is a public linear function `Λ` of the view values. -/
theorem isViewComputable_iff (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) :
    IsViewComputable Vu Au ↔ ∃ Λ : W →ₗ[F] K, Au = Λ ∘ₗ Vu :=
  ker_le_ker_iff_exists_comp Vu Au

variable [Module.Finite F E]

/-- A view-computable row has `d = 0`. -/
theorem IsViewComputable.excess_eq_zero {Vu : U →ₗ[F] W} {Au : U →ₗ[F] K}
    (h : IsViewComputable Vu Au) (G : E →ₗ[F] U) : excess (Vu ∘ₗ G) (Au ∘ₗ G) = 0 := by
  rw [excess_eq_zero_iff]
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx ⊢
  exact h hx

/-- **L2 (trichotomy).** Every leaf row is in exactly one of the classes H (hidden), S
(view-computable), B (bad). -/
theorem trichotomy (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) :
    (IsHidden G Vu Au ∧ ¬ IsViewComputable Vu Au ∧ ¬ IsBad G Vu Au) ∨
    (¬ IsHidden G Vu Au ∧ IsViewComputable Vu Au ∧ ¬ IsBad G Vu Au) ∨
    (¬ IsHidden G Vu Au ∧ ¬ IsViewComputable Vu Au ∧ IsBad G Vu Au) := by
  unfold IsHidden IsBad
  by_cases hS : IsViewComputable Vu Au
  · have := hS.excess_eq_zero G
    right; left
    exact ⟨by omega, hS, fun h => h.2 hS⟩
  · by_cases hd : excess (Vu ∘ₗ G) (Au ∘ₗ G) = 0
    · right; right
      exact ⟨by omega, hS, hd, hS⟩
    · left
      exact ⟨by omega, hS, fun h => hd h.1⟩

/-- **L2 (shape of a class-B row).** A row is class B iff it is not view-computable and
`Au = Λ ∘ Vu + ψ` where `ψ` vanishes on the pads (`ψ ∘ G = 0`). Necessarily `ψ ≠ 0` then; this `ψ`
is the pad-free data functional `psi(D)` of the notes. -/
theorem isBad_iff (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) :
    IsBad G Vu Au ↔
      ¬ IsViewComputable Vu Au ∧
        ∃ (Λ : W →ₗ[F] K) (ψ : U →ₗ[F] K), Au = Λ ∘ₗ Vu + ψ ∧ ψ ∘ₗ G = 0 ∧ ψ ≠ 0 := by
  unfold IsBad
  constructor
  · rintro ⟨hd, hS⟩
    refine ⟨hS, ?_⟩
    obtain ⟨Λ, hΛ⟩ := (excess_eq_zero_iff_exists_comp _ _).mp hd
    refine ⟨Λ, Au - Λ ∘ₗ Vu, by abel, ?_, ?_⟩
    · rw [LinearMap.sub_comp, hΛ, LinearMap.comp_assoc, sub_self]
    · intro h0
      exact hS ((isViewComputable_iff Vu Au).mpr ⟨Λ, by rw [← sub_eq_zero]; exact h0⟩)
  · rintro ⟨hS, Λ, ψ, hA, hψ, -⟩
    refine ⟨?_, hS⟩
    rw [excess_eq_zero_iff_exists_comp]
    refine ⟨Λ, ?_⟩
    rw [hA, LinearMap.add_comp, hψ, add_zero, LinearMap.comp_assoc]

end Classes

/-! ## L3: the "queries + 1" criterion in the dual space -/

section Dual

variable {U : Type*} [AddCommGroup U] [Module F U]

omit [AddCommGroup E] [Module F E] [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K] in
/-- **L3 (abstract form).** `S` = span of the view functionals, `R` = span of the lane functionals of
one leaf row, both inside the dual of the unknown space `U`; `P` = functionals vanishing on the pad
subspace `Pd` ("pad-free" functionals). Suppose every pad-free functional in the span of the view
*extended by the row* already lies in the span of the view. If every functional of `R` agrees on the
pads with some functional of `S` (this is `d = 0`), then `R ≤ S` (the row is class S, not B). -/
theorem le_of_sup_inf_le (Pd : Submodule F U) (S R : Submodule F (Dual F U))
    (hcrit : (S ⊔ R) ⊓ Pd.dualAnnihilator ≤ S)
    (hd : ∀ ρ ∈ R, ∃ v ∈ S, ∀ u ∈ Pd, ρ u = v u) : R ≤ S := by
  intro ρ hρ
  obtain ⟨v, hv, hagree⟩ := hd ρ hρ
  have hmem : ρ - v ∈ (S ⊔ R) ⊓ Pd.dualAnnihilator := by
    refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_right hρ) (Submodule.mem_sup_left hv), ?_⟩
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    intro u hu
    rw [LinearMap.sub_apply, hagree u hu, sub_self]
  have := Submodule.add_mem _ (hcrit hmem) hv
  rwa [sub_add_cancel] at this

omit [AddCommGroup E] [Module F E] [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K] in
/-- **L3 (form of the notes).** With `C` the span of the claim row: if
`span(V) ∩ P = C` and `span(V ∪ R_x) ∩ P = C` (the leak-freeness condition for the view and for the
view extended by one extra opened row), then `d = 0` forces `R ≤ span(V)`. -/
theorem le_of_inf_eq_claim (Pd : Submodule F U) (S R C : Submodule F (Dual F U))
    (hS : S ⊓ Pd.dualAnnihilator = C) (hSR : (S ⊔ R) ⊓ Pd.dualAnnihilator = C)
    (hd : ∀ ρ ∈ R, ∃ v ∈ S, ∀ u ∈ Pd, ρ u = v u) : R ≤ S :=
  le_of_sup_inf_le Pd S R (by rw [hSR, ← hS]; exact inf_le_left) hd

omit [AddCommGroup E] [Module F E] in
/-- Dictionary between maps and functionals: the view determines the row (`ker Vu ≤ ker Au`) iff
every lane functional `φ ∘ Au` of the row is a combination `ψ ∘ Vu` of view functionals. -/
theorem ker_le_ker_iff_range_dualMap_le (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K) :
    ker Vu ≤ ker Au ↔ range Au.dualMap ≤ range Vu.dualMap := by
  constructor
  · intro h
    obtain ⟨Λ, rfl⟩ := (ker_le_ker_iff_exists_comp Vu Au).mp h
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ ∘ₗ Λ, rfl⟩
  · intro h x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← Module.forall_dual_apply_eq_zero_iff F]
    intro φ
    obtain ⟨ψ, hψ⟩ := h ⟨φ, rfl⟩
    have := congrArg (fun g : Dual F U => g x) hψ
    simp only [LinearMap.dualMap_apply] at this
    rw [← this, hx, map_zero]

/-- **L3 (map form): the "queries + 1" criterion excludes class B.** `G` embeds the pads in the
unknown space `U`; `Vu`, `Au` are the view and one leaf row. If every functional in
`span(view rows ∪ row lanes)` that vanishes on the pads already lies in the span of the view rows,
then the row is not class B. -/
theorem not_isBad_of_queries_plus_one [Module.Finite F E]
    (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : U →ₗ[F] K)
    (hcrit : (range Vu.dualMap ⊔ range Au.dualMap) ⊓ (range G).dualAnnihilator
      ≤ range Vu.dualMap) :
    ¬ IsBad G Vu Au := by
  rintro ⟨hd, hS⟩
  apply hS
  unfold IsViewComputable
  rw [ker_le_ker_iff_range_dualMap_le]
  refine le_of_sup_inf_le (range G) _ _ hcrit ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨Λ, hΛ⟩ := (excess_eq_zero_iff_exists_comp _ _).mp hd
  refine ⟨Vu.dualMap (φ ∘ₗ Λ), ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨r, rfl⟩
  have := congrArg (fun g : E →ₗ[F] K => φ (g r)) hΛ
  simpa using this

end Dual

end HinokiZK

#print axioms HinokiZK.card_fiber_eq_zero_or
#print axioms HinokiZK.card_view_fiber
#print axioms HinokiZK.card_fiber_mul_le
#print axioms HinokiZK.card_fiber_mul_eq
#print axioms HinokiZK.card_reachable
#print axioms HinokiZK.excess_eq_zero_iff_exists_comp
#print axioms HinokiZK.trichotomy
#print axioms HinokiZK.isBad_iff
#print axioms HinokiZK.excess_le_excess_prod_add_card
#print axioms HinokiZK.le_of_inf_eq_claim
#print axioms HinokiZK.not_isBad_of_queries_plus_one
