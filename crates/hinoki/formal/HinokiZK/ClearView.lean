/-
# ClearView: the linear-algebra core of the clear-view reduction (note `cv-reduce.md`, section 5)

Setting (abstract; no protocol constants).  `K` is a field, and

* `R`  the space of compact pads (the prover's uniform randomness; finite),
* `Dt` the space of data vectors (packed witness words and the inner masks),
* `M`  the message space, with `ι : Dt → M` (embedding of the data) and `G : R → M`
       (pads through the public mixer), so that the committed message is `ι D + G r`,
* `Y`  the space of values of the opening's linear view, `V : M → Y`,
* `q : Dt → K` the public claim functional (the opening proves `q D = t`).

`CV V G ι q` is the clear-view condition in its "compensation" form:

    every claim-preserving change of the data is matched, on the view, by a change of the pads.

## What is proved (no `sorry`, no extra axioms)

* `CV.card_fibre_eq`  : under `CV`, for two data vectors with the same claim value the number of pad
  vectors `r` that produce a given view `y` is the same.  With `r` uniform this says: the two view
  distributions are IDENTICAL.  Taking `D₂` to be the simulator's stand-in data vector with the right
  claim value, this is the perfect simulation step of the opening.
* `cv_of_card_fibre_eq` : conversely, if the fibre counts agree for all pairs of data vectors with the
  same claim value, then `CV` holds.  So `CV` is equivalent to perfect independence of the view from
  the data (given the claim) when the data ranges over the whole of `Dt`.
* `CV.row_form` : under `CV`, every functional `c` on the view space that kills the pads
  (`c ∘ V ∘ G = 0`) sees the data only through the claim: `c ∘ V ∘ ι = lam • q`.  (The "row" form
  of the condition used in the notes; the converse needs finite-dimensional duality and is proved on
  paper only.)
-/
import Mathlib.Tactic

namespace HinokiZK.ClearView

open Finset

variable {K R Dt M Y : Type*} [Field K]
  [AddCommGroup R] [Module K R] [AddCommGroup Dt] [Module K Dt]
  [AddCommGroup M] [Module K M] [AddCommGroup Y] [Module K Y]

/-- The clear-view condition: a data change `δ` that preserves the claim (`q δ = 0`) is
compensated on the view by some pad change `ρ`. -/
def CV (V : M →ₗ[K] Y) (G : R →ₗ[K] M) (ι : Dt →ₗ[K] M) (q : Dt →ₗ[K] K) : Prop :=
  ∀ δ : Dt, q δ = 0 → ∃ ρ : R, V (ι δ) = V (G ρ)

section Fibre

variable [Fintype R] [DecidableEq Y]

/-- Number of pad vectors that produce the view `y` from the data vector `D`. -/
def fibre (V : M →ₗ[K] Y) (G : R →ₗ[K] M) (ι : Dt →ₗ[K] M) (D : Dt) (y : Y) : ℕ :=
  (univ.filter fun r : R => V (ι D + G r) = y).card

/-- Under `CV`, two data vectors with the same claim value have the same view distribution
(equal fibre counts for uniform pads). -/
theorem CV.card_fibre_eq {V : M →ₗ[K] Y} {G : R →ₗ[K] M} {ι : Dt →ₗ[K] M} {q : Dt →ₗ[K] K}
    (h : CV V G ι q) {D₁ D₂ : Dt} (hq : q D₁ = q D₂) (y : Y) :
    fibre V G ι D₁ y = fibre V G ι D₂ y := by
  obtain ⟨ρ, hρ⟩ := h (D₁ - D₂) (by rw [map_sub, hq, sub_self])
  have key : ∀ r : R, V (ι D₁ + G r) = V (ι D₂ + G (r + ρ)) := by
    intro r
    have h1 : ι D₁ = ι D₂ + ι (D₁ - D₂) := by rw [map_sub]; abel
    rw [h1, map_add, map_add, hρ, map_add, map_add, map_add]
    abel
  unfold fibre
  refine Finset.card_bij' (fun r _ => r + ρ) (fun r _ => r - ρ) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← key r]; exact hr
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [key (r - ρ), sub_add_cancel]; exact hr
  · intro r _; simp
  · intro r _; simp

/-- Conversely, equal fibre counts for all pairs of data vectors with the same claim value
force `CV`. -/
theorem cv_of_card_fibre_eq {V : M →ₗ[K] Y} {G : R →ₗ[K] M} {ι : Dt →ₗ[K] M} {q : Dt →ₗ[K] K}
    (h : ∀ D₁ D₂ : Dt, q D₁ = q D₂ → ∀ y : Y, fibre V G ι D₁ y = fibre V G ι D₂ y) :
    CV V G ι q := by
  intro δ hδ
  have h0 := h δ 0 (by rw [hδ, map_zero]) (V (ι δ + G 0))
  have hpos : 0 < fibre V G ι δ (V (ι δ + G 0)) := by
    unfold fibre
    exact Finset.card_pos.mpr ⟨0, by simp⟩
  rw [h0] at hpos
  unfold fibre at hpos
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and, map_zero, zero_add, add_zero] at hr
  exact ⟨r, hr.symm⟩

/-- `CV` is equivalent to perfect independence of the view from the data given the claim. -/
theorem cv_iff_card_fibre_eq {V : M →ₗ[K] Y} {G : R →ₗ[K] M} {ι : Dt →ₗ[K] M} {q : Dt →ₗ[K] K} :
    CV V G ι q ↔
      ∀ D₁ D₂ : Dt, q D₁ = q D₂ → ∀ y : Y, fibre V G ι D₁ y = fibre V G ι D₂ y :=
  ⟨fun h _ _ hq y => h.card_fibre_eq hq y, cv_of_card_fibre_eq⟩

end Fibre

/-- A functional that vanishes on the kernel of `q` is a multiple of `q`. -/
theorem exists_smul_of_ker_le {q g : Dt →ₗ[K] K} (h : ∀ δ, q δ = 0 → g δ = 0) :
    ∃ lam : K, g = lam • q := by
  by_cases hq : ∀ d, q d = 0
  · refine ⟨0, ?_⟩
    ext d
    simp [h d (hq d)]
  · simp only [not_forall] at hq
    obtain ⟨d0, hd0⟩ := hq
    refine ⟨g d0 / q d0, ?_⟩
    ext d
    have hker : q (d - (q d / q d0) • d0) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd0, sub_self]
    have hg := h _ hker
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hg
    rw [LinearMap.smul_apply, smul_eq_mul, hg]
    field_simp

/-- Row form: under `CV`, a functional on the view that kills the pads sees the data only
through the claim. -/
theorem CV.row_form {V : M →ₗ[K] Y} {G : R →ₗ[K] M} {ι : Dt →ₗ[K] M} {q : Dt →ₗ[K] K}
    (h : CV V G ι q) (c : Y →ₗ[K] K) (hc : ∀ r : R, c (V (G r)) = 0) :
    ∃ lam : K, c ∘ₗ V ∘ₗ ι = lam • q := by
  apply exists_smul_of_ker_le
  intro δ hδ
  obtain ⟨ρ, hρ⟩ := h δ hδ
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [hρ]; exact hc ρ

end HinokiZK.ClearView
