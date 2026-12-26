/-
# HinokiZK.Main — the leaf-hiding hop of the conditional theorem (synthesis section 3, hop G2 -> G3)

Reference: `synthesis.md`, section 2 (linear model, row classes), section 3 (main theorem, conditional)
and section 4 (proof outline, hop "G2 -> G3, unsalted leaf hiding; the only step that uses RC").

This file composes what the other files prove:

* `Coset.lean`        (L1, L2): conditional law of a linear row given a linear view; classes H / S / B;
* `LeafHiding.lean`   (L5): position-free random-oracle leaf hiding;
* `PositionBound.lean`(L5, position-bound variant = Zook Lemma B.2);
* `RandomPoly.lean`   (L10, single lane): `t + 1` dedicated random coefficients, `t` openings.

## The finite linear model (ONE fixed public datum)

All public data that define the linear maps (mixer seed, challenges, opened positions) are FIXED.
* `F` finite field, `E` finite pad space (`r` uniform on `E`), `U` space of masked messages,
  `Dat` an arbitrary finite type (the data `D`, and anything else independent of the pads; uniform on
  `Dat`; take `Dat = Unit` for a fixed witness);
* masked message `msg (δ, r) = G r + ι δ` with `G : E →ₗ U` linear and `ι : Dat → U` ARBITRARY;
* the distinguisher's view is `view (δ, r) = (δ, Vu (msg (δ, r)))`: the clear linear view AND all of
  the data `δ` (this is the "given the view and the data" conditioning of the synthesis, which is
  stronger than conditioning on the witness);
* leaf `x : J` has row `Au x (msg (δ, r)) ∈ K x` (the lane count may depend on the leaf), hashed
  unsalted as `H (enc x row)` where `enc x : K x → Rows` is injective (the byte encoding);
* classes are those of `Coset.lean`: `IsHidden G Vu (Au x)`, `IsViewComputable Vu (Au x)`,
  `IsBad G Vu (Au x)`.  Opened leaves are class S (their rows are in the view), so `J` may be taken
  to be ALL leaves of all trees.

## What is proved here (machine-checked, no `sorry`, no new axioms)

* `card_guess_mul_le` — L1 lifted to the model: for every view value `z0 = (δ0, c)` and row `k`,
  `#{ω | view ω = z0 ∧ row ω = k} * |F|^d ≤ #{ω | view ω = z0}`, `d = excess (Vu ∘ G) (Au ∘ G)`.
* `RowCondition` — the per-transcript row condition: no leaf is class B, and every class-H leaf has
  excess at least `d`.  (`RowCondition.of_no_bad`: with `d = 1` the second clause is automatic.)
  `RowCondition.exists_recompute`: under it there are public linear maps `Λ x` with
  `Au x = Λ x ∘ Vu` for every non-hidden leaf (the simulator's recomputation of class-S rows).
  `rowCondition_example`: the condition is satisfiable with a genuinely hidden leaf.
* `unsalted_leaf_hiding` — **main theorem of this file**: for a `q`-query adaptive distinguisher,
  `|F|^d * |#realAccept - #simAccept| ≤ (q + n_S) * n_H * |Ω| * #oracleCoins
                                         + |F|^d * #{ω | two class-H rows have equal encodings} * #oracleCoins`,
  where the real experiment shows `H(enc x row_x)` for every leaf and the simulated one shows a uniform
  digest for class-H leaves and `H(enc x (Λ x view))` for class-S leaves.  Dividing by
  `|F|^d * #coins`: advantage `≤ (q + n_S) * n_H * |F|^(-d) + delta`.
* `unsalted_leaf_hiding_weighted` — the same hop with PER-LEAF excess bounds `dx x`: advantage
  `≤ (q + n_S) * Σ_{x class H} |F|^(-dx x) + delta` (the `gamma ≤ Σ_x |F|^(-d_x)` of the synthesis).
  `unsalted_leaf_hiding` uses ONE bound `d` for all class-H leaves, i.e. `gamma ≤ n_H * |F|^(-min d_x)`;
  for the Recovery counts with `d = 16 / 7` that is `196543 * 2^-896`, about `2^-878.4`, which is NOT
  below the `2^-879` of the synthesis (`Numbers.gamma_common_d`).  The figure `2^-879` corresponds to
  the weighted theorem (`Numbers.gamma_measured`).
* `card_collision_mul_le` — bound on the collision count from pair ranks (single row space):
  `#{ω | two class-H rows equal} * |F|^p ≤ n_H^2 * |Ω|` if every pair of distinct class-H leaves has
  `excess (Vu ∘ G) ((Au x - Au y) ∘ G) ≥ p`.
* `unsalted_leaf_hiding_explicit` — the two combined: advantage
  `≤ (q + n_S) * n_H * |F|^(-d) + n_H^2 * |F|^(-p)`, in cleared-denominator form.
* `unsalted_leaf_hiding_position_bound` — the same hop when the leaf hash binds the position
  (`H(enc i row)`, `enc` jointly injective): advantage `≤ q * |F|^(-d)`, no sum, no collision term.
* `idealised_position_bound` — UNCONDITIONAL instance for the idealised single-lane protocol of
  `RandomPoly.lean`: one polynomial `m + Z * r` with `t + 1` dedicated uniform coefficients, `t` opened
  evaluations in the view, any family of unopened evaluation points hashed with their position:
  advantage `≤ q / |F|` for every message `m`.

## What is NOT proved here (stays a hypothesis or outside the formal statement)

* **A5 / beta.**  `RowCondition` is a HYPOTHESIS about one fixed public datum.  Nothing here shows it
  holds for Hinoki's matrices, and the probability `beta` that it fails over mixer seed, challenges
  and positions does not appear: the theorem is the hop on one good transcript.  Averaging over
  public data (the `+ beta` term) is a paper step.
* **A4 / eps_int.**  Clear-view zero knowledge is not used and not stated.  Both experiments here use
  the REAL clear view; replacing it by a simulated one (hop G3 -> G4) is outside this file.
* **PRG hop, Fiat-Shamir hop (L7), Merkle nodes (L6).**  Pads are uniform on `E` by fiat; the oracle
  `H` is only the leaf hash; challenges are fixed; internal nodes / roots are post-processing by the
  distinguisher and their node-hash queries are not counted here.
* Hence this file does NOT prove that unsalted Hinoki is zero knowledge.  It proves: *in the finite
  linear model, on a transcript satisfying the row condition, real unsalted leaf digests are
  query-bounded indistinguishable from [uniform for class H, recomputed for class S]*.
* In `unsalted_leaf_hiding` the distinctness term is the count of collisions of ENCODED class-H rows,
  left explicit.  It is bounded by pair ranks only in the single-row-space case
  (`card_collision_mul_le`); cross-tree pairs with different lane counts are not treated (there, an
  injective length-separating encoding makes them impossible, which is not formalised).
* The idealised instance is single-lane (rows are one field element: `q / |F|`, i.e. 128 bits for
  GF(2^128), not the 2,048 / 896 bits of the synthesis) and position-bound.  The multi-lane part of
  L10 and the position-free variant are not formalised.
* Distinguishers are deterministic and bounded only in leaf-oracle queries, as in L5.
-/
import HinokiZK.Coset
import HinokiZK.LeafHiding
import HinokiZK.PositionBound
import HinokiZK.RandomPoly

namespace HinokiZK
namespace Main

open Finset Module LinearMap
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Counting helpers -/

/-- Fixing the first coordinate: `#{(a, b) | a = a0 ∧ P b} = #{b | P b}`. -/
theorem card_filter_fst_eq_and {α β : Type*} [Fintype α] [Fintype β] (a0 : α) (P : β → Prop) :
    (univ.filter fun ω : α × β => ω.1 = a0 ∧ P ω.2).card = (univ.filter P).card := by
  refine Finset.card_bij' (fun ω _ => ω.2) (fun b _ => (a0, b)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact hω.2
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact hb
  · rintro ⟨a, b⟩ hω
    simp only [mem_filter, mem_univ, true_and] at hω
    simp [hω.1]
  · intro b _
    rfl

/-- Averaging a conditional bound: if `Pr[P | z = z0] ≤ 1 / M` for every `z0`, then `Pr[P] ≤ 1 / M`. -/
theorem card_mul_le_of_fiberwise {Ω Z : Type*} [Fintype Ω] [Fintype Z] (z : Ω → Z) (P : Ω → Prop)
    (M : ℕ)
    (h : ∀ z0, (univ.filter fun ω => z ω = z0 ∧ P ω).card * M
      ≤ (univ.filter fun ω => z ω = z0).card) :
    (univ.filter P).card * M ≤ Fintype.card Ω := by
  have h1 : (univ.filter P).card = ∑ z0, (univ.filter fun ω => z ω = z0 ∧ P ω).card := by
    rw [card_eq_sum_card_fiberwise (f := z) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
    refine sum_congr rfl fun z0 _ => ?_
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    tauto
  have h2 : Fintype.card Ω = ∑ z0, (univ.filter fun ω => z ω = z0).card := by
    rw [← card_univ (α := Ω)]
    exact card_eq_sum_card_fiberwise (f := z) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [h1, h2, sum_mul]
  exact sum_le_sum fun z0 _ => h z0

/-! ### The finite linear model -/

variable {F E U W Dat : Type*} [Field F] [Fintype F]
  [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] [Fintype W] [Fintype Dat]

/-- The masked message `m = G r + ι(δ)` for coins `ω = (δ, r)`: pads `r` enter linearly through `G`,
the data `δ` through an arbitrary map `ι`. -/
def msg (G : E →ₗ[F] U) (ι : Dat → U) (ω : Dat × E) : U := G ω.2 + ι ω.1

/-- What the distinguisher sees besides digests: the data `δ` and the clear linear view `Vu m`. -/
def view (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (ω : Dat × E) : Dat × W :=
  (ω.1, Vu (msg G ι ω))

omit [Fintype W] in
/-- **L1 in the linear model (guessing bound given the view and the data).**
For every value `z0 = (δ0, c)` of (data, clear view) and every row value `k`:
`#{ω | view ω = z0 ∧ Au (msg ω) = k} * |F|^d ≤ #{ω | view ω = z0}` with
`d = excess (Vu ∘ G) (Au ∘ G) = rank [VG; AG] - rank VG`.  That is
`Pr[row = k | data, view] ≤ |F|^(-d)` for uniform pads.  Derived from `card_fiber_mul_le`
(synthesis L1) by fixing the data and absorbing the affine shifts. -/
theorem card_guess_mul_le {K : Type*} [AddCommGroup K] [Module F K]
    (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (Au : U →ₗ[F] K) (z0 : Dat × W) (k : K) :
    (univ.filter fun ω : Dat × E => view G Vu ι ω = z0 ∧ Au (msg G ι ω) = k).card
        * Fintype.card F ^ excess (Vu ∘ₗ G) (Au ∘ₗ G)
      ≤ (univ.filter fun ω : Dat × E => view G Vu ι ω = z0).card := by
  obtain ⟨δ0, c⟩ := z0
  have e1 : (univ.filter fun ω : Dat × E => view G Vu ι ω = (δ0, c) ∧ Au (msg G ι ω) = k)
      = univ.filter fun ω : Dat × E => ω.1 = δ0 ∧
          ((Vu ∘ₗ G) ω.2 = c - Vu (ι δ0) ∧ (Au ∘ₗ G) ω.2 = k - Au (ι δ0)) := by
    ext ⟨δ, r⟩
    simp only [mem_filter, mem_univ, true_and, view, msg, Prod.mk.injEq, map_add,
      LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨rfl, h1⟩, h2⟩
      exact ⟨rfl, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨rfl, by rw [h1, sub_add_cancel]⟩, by rw [h2, sub_add_cancel]⟩
  have e2 : (univ.filter fun ω : Dat × E => view G Vu ι ω = (δ0, c))
      = univ.filter fun ω : Dat × E => ω.1 = δ0 ∧ (Vu ∘ₗ G) ω.2 = c - Vu (ι δ0) := by
    ext ⟨δ, r⟩
    simp only [mem_filter, mem_univ, true_and, view, msg, Prod.mk.injEq, map_add,
      LinearMap.comp_apply]
    constructor
    · rintro ⟨rfl, h1⟩
      exact ⟨rfl, eq_sub_of_add_eq h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨rfl, by rw [h1, sub_add_cancel]⟩
  have hA : (univ.filter fun ω : Dat × E => ω.1 = δ0 ∧
        ((Vu ∘ₗ G) ω.2 = c - Vu (ι δ0) ∧ (Au ∘ₗ G) ω.2 = k - Au (ι δ0))).card
      = (univ.filter fun r : E =>
          (Vu ∘ₗ G) r = c - Vu (ι δ0) ∧ (Au ∘ₗ G) r = k - Au (ι δ0)).card := by
    convert card_filter_fst_eq_and δ0
      (fun r : E => (Vu ∘ₗ G) r = c - Vu (ι δ0) ∧ (Au ∘ₗ G) r = k - Au (ι δ0))
  have hB : (univ.filter fun ω : Dat × E => ω.1 = δ0 ∧ (Vu ∘ₗ G) ω.2 = c - Vu (ι δ0)).card
      = (univ.filter fun r : E => (Vu ∘ₗ G) r = c - Vu (ι δ0)).card := by
    convert card_filter_fst_eq_and δ0 (fun r : E => (Vu ∘ₗ G) r = c - Vu (ι δ0))
  rw [e1, e2, hA, hB]
  convert card_fiber_mul_le (Vu ∘ₗ G) (Au ∘ₗ G) (c - Vu (ι δ0)) (k - Au (ι δ0))

/-! ### The row condition and the leaf-hiding hop (position-free leaf hash) -/

section PositionFree

variable {J Rows Dig : Type*} [Fintype J] [Fintype Rows] [Fintype Dig]
  {K : J → Type*} [∀ x, AddCommGroup (K x)] [∀ x, Module F (K x)]

/-- **Row condition for one fixed public datum** (synthesis section 2, `Good(z)` without the pair
clause): no leaf is class B, and every class-H leaf has at least `d` free dimensions given the view. -/
structure RowCondition (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : ∀ x : J, U →ₗ[F] K x) (d : ℕ) :
    Prop where
  /-- no leaf is in the bad class B -/
  no_bad : ∀ x, ¬ IsBad G Vu (Au x)
  /-- every hidden leaf has excess at least `d` -/
  excess_ge : ∀ x, IsHidden G Vu (Au x) → d ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G)

omit [Fintype F] [Fintype E] [Fintype W] [Fintype J] in
/-- With `d = 1` the row condition is exactly "no class-B leaf" (class H means `d_x ≥ 1`). -/
theorem RowCondition.of_no_bad (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : ∀ x : J, U →ₗ[F] K x)
    (h : ∀ x, ¬ IsBad G Vu (Au x)) : RowCondition G Vu Au 1 :=
  ⟨h, fun _ hx => hx⟩

omit [Fintype F] [Fintype W] [Fintype J] in
/-- Under the row condition every non-hidden leaf is class S (L2, trichotomy). -/
theorem RowCondition.viewComputable {G : E →ₗ[F] U} {Vu : U →ₗ[F] W} {Au : ∀ x : J, U →ₗ[F] K x}
    {d : ℕ} (h : RowCondition G Vu Au d) (x : J) (hx : ¬ IsHidden G Vu (Au x)) :
    IsViewComputable Vu (Au x) := by
  have : Module.Finite F E := Module.Finite.of_finite
  rcases trichotomy G Vu (Au x) with h1 | h1 | h1
  · exact absurd h1.1 hx
  · exact h1.2.1
  · exact absurd h1.2.2 (h.no_bad x)

omit [Fintype F] [Fintype W] [Fintype J] in
/-- Under the row condition there are public linear maps `Λ x` recomputing every non-hidden row from
the clear view: `Au x = Λ x ∘ Vu` (the simulator's step "for class S compute the row
`Lambda_x * (view values)`").  So the hypothesis `hΛ` of the main theorem is satisfiable. -/
theorem RowCondition.exists_recompute {G : E →ₗ[F] U} {Vu : U →ₗ[F] W}
    {Au : ∀ x : J, U →ₗ[F] K x} {d : ℕ} (h : RowCondition G Vu Au d) :
    ∃ Λ : ∀ x, W →ₗ[F] K x, ∀ x, ¬ IsHidden G Vu (Au x) → Au x = Λ x ∘ₗ Vu := by
  have hex : ∀ x, ∃ L : W →ₗ[F] K x, ¬ IsHidden G Vu (Au x) → Au x = L ∘ₗ Vu := by
    intro x
    by_cases hx : IsHidden G Vu (Au x)
    · exact ⟨0, fun h' => absurd hx h'⟩
    · obtain ⟨L, hL⟩ := (isViewComputable_iff Vu (Au x)).mp (h.viewComputable x hx)
      exact ⟨L, fun _ => hL⟩
  choose Λ hΛ using hex
  exact ⟨Λ, hΛ⟩

omit [Fintype F] in
/-- Sanity check that the row condition is satisfiable with a genuinely hidden leaf: one pad word
`r ∈ F`, empty view (`Vu = 0`), one leaf whose row is the pad itself.  The leaf is class H and the
row condition holds with `d = 1`.  (Not a lemma of the synthesis; it only shows that the hypotheses
of `unsalted_leaf_hiding` are not contradictory.) -/
theorem rowCondition_example :
    IsHidden (LinearMap.id : F →ₗ[F] F) (0 : F →ₗ[F] F) (LinearMap.id : F →ₗ[F] F) ∧
    RowCondition (J := Unit) (K := fun _ => F) (LinearMap.id : F →ₗ[F] F) (0 : F →ₗ[F] F)
      (fun _ => LinearMap.id) 1 := by
  have hH : IsHidden (LinearMap.id : F →ₗ[F] F) (0 : F →ₗ[F] F) (LinearMap.id : F →ₗ[F] F) := by
    unfold IsHidden
    by_contra hlt
    have h0 : excess ((0 : F →ₗ[F] F) ∘ₗ LinearMap.id) ((LinearMap.id : F →ₗ[F] F) ∘ₗ LinearMap.id)
        = 0 := by omega
    rw [excess_eq_zero_iff] at h0
    have h1 : (1 : F) ∈ ker ((LinearMap.id : F →ₗ[F] F) ∘ₗ LinearMap.id) :=
      h0 (show (1 : F) ∈ ker ((0 : F →ₗ[F] F) ∘ₗ LinearMap.id) by
        rw [LinearMap.mem_ker]; rfl)
    rw [LinearMap.mem_ker] at h1
    exact one_ne_zero h1
  exact ⟨hH, RowCondition.of_no_bad _ _ _ (fun _ hB => by
    have h0 := hB.1
    have h1 : 1 ≤ excess ((0 : F →ₗ[F] F) ∘ₗ LinearMap.id)
        ((LinearMap.id : F →ₗ[F] F) ∘ₗ LinearMap.id) := hH
    omega)⟩

/-- Index type of the class-H leaves. -/
abbrev HiddenIdx (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : ∀ x : J, U →ₗ[F] K x) : Type _ :=
  {x : J // IsHidden G Vu (Au x)}

/-- Index type of the non-hidden leaves (class S under the row condition). -/
abbrev SimIdx (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : ∀ x : J, U →ₗ[F] K x) : Type _ :=
  {x : J // ¬ IsHidden G Vu (Au x)}

/-- Classical equality test on the class-H index type, fixed so that the finite-type instances on
the coin space agree with those used in `LeafHiding.lean`. -/
local instance (priority := high) hiddenIdxDecEq (G : E →ₗ[F] U) (Vu : U →ₗ[F] W)
    (Au : ∀ x : J, U →ₗ[F] K x) : DecidableEq (HiddenIdx G Vu Au) :=
  fun a b => Classical.propDecidable (a = b)

/-- Coins of both experiments: `(δ, r)`, the leaf oracle `H`, and one ideal digest per class-H leaf. -/
abbrev Coins (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : ∀ x : J, U →ₗ[F] K x) (Rows Dig : Type*) :
    Type _ :=
  (Dat × E) × ((Rows → Dig) × (HiddenIdx G Vu Au → Dig))

/-- The encoded rows of the class-H leaves. -/
def hiddenRows (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (Au : ∀ x : J, U →ₗ[F] K x)
    (enc : ∀ x, K x → Rows) (ω : Dat × E) (i : HiddenIdx G Vu Au) : Rows :=
  enc i.1 (Au i.1 (msg G ι ω))

/-- REAL experiment: the distinguisher gets (data, clear view), the unsalted digest
`H (enc x row_x)` of EVERY leaf, and oracle access to `H`. -/
def realAccept (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (Au : ∀ x : J, U →ₗ[F] K x)
    (enc : ∀ x, K x → Rows) (D : Dat × W → (J → Dig) → LeafHiding.Tree Rows Dig)
    (c : Coins (Dat := Dat) G Vu Au Rows Dig) : Bool :=
  (D (view G Vu ι c.1) (fun x => c.2.1 (enc x (Au x (msg G ι c.1))))).run c.2.1

/-- SIMULATED experiment: the digest of a class-H leaf is an independent uniform value; the digest
of any other leaf is `H (enc x (Λ x v))`, computed from the clear view `v` alone. -/
def simAccept (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (Au : ∀ x : J, U →ₗ[F] K x)
    (Λ : ∀ x, W →ₗ[F] K x)
    (enc : ∀ x, K x → Rows) (D : Dat × W → (J → Dig) → LeafHiding.Tree Rows Dig)
    (c : Coins (Dat := Dat) G Vu Au Rows Dig) : Bool :=
  (D (view G Vu ι c.1) (fun x => if h : IsHidden G Vu (Au x) then c.2.2 ⟨x, h⟩
      else c.2.1 (enc x (Λ x (view G Vu ι c.1).2)))).run c.2.1

/-- Guessing hypothesis of L5 for the class-H leaves, from L1 and the row condition. -/
theorem guess_hidden (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (Au : ∀ x : J, U →ₗ[F] K x)
    (enc : ∀ x, K x → Rows) (henc : ∀ x, Function.Injective (enc x)) {d : ℕ}
    (hd : ∀ x, IsHidden G Vu (Au x) → d ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G))
    (i : HiddenIdx G Vu Au) (z0 : Dat × W) (σ : Rows) :
    (univ.filter fun ω : Dat × E => view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = σ).card
        * Fintype.card F ^ d
      ≤ 1 * (univ.filter fun ω : Dat × E => view G Vu ι ω = z0).card := by
  rw [one_mul]
  by_cases hσ : ∃ k, enc i.1 k = σ
  · obtain ⟨k, rfl⟩ := hσ
    have e : (univ.filter fun ω : Dat × E =>
          view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = enc i.1 k)
        = univ.filter fun ω : Dat × E => view G Vu ι ω = z0 ∧ Au i.1 (msg G ι ω) = k := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, hiddenRows, (henc i.1).eq_iff]
    rw [e]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (card_guess_mul_le G Vu ι (Au i.1) z0 k)
    exact Nat.pow_le_pow_right Fintype.card_pos (hd i.1 i.2)
  · have e : (univ.filter fun ω : Dat × E =>
          view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = σ) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro ω - ⟨-, h⟩
      exact hσ ⟨_, h⟩
    rw [e, card_empty, zero_mul]
    exact Nat.zero_le _

/-- **Main theorem of this file: the unsalted leaf-hiding hop G2 -> G3 of the conditional theorem
(synthesis sections 3 and 4), in the finite linear model, for one fixed public datum.**

In words.  Pads `r` are uniform on `E` and independent of the data `δ`; the masked message is
`G r + ι δ`; the distinguisher sees the data, the clear linear view `Vu m`, one digest per leaf, and
may make at most `q` adaptive queries to the leaf oracle `H`.  ASSUME the row condition
(`RowCondition`: no class-B leaf; every class-H leaf has excess `≥ d`), and let `Λ x` be linear maps
recomputing the non-hidden rows from the view (they exist by `RowCondition.exists_recompute`;
conversely the existence of such `Λ` already implies the no-class-B clause, so `hΛ` and
`hRC.no_bad` say the same thing twice, once as data and once as a property).
Then the number of coins on which the distinguisher accepts with the REAL unsalted digests
`H(enc x row_x)` and the number on which it accepts with SIMULATED digests (uniform for class H,
`H(enc x (Λ x view))` otherwise) satisfy

`|F|^d * |#real - #sim| ≤ (q + n_S) * n_H * |Ω| * #oracleCoins
                           + |F|^d * #{ω | two class-H leaves have equal encoded rows} * #oracleCoins`

(`n_H`, `n_S` = numbers of hidden / non-hidden leaves, `Ω = Dat × E`).  Dividing by
`|F|^d * |Ω| * #oracleCoins`:  advantage `≤ (q + n_S) * n_H * |F|^(-d) + delta`.

It composes L1 (`card_guess_mul_le`), L2 (`trichotomy`) and L5 (`LeafHiding.leafHiding_abs`).
It is NOT the full theorem of section 3: A4 (clear-view ZK), the PRG and Fiat-Shamir hops, and the
probability `beta` that the row condition fails are outside the statement. -/
theorem unsalted_leaf_hiding (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J, U →ₗ[F] K x) (enc : ∀ x, K x → Rows) (henc : ∀ x, Function.Injective (enc x))
    (Λ : ∀ x, W →ₗ[F] K x) (d q : ℕ)
    (hRC : RowCondition G Vu Au d)
    (hΛ : ∀ x, ¬ IsHidden G Vu (Au x) → Au x = Λ x ∘ₗ Vu)
    (D : Dat × W → (J → Dig) → LeafHiding.Tree Rows Dig)
    (hq : ∀ z0 a, (D z0 a).DepthLE q) :
    ((Fintype.card F ^ d : ℕ) : ℤ) *
        |((univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
              realAccept G Vu ι Au enc D c = true).card : ℤ)
          - ((univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
              simAccept G Vu ι Au Λ enc D c = true).card : ℤ)|
      ≤ (((q + Fintype.card (SimIdx G Vu Au)) * Fintype.card (HiddenIdx G Vu Au)
            * Fintype.card (Dat × E)
            * Fintype.card ((Rows → Dig) × (HiddenIdx G Vu Au → Dig))
          + Fintype.card F ^ d * LeafHiding.collCount (hiddenRows G Vu ι Au enc)
            * Fintype.card ((Rows → Dig) × (HiddenIdx G Vu Au → Dig)) : ℕ) : ℤ) := by
  -- the distinguisher of L5: reassemble the label vector from its hidden and simulable parts
  let D' : Dat × W → (HiddenIdx G Vu Au → Dig) → (SimIdx G Vu Au → Dig) → LeafHiding.Tree Rows Dig :=
    fun z a b => D z (fun x => if h : IsHidden G Vu (Au x) then a ⟨x, h⟩ else b ⟨x, h⟩)
  let rec' : SimIdx G Vu Au → Dat × W → Rows := fun j z => enc j.1 (Λ j.1 z.2)
  have key := LeafHiding.leafHiding_abs (view G Vu ι) (hiddenRows G Vu ι Au enc) rec' D'
    (fun _ => 1) (Fintype.card F ^ d) q
    (fun i z0 σ => by convert guess_hidden G Vu ι Au enc henc hRC.excess_ge i z0 σ)
    (fun z0 a b => hq z0 _)
  have hpt : ∀ c : Coins (Dat := Dat) G Vu Au Rows Dig, realAccept G Vu ι Au enc D c
      = LeafHiding.realAcc (view G Vu ι) (hiddenRows G Vu ι Au enc) rec' D' c.1 c.2 := by
    intro c
    have hlab : (fun x => c.2.1 (enc x (Au x (msg G ι c.1))))
        = fun x => if h : IsHidden G Vu (Au x)
            then c.2.1 (hiddenRows G Vu ι Au enc c.1 ⟨x, h⟩)
            else c.2.1 (rec' ⟨x, h⟩ (view G Vu ι c.1)) := by
      funext x
      by_cases h : IsHidden G Vu (Au x)
      · simp only [h, ↓reduceDIte, hiddenRows]
      · have hx := congrArg (fun f : U →ₗ[F] K x => f (msg G ι c.1)) (hΛ x h)
        simp only [LinearMap.comp_apply] at hx
        simp only [h, ↓reduceDIte, rec', view, hx]
    simp only [realAccept, LeafHiding.realAcc, D', hlab]
  have hpt' : ∀ c : Coins (Dat := Dat) G Vu Au Rows Dig, simAccept G Vu ι Au Λ enc D c
      = LeafHiding.idealAccZ rec' D' (view G Vu ι c.1) c.2 := fun _ => rfl
  have hreal : (univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
        realAccept G Vu ι Au enc D c = true).card
      = LeafHiding.realCount (view G Vu ι) (hiddenRows G Vu ι Au enc) rec' D' := by
    unfold LeafHiding.realCount
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      (fun c hc => ⟨c, ?_, rfl⟩)
    · simpa only [mem_filter, mem_univ, true_and, hpt] using hc
    · simpa only [mem_filter, mem_univ, true_and, hpt] using hc
  have hsim : (univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
        simAccept G Vu ι Au Λ enc D c = true).card
      = LeafHiding.idealCount (view G Vu ι) rec' D' := by
    unfold LeafHiding.idealCount
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      (fun c hc => ⟨c, ?_, rfl⟩)
    · simpa only [mem_filter, mem_univ, true_and, hpt'] using hc
    · simpa only [mem_filter, mem_univ, true_and, hpt'] using hc
  rw [hreal, hsim]
  refine le_trans key (le_of_eq ?_)
  simp only [LeafHiding.errBound, sum_const, card_univ, smul_eq_mul, mul_one]

/-- Guessing bound for ONE class-H leaf with its own excess bound `dx`, scaled to a common
denominator `|F|^Dmax`: `Pr[row_i = σ | data, view] ≤ |F|^(-dx) = |F|^(Dmax - dx) / |F|^Dmax`. -/
theorem guess_hidden_weighted (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J, U →ₗ[F] K x) (enc : ∀ x, K x → Rows) (henc : ∀ x, Function.Injective (enc x))
    (i : HiddenIdx G Vu Au) {dx Dmax : ℕ} (hdx : dx ≤ excess (Vu ∘ₗ G) (Au i.1 ∘ₗ G))
    (hD : dx ≤ Dmax) (z0 : Dat × W) (σ : Rows) :
    (univ.filter fun ω : Dat × E => view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = σ).card
        * Fintype.card F ^ Dmax
      ≤ Fintype.card F ^ (Dmax - dx)
        * (univ.filter fun ω : Dat × E => view G Vu ι ω = z0).card := by
  have h1 : (univ.filter fun ω : Dat × E =>
        view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = σ).card * Fintype.card F ^ dx
      ≤ (univ.filter fun ω : Dat × E => view G Vu ι ω = z0).card := by
    by_cases hσ : ∃ k, enc i.1 k = σ
    · obtain ⟨k, rfl⟩ := hσ
      have e : (univ.filter fun ω : Dat × E =>
            view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = enc i.1 k)
          = univ.filter fun ω : Dat × E => view G Vu ι ω = z0 ∧ Au i.1 (msg G ι ω) = k := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, hiddenRows, (henc i.1).eq_iff]
      rw [e]
      refine le_trans (Nat.mul_le_mul_left _ ?_) (card_guess_mul_le G Vu ι (Au i.1) z0 k)
      exact Nat.pow_le_pow_right Fintype.card_pos hdx
    · have e : (univ.filter fun ω : Dat × E =>
            view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = σ) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ω - ⟨-, h⟩
        exact hσ ⟨_, h⟩
      rw [e, card_empty, zero_mul]
      exact Nat.zero_le _
  have hpow : Fintype.card F ^ Dmax = Fintype.card F ^ dx * Fintype.card F ^ (Dmax - dx) := by
    rw [← pow_add, Nat.add_sub_cancel' hD]
  calc _ = (univ.filter fun ω : Dat × E =>
            view G Vu ι ω = z0 ∧ hiddenRows G Vu ι Au enc ω i = σ).card * Fintype.card F ^ dx
          * Fintype.card F ^ (Dmax - dx) := by rw [hpow, mul_assoc]
    _ ≤ (univ.filter fun ω : Dat × E => view G Vu ι ω = z0).card
          * Fintype.card F ^ (Dmax - dx) := Nat.mul_le_mul_right _ h1
    _ = _ := Nat.mul_comm _ _

/-- **The hop G2 -> G3 with PER-LEAF excess bounds** (the form `gamma ≤ Σ_x |F|^(-d_x)` of synthesis
section 2; `unsalted_leaf_hiding` is the special case of one common bound `d`, which only gives
`gamma ≤ n_H * |F|^(-min d_x)`).

Same model and experiments as `unsalted_leaf_hiding`.  ASSUME linear maps `Λ x` recomputing every
non-hidden row from the view (`hΛ`; this is equivalent to "no class-B leaf"), and for every class-H
leaf `x` a number `dx x` with `dx x ≤ excess` of that leaf and `dx x ≤ Dmax` (`Dmax` is only a common
exponent used to clear denominators).  Then for a `q`-query adaptive distinguisher

`|F|^Dmax * |#real - #sim| ≤ (q + n_S) * (Σ_{x class H} |F|^(Dmax - dx x)) * |Ω| * #oracleCoins
                              + |F|^Dmax * #{ω | two class-H leaves have equal encoded rows} * #oracleCoins`.

Dividing by `|F|^Dmax * |Ω| * #oracleCoins`:
advantage `≤ (q + n_S) * Σ_{x class H} |F|^(-dx x) + delta`.
With `|F| = 2^128`, `Dmax = 16`, `dx = 16` on 131,035 leaves and `dx = 7` on 65,508 leaves the sum
is the quantity bounded by `Numbers.gamma_measured` (`< 2^-879`); those ranks are inputs, not proved.
The same limits as for `unsalted_leaf_hiding` apply (A4, A5/beta, PRG and Fiat-Shamir hops are
outside the statement). -/
theorem unsalted_leaf_hiding_weighted (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J, U →ₗ[F] K x) (enc : ∀ x, K x → Rows) (henc : ∀ x, Function.Injective (enc x))
    (Λ : ∀ x, W →ₗ[F] K x) (dx : J → ℕ) (Dmax q : ℕ)
    (hdx : ∀ x, IsHidden G Vu (Au x) → dx x ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G) ∧ dx x ≤ Dmax)
    (hΛ : ∀ x, ¬ IsHidden G Vu (Au x) → Au x = Λ x ∘ₗ Vu)
    (D : Dat × W → (J → Dig) → LeafHiding.Tree Rows Dig)
    (hq : ∀ z0 a, (D z0 a).DepthLE q) :
    ((Fintype.card F ^ Dmax : ℕ) : ℤ) *
        |((univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
              realAccept G Vu ι Au enc D c = true).card : ℤ)
          - ((univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
              simAccept G Vu ι Au Λ enc D c = true).card : ℤ)|
      ≤ (((q + Fintype.card (SimIdx G Vu Au))
            * (∑ i : HiddenIdx G Vu Au, Fintype.card F ^ (Dmax - dx i.1))
            * Fintype.card (Dat × E)
            * Fintype.card ((Rows → Dig) × (HiddenIdx G Vu Au → Dig))
          + Fintype.card F ^ Dmax * LeafHiding.collCount (hiddenRows G Vu ι Au enc)
            * Fintype.card ((Rows → Dig) × (HiddenIdx G Vu Au → Dig)) : ℕ) : ℤ) := by
  let D' : Dat × W → (HiddenIdx G Vu Au → Dig) → (SimIdx G Vu Au → Dig) → LeafHiding.Tree Rows Dig :=
    fun z a b => D z (fun x => if h : IsHidden G Vu (Au x) then a ⟨x, h⟩ else b ⟨x, h⟩)
  let rec' : SimIdx G Vu Au → Dat × W → Rows := fun j z => enc j.1 (Λ j.1 z.2)
  have key := LeafHiding.leafHiding_abs (view G Vu ι) (hiddenRows G Vu ι Au enc) rec' D'
    (fun i => Fintype.card F ^ (Dmax - dx i.1)) (Fintype.card F ^ Dmax) q
    (fun i z0 σ => by
      convert guess_hidden_weighted G Vu ι Au enc henc i (hdx i.1 i.2).1 (hdx i.1 i.2).2 z0 σ)
    (fun z0 a b => hq z0 _)
  have hpt : ∀ c : Coins (Dat := Dat) G Vu Au Rows Dig, realAccept G Vu ι Au enc D c
      = LeafHiding.realAcc (view G Vu ι) (hiddenRows G Vu ι Au enc) rec' D' c.1 c.2 := by
    intro c
    have hlab : (fun x => c.2.1 (enc x (Au x (msg G ι c.1))))
        = fun x => if h : IsHidden G Vu (Au x)
            then c.2.1 (hiddenRows G Vu ι Au enc c.1 ⟨x, h⟩)
            else c.2.1 (rec' ⟨x, h⟩ (view G Vu ι c.1)) := by
      funext x
      by_cases h : IsHidden G Vu (Au x)
      · simp only [h, ↓reduceDIte, hiddenRows]
      · have hx := congrArg (fun f : U →ₗ[F] K x => f (msg G ι c.1)) (hΛ x h)
        simp only [LinearMap.comp_apply] at hx
        simp only [h, ↓reduceDIte, rec', view, hx]
    simp only [realAccept, LeafHiding.realAcc, D', hlab]
  have hpt' : ∀ c : Coins (Dat := Dat) G Vu Au Rows Dig, simAccept G Vu ι Au Λ enc D c
      = LeafHiding.idealAccZ rec' D' (view G Vu ι c.1) c.2 := fun _ => rfl
  have hreal : (univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
        realAccept G Vu ι Au enc D c = true).card
      = LeafHiding.realCount (view G Vu ι) (hiddenRows G Vu ι Au enc) rec' D' := by
    unfold LeafHiding.realCount
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      (fun c hc => ⟨c, ?_, rfl⟩)
    · simpa only [mem_filter, mem_univ, true_and, hpt] using hc
    · simpa only [mem_filter, mem_univ, true_and, hpt] using hc
  have hsim : (univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
        simAccept G Vu ι Au Λ enc D c = true).card
      = LeafHiding.idealCount (view G Vu ι) rec' D' := by
    unfold LeafHiding.idealCount
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      (fun c hc => ⟨c, ?_, rfl⟩)
    · simpa only [mem_filter, mem_univ, true_and, hpt'] using hc
    · simpa only [mem_filter, mem_univ, true_and, hpt'] using hc
  rw [hreal, hsim]
  refine le_trans key (le_of_eq ?_)
  simp only [LeafHiding.errBound]

end PositionFree

/-! ### The collision term from pair ranks (one row space) -/

section Pairs

variable {J Rows Dig : Type*} [Fintype J] [Fintype Rows] [Fintype Dig]
  {K0 : Type*} [AddCommGroup K0] [Module F K0]

/-- Same classical equality test as `hiddenIdxDecEq`, for a constant row space. -/
local instance (priority := high) hiddenIdxDecEq' (G : E →ₗ[F] U) (Vu : U →ₗ[F] W)
    (Au : J → U →ₗ[F] K0) : DecidableEq (HiddenIdx G Vu Au) :=
  fun a b => Classical.propDecidable (a = b)

/-- **Pair bound (L1 applied to `(R_x - R_y) G`, summed over pairs).**  All leaves have rows in one
space `K0` with one injective encoding `e`.  If every two distinct class-H leaves have pair rank
`excess (Vu ∘ G) ((Au x - Au y) ∘ G) ≥ p`, then
`#{ω | two class-H rows coincide} * |F|^p ≤ n_H * n_H * |Ω|`, i.e. `delta ≤ n_H^2 * |F|^(-p)`
(ordered pairs; the synthesis counts unordered pairs, a factor 2 better). -/
theorem card_collision_mul_le (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : J → U →ₗ[F] K0) (e : K0 → Rows) (he : Function.Injective e) (p : ℕ)
    (hp : ∀ x y, x ≠ y → IsHidden G Vu (Au x) → IsHidden G Vu (Au y) →
      p ≤ excess (Vu ∘ₗ G) ((Au x - Au y) ∘ₗ G)) :
    LeafHiding.collCount (hiddenRows G Vu ι Au (fun _ => e)) * Fintype.card F ^ p
      ≤ Fintype.card (HiddenIdx G Vu Au) * Fintype.card (HiddenIdx G Vu Au)
          * Fintype.card (Dat × E) := by
  set X := hiddenRows G Vu ι Au (fun _ => e) with hX
  -- one ordered pair
  have hpair : ∀ ij : HiddenIdx G Vu Au × HiddenIdx G Vu Au, ij.1 ≠ ij.2 →
      (univ.filter fun ω : Dat × E => X ω ij.1 = X ω ij.2).card * Fintype.card F ^ p
        ≤ Fintype.card (Dat × E) := by
    rintro ⟨i, j⟩ hij
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    refine card_mul_le_of_fiberwise (view G Vu ι) _ _ fun z0 => ?_
    refine le_trans (Nat.mul_le_mul (card_le_card ?_)
        (Nat.pow_le_pow_right Fintype.card_pos (hp i.1 j.1 hne i.2 j.2)))
      (le_trans (card_guess_mul_le G Vu ι (Au i.1 - Au j.1) z0 0) (card_le_card ?_))
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      refine ⟨hω.1, ?_⟩
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact he hω.2
    · intro ω hω
      simpa only [mem_filter, mem_univ, true_and] using hω
  have hsub : (univ.filter fun ω : Dat × E => ¬ Function.Injective (X ω))
      ⊆ (univ.filter fun ij : HiddenIdx G Vu Au × HiddenIdx G Vu Au => ij.1 ≠ ij.2).biUnion
          (fun ij => univ.filter fun ω : Dat × E => X ω ij.1 = X ω ij.2) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hω
    obtain ⟨i, j, hEq, hne⟩ := hω
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨(i, j), hne, hEq⟩
  unfold LeafHiding.collCount
  calc (univ.filter fun ω : Dat × E => ¬ Function.Injective (X ω)).card * Fintype.card F ^ p
      ≤ (∑ ij ∈ univ.filter (fun ij : HiddenIdx G Vu Au × HiddenIdx G Vu Au => ij.1 ≠ ij.2),
          (univ.filter fun ω : Dat × E => X ω ij.1 = X ω ij.2).card) * Fintype.card F ^ p :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ ij ∈ univ.filter (fun ij : HiddenIdx G Vu Au × HiddenIdx G Vu Au => ij.1 ≠ ij.2),
          (univ.filter fun ω : Dat × E => X ω ij.1 = X ω ij.2).card * Fintype.card F ^ p := by
        rw [sum_mul]
    _ ≤ ∑ _ij ∈ univ.filter (fun ij : HiddenIdx G Vu Au × HiddenIdx G Vu Au => ij.1 ≠ ij.2),
          Fintype.card (Dat × E) :=
        sum_le_sum fun ij hij => hpair ij (by simpa using hij)
    _ = (univ.filter (fun ij : HiddenIdx G Vu Au × HiddenIdx G Vu Au => ij.1 ≠ ij.2)).card
          * Fintype.card (Dat × E) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card (HiddenIdx G Vu Au) * Fintype.card (HiddenIdx G Vu Au)
          * Fintype.card (Dat × E) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [← Fintype.card_prod]
        exact card_le_univ _

/-- **The leaf-hiding hop with every term explicit (one row space).**
Assume the row condition with excess `≥ d` and pair rank `≥ p` for all pairs of distinct class-H
leaves.  Then, for a `q`-query distinguisher,

`|F|^d * |F|^p * |#real - #sim| ≤ ((q + n_S) * n_H * |F|^p + |F|^d * n_H * n_H) * |Ω| * #oracleCoins`,

i.e. advantage `≤ (q + n_S) * n_H * |F|^(-d) + n_H^2 * |F|^(-p)`.  This is the term
`(Q_L + n_S + |I|) * gamma + delta` of the synthesis theorem with `gamma ≤ n_H |F|^(-d)` and
`delta ≤ n_H^2 |F|^(-p)`, for one fixed public datum satisfying the row condition.  (Opened leaves
are counted inside `n_S` here because `J` may contain them.) -/
theorem unsalted_leaf_hiding_explicit (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : J → U →ₗ[F] K0) (e : K0 → Rows) (he : Function.Injective e)
    (Λ : J → W →ₗ[F] K0) (d p q : ℕ)
    (hRC : RowCondition G Vu Au d)
    (hp : ∀ x y, x ≠ y → IsHidden G Vu (Au x) → IsHidden G Vu (Au y) →
      p ≤ excess (Vu ∘ₗ G) ((Au x - Au y) ∘ₗ G))
    (hΛ : ∀ x, ¬ IsHidden G Vu (Au x) → Au x = Λ x ∘ₗ Vu)
    (D : Dat × W → (J → Dig) → LeafHiding.Tree Rows Dig)
    (hq : ∀ z0 a, (D z0 a).DepthLE q) :
    ((Fintype.card F ^ d * Fintype.card F ^ p : ℕ) : ℤ) *
        |((univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
              realAccept G Vu ι Au (fun _ => e) D c = true).card : ℤ)
          - ((univ.filter fun c : Coins (Dat := Dat) G Vu Au Rows Dig =>
              simAccept G Vu ι Au Λ (fun _ => e) D c = true).card : ℤ)|
      ≤ ((((q + Fintype.card (SimIdx G Vu Au)) * Fintype.card (HiddenIdx G Vu Au)
              * Fintype.card F ^ p
            + Fintype.card F ^ d
              * (Fintype.card (HiddenIdx G Vu Au) * Fintype.card (HiddenIdx G Vu Au)))
          * Fintype.card (Dat × E)
          * Fintype.card ((Rows → Dig) × (HiddenIdx G Vu Au → Dig)) : ℕ) : ℤ) := by
  have h1 := unsalted_leaf_hiding G Vu ι Au (fun _ => e) (fun _ => he) Λ d q hRC hΛ D hq
  have h2 := card_collision_mul_le (Rows := Rows) G Vu ι Au e he p hp
  have h2' : ((LeafHiding.collCount (hiddenRows G Vu ι Au (fun _ => e)) : ℕ) : ℤ)
        * ((Fintype.card F ^ p : ℕ) : ℤ)
      ≤ ((Fintype.card (HiddenIdx G Vu Au) * Fintype.card (HiddenIdx G Vu Au)
          * Fintype.card (Dat × E) : ℕ) : ℤ) := by exact_mod_cast h2
  have hMp : (0 : ℤ) ≤ ((Fintype.card F ^ p : ℕ) : ℤ) := Int.natCast_nonneg _
  have hc : (0 : ℤ) ≤ ((Fintype.card F ^ d : ℕ) : ℤ)
      * ((Fintype.card ((Rows → Dig) × (HiddenIdx G Vu Au → Dig)) : ℕ) : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have a1 := mul_le_mul_of_nonneg_left h1 hMp
  have a2 := mul_le_mul_of_nonneg_left h2' hc
  push_cast at a1 a2 ⊢
  linarith [a1, a2]

end Pairs

/-! ### The same hop with a position-bound leaf hash (Zook Lemma B.2 shape) -/

section PositionBoundHop

variable {JH Q Dig : Type*} [Fintype JH] [Fintype Q] [Fintype Dig]
  {K0 : Type*} [AddCommGroup K0] [Module F K0]

/-- **Leaf-hiding hop with a position-bound leaf hash.**  `JH` indexes hidden leaves only; leaf `i`
with row `k` is hashed at the oracle point `enc i k`, with `enc` jointly injective in (index, row)
(`PositionBound.EncInj`).  If every leaf of `JH` has excess `≥ d` in the linear model, then for a
`q`-query adaptive distinguisher that sees the data and the clear view,

`|#real - #ideal| * |F|^d ≤ q * #coins`,   i.e. advantage `≤ q * |F|^(-d)`:

no sum over leaves and no distinctness term.  Composes L1 (`card_guess_mul_le`) with
`PositionBound.position_bound_leaf_hiding_abs`.  Class-S and opened leaves are not in `JH`: the
distinguisher can compute their rows from its view and hash them itself (those queries count in `q`).
The row condition (every leaf outside `JH` is class S) is NOT part of this statement, and A4, the
PRG / Fiat-Shamir hops and `beta` are outside it. -/
theorem unsalted_leaf_hiding_position_bound (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : JH → U →ₗ[F] K0) (enc : JH → K0 → Q) (henc : PositionBound.EncInj enc) (d q : ℕ)
    (hd : ∀ i, d ≤ excess (Vu ∘ₗ G) (Au i ∘ₗ G))
    (D : Dat × W → (JH → Dig) → PositionBound.Client Q Dig)
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) :
    |((univ.filter (PositionBound.realAcc D (view G Vu ι)
            (fun ω i => Au i (msg G ι ω)) enc)).card : ℤ)
        - ((univ.filter (PositionBound.idealAcc (J := JH) D (view G Vu ι))).card : ℤ)|
        * ((Fintype.card F ^ d : ℕ) : ℤ)
      ≤ (q : ℤ) * (Fintype.card (PositionBound.Coins (Dat × E) Q JH Dig) : ℤ) := by
  have hG : PositionBound.GuessBound (view G Vu ι) (fun ω i => Au i (msg G ι ω)) 1
      (Fintype.card F ^ d) := by
    intro z0 i σ
    rw [one_mul]
    refine le_trans (Nat.mul_le_mul (card_le_card ?_)
        (Nat.pow_le_pow_right Fintype.card_pos (hd i)))
      (le_trans (card_guess_mul_le G Vu ι (Au i) z0 σ) (card_le_card ?_))
    · intro ω hω
      simpa only [mem_filter, mem_univ, true_and] using hω
    · intro ω hω
      simpa only [mem_filter, mem_univ, true_and] using hω
  have key := PositionBound.position_bound_leaf_hiding_abs D (view G Vu ι)
    (fun ω i => Au i (msg G ι ω)) henc hq hG
  simpa using key

end PositionBoundHop

end

/-! ### The idealised unconditional instance (L10, single lane, position-bound) -/

section Idealised

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Unconditional unsalted leaf hiding for the idealised single-lane protocol (L10 + L5,
position-bound).**  One polynomial `p_c = m + Z * r_c` carries `t + 1` dedicated uniform coefficients
`c` (used nowhere else).  The view consists of its evaluations at `t` distinct opened points `v`.
The hidden leaves are the evaluations at any family of points `pts j` different from all opened
points (with `Z` nonzero at all points involved); leaf `j` is hashed with its position, at the oracle
point `enc j (p_c (pts j))`, `enc` jointly injective.  Then for EVERY message polynomial `m` and
every `q`-query adaptive distinguisher (which may depend on `m`),

`|#real - #ideal| * |F| ≤ q * #coins`,   i.e. advantage `≤ q / |F|`,

with no hypothesis on ranks: the row condition is a theorem here (`residual_uniform`).
This is NOT a statement about Hinoki, whose pads are reused across lanes and levels. -/
theorem idealised_position_bound {t : ℕ} {P Q Dig : Type*} [Fintype P] [Fintype Q] [Fintype Dig]
    (m Z : F[X]) (v : Fin t → F) (hv : Function.Injective v) (hZ : ∀ i, Z.eval (v i) ≠ 0)
    (pts : P → F) (hpts : ∀ j i, v i ≠ pts j) (hZp : ∀ j, Z.eval (pts j) ≠ 0)
    (enc : P → F → Q) (henc : PositionBound.EncInj enc) (q : ℕ)
    (D : (Fin t → F) → (P → Dig) → PositionBound.Client Q Dig)
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) :
    |((Finset.univ.filter (PositionBound.realAcc D (evalMap (n := t + 1) m Z v)
            (fun c j => (masked m Z c).eval (pts j)) enc)).card : ℤ)
        - ((Finset.univ.filter
            (PositionBound.idealAcc (J := P) D (evalMap (n := t + 1) m Z v))).card : ℤ)|
        * (Fintype.card F : ℤ)
      ≤ (q : ℤ) * (Fintype.card (PositionBound.Coins (Fin (t + 1) → F) Q P Dig) : ℤ) := by
  classical
  have hG : PositionBound.GuessBound (evalMap (n := t + 1) m Z v)
      (fun c j => (masked m Z c).eval (pts j)) 1 (Fintype.card F) := by
    intro y j σ
    have h := (residual_uniform m Z v hv hZ (pts j) (hpts j) (hZp j) y σ).1
    rw [one_mul]
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (le_trans (le_of_eq h) (Finset.card_le_card ?_))
    · intro c hc
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, evalMap, funext_iff] using hc
    · intro c hc
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, evalMap, funext_iff] using hc
  have key := PositionBound.position_bound_leaf_hiding_abs D (evalMap (n := t + 1) m Z v)
    (fun c j => (masked m Z c).eval (pts j)) henc hq hG
  simpa using key

end Idealised

end Main
end HinokiZK

#print axioms HinokiZK.Main.card_guess_mul_le
#print axioms HinokiZK.Main.RowCondition.exists_recompute
#print axioms HinokiZK.Main.rowCondition_example
#print axioms HinokiZK.Main.unsalted_leaf_hiding
#print axioms HinokiZK.Main.unsalted_leaf_hiding_weighted
#print axioms HinokiZK.Main.card_collision_mul_le
#print axioms HinokiZK.Main.unsalted_leaf_hiding_explicit
#print axioms HinokiZK.Main.unsalted_leaf_hiding_position_bound
#print axioms HinokiZK.Main.idealised_position_bound
