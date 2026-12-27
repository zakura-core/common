/-
# HinokiZK.Hybrid: the leaf oracle of the HYBRID (level-0 tree unsalted, level-1 tree salted)

Reference: `notes/target100.md` section 0 item 6 and section 10 item 1(e); `notes/t100-indep.md`
section 7 (Theorem 2T).  The hybrid removes the 37 level-0 salts and keeps the 28 level-1 salts.

## Model (abstract, finite, counting form; one fixed public datum)

* `Ω0`     everything random on the prover side EXCEPT the salts of the hidden salted leaves
           (pads, data, opened salts, ...), uniform;
* `Salt`   the salt space (`|Salt| = 2^256` for 32-byte salts); the salts of the hidden salted leaves
           are `s : J1 → Salt`, uniform and independent of `Ω0`: the prover coins are
           `Ω0 × (J1 → Salt)` with the counting measure;
* `z : Ω0 → Z`  the clear view.  It does NOT depend on `s` (the salts of unopened leaves are not
           disclosed);
* `J0`     the hidden UNSALTED leaves (level 0, class H), rows `X0 ω0 x : Rows0`;
* `J1`     the hidden SALTED leaves (level 1, all unopened ones), rows `X1 ω0 j : Rows1`.
           NO hypothesis is made on `X1`: a level-1 row may be a function of the view;
* `JS`     the simulable leaves (opened leaves of both trees with their salts, view-recomputable
           level-0 rows): preimage `rec j (z ω)`;
* leaf-hash preimages `Pre = Rows0 ⊕ (Salt × Rows1)`: an unsalted leaf is `H (inl row)`, a salted
           leaf is `H (inr (salt, row))`.  The disjoint sum models that the two kinds of leaves are
           hashed in disjoint domains (in the crate: different personalisation and input length).
           This domain separation is a MODELLING ASSUMPTION of this file.

Hypothesis on the unsalted leaves only (`hg0`): for all `x`, `z0`, `σ`

    #{ω0 | z ω0 = z0 ∧ X0 ω0 x = σ} * M0 ≤ e0 x * #{ω0 | z ω0 = z0},

i.e. `Pr[row_x = σ | view] ≤ e0 x / M0`.  For a row that is affine-uniform of dimension `d_x` given
the view this holds with `e0 x / M0 = |F|^(-d_x)` (`linear_guess`, from `Main.card_guess_mul_le`).

## What is proved (no `sorry`, no extra axioms)

* `card_salt_coord_mul_le`   one uniform independent salt coordinate equals a value that does not
                             depend on it with probability at most `1/|Salt|`;
* `hybrid_guess`             per-leaf guessing bound for all hidden leaves with the common
                             denominator `M0 * |Salt|`: numerator `e0 x * |Salt|` (unsalted),
                             `M0` (salted, i.e. `1/|Salt|`, with no hypothesis on the row);
* `hybrid_hit_count`         `q` view-dependent points hit some hidden preimage with probability at
                             most `q * (Σ_x e0 x / M0 + n1/|Salt|)`;
* `hybrid_adaptive_hit`      the same for the points touched by an adaptive `q`-query run;
* `hybrid_leaf_hiding`       real versus ideal digests: advantage
                             `≤ (q + |JS|) (Σ_x e0 x / M0 + n1/|Salt|) + Pr[preimages not distinct]`;
* `hybrid_collCount_mul_le`  `Pr[preimages not distinct] ≤ Pr[two unsalted hidden rows equal] + n1^2/|Salt|`;
* `hybrid_leaf_hiding_explicit`           the two combined;
* `hybrid_leaf_hiding_explicit_of_injective`  the case where the unsalted hidden preimages are
                             pairwise distinct by construction (position-bound level-0 leaf hash);
* `hybrid_position_bound`    every leaf hash position-bound: advantage `≤ q * max(E0/M0, 1/|Salt|)`;
* `linear_guess`, `hybrid_leaf_hiding_linear`  the instance where the unsalted rows are linear in
                             uniform pads and `dx x ≤ excess`: `e0 x / M0 = |F|^(-dx x)`.

## What is NOT here

The rank statements (that a level-0 row has `d_x ≥ 2`: Theorem L0+ of `notes/target100.md`), the
bound on `Pr[two unsalted hidden rows equal]` (it stays an explicit term here; on paper it is at
most `2^-853.6` for the level-0 tree of the stand-in, with no condition on pairs in the bad event:
`notes/hyb-pair.md` Lemma KP and Theorem PF, not machine-checked),
the derivation of the salts from a seed (PRG hop), the Merkle nodes, Fiat-Shamir, the clear-view
simulator (A4).  See `README.md`.
-/
import HinokiZK.LeafHiding
import HinokiZK.PositionBound
import HinokiZK.Main
import HinokiZK.TwoTier

namespace HinokiZK
namespace Hybrid

open Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω0 Z J0 J1 JS Rows0 Rows1 Salt Dig : Type*}
  [Fintype Ω0] [Fintype Z] [Fintype J0] [Fintype J1] [Fintype JS]
  [Fintype Rows0] [Fintype Rows1] [Fintype Salt] [Fintype Dig]

/-- Leaf-hash preimages of the hybrid: an unsalted row, or a (salt, row) pair. -/
abbrev Pre (Rows0 Salt Rows1 : Type*) := Rows0 ⊕ (Salt × Rows1)

/-- The view of the hybrid experiment: a function of `Ω0` only (hidden salts are not disclosed). -/
def hview (z : Ω0 → Z) (ω : Ω0 × (J1 → Salt)) : Z := z ω.1

/-- The preimages of the hidden leaves: `inl (row)` for an unsalted leaf, `inr (salt, row)` for a
salted leaf. -/
def hrows (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1) (ω : Ω0 × (J1 → Salt)) :
    J0 ⊕ J1 → Pre Rows0 Salt Rows1 :=
  Sum.elim (fun x => Sum.inl (X0 ω.1 x)) (fun j => Sum.inr (ω.2 j, X1 ω.1 j))

/-- Numerators of the per-leaf guessing bounds over the common denominator `M0 * |Salt|`. -/
def hnum (Salt : Type*) [Fintype Salt] (e0 : J0 → ℕ) (M0 : ℕ) : J0 ⊕ J1 → ℕ :=
  Sum.elim (fun x => e0 x * Fintype.card Salt) (fun _ => M0)

theorem sum_hnum (e0 : J0 → ℕ) (M0 : ℕ) :
    ∑ i : J0 ⊕ J1, hnum (J1 := J1) Salt e0 M0 i
      = Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0 := by
  rw [Fintype.sum_sum_type]
  simp only [hnum, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
  rw [← sum_mul, mul_comm]

/-! ### One uniform salt coordinate -/

/-- **A uniform independent salt is guessed with probability at most `1/|Salt|`.**
Coins `(ω0, s)` uniform on `Ω0 × (J1 → Salt)`.  Let `c (ω0, s)` be any `Salt`-valued quantity that
does not depend on the coordinate `s j`, and `P` any event on `Ω0`.  Then

    #{(ω0, s) | P ω0 ∧ s j = c (ω0, s)} * |Salt| ≤ #{(ω0, s) | P ω0}. -/
theorem card_salt_coord_mul_le (j : J1) (P : Ω0 → Prop) (c : Ω0 × (J1 → Salt) → Salt)
    (hc : ∀ ω0 s t, c (ω0, Function.update s j t) = c (ω0, s)) :
    (univ.filter fun ω : Ω0 × (J1 → Salt) => P ω.1 ∧ ω.2 j = c ω).card * Fintype.card Salt
      ≤ (univ.filter fun ω : Ω0 × (J1 → Salt) => P ω.1).card := by
  rw [← card_univ (α := Salt), ← card_product]
  refine card_le_card_of_injOn
    (fun p : (Ω0 × (J1 → Salt)) × Salt => (p.1.1, Function.update p.1.2 j p.2)) ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    exact hp.1
  · intro p hp p' hp' h
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hp hp'
    obtain ⟨⟨a, f⟩, r⟩ := p
    obtain ⟨⟨a', f'⟩, r'⟩ := p'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨ha, hf⟩ := h
    subst ha
    have hr : r = r' := by
      have := congrFun hf j
      simpa using this
    subst hr
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    funext k
    by_cases hk : k = j
    · subst hk
      have h1 : f k = c (a, f) := hp.2
      have h2 : f' k = c (a, f') := hp'.2
      rw [h1, h2, ← hc a f r, ← hc a f' r, hf]
    · have := congrFun hf k
      simpa [Function.update_of_ne hk] using this

/-- Counting over the product: an event on `Ω0` alone. -/
theorem card_filter_fst (P : Ω0 → Prop) :
    (univ.filter fun ω : Ω0 × (J1 → Salt) => P ω.1).card
      = (univ.filter P).card * Fintype.card (J1 → Salt) := by
  rw [← card_univ (α := J1 → Salt), ← card_product]
  congr 1
  ext ⟨a, s⟩
  simp

/-! ### The guessing bound for all hidden leaves of the hybrid -/

/-- **Per-leaf guessing bound of the hybrid.**  If every hidden unsalted row has conditional guessing
probability at most `e0 x / M0` given the view, then every hidden preimage has conditional guessing
probability at most `hnum i / (M0 * |Salt|)`: `e0 x / M0` for an unsalted leaf and `1/|Salt|` for a
salted leaf, the latter with NO hypothesis on the salted row. -/
theorem hybrid_guess (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (e0 : J0 → ℕ) (M0 : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (i : J0 ⊕ J1) (z0 : Z) (σ : Pre Rows0 Salt Rows1) :
    (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0 ∧ hrows X0 X1 ω i = σ).card
        * (M0 * Fintype.card Salt)
      ≤ hnum Salt e0 M0 i
        * (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card := by
  have hV : (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card
      = (univ.filter fun ω0 => z ω0 = z0).card * Fintype.card (J1 → Salt) :=
    card_filter_fst (fun ω0 => z ω0 = z0)
  rcases i with x | j
  · rcases σ with σ0 | τ
    · have e : (univ.filter fun ω : Ω0 × (J1 → Salt) =>
            hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inl x) = Sum.inl σ0)
          = univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0 ∧ X0 ω.1 x = σ0 := by
        ext ω
        simp [hview, hrows]
      have hA : (univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0 ∧ X0 ω.1 x = σ0).card
          = (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0).card
            * Fintype.card (J1 → Salt) := by
        convert card_filter_fst (J1 := J1) (Salt := Salt) (fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0)
      rw [e, hA, hV]
      simp only [hnum, Sum.elim_inl]
      have h := hg0 x z0 σ0
      calc (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0).card * Fintype.card (J1 → Salt)
              * (M0 * Fintype.card Salt)
          = ((univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0).card * M0)
              * (Fintype.card (J1 → Salt) * Fintype.card Salt) := by ring
        _ ≤ (e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
              * (Fintype.card (J1 → Salt) * Fintype.card Salt) := Nat.mul_le_mul_right _ h
        _ = e0 x * Fintype.card Salt
              * ((univ.filter fun ω0 => z ω0 = z0).card * Fintype.card (J1 → Salt)) := by ring
    · have e : (univ.filter fun ω : Ω0 × (J1 → Salt) =>
            hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inl x) = Sum.inr τ) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ω - ⟨-, h⟩
        simp [hrows] at h
      rw [e, card_empty, zero_mul]
      exact Nat.zero_le _
  · rcases σ with σ0 | ⟨s0, ρ⟩
    · have e : (univ.filter fun ω : Ω0 × (J1 → Salt) =>
            hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inr j) = Sum.inl σ0) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ω - ⟨-, h⟩
        simp [hrows] at h
      rw [e, card_empty, zero_mul]
      exact Nat.zero_le _
    · have hsub : (univ.filter fun ω : Ω0 × (J1 → Salt) =>
            hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inr j) = Sum.inr (s0, ρ))
          ⊆ univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0 ∧ ω.2 j = s0 := by
        intro ω hω
        simp only [mem_filter, mem_univ, true_and, hview, hrows, Sum.elim_inr, Sum.inr.injEq,
          Prod.mk.injEq] at hω ⊢
        exact ⟨hω.1, hω.2.1⟩
      have hs := card_salt_coord_mul_le (Ω0 := Ω0) (Salt := Salt) j (fun ω0 => z ω0 = z0)
        (fun _ => s0) (fun _ _ _ => rfl)
      simp only [hnum, Sum.elim_inr]
      calc (univ.filter fun ω : Ω0 × (J1 → Salt) =>
              hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inr j) = Sum.inr (s0, ρ)).card
              * (M0 * Fintype.card Salt)
          ≤ (univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0 ∧ ω.2 j = s0).card
              * (M0 * Fintype.card Salt) := Nat.mul_le_mul_right _ (card_le_card hsub)
        _ = M0 * ((univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0 ∧ ω.2 j = s0).card
              * Fintype.card Salt) := by ring
        _ ≤ M0 * (univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0).card :=
            Nat.mul_le_mul_left _ hs
        _ = M0 * (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card := rfl

/-! ### Hit bounds -/

/-- **Hit bound of the hybrid, view-dependent target sets.**  For target sets `S z0` of at most `q`
preimages chosen as a function of the view, the number of prover coins for which some hidden leaf
preimage (unsalted or salted) lies in the target set satisfies

    #hit * (M0 * |Salt|) ≤ q * (|Salt| * Σ_x e0 x + n1 * M0) * #coins,

i.e. `Pr[hit] ≤ q * (Σ_x e0 x / M0 + n1 / |Salt|)`. -/
theorem hybrid_hit_count (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (e0 : J0 → ℕ) (M0 : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (S : Z → Finset (Pre Rows0 Salt Rows1)) (q : ℕ) (hS : ∀ z0, (S z0).card ≤ q) :
    (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ i, hrows X0 X1 ω i ∈ S (hview z ω)).card
        * (M0 * Fintype.card Salt)
      ≤ q * (Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0)
          * Fintype.card (Ω0 × (J1 → Salt)) := by
  have h := LeafHiding.hit_count (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1)
    (hnum Salt e0 M0) (M0 * Fintype.card Salt)
    (fun i z0 σ => by convert hybrid_guess z X0 X1 e0 M0 hg0 i z0 σ) S q hS
  rw [sum_hnum] at h
  convert h

/-- **Hit bound of the hybrid, adaptive queries.**  Summed over all prover coins, the number of
oracle coins `(H, u)` for which the ideal run of a `q`-query adaptive distinguisher (which also
evaluates the `|JS|` simulable leaves) touches the preimage of some hidden leaf is at most
`(q + |JS|) * (Σ_x e0 x / M0 + n1/|Salt|)` times the number of all coins. -/
theorem hybrid_adaptive_hit (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (e0 : J0 → ℕ) (M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    (∑ ω : Ω0 × (J1 → Salt),
        (univ.filter fun p : LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          ∃ i, hrows X0 X1 ω i ∈ LeafHiding.touched rec D (hview z ω) p).card)
        * (M0 * Fintype.card Salt)
      ≤ (q + Fintype.card JS) * (Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0)
          * Fintype.card (Ω0 × (J1 → Salt))
          * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) := by
  have h := LeafHiding.total_hit_le (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D
    (hnum Salt e0 M0) (M0 * Fintype.card Salt) q
    (fun i z0 σ => by convert hybrid_guess z X0 X1 e0 M0 hg0 i z0 σ) hq
  rw [sum_hnum] at h
  convert h

/-! ### Leaf hiding for the hybrid (position-free leaf hashes) -/

/-- **Leaf hiding of the hybrid.**  Real experiment: the distinguisher gets the view, the digests
`H (inl row_x)` of the hidden unsalted leaves, `H (inr (salt_j, row_j))` of the hidden salted
leaves, the digests of the simulable leaves, and oracle access to `H`.  Ideal experiment: the
digests of ALL hidden leaves are independent uniform values.  For a `q`-query adaptive
distinguisher

    (M0 * |Salt|) * |#real - #ideal|
       ≤ (q + |JS|) * (|Salt| * Σ_x e0 x + n1 * M0) * #proverCoins * #oracleCoins
         + (M0 * |Salt|) * #{prover coins with two equal hidden preimages} * #oracleCoins,

i.e. advantage `≤ (q + |JS|) (Σ_x e0 x / M0 + n1/|Salt|) + delta`. -/
theorem hybrid_leaf_hiding (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (e0 : J0 → ℕ) (M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ (((q + Fintype.card JS) * (Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + (M0 * Fintype.card Salt)
            * LeafHiding.collCount (hrows (Salt := Salt) X0 X1)
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  have h := LeafHiding.leafHiding_abs (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D
    (hnum Salt e0 M0) (M0 * Fintype.card Salt) q
    (fun i z0 σ => by convert hybrid_guess z X0 X1 e0 M0 hg0 i z0 σ) hq
  simp only [LeafHiding.errBound, sum_hnum] at h
  convert h

/-! ### The collision term -/

/-- Two distinct salts of the hidden salted leaves coincide with probability at most
`n1^2 / |Salt|` (ordered pairs). -/
theorem card_salt_collision_mul_le :
    (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j').card
        * Fintype.card Salt
      ≤ Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)) := by
  have hsub : (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j')
      ⊆ (univ : Finset (J1 × J1)).biUnion (fun p =>
          univ.filter fun ω : Ω0 × (J1 → Salt) => p.1 ≠ p.2 ∧ ω.2 p.1 = ω.2 p.2) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨j, j', hne, heq⟩ := hω
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨(j, j'), hne, heq⟩
  have hone : ∀ p : J1 × J1,
      (univ.filter fun ω : Ω0 × (J1 → Salt) => p.1 ≠ p.2 ∧ ω.2 p.1 = ω.2 p.2).card
          * Fintype.card Salt
        ≤ Fintype.card (Ω0 × (J1 → Salt)) := by
    intro p
    by_cases hp : p.1 = p.2
    · have e : (univ.filter fun ω : Ω0 × (J1 → Salt) => p.1 ≠ p.2 ∧ ω.2 p.1 = ω.2 p.2) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ω - ⟨h, -⟩
        exact h hp
      rw [e, card_empty, zero_mul]
      exact Nat.zero_le _
    · have h := card_salt_coord_mul_le (Ω0 := Ω0) (Salt := Salt) p.1 (fun _ => True)
        (fun ω => ω.2 p.2)
        (fun ω0 s t => by
          show Function.update s p.1 t p.2 = s p.2
          exact Function.update_of_ne (Ne.symm hp) _ _)
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (h.trans (card_le_univ _))
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact hω.2
  calc (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j').card
          * Fintype.card Salt
      ≤ (∑ p : J1 × J1,
          (univ.filter fun ω : Ω0 × (J1 → Salt) => p.1 ≠ p.2 ∧ ω.2 p.1 = ω.2 p.2).card)
          * Fintype.card Salt :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p : J1 × J1,
          (univ.filter fun ω : Ω0 × (J1 → Salt) => p.1 ≠ p.2 ∧ ω.2 p.1 = ω.2 p.2).card
            * Fintype.card Salt := sum_mul _ _ _
    _ ≤ ∑ _p : J1 × J1, Fintype.card (Ω0 × (J1 → Salt)) := sum_le_sum fun p _ => hone p
    _ = Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)) := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod J1 J1, sq]

/-- **Collision term of the hybrid.**  The hidden preimages fail to be pairwise distinct only if
two hidden UNSALTED rows are equal (the pair clause of level 0) or two hidden salts coincide:

    #coll * |Salt| ≤ #{ω0 | X0 ω0 not injective} * |J1 → Salt| * |Salt| + n1^2 * #proverCoins,

i.e. `delta ≤ delta_0 + n1^2 / |Salt|`.  No hypothesis on the salted rows. -/
theorem hybrid_collCount_mul_le (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1) :
    LeafHiding.collCount (hrows (Salt := Salt) X0 X1) * Fintype.card Salt
      ≤ LeafHiding.collCount X0 * Fintype.card (J1 → Salt) * Fintype.card Salt
        + Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)) := by
  have hsub : (univ.filter fun ω : Ω0 × (J1 → Salt) =>
        ¬ Function.Injective (hrows (Salt := Salt) X0 X1 ω))
      ⊆ (univ.filter fun ω : Ω0 × (J1 → Salt) => ¬ Function.Injective (X0 ω.1))
        ∪ (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j') := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h0, h1⟩ := hcon
    rw [not_not] at h0
    apply hω
    intro a b hab
    rcases a with x | j <;> rcases b with y | k
    · simp only [hrows, Sum.elim_inl, Sum.inl.injEq] at hab
      rw [h0 hab]
    · simp [hrows] at hab
    · simp [hrows] at hab
    · simp only [hrows, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at hab
      by_contra hne
      exact h1 ⟨j, k, fun h => hne (by rw [h]), hab.1⟩
  have h1 := card_salt_collision_mul_le (Ω0 := Ω0) (J1 := J1) (Salt := Salt)
  have h0 : (univ.filter fun ω : Ω0 × (J1 → Salt) => ¬ Function.Injective (X0 ω.1)).card
      = LeafHiding.collCount X0 * Fintype.card (J1 → Salt) := by
    unfold LeafHiding.collCount
    convert card_filter_fst (J1 := J1) (Salt := Salt) (fun ω0 => ¬ Function.Injective (X0 ω0))
  have hc : LeafHiding.collCount (hrows (Salt := Salt) X0 X1)
      ≤ LeafHiding.collCount X0 * Fintype.card (J1 → Salt)
        + (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j').card := by
    rw [← h0]
    unfold LeafHiding.collCount
    convert (card_le_card hsub).trans (card_union_le _ _)
  calc LeafHiding.collCount (hrows (Salt := Salt) X0 X1) * Fintype.card Salt
      ≤ (LeafHiding.collCount X0 * Fintype.card (J1 → Salt)
        + (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j').card)
          * Fintype.card Salt := Nat.mul_le_mul_right _ hc
    _ = LeafHiding.collCount X0 * Fintype.card (J1 → Salt) * Fintype.card Salt
        + (univ.filter fun ω : Ω0 × (J1 → Salt) => ∃ j j' : J1, j ≠ j' ∧ ω.2 j = ω.2 j').card
          * Fintype.card Salt := by ring
    _ ≤ _ := Nat.add_le_add_left h1 _

/-- **Leaf hiding of the hybrid, explicit form.**  With `N = #proverCoins = |Ω0| * |J1 → Salt|` and
`O = #oracleCoins`:

    (M0 * |Salt|) * |#real - #ideal|
       ≤ (q + |JS|) * (|Salt| * Σ_x e0 x + n1 * M0) * N * O
         + M0 * (#{ω0 | two hidden unsalted rows equal} * |J1 → Salt| * |Salt| + n1^2 * N) * O.

Dividing by `M0 * |Salt| * N * O`:

    advantage ≤ (q + |JS|) * (Σ_x e0 x / M0 + n1 / |Salt|) + delta_0 + n1^2 / |Salt|,

`delta_0 = Pr[two hidden unsalted rows are equal]` (an unconditional probability over the prover
coins; it is an explicit term here, NOT bounded in Lean; paper bound `2^-853.6`,
`notes/hyb-pair.md` Theorem PF). -/
theorem hybrid_leaf_hiding_explicit (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (e0 : J0 → ℕ) (M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ (((q + Fintype.card JS) * (Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + M0 * (LeafHiding.collCount X0 * Fintype.card (J1 → Salt) * Fintype.card Salt
                + Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  refine (hybrid_leaf_hiding z X0 X1 rec D e0 M0 q hg0 hq).trans ?_
  have hc := hybrid_collCount_mul_le (Salt := Salt) X0 X1
  have : (M0 * Fintype.card Salt) * LeafHiding.collCount (hrows (Salt := Salt) X0 X1)
        * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
      ≤ M0 * (LeafHiding.collCount X0 * Fintype.card (J1 → Salt) * Fintype.card Salt
            + Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)))
        * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) := by
    refine Nat.mul_le_mul_right _ ?_
    calc (M0 * Fintype.card Salt) * LeafHiding.collCount (hrows (Salt := Salt) X0 X1)
        = M0 * (LeafHiding.collCount (hrows (Salt := Salt) X0 X1) * Fintype.card Salt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  exact_mod_cast Nat.add_le_add_left this _

/-- **Leaf hiding of the hybrid when the unsalted hidden preimages are pairwise distinct by
construction** (for instance a position-bound level-0 leaf hash: `Rows0 = index × row`).  Then

    advantage ≤ (q + |JS|) * (Σ_x e0 x / M0 + n1 / |Salt|) + n1^2 / |Salt|,

with no pair clause. -/
theorem hybrid_leaf_hiding_explicit_of_injective (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0)
    (X1 : Ω0 → J1 → Rows1) (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (e0 : J0 → ℕ) (M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q)
    (hinj : ∀ ω0, Function.Injective (X0 ω0)) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ ((((q + Fintype.card JS) * (Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0)
            + M0 * Fintype.card J1 ^ 2)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  have h := hybrid_leaf_hiding_explicit (Salt := Salt) z X0 X1 rec D e0 M0 q hg0 hq
  have hc : LeafHiding.collCount X0 = 0 := by
    unfold LeafHiding.collCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ω _
    exact not_not.mpr (hinj ω)
  rw [hc] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

/-! ### Every leaf hash position-bound -/

/-- **Hybrid with position-bound leaf hashes.**  The leaf of index `i` with preimage `σ` is hashed
at the oracle point `enc i σ`, `enc` jointly injective.  If every hidden unsalted row has guessing
probability at most `E0 / M0` given the view, a `q`-query adaptive distinguisher has

    |#real - #ideal| * (M0 * |Salt|) ≤ q * max (E0 * |Salt|) M0 * #coins,

i.e. advantage `≤ q * max (E0 / M0, 1 / |Salt|)`: no sum over leaves, no collision term. -/
theorem hybrid_position_bound {Q : Type*} [Fintype Q]
    (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (enc : J0 ⊕ J1 → Pre Rows0 Salt Rows1 → Q) (henc : PositionBound.EncInj enc)
    (D : Z → (J0 ⊕ J1 → Dig) → PositionBound.Client Q Dig)
    (E0 M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ E0 * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) :
    |((univ.filter (PositionBound.realAcc D (hview (J1 := J1) (Salt := Salt) z)
          (hrows X0 X1) enc)).card : ℤ)
        - ((univ.filter (PositionBound.idealAcc D
          (hview (J1 := J1) (Salt := Salt) z))).card : ℤ)|
        * ((M0 * Fintype.card Salt : ℕ) : ℤ)
      ≤ (q : ℤ) * ((max (E0 * Fintype.card Salt) M0 : ℕ) : ℤ)
          * (Fintype.card (PositionBound.Coins (Ω0 × (J1 → Salt)) Q (J0 ⊕ J1) Dig) : ℤ) := by
  have hG : PositionBound.GuessBound (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1)
      (max (E0 * Fintype.card Salt) M0) (M0 * Fintype.card Salt) := by
    intro z0 i σ
    refine le_trans (by convert hybrid_guess z X0 X1 (fun _ => E0) M0 hg0 i z0 σ)
      (Nat.mul_le_mul_right _ ?_)
    rcases i with x | j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have key := PositionBound.position_bound_leaf_hiding_abs D
    (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) henc hq hG
  convert key

end

/-! ### The linear instance: unsalted rows affine-uniform of dimension `d_x` given the view -/

section Linear

open Module LinearMap

variable {F E U W Dat : Type*} [Field F] [Fintype F]
  [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] [Fintype W] [Fintype Dat]
variable {J0 J1 JS Rows0 Rows1 Salt Dig : Type*}
  [Fintype J0] [Fintype J1] [Fintype JS]
  [Fintype Rows0] [Fintype Rows1] [Fintype Salt] [Fintype Dig]
variable {K : J0 → Type*} [∀ x, AddCommGroup (K x)] [∀ x, Module F (K x)]

omit [Fintype W] [Fintype J0] [Fintype Rows0] in
/-- **Guessing bound of an unsalted row in the linear model of `Main.lean`.**  Pads `r` uniform,
message `G r + ι δ`, view `(δ, Vu m)`, row `enc x (Au x m)` with `enc x` injective.  If
`dx ≤ excess (Vu ∘ G) (Au x ∘ G)` (the row keeps at least `dx` free field elements given the view)
and `dx ≤ Dmax`, then `Pr[row = σ | view] ≤ |F|^(Dmax - dx) / |F|^Dmax = |F|^(-dx)`. -/
theorem linear_guess (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J0, U →ₗ[F] K x) (enc : ∀ x, K x → Rows0)
    (henc : ∀ x, Function.Injective (enc x)) (x : J0) {dx Dmax : ℕ}
    (hdx : dx ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G)) (hD : dx ≤ Dmax) (z0 : Dat × W) (σ : Rows0) :
    (univ.filter fun ω : Dat × E =>
        Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = σ).card
        * Fintype.card F ^ Dmax
      ≤ Fintype.card F ^ (Dmax - dx)
        * (univ.filter fun ω : Dat × E => Main.view G Vu ι ω = z0).card := by
  classical
  have h1 : (univ.filter fun ω : Dat × E =>
        Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = σ).card * Fintype.card F ^ dx
      ≤ (univ.filter fun ω : Dat × E => Main.view G Vu ι ω = z0).card := by
    by_cases hσ : ∃ k, enc x k = σ
    · obtain ⟨k, rfl⟩ := hσ
      have e : (univ.filter fun ω : Dat × E =>
            Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = enc x k)
          = univ.filter fun ω : Dat × E =>
            Main.view G Vu ι ω = z0 ∧ Au x (Main.msg G ι ω) = k := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, (henc x).eq_iff]
      rw [e]
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Main.card_guess_mul_le G Vu ι (Au x) z0 k)
      exact Nat.pow_le_pow_right Fintype.card_pos hdx
    · have e : (univ.filter fun ω : Dat × E =>
            Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = σ) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ω - ⟨-, h⟩
        exact hσ ⟨_, h⟩
      rw [e, card_empty, zero_mul]
      exact Nat.zero_le _
  have hpow : Fintype.card F ^ Dmax = Fintype.card F ^ dx * Fintype.card F ^ (Dmax - dx) := by
    rw [← pow_add, Nat.add_sub_cancel' hD]
  calc _ = (univ.filter fun ω : Dat × E =>
            Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = σ).card * Fintype.card F ^ dx
          * Fintype.card F ^ (Dmax - dx) := by rw [hpow, mul_assoc]
    _ ≤ (univ.filter fun ω : Dat × E => Main.view G Vu ι ω = z0).card
          * Fintype.card F ^ (Dmax - dx) := Nat.mul_le_mul_right _ h1
    _ = _ := Nat.mul_comm _ _

/-- **The hybrid leaf-hiding hop in the linear model** (one fixed public datum).

Prover coins `((δ, r), s)`: data `δ`, pads `r` uniform on `E`, hidden salts `s : J1 → Salt` uniform
and independent.  Hidden unsalted leaf `x : J0` has row `enc x (Au x m)`, `m = G r + ι δ`, and keeps
`dx x ≤ excess` free field elements given the view `(δ, Vu m)`, `dx x ≤ Dmax`.  Hidden salted leaf
`j : J1` has preimage `(s j, X1 (δ, r) j)` with `X1` ARBITRARY.  Then, for a `q`-query adaptive
distinguisher that also receives the digests of `|JS|` simulable leaves,

    (|F|^Dmax * |Salt|) * |#real - #ideal|
      ≤ (q + |JS|) * (|Salt| * Σ_x |F|^(Dmax - dx x) + n1 * |F|^Dmax) * N * O
        + |F|^Dmax * (#{(δ, r) | two hidden unsalted encoded rows equal} * |J1 → Salt| * |Salt|
                      + n1^2 * N) * O,

that is

    advantage ≤ (q + |JS|) * (Σ_x |F|^(-dx x) + n1 / |Salt|) + delta_0 + n1^2 / |Salt|.

With `dx x ≥ 2` for all `x`, `|F| = 2^128`, `|Salt| = 2^256`:
`(q + |JS|) * (n0 + n1) * 2^-256 + delta_0 + n1^2 * 2^-256` (`HybridNumbers`). -/
theorem hybrid_leaf_hiding_linear (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J0, U →ₗ[F] K x) (enc : ∀ x, K x → Rows0)
    (henc : ∀ x, Function.Injective (enc x))
    (X1 : Dat × E → J1 → Rows1) (rec : JS → Dat × W → Pre Rows0 Salt Rows1)
    (D : Dat × W → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (dx : J0 → ℕ) (Dmax q : ℕ)
    (hdx : ∀ x, dx x ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G) ∧ dx x ≤ Dmax)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((Fintype.card F ^ Dmax * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) (Main.view G Vu ι))
              (hrows (fun ω x => enc x (Au x (Main.msg G ι ω))) X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) (Main.view G Vu ι)) rec D : ℤ)|
      ≤ (((q + Fintype.card JS)
              * (Fintype.card Salt * (∑ x, Fintype.card F ^ (Dmax - dx x))
                  + Fintype.card J1 * Fintype.card F ^ Dmax)
            * Fintype.card ((Dat × E) × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + Fintype.card F ^ Dmax
            * (LeafHiding.collCount (fun (ω : Dat × E) x => enc x (Au x (Main.msg G ι ω)))
                  * Fintype.card (J1 → Salt) * Fintype.card Salt
                + Fintype.card J1 ^ 2 * Fintype.card ((Dat × E) × (J1 → Salt)))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  classical
  refine hybrid_leaf_hiding_explicit (Salt := Salt) (Main.view G Vu ι)
    (fun ω x => enc x (Au x (Main.msg G ι ω))) X1 rec D
    (fun x => Fintype.card F ^ (Dmax - dx x)) (Fintype.card F ^ Dmax) q ?_ hq
  intro x z0 σ
  convert linear_guess G Vu ι Au enc henc x (hdx x).1 (hdx x).2 z0 σ

end Linear

/-! ### Probability form -/

section PrForm

variable {Ω0 Z J0 J1 JS Rows0 Rows1 Salt Dig : Type*}
  [Fintype Ω0] [Fintype Z] [Fintype J0] [Fintype J1] [Fintype JS]
  [Fintype Rows0] [Fintype Rows1] [Fintype Salt] [Fintype Dig]

/-- **Leaf hiding of the hybrid, probability form** (`TwoTier.pr` = uniform probability on a finite
coin type).  Under the hypotheses of `hybrid_leaf_hiding`, with `M0 > 0`:

    |Pr[real = 1] - Pr[ideal = 1]|
       ≤ (q + |JS|) * (Σ_x e0 x / M0 + n1 / |Salt|)
         + Pr[two hidden unsalted rows are equal] + n1^2 / |Salt|.

The first probability is over prover coins `(ω0, s)`, the oracle `H` and the ideal labels; the
pair-clause probability is over `ω0`. -/
theorem hybrid_leaf_hiding_pr [Nonempty Ω0] [Nonempty Salt]
    (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (e0 : J0 → ℕ) (M0 q : ℕ) (hM0 : 0 < M0)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    |TwoTier.pr (fun c : (Ω0 × (J1 → Salt))
            × LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          LeafHiding.realAcc (hview z) (hrows X0 X1) rec D c.1 c.2 = true)
        - TwoTier.pr (fun c : (Ω0 × (J1 → Salt))
            × LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          LeafHiding.idealAccZ rec D (hview z c.1) c.2 = true)|
      ≤ ((q + Fintype.card JS : ℕ) : ℚ)
          * (((∑ x, e0 x : ℕ) : ℚ) / M0 + (Fintype.card J1 : ℚ) / Fintype.card Salt)
        + TwoTier.pr (fun ω0 : Ω0 => ¬ Function.Injective (X0 ω0))
        + (Fintype.card J1 : ℚ) ^ 2 / Fintype.card Salt := by
  have h := hybrid_leaf_hiding_explicit (Salt := Salt) z X0 X1 rec D e0 M0 q hg0 hq
  set R := LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D with hRdef
  set I := LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D with hIdef
  set O := Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) with hOdef
  set P := Fintype.card (J1 → Salt) with hPdef
  set S := Fintype.card Salt with hSdef
  set c0 := LeafHiding.collCount X0 with hc0def
  set N0 := Fintype.card Ω0 with hN0def
  have hW : Fintype.card (Ω0 × (J1 → Salt)) = N0 * P := Fintype.card_prod _ _
  rw [hW] at h
  have hN0 : (0 : ℚ) < N0 := by exact_mod_cast Fintype.card_pos (α := Ω0)
  have hS : (0 : ℚ) < S := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hP : (0 : ℚ) < P := by exact_mod_cast Fintype.card_pos (α := J1 → Salt)
  have hM : (0 : ℚ) < M0 := by exact_mod_cast hM0
  have hcR : (univ.filter fun c : (Ω0 × (J1 → Salt))
            × LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          LeafHiding.realAcc (hview z) (hrows X0 X1) rec D c.1 c.2 = true).card = R := by
    rw [hRdef]
    unfold LeafHiding.realCount
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      (fun c hc => ⟨c, ?_, rfl⟩)
    · simpa only [mem_filter, mem_univ, true_and] using hc
    · simpa only [mem_filter, mem_univ, true_and] using hc
  have hcI : (univ.filter fun c : (Ω0 × (J1 → Salt))
            × LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          LeafHiding.idealAccZ rec D (hview z c.1) c.2 = true).card = I := by
    rw [hIdef]
    unfold LeafHiding.idealCount
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      (fun c hc => ⟨c, ?_, rfl⟩)
    · simpa only [mem_filter, mem_univ, true_and] using hc
    · simpa only [mem_filter, mem_univ, true_and] using hc
  have hprR : TwoTier.pr (fun c : (Ω0 × (J1 → Salt))
            × LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          LeafHiding.realAcc (hview z) (hrows X0 X1) rec D c.1 c.2 = true)
      = (R : ℚ) / ((N0 : ℚ) * P * O) := by
    rw [TwoTier.pr_eq_card_div, hcR, Fintype.card_prod, hW]
    push_cast
    rfl
  have hprI : TwoTier.pr (fun c : (Ω0 × (J1 → Salt))
            × LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1) =>
          LeafHiding.idealAccZ rec D (hview z c.1) c.2 = true)
      = (I : ℚ) / ((N0 : ℚ) * P * O) := by
    rw [TwoTier.pr_eq_card_div, hcI, Fintype.card_prod, hW]
    push_cast
    rfl
  have hpr0 : TwoTier.pr (fun ω0 : Ω0 => ¬ Function.Injective (X0 ω0)) = (c0 : ℚ) / N0 := by
    rw [TwoTier.pr_eq_card_div]
    rfl
  rw [hprR, hprI, hpr0, div_sub_div_same, abs_div]
  have hq' : ((M0 * S : ℕ) : ℚ) * |(R : ℚ) - (I : ℚ)|
      ≤ (((q + Fintype.card JS) * (S * (∑ x, e0 x) + Fintype.card J1 * M0) * (N0 * P) * O
          + M0 * (c0 * P * S + Fintype.card J1 ^ 2 * (N0 * P)) * O : ℕ) : ℚ) := by
    have := (Int.cast_le (R := ℚ)).mpr h
    push_cast at this ⊢
    simpa using this
  rcases Nat.eq_zero_or_pos O with hO0 | hOpos
  · rw [hO0]
    simp only [Nat.cast_zero, mul_zero, abs_zero, div_zero]
    have := TwoTier.pr_nonneg (fun ω0 : Ω0 => ¬ Function.Injective (X0 ω0))
    rw [hpr0] at this
    positivity
  · have hO : (0 : ℚ) < O := by exact_mod_cast hOpos
    have hden : (0 : ℚ) < (N0 : ℚ) * P * O := by positivity
    rw [abs_of_pos hden, div_le_iff₀ hden]
    have hMS : (0 : ℚ) < ((M0 * S : ℕ) : ℚ) := by push_cast; positivity
    refine le_of_mul_le_mul_left (le_trans hq' (le_of_eq ?_)) hMS
    push_cast
    field_simp
    ring

end PrForm

end Hybrid
end HinokiZK

#print axioms HinokiZK.Hybrid.card_salt_coord_mul_le
#print axioms HinokiZK.Hybrid.hybrid_guess
#print axioms HinokiZK.Hybrid.hybrid_hit_count
#print axioms HinokiZK.Hybrid.hybrid_adaptive_hit
#print axioms HinokiZK.Hybrid.hybrid_leaf_hiding
#print axioms HinokiZK.Hybrid.hybrid_collCount_mul_le
#print axioms HinokiZK.Hybrid.hybrid_leaf_hiding_explicit
#print axioms HinokiZK.Hybrid.hybrid_leaf_hiding_explicit_of_injective
#print axioms HinokiZK.Hybrid.hybrid_position_bound
#print axioms HinokiZK.Hybrid.linear_guess
#print axioms HinokiZK.Hybrid.hybrid_leaf_hiding_linear
#print axioms HinokiZK.Hybrid.hybrid_leaf_hiding_pr
