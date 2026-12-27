/-
# HinokiZK.HybridReal: the hybrid's mixed per-query coefficient, and the real profiles at 3,072 pads

Part 1 (abstract random-oracle lemma, no hypothesis about Hinoki).  `LeafHiding.hit_count` charges
one oracle query with the SUM over hidden leaves of their guessing bounds.  Here the hypothesis is
per oracle POINT: for every view `z0` and point `σ`,

    Σ_i #{ω | z ω = z0 ∧ X ω i = σ} * M ≤ B * #{ω | z ω = z0}

(the expected number of hidden leaves whose preimage is `σ`, given the view, is at most `B / M`).
`leafHiding_pt_abs` is L5 with coefficient `(q + |JS|) * B / M` per run.

Part 2 (hybrid).  Preimages `Rows0 ⊕ (Salt × Rows1)`: the two leaf hashes have disjoint domains,
so one query can hit unsalted leaves or salted leaves, not both.  `hybrid_point` gives
`B = max (E0 * |Salt|) (n1 * M0)` over the denominator `M0 * |Salt|`, where `E0 / M0` bounds the
per-point sum of the UNSALTED leaves, and `hybrid_mixed` is the single statement

    advantage ≤ (q + |JS|) * max (E0 / M0) (n1 / |Salt|) + delta_0 + n1^2 / |Salt|.

* position-bound unsalted leaves (`X0 ω x = (x, Y ω x)`): `E0` = the per-leaf bound, `delta_0 = 0`
  (`hybrid_mixed_position_bound`);
* position-free unsalted leaves: `E0 = Σ_x e0 x` (`hybrid_mixed_position_free`);
* linear model of `Main.lean`, every hidden unsalted row with excess `≥ d`
  (`hybrid_mixed_linear_position_bound`, `hybrid_mixed_linear_position_free`).

Part 3: hypothesis-free arithmetic for the real pinned profiles at `PAD_WORDS = 3072`
(`notes` of the 3,072-pad study).  The row counts, query counts and transcript counts are INPUTS
read from the code (`Policy::new`); nothing in Part 3 is a statement about Hinoki's matrices.

NOT proved here: that Hinoki's hidden level-0 rows satisfy the excess hypothesis (`d_x ≥ 2`; that
is the tier-1 event), A4, the PRG and Fiat-Shamir hops, `delta_0` (paper bound, Theorem PF).
-/
import HinokiZK.Hybrid

namespace HinokiZK
namespace HybridReal

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-! ## Part 1: L5 with a per-point guessing hypothesis -/

section Point

open LeafHiding

variable {Rows Dig Ω Z JH JS : Type*} [Fintype Ω] [Fintype Z] [Fintype Rows] [Fintype Dig]
  [Fintype JH] [Fintype JS]

/-- **Hit count, per-point hypothesis.**  If for every view `z0` and point `σ` the number of
(coin, leaf) pairs with `X ω i = σ` in the fibre of `z0` is at most `B / M` times the fibre, then
for view-dependent target sets of at most `q` points the hit probability is at most `q * B / M`. -/
theorem hit_count_pt (z : Ω → Z) (X : Ω → JH → Rows) (B M : ℕ)
    (hg : ∀ z0 σ, (∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M
        ≤ B * (univ.filter (fun ω => z ω = z0)).card)
    (S : Z → Finset Rows) (q : ℕ) (hS : ∀ z0, (S z0).card ≤ q) :
    (univ.filter (fun ω => ∃ i, X ω i ∈ S (z ω))).card * M ≤ q * B * Fintype.card Ω := by
  have hfib : ∀ z0, (univ.filter (fun ω => z ω = z0 ∧ ∃ i, X ω i ∈ S z0)).card * M
      ≤ q * B * (univ.filter (fun ω => z ω = z0)).card := by
    intro z0
    have hsub : univ.filter (fun ω => z ω = z0 ∧ ∃ i, X ω i ∈ S z0)
        ⊆ (S z0).biUnion (fun σ => univ.biUnion
            (fun i => univ.filter (fun ω => z ω = z0 ∧ X ω i = σ))) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
      obtain ⟨h1, i, hi⟩ := hω
      exact ⟨X ω i, hi, i, h1, rfl⟩
    have hcard : (univ.filter (fun ω => z ω = z0 ∧ ∃ i, X ω i ∈ S z0)).card
        ≤ ∑ σ ∈ S z0, ∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card :=
      (card_le_card hsub).trans (card_biUnion_le.trans
        (sum_le_sum (fun σ _ => card_biUnion_le)))
    calc (univ.filter (fun ω => z ω = z0 ∧ ∃ i, X ω i ∈ S z0)).card * M
        ≤ (∑ σ ∈ S z0, ∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M :=
          Nat.mul_le_mul_right _ hcard
      _ = ∑ σ ∈ S z0, (∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M := by
          rw [sum_mul]
      _ ≤ ∑ _σ ∈ S z0, B * (univ.filter (fun ω => z ω = z0)).card :=
          sum_le_sum (fun σ _ => hg z0 σ)
      _ = (S z0).card * (B * (univ.filter (fun ω => z ω = z0)).card) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ q * (B * (univ.filter (fun ω => z ω = z0)).card) := Nat.mul_le_mul_right _ (hS z0)
      _ = q * B * (univ.filter (fun ω => z ω = z0)).card := by ring
  have hsplit : (univ.filter (fun ω => ∃ i, X ω i ∈ S (z ω))).card
      = ∑ z0, (univ.filter (fun ω => z ω = z0 ∧ ∃ i, X ω i ∈ S z0)).card := by
    rw [card_eq_sum_card_fiberwise (f := z) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun z0 _ => ?_)
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
  have htot : Fintype.card Ω = ∑ z0, (univ.filter (fun ω => z ω = z0)).card := by
    rw [← card_univ (α := Ω)]
    exact card_eq_sum_card_fiberwise (f := z) (t := univ) (fun _ _ => mem_univ _)
  rw [hsplit, sum_mul, htot, mul_sum]
  exact sum_le_sum (fun z0 _ => hfib z0)

/-- Total number of hits `(ω, H, u)` under the per-point hypothesis. -/
theorem total_hit_pt (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (B M q : ℕ)
    (hg : ∀ z0 σ, (∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M
        ≤ B * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    (∑ ω, (univ.filter (fun p : OCoins Rows Dig JH =>
        ∃ i, X ω i ∈ touched rec D (z ω) p)).card) * M
      ≤ (q + Fintype.card JS) * B * Fintype.card Ω * Fintype.card (OCoins Rows Dig JH) := by
  rw [← card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) =>
    ∃ i, X ω i ∈ touched rec D (z ω) p), card_filter_prod_right (fun ω (p : OCoins Rows Dig JH) =>
    ∃ i, X ω i ∈ touched rec D (z ω) p), sum_mul]
  calc ∑ p : OCoins Rows Dig JH,
        (univ.filter (fun ω => ∃ i, X ω i ∈ touched rec D (z ω) p)).card * M
      ≤ ∑ _p : OCoins Rows Dig JH, (q + Fintype.card JS) * B * Fintype.card Ω :=
        sum_le_sum (fun p _ => hit_count_pt z X B M hg (fun z0 => touched rec D z0 p) _
          (fun z0 => card_touched_le rec D q hq z0 p))
    _ = (q + Fintype.card JS) * B * Fintype.card Ω * Fintype.card (OCoins Rows Dig JH) := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- Error bound with a per-point coefficient, scaled by `M * #coins`. -/
noncomputable def errPt (X : Ω → JH → Rows) (B M q : ℕ) (JS : Type*) [Fintype JS] : ℕ :=
  (q + Fintype.card JS) * B * Fintype.card Ω * Fintype.card (OCoins Rows Dig JH)
    + M * collCount X * Fintype.card (OCoins Rows Dig JH)

theorem coll_sum (X : Ω → JH → Rows) :
    (∑ ω : Ω, (if Function.Injective (X ω) then 0 else Fintype.card (OCoins Rows Dig JH)))
      = collCount X * Fintype.card (OCoins Rows Dig JH) := by
  unfold collCount
  rw [card_filter, sum_mul]
  refine sum_congr rfl (fun ω _ => ?_)
  by_cases hx : Function.Injective (X ω) <;> simp [hx]

theorem leafHiding_pt_real_le (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (B M q : ℕ)
    (hg : ∀ z0 σ, (∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M
        ≤ B * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    M * realCount z X rec D
      ≤ M * idealCount z rec D + errPt (Rows := Rows) (Dig := Dig) X B M q JS := by
  have hper : ∀ ω, (univ.filter (fun p : OCoins Rows Dig JH => realAcc z X rec D ω p = true)).card
      ≤ (univ.filter (fun p : OCoins Rows Dig JH => idealAccZ rec D (z ω) p = true)).card
        + (univ.filter (fun p : OCoins Rows Dig JH => ∃ i, X ω i ∈ touched rec D (z ω) p)).card
        + (if Function.Injective (X ω) then 0 else Fintype.card (OCoins Rows Dig JH)) := by
    intro ω
    by_cases hx : Function.Injective (X ω)
    · simpa [hx] using (per_omega z X rec D ω hx).1
    · simp only [hx, ↓reduceIte]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
  have hsum := sum_le_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => hper ω)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hhit := total_hit_pt z X rec D B M q hg hq
  unfold realCount idealCount errPt
  rw [card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => realAcc z X rec D ω p = true),
    card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => idealAccZ rec D (z ω) p = true)]
  rw [coll_sum] at hsum
  nlinarith [Nat.mul_le_mul_left M hsum]

theorem leafHiding_pt_ideal_le (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (B M q : ℕ)
    (hg : ∀ z0 σ, (∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M
        ≤ B * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    M * idealCount z rec D
      ≤ M * realCount z X rec D + errPt (Rows := Rows) (Dig := Dig) X B M q JS := by
  have hper : ∀ ω, (univ.filter (fun p : OCoins Rows Dig JH => idealAccZ rec D (z ω) p = true)).card
      ≤ (univ.filter (fun p : OCoins Rows Dig JH => realAcc z X rec D ω p = true)).card
        + (univ.filter (fun p : OCoins Rows Dig JH => ∃ i, X ω i ∈ touched rec D (z ω) p)).card
        + (if Function.Injective (X ω) then 0 else Fintype.card (OCoins Rows Dig JH)) := by
    intro ω
    by_cases hx : Function.Injective (X ω)
    · simpa [hx] using (per_omega z X rec D ω hx).2
    · simp only [hx, ↓reduceIte]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
  have hsum := sum_le_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => hper ω)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hhit := total_hit_pt z X rec D B M q hg hq
  unfold realCount idealCount errPt
  rw [card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => realAcc z X rec D ω p = true),
    card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => idealAccZ rec D (z ω) p = true)]
  rw [coll_sum] at hsum
  nlinarith [Nat.mul_le_mul_left M hsum]

/-- **L5 with a per-point guessing hypothesis.**
`M * |#real - #ideal| ≤ (q + |JS|) * B * |Ω| * #oracleCoins + M * #{ω | X ω not injective} * #oracleCoins`,
i.e. advantage `≤ (q + |JS|) * B / M + delta`. -/
theorem leafHiding_pt_abs (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (B M q : ℕ)
    (hg : ∀ z0 σ, (∑ i, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M
        ≤ B * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    (M : ℤ) * |(realCount z X rec D : ℤ) - (idealCount z rec D : ℤ)|
      ≤ (errPt (Rows := Rows) (Dig := Dig) X B M q JS : ℤ) := by
  have h1 := leafHiding_pt_real_le z X rec D B M q hg hq
  have h2 := leafHiding_pt_ideal_le z X rec D B M q hg hq
  have h1' : (M : ℤ) * realCount z X rec D
      ≤ M * idealCount z rec D + errPt (Rows := Rows) (Dig := Dig) X B M q JS := by
    exact_mod_cast h1
  have h2' : (M : ℤ) * idealCount z rec D
      ≤ M * realCount z X rec D + errPt (Rows := Rows) (Dig := Dig) X B M q JS := by
    exact_mod_cast h2
  rcases abs_cases ((realCount z X rec D : ℤ) - (idealCount z rec D : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith

end Point

/-! ## Part 2: the hybrid's mixed coefficient -/

section Mixed

open Hybrid

variable {Ω0 Z J0 J1 JS Rows0 Rows1 Salt Dig : Type*}
  [Fintype Ω0] [Fintype Z] [Fintype J0] [Fintype J1] [Fintype JS]
  [Fintype Rows0] [Fintype Rows1] [Fintype Salt] [Fintype Dig]

/-- **Per-point bound of the hybrid.**  If, given the view, the expected number of hidden UNSALTED
leaves whose row equals a given point is at most `E0 / M0`, then the expected number of hidden
leaves (unsalted or salted) whose preimage equals a given oracle point is at most
`max (E0 / M0) (n1 / |Salt|)`.  No hypothesis on the salted rows. -/
theorem hybrid_point (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1) (E0 M0 : ℕ)
    (hpt0 : ∀ z0 σ, (∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card) * M0
        ≤ E0 * (univ.filter fun ω0 => z ω0 = z0).card)
    (z0 : Z) (σ : Pre Rows0 Salt Rows1) :
    (∑ i : J0 ⊕ J1, (univ.filter fun ω : Ω0 × (J1 → Salt) =>
        hview z ω = z0 ∧ hrows X0 X1 ω i = σ).card) * (M0 * Fintype.card Salt)
      ≤ max (E0 * Fintype.card Salt) (Fintype.card J1 * M0)
        * (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card := by
  have hV : (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card
      = (univ.filter fun ω0 => z ω0 = z0).card * Fintype.card (J1 → Salt) :=
    card_filter_fst (fun ω0 => z ω0 = z0)
  rw [Fintype.sum_sum_type]
  rcases σ with σ0 | τ
  · have hr : ∀ j : J1, (univ.filter fun ω : Ω0 × (J1 → Salt) =>
          hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inr j) = Sum.inl σ0).card = 0 := by
      intro j
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro ω - ⟨-, h⟩
      simp [hrows] at h
    have hl : ∀ x : J0, (univ.filter fun ω : Ω0 × (J1 → Salt) =>
          hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inl x) = Sum.inl σ0).card
        = (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0).card * Fintype.card (J1 → Salt) := by
      intro x
      have e : (univ.filter fun ω : Ω0 × (J1 → Salt) =>
            hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inl x) = Sum.inl σ0)
          = univ.filter fun ω : Ω0 × (J1 → Salt) => z ω.1 = z0 ∧ X0 ω.1 x = σ0 := by
        ext ω
        simp [hview, hrows]
      rw [e]
      convert card_filter_fst (J1 := J1) (Salt := Salt) (fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0)
    simp only [hr, hl, sum_const_zero, add_zero]
    rw [← sum_mul, hV]
    calc (∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0).card)
            * Fintype.card (J1 → Salt) * (M0 * Fintype.card Salt)
        = ((∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ0).card) * M0)
            * (Fintype.card (J1 → Salt) * Fintype.card Salt) := by ring
      _ ≤ (E0 * (univ.filter fun ω0 => z ω0 = z0).card)
            * (Fintype.card (J1 → Salt) * Fintype.card Salt) :=
          Nat.mul_le_mul_right _ (hpt0 z0 σ0)
      _ = E0 * Fintype.card Salt
            * ((univ.filter fun ω0 => z ω0 = z0).card * Fintype.card (J1 → Salt)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  · have hl : ∀ x : J0, (univ.filter fun ω : Ω0 × (J1 → Salt) =>
          hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inl x) = Sum.inr τ).card = 0 := by
      intro x
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro ω - ⟨-, h⟩
      simp [hrows] at h
    have htriv : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ M0 * (univ.filter fun ω0 => z ω0 = z0).card := by
      intro x z0 σ
      rw [mul_comm]
      refine Nat.mul_le_mul_left _ (card_le_card ?_)
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact hω.1
    have hr : ∀ j : J1, (univ.filter fun ω : Ω0 × (J1 → Salt) =>
          hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inr j) = Sum.inr τ).card
          * (M0 * Fintype.card Salt)
        ≤ M0 * (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card := by
      intro j
      have h := hybrid_guess (Salt := Salt) z X0 X1 (fun _ => M0) M0 htriv (Sum.inr j) z0
        (Sum.inr τ)
      simpa [hnum] using h
    simp only [hl, sum_const_zero, zero_add]
    rw [sum_mul]
    calc ∑ j : J1, (univ.filter fun ω : Ω0 × (J1 → Salt) =>
            hview z ω = z0 ∧ hrows X0 X1 ω (Sum.inr j) = Sum.inr τ).card
            * (M0 * Fintype.card Salt)
        ≤ ∑ _j : J1, M0 * (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card :=
          sum_le_sum (fun j _ => hr j)
      _ = Fintype.card J1 * M0
            * (univ.filter fun ω : Ω0 × (J1 → Salt) => hview z ω = z0).card := by
          rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

/-- The hybrid's mixed coefficient with the collision count of all hidden preimages. -/
theorem hybrid_mixed_raw (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (E0 M0 q : ℕ)
    (hpt0 : ∀ z0 σ, (∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card) * M0
        ≤ E0 * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ (((q + Fintype.card JS) * max (E0 * Fintype.card Salt) (Fintype.card J1 * M0)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + (M0 * Fintype.card Salt)
            * LeafHiding.collCount (hrows (Salt := Salt) X0 X1)
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  have h := leafHiding_pt_abs (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D
    (max (E0 * Fintype.card Salt) (Fintype.card J1 * M0)) (M0 * Fintype.card Salt) q
    (fun z0 σ => by convert hybrid_point z X0 X1 E0 M0 hpt0 z0 σ) hq
  simp only [errPt] at h
  convert h

/-- **The hybrid's mixed coefficient, single statement.**  Level-0 leaves unsalted, level-1 leaves
salted and position-free, two leaf hashes with disjoint domains.  Hypothesis on the unsalted
leaves only: per point, `Σ_x Pr[row_x = σ | view] ≤ E0 / M0`.  With `N = #proverCoins`,
`O = #oracleCoins`:

    (M0 * |Salt|) * |#real - #ideal|
      ≤ (q + |JS|) * max (E0 * |Salt|) (n1 * M0) * N * O
        + M0 * (#{ω0 | two hidden unsalted preimages equal} * |J1 → Salt| * |Salt| + n1^2 * N) * O,

i.e. `advantage ≤ (q + |JS|) * max (E0 / M0) (n1 / |Salt|) + delta_0 + n1^2 / |Salt|`. -/
theorem hybrid_mixed (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (E0 M0 q : ℕ)
    (hpt0 : ∀ z0 σ, (∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card) * M0
        ≤ E0 * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ (((q + Fintype.card JS) * max (E0 * Fintype.card Salt) (Fintype.card J1 * M0)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + M0 * (LeafHiding.collCount X0 * Fintype.card (J1 → Salt) * Fintype.card Salt
                + Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  refine (hybrid_mixed_raw z X0 X1 rec D E0 M0 q hpt0 hq).trans ?_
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

/-- Position-free unsalted leaves: per-leaf bounds `e0 x / M0` give the per-point bound
`(Σ_x e0 x) / M0`. -/
theorem point_of_leaf (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (e0 : J0 → ℕ) (M0 : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card) (z0 : Z) (σ : Rows0) :
    (∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card) * M0
      ≤ (∑ x, e0 x) * (univ.filter fun ω0 => z ω0 = z0).card := by
  rw [sum_mul, sum_mul]
  exact sum_le_sum (fun x _ => hg0 x z0 σ)

/-- Position-bound unsalted leaves: the preimage determines its leaf (`tag (X0 ω x) = x`, e.g.
`preimage_x = (x, row_x)` or `tag(x) || row_x`).  Then a per-leaf bound `E / M0` IS the per-point
bound, because a point can only be the preimage of the leaf it names. -/
theorem point_of_tagged (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (tag : Rows0 → J0)
    (htag : ∀ ω0 x, tag (X0 ω0 x) = x) (E M0 : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ E * (univ.filter fun ω0 => z ω0 = z0).card) (z0 : Z) (σ : Rows0) :
    (∑ x, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card) * M0
      ≤ E * (univ.filter fun ω0 => z ω0 = z0).card := by
  have hz : ∀ x ∈ (univ : Finset J0), x ≠ tag σ →
      (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card = 0 := by
    intro x _ hx
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ω - ⟨-, h⟩
    exact hx (by rw [← h, htag])
  rw [sum_eq_single_of_mem (tag σ) (mem_univ _) hz]
  exact hg0 (tag σ) z0 σ

/-- **Hybrid, position-free unsalted leaves, mixed coefficient.**
`advantage ≤ (q + |JS|) * max (Σ_x e0 x / M0) (n1 / |Salt|) + delta_0 + n1^2 / |Salt|`
(compare `Hybrid.hybrid_leaf_hiding_explicit`, which has the sum of the two instead of the max). -/
theorem hybrid_mixed_position_free (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (e0 : J0 → ℕ) (M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ e0 x * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ (((q + Fintype.card JS) * max ((∑ x, e0 x) * Fintype.card Salt) (Fintype.card J1 * M0)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + M0 * (LeafHiding.collCount X0 * Fintype.card (J1 → Salt) * Fintype.card Salt
                + Fintype.card J1 ^ 2 * Fintype.card (Ω0 × (J1 → Salt)))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) :=
  hybrid_mixed z X0 X1 rec D (∑ x, e0 x) M0 q (point_of_leaf z X0 e0 M0 hg0) hq

/-- **Hybrid, position-bound unsalted leaves and position-free salted leaves, mixed coefficient.**
The unsalted preimage determines its leaf (`tag (X0 ω x) = x`); every hidden unsalted preimage has
guessing probability `≤ E / M0` given the view.  Then

    (M0 * |Salt|) * |#real - #ideal|
      ≤ ((q + |JS|) * max (E * |Salt|) (n1 * M0) + M0 * n1^2) * N * O,

i.e. `advantage ≤ (q + |JS|) * max (E / M0) (n1 / |Salt|) + n1^2 / |Salt|`: no sum over the
unsalted leaves and no pair clause. -/
theorem hybrid_mixed_position_bound (z : Ω0 → Z) (X0 : Ω0 → J0 → Rows0) (X1 : Ω0 → J1 → Rows1)
    (tag : Rows0 → J0) (htag : ∀ ω0 x, tag (X0 ω0 x) = x)
    (rec : JS → Z → Pre Rows0 Salt Rows1)
    (D : Z → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (E M0 q : ℕ)
    (hg0 : ∀ x z0 σ, (univ.filter fun ω0 => z ω0 = z0 ∧ X0 ω0 x = σ).card * M0
        ≤ E * (univ.filter fun ω0 => z ω0 = z0).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((M0 * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) z) (hrows X0 X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) z) rec D : ℤ)|
      ≤ ((((q + Fintype.card JS) * max (E * Fintype.card Salt) (Fintype.card J1 * M0)
            + M0 * Fintype.card J1 ^ 2)
            * Fintype.card (Ω0 × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ)
          : ℤ) := by
  have h := hybrid_mixed (Salt := Salt) z X0 X1 rec D E M0 q
    (point_of_tagged z X0 tag htag E M0 hg0) hq
  have hc : LeafHiding.collCount X0 = 0 := by
    unfold LeafHiding.collCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ω _
    refine not_not.mpr (fun a b hab => ?_)
    rw [← htag ω a, hab, htag]
  rw [hc] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end Mixed

/-! ### The linear model of `Main.lean` -/

section Linear

open Module LinearMap Hybrid

variable {F E U W Dat : Type*} [Field F] [Fintype F]
  [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] [Fintype W] [Fintype Dat]
variable {J0 J1 JS Rows0 Rows1 Salt Dig : Type*}
  [Fintype J0] [Fintype J1] [Fintype JS]
  [Fintype Rows0] [Fintype Rows1] [Fintype Salt] [Fintype Dig]
variable {K : J0 → Type*} [∀ x, AddCommGroup (K x)] [∀ x, Module F (K x)]

/-- Per-leaf guessing bound `|F|^(-d)` from excess `≥ d` (`Hybrid.linear_guess` with `Dmax = d`). -/
theorem linear_guess_d (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J0, U →ₗ[F] K x) (enc : ∀ x, K x → Rows0)
    (henc : ∀ x, Function.Injective (enc x)) (d : ℕ)
    (hd : ∀ x, d ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G)) (x : J0) (z0 : Dat × W) (σ : Rows0) :
    (univ.filter fun ω : Dat × E =>
        Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = σ).card * Fintype.card F ^ d
      ≤ 1 * (univ.filter fun ω : Dat × E => Main.view G Vu ι ω = z0).card := by
  have h := linear_guess G Vu ι Au enc henc x (hd x) le_rfl z0 σ
  rw [Nat.sub_self, pow_zero] at h
  convert h

/-- **Hybrid in the linear model, position-bound unsalted leaves.**  Pads `r` uniform on `E`,
message `m = G r + ι δ`, view `(δ, Vu m)`; hidden unsalted leaf `x` has preimage `enc x (Au x m)`
with `enc x` injective and `tag (enc x k) = x` (the preimage names its leaf), and excess `≥ d`
given the view; hidden salted leaf `j` has preimage `(s j, X1 (δ, r) j)`, `X1` arbitrary, salts
uniform and independent.  Then

    (|F|^d * |Salt|) * |#real - #ideal|
      ≤ ((q + |JS|) * max |Salt| (n1 * |F|^d) + |F|^d * n1^2) * N * O,

i.e. `advantage ≤ (q + |JS|) * max (|F|^-d) (n1 / |Salt|) + n1^2 / |Salt|`. -/
theorem hybrid_mixed_linear_position_bound (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J0, U →ₗ[F] K x) (enc : ∀ x, K x → Rows0)
    (henc : ∀ x, Function.Injective (enc x))
    (tag : Rows0 → J0) (htag : ∀ x k, tag (enc x k) = x)
    (X1 : Dat × E → J1 → Rows1) (rec : JS → Dat × W → Pre Rows0 Salt Rows1)
    (D : Dat × W → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (d q : ℕ) (hd : ∀ x, d ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G))
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((Fintype.card F ^ d * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) (Main.view G Vu ι))
              (hrows (fun ω x => enc x (Au x (Main.msg G ι ω))) X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) (Main.view G Vu ι)) rec D : ℤ)|
      ≤ ((((q + Fintype.card JS) * max (Fintype.card Salt) (Fintype.card J1 * Fintype.card F ^ d)
            + Fintype.card F ^ d * Fintype.card J1 ^ 2)
            * Fintype.card ((Dat × E) × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ)
          : ℤ) := by
  have h := hybrid_mixed_position_bound (Salt := Salt) (Main.view G Vu ι)
    (fun ω x => enc x (Au x (Main.msg G ι ω))) X1 tag (fun ω x => htag x _) rec D 1
    (Fintype.card F ^ d) q (fun x z0 σ => by convert linear_guess_d G Vu ι Au enc henc d hd x z0 σ) hq
  rw [one_mul] at h
  exact h

/-- **Hybrid in the linear model, position-free unsalted leaves.**  Same model without `tag`:

    advantage ≤ (q + |JS|) * max (n0 * |F|^-d) (n1 / |Salt|) + delta_0 + n1^2 / |Salt|. -/
theorem hybrid_mixed_linear_position_free (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U)
    (Au : ∀ x : J0, U →ₗ[F] K x) (enc : ∀ x, K x → Rows0)
    (henc : ∀ x, Function.Injective (enc x))
    (X1 : Dat × E → J1 → Rows1) (rec : JS → Dat × W → Pre Rows0 Salt Rows1)
    (D : Dat × W → (J0 ⊕ J1 → Dig) → (JS → Dig) → LeafHiding.Tree (Pre Rows0 Salt Rows1) Dig)
    (d q : ℕ) (hd : ∀ x, d ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G))
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    ((Fintype.card F ^ d * Fintype.card Salt : ℕ) : ℤ) *
        |(LeafHiding.realCount (hview (J1 := J1) (Salt := Salt) (Main.view G Vu ι))
              (hrows (fun ω x => enc x (Au x (Main.msg G ι ω))) X1) rec D : ℤ)
          - (LeafHiding.idealCount (hview (J1 := J1) (Salt := Salt) (Main.view G Vu ι)) rec D : ℤ)|
      ≤ (((q + Fintype.card JS)
              * max (Fintype.card J0 * Fintype.card Salt) (Fintype.card J1 * Fintype.card F ^ d)
            * Fintype.card ((Dat × E) × (J1 → Salt))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1))
          + Fintype.card F ^ d
            * (LeafHiding.collCount (fun (ω : Dat × E) x => enc x (Au x (Main.msg G ι ω)))
                  * Fintype.card (J1 → Salt) * Fintype.card Salt
                + Fintype.card J1 ^ 2 * Fintype.card ((Dat × E) × (J1 → Salt)))
            * Fintype.card (LeafHiding.OCoins (Pre Rows0 Salt Rows1) Dig (J0 ⊕ J1)) : ℕ) : ℤ) := by
  have h := hybrid_mixed_position_free (Salt := Salt) (Main.view G Vu ι)
    (fun ω x => enc x (Au x (Main.msg G ι ω))) X1 rec D (fun _ => 1)
    (Fintype.card F ^ d) q (fun x z0 σ => by convert linear_guess_d G Vu ι Au enc henc d hd x z0 σ) hq
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  exact h

end Linear

/-! ## Part 3: arithmetic for the real pinned profiles at `PAD_WORDS = 3072`

INPUTS (from `Policy::new` run at 3,072 pads and from the callers' `PROFILE`s; not proved here):

* `N = 2^16` (JoinSplit<2>, OrchardRecovery, SaplingRecovery, payment first key):
  level 0 `2^18` rows, 38 opened; level 1 `2^17` rows, 28 opened; Merkle depth 18;
* `N = 2^17` (JoinSplit<5>, payment second key, key-switch validity):
  level 0 `2^19` rows, 38 opened; level 1 `2^18` rows, 28 opened; depth 19;
* `N = 2^13` (key-switch authorization, ladder `4-7~12-11`, grinding 13):
  level 0 `2^13` rows, 58 opened; level 1 `2^13` rows, 33 opened; depth 13.

`hashHybPB` / `hashHybPF` is the hash part of the bound of Theorem HYB (everything except the
tier-1 term `Pr[E_0]`, which is NOT in this file) with every oracle budget set to `Q`, for a
position-bound / position-free level-0 leaf hash; `relExtraInh` / `relExtraPath` is what Theorem
REL adds (`eps_prg^s + eps_fs^s + eps_conv`, with the inherited or the path form of `eps_conv`).
`nfin` = transcript finalisations per proof, `ng` = grinds per proof, `nseed` = secret seeds.
The "stated" theorems use `nfin = 2^20`, `ng = 2^12`; the "meas" theorems use `nfin = 2^11`,
`ng = 2^9`, an envelope of the counts measured on the real circuits (at most 1,567 and 481). -/

namespace Numbers

set_option exponentiation.threshold 20000

/-- Hidden (unopened) leaves and salt bytes of the three real geometries. -/
theorem hidden_leaves :
    2 ^ 18 - 38 = 262106 ∧ 2 ^ 17 - 28 = 131044 ∧ 2 ^ 19 - 38 = 524250 ∧ 2 ^ 18 - 28 = 262116
      ∧ 2 ^ 13 - 58 = 8134 ∧ 2 ^ 13 - 33 = 8159 := by norm_num

/-- Bytes saved by the hybrid: 38 level-0 salts (Recovery ladder), 58 (key-switch authorization);
bytes of level-1 salts kept. -/
theorem salt_bytes : 38 * 32 = 1216 ∧ 28 * 32 = 896 ∧ 58 * 32 = 1856 ∧ 33 * 32 = 1056 := by
  norm_num

/-- View rows of the level-0 rank argument (`view_count + q1`), from the inventory
`2 + 2 Σ f_i (level 0) + 14 + pins + 16 q0 + 2 Σ f_i (level 1) + final_words + 8 q1`. -/
theorem view_rows :
    2 + 2 * (6 + 6 + 6 + 5) + 14 + 2 + 16 * 38 + 2 * (5 + 5 + 5) + 512 + 8 * 28 = 1438 ∧
    2 + 2 * (6 + 6 + 6 + 6) + 14 + 2 + 16 * 38 + 2 * (6 + 5 + 5) + 1024 + 8 * 28 = 1954 ∧
    2 + 2 * (5 + 5 + 5 + 5) + 14 + 2 + 16 * 58 + 2 * (5 + 5 + 5) + 64 + 8 * 33 = 1344 ∧
    1438 ≤ 3072 ∧ 1954 ≤ 3072 ∧ 1344 ≤ 3072 := by norm_num

/-- **Mixed coefficient, position-bound level 0, `d = 2`, `|F| = 2^128`, `|Salt| = 2^256`**
(`hybrid_mixed_linear_position_bound`): `max |Salt| (n1 * |F|^2) = n1 * 2^256`, so the per-query
coefficient is `n1 / 2^256`: below `2^-239` (N = 2^16), `2^-238` (N = 2^17), `2^-243` (N = 2^13). -/
theorem mixed_coeff_pb :
    max (2 ^ 256) (131044 * (2 ^ 128) ^ 2) = 131044 * 2 ^ 256 ∧
    max (2 ^ 256) (262116 * (2 ^ 128) ^ 2) = 262116 * 2 ^ 256 ∧
    max (2 ^ 256) (8159 * (2 ^ 128) ^ 2) = 8159 * 2 ^ 256 ∧
    (131044 : ℚ) / 2 ^ 256 < 1 / 2 ^ 239 ∧ (262116 : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 ∧
    (8159 : ℚ) / 2 ^ 256 < 1 / 2 ^ 243 := by norm_num

/-- **Mixed coefficient, position-free level 0, `d = 2`** (`hybrid_mixed_linear_position_free`):
`max (n0 * |Salt|) (n1 * |F|^2) = n0 * 2^256` for the Recovery ladder (the unsalted tree has more
hidden leaves) and `n1 * 2^256` for key-switch authorization; per query below `2^-238`, `2^-237`,
`2^-243`. -/
theorem mixed_coeff_pf :
    max (262106 * 2 ^ 256) (131044 * (2 ^ 128) ^ 2) = 262106 * 2 ^ 256 ∧
    max (524250 * 2 ^ 256) (262116 * (2 ^ 128) ^ 2) = 524250 * 2 ^ 256 ∧
    max (8134 * 2 ^ 256) (8159 * (2 ^ 128) ^ 2) = 8159 * 2 ^ 256 ∧
    (262106 : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 ∧ (524250 : ℚ) / 2 ^ 256 < 1 / 2 ^ 237 ∧
    (8159 : ℚ) / 2 ^ 256 < 1 / 2 ^ 243 := by norm_num

/-- The birthday term `n1^2 / |Salt|` of `hybrid_mixed` for the three geometries. -/
theorem salt_birthday :
    (131044 : ℚ) ^ 2 / 2 ^ 256 < 1 / 2 ^ 222 ∧ (262116 : ℚ) ^ 2 / 2 ^ 256 < 1 / 2 ^ 220 ∧
    (8159 : ℚ) ^ 2 / 2 ^ 256 < 1 / 2 ^ 230 := by norm_num

/-- Pair clause (position-free only): `C(n0, 2) * 2^-886 < 2^-849` for `n0 ≤ 2^19`
(`2^-886` is an upper bound of Lemma KP's `E|F|^(-rho) ≤ 2^-886.63`, a paper bound). -/
theorem pair_clause : ((2 : ℚ) ^ 19 * (2 ^ 19 - 1) / 2) / 2 ^ 886 < 1 / 2 ^ 849 := by norm_num

/-- Terms common to the hybrid bound: PRG, Fiat-Shamir (Merkle path `d0`, grinds, finalisations)
and the salted level-1 hop. -/
def hashCommon (Q d0 J1 q1 nfin ng nseed : ℚ) : ℚ :=
  (nseed * Q + Q * (1 + 1 / 2 ^ 760) + d0 * Q + (1 + ng) * Q + nfin * (Q + 1)
    + (Q + q1) * J1 + J1 * (J1 - 1) / 2) / 2 ^ 256

/-- Hash part of Theorem HYB, position-bound level-0 leaf hash. -/
def hashHybPB (Q d0 _J0 J1 q0 q1 nfin ng nseed : ℚ) : ℚ :=
  hashCommon Q d0 J1 q1 nfin ng nseed + (Q + q0) / 2 ^ 256

/-- Hash part of Theorem HYB, position-free level-0 leaf hash (pair clause bounded by `2^-849`). -/
def hashHybPF (Q d0 J0 J1 q0 q1 nfin ng nseed : ℚ) : ℚ :=
  hashCommon Q d0 J1 q1 nfin ng nseed + (Q + q0) * J0 / 2 ^ 256 + 1 / 2 ^ 849

/-- What Theorem REL adds, with `eps_conv = (n0 Q + (n0 - 1) Q + Q + 2) / 2^256`. -/
def relExtraInh (Q d0 n0 nfin ng nseed : ℚ) : ℚ :=
  ((nseed + 1) * Q + Q + d0 * Q + (1 + ng) * Q + nfin * (Q + 1)
    + (n0 * Q + (n0 - 1) * Q + Q + 2)) / 2 ^ 256

/-- What Theorem REL adds, with the path form `eps_conv = (Q + d0 Q + Q + 2) / 2^256`. -/
def relExtraPath (Q d0 _n0 nfin ng nseed : ℚ) : ℚ :=
  ((nseed + 1) * Q + Q + d0 * Q + (1 + ng) * Q + nfin * (Q + 1)
    + (Q + d0 * Q + Q + 2)) / 2 ^ 256

theorem stated_n16_q64_pb_inh :
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6
      + relExtraInh (2 ^ 64) 18 262144 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q64_pb_path :
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6
      + relExtraPath (2 ^ 64) 18 262144 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q64_pf_inh :
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6
      + relExtraInh (2 ^ 64) 18 262144 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q64_pf_path :
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 1048576 4096 6
      + relExtraPath (2 ^ 64) 18 262144 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q100_pb_inh :
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6
      + relExtraInh (2 ^ 100) 18 262144 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q100_pb_path :
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6
      + relExtraPath (2 ^ 100) 18 262144 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q100_pf_inh :
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6
      + relExtraInh (2 ^ 100) 18 262144 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q100_pf_path :
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 1048576 4096 6
      + relExtraPath (2 ^ 100) 18 262144 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q128_pb_inh :
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6
      + relExtraInh (2 ^ 128) 18 262144 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q128_pb_path :
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6
      + relExtraPath (2 ^ 128) 18 262144 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q128_pf_inh :
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6
      + relExtraInh (2 ^ 128) 18 262144 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n16_q128_pf_path :
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 1048576 4096 6
      + relExtraPath (2 ^ 128) 18 262144 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q64_pb_inh :
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6
      + relExtraInh (2 ^ 64) 19 524288 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q64_pb_path :
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6
      + relExtraPath (2 ^ 64) 19 524288 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q64_pf_inh :
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6
      + relExtraInh (2 ^ 64) 19 524288 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q64_pf_path :
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 1048576 4096 6
      + relExtraPath (2 ^ 64) 19 524288 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q100_pb_inh :
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6
      + relExtraInh (2 ^ 100) 19 524288 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q100_pb_path :
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6
      + relExtraPath (2 ^ 100) 19 524288 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q100_pf_inh :
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6
      + relExtraInh (2 ^ 100) 19 524288 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q100_pf_path :
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 1048576 4096 6
      + relExtraPath (2 ^ 100) 19 524288 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q128_pb_inh :
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6
      + relExtraInh (2 ^ 128) 19 524288 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q128_pb_path :
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6
      + relExtraPath (2 ^ 128) 19 524288 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q128_pf_inh :
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6
      + relExtraInh (2 ^ 128) 19 524288 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n17_q128_pf_path :
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 1048576 4096 6
      + relExtraPath (2 ^ 128) 19 524288 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q64_pb_inh :
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6
      + relExtraInh (2 ^ 64) 13 8192 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q64_pb_path :
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6
      + relExtraPath (2 ^ 64) 13 8192 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q64_pf_inh :
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6
      + relExtraInh (2 ^ 64) 13 8192 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q64_pf_path :
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 171 ∧
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 1048576 4096 6
      + relExtraPath (2 ^ 64) 13 8192 1048576 4096 6 < 1 / 2 ^ 170 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q100_pb_inh :
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6
      + relExtraInh (2 ^ 100) 13 8192 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q100_pb_path :
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6
      + relExtraPath (2 ^ 100) 13 8192 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q100_pf_inh :
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6
      + relExtraInh (2 ^ 100) 13 8192 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q100_pf_path :
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 135 ∧
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 1048576 4096 6
      + relExtraPath (2 ^ 100) 13 8192 1048576 4096 6 < 1 / 2 ^ 134 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q128_pb_inh :
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6
      + relExtraInh (2 ^ 128) 13 8192 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q128_pb_path :
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6
      + relExtraPath (2 ^ 128) 13 8192 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q128_pf_inh :
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6
      + relExtraInh (2 ^ 128) 13 8192 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem stated_n13_q128_pf_path :
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6 < 1 / 2 ^ 107 ∧
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 1048576 4096 6
      + relExtraPath (2 ^ 128) 13 8192 1048576 4096 6 < 1 / 2 ^ 106 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q64_pb_inh :
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 174 ∧
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 2048 512 6
      + relExtraInh (2 ^ 64) 18 262144 2048 512 6 < 1 / 2 ^ 172 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q64_pb_path :
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 174 ∧
    hashHybPB (2 ^ 64) 18 262106 131044 38 28 2048 512 6
      + relExtraPath (2 ^ 64) 18 262144 2048 512 6 < 1 / 2 ^ 174 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q64_pf_inh :
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 173 ∧
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 2048 512 6
      + relExtraInh (2 ^ 64) 18 262144 2048 512 6 < 1 / 2 ^ 172 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q64_pf_path :
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 173 ∧
    hashHybPF (2 ^ 64) 18 262106 131044 38 28 2048 512 6
      + relExtraPath (2 ^ 64) 18 262144 2048 512 6 < 1 / 2 ^ 173 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q100_pb_inh :
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 138 ∧
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 2048 512 6
      + relExtraInh (2 ^ 100) 18 262144 2048 512 6 < 1 / 2 ^ 136 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q100_pb_path :
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 138 ∧
    hashHybPB (2 ^ 100) 18 262106 131044 38 28 2048 512 6
      + relExtraPath (2 ^ 100) 18 262144 2048 512 6 < 1 / 2 ^ 138 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q100_pf_inh :
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 137 ∧
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 2048 512 6
      + relExtraInh (2 ^ 100) 18 262144 2048 512 6 < 1 / 2 ^ 136 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q100_pf_path :
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 137 ∧
    hashHybPF (2 ^ 100) 18 262106 131044 38 28 2048 512 6
      + relExtraPath (2 ^ 100) 18 262144 2048 512 6 < 1 / 2 ^ 137 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q128_pb_inh :
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 110 ∧
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 2048 512 6
      + relExtraInh (2 ^ 128) 18 262144 2048 512 6 < 1 / 2 ^ 108 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q128_pb_path :
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 110 ∧
    hashHybPB (2 ^ 128) 18 262106 131044 38 28 2048 512 6
      + relExtraPath (2 ^ 128) 18 262144 2048 512 6 < 1 / 2 ^ 110 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q128_pf_inh :
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 109 ∧
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 2048 512 6
      + relExtraInh (2 ^ 128) 18 262144 2048 512 6 < 1 / 2 ^ 108 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n16_q128_pf_path :
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 2048 512 6 < 1 / 2 ^ 109 ∧
    hashHybPF (2 ^ 128) 18 262106 131044 38 28 2048 512 6
      + relExtraPath (2 ^ 128) 18 262144 2048 512 6 < 1 / 2 ^ 109 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q64_pb_inh :
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 173 ∧
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 2048 512 6
      + relExtraInh (2 ^ 64) 19 524288 2048 512 6 < 1 / 2 ^ 171 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q64_pb_path :
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 173 ∧
    hashHybPB (2 ^ 64) 19 524250 262116 38 28 2048 512 6
      + relExtraPath (2 ^ 64) 19 524288 2048 512 6 < 1 / 2 ^ 173 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q64_pf_inh :
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 172 ∧
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 2048 512 6
      + relExtraInh (2 ^ 64) 19 524288 2048 512 6 < 1 / 2 ^ 171 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q64_pf_path :
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 172 ∧
    hashHybPF (2 ^ 64) 19 524250 262116 38 28 2048 512 6
      + relExtraPath (2 ^ 64) 19 524288 2048 512 6 < 1 / 2 ^ 172 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q100_pb_inh :
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 137 ∧
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 2048 512 6
      + relExtraInh (2 ^ 100) 19 524288 2048 512 6 < 1 / 2 ^ 135 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q100_pb_path :
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 137 ∧
    hashHybPB (2 ^ 100) 19 524250 262116 38 28 2048 512 6
      + relExtraPath (2 ^ 100) 19 524288 2048 512 6 < 1 / 2 ^ 137 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q100_pf_inh :
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 136 ∧
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 2048 512 6
      + relExtraInh (2 ^ 100) 19 524288 2048 512 6 < 1 / 2 ^ 135 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q100_pf_path :
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 136 ∧
    hashHybPF (2 ^ 100) 19 524250 262116 38 28 2048 512 6
      + relExtraPath (2 ^ 100) 19 524288 2048 512 6 < 1 / 2 ^ 136 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q128_pb_inh :
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 109 ∧
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 2048 512 6
      + relExtraInh (2 ^ 128) 19 524288 2048 512 6 < 1 / 2 ^ 107 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q128_pb_path :
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 109 ∧
    hashHybPB (2 ^ 128) 19 524250 262116 38 28 2048 512 6
      + relExtraPath (2 ^ 128) 19 524288 2048 512 6 < 1 / 2 ^ 109 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q128_pf_inh :
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 108 ∧
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 2048 512 6
      + relExtraInh (2 ^ 128) 19 524288 2048 512 6 < 1 / 2 ^ 107 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n17_q128_pf_path :
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 2048 512 6 < 1 / 2 ^ 108 ∧
    hashHybPF (2 ^ 128) 19 524250 262116 38 28 2048 512 6
      + relExtraPath (2 ^ 128) 19 524288 2048 512 6 < 1 / 2 ^ 108 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q64_pb_inh :
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 178 ∧
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 2048 512 6
      + relExtraInh (2 ^ 64) 13 8192 2048 512 6 < 1 / 2 ^ 177 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q64_pb_path :
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 178 ∧
    hashHybPB (2 ^ 64) 13 8134 8159 58 33 2048 512 6
      + relExtraPath (2 ^ 64) 13 8192 2048 512 6 < 1 / 2 ^ 178 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q64_pf_inh :
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 177 ∧
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 2048 512 6
      + relExtraInh (2 ^ 64) 13 8192 2048 512 6 < 1 / 2 ^ 176 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q64_pf_path :
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 177 ∧
    hashHybPF (2 ^ 64) 13 8134 8159 58 33 2048 512 6
      + relExtraPath (2 ^ 64) 13 8192 2048 512 6 < 1 / 2 ^ 177 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q100_pb_inh :
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 142 ∧
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 2048 512 6
      + relExtraInh (2 ^ 100) 13 8192 2048 512 6 < 1 / 2 ^ 141 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q100_pb_path :
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 142 ∧
    hashHybPB (2 ^ 100) 13 8134 8159 58 33 2048 512 6
      + relExtraPath (2 ^ 100) 13 8192 2048 512 6 < 1 / 2 ^ 142 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q100_pf_inh :
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 141 ∧
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 2048 512 6
      + relExtraInh (2 ^ 100) 13 8192 2048 512 6 < 1 / 2 ^ 140 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q100_pf_path :
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 141 ∧
    hashHybPF (2 ^ 100) 13 8134 8159 58 33 2048 512 6
      + relExtraPath (2 ^ 100) 13 8192 2048 512 6 < 1 / 2 ^ 141 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q128_pb_inh :
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 114 ∧
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 2048 512 6
      + relExtraInh (2 ^ 128) 13 8192 2048 512 6 < 1 / 2 ^ 113 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q128_pb_path :
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 114 ∧
    hashHybPB (2 ^ 128) 13 8134 8159 58 33 2048 512 6
      + relExtraPath (2 ^ 128) 13 8192 2048 512 6 < 1 / 2 ^ 114 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q128_pf_inh :
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 113 ∧
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 2048 512 6
      + relExtraInh (2 ^ 128) 13 8192 2048 512 6 < 1 / 2 ^ 112 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

theorem meas_n13_q128_pf_path :
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 2048 512 6 < 1 / 2 ^ 113 ∧
    hashHybPF (2 ^ 128) 13 8134 8159 58 33 2048 512 6
      + relExtraPath (2 ^ 128) 13 8192 2048 512 6 < 1 / 2 ^ 113 := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]

end Numbers

end HybridReal
end HinokiZK

#print axioms HinokiZK.HybridReal.leafHiding_pt_abs
#print axioms HinokiZK.HybridReal.hybrid_mixed
#print axioms HinokiZK.HybridReal.hybrid_mixed_position_bound
#print axioms HinokiZK.HybridReal.hybrid_mixed_position_free
#print axioms HinokiZK.HybridReal.hybrid_mixed_linear_position_bound
#print axioms HinokiZK.HybridReal.hybrid_mixed_linear_position_free
