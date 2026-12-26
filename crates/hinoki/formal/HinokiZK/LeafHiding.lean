/-
# LeafHiding: unsalted, position-free leaf hiding in the random-oracle model

This file formalizes Lemma **L5** of the synthesis note (section 5.2), the random-oracle lemma that the
conditional zero-knowledge theorem for unsalted Hinoki (leaf = H(row)) uses.

## Model

* `Ω`     finite type of prover randomness (uniform),
* `Z`     the clear view, `z : Ω → Z`,
* `Rows`, `Dig`  finite types of Merkle rows and digests,
* `H : Rows → Dig`  a uniformly random function (the leaf hash, a random oracle),
* `JH`    index type of the *hidden* leaves, with rows `X ω i`,
* `JS`    index type of the *simulable* leaves, whose rows are `rec j (z ω)` (a function of the view),
* a deterministic adaptive distinguisher: for every view `z0` and label vectors `(a, b)` a query tree
  `D z0 a b : Tree Rows Dig` (`done b | query r k`), of depth at most `q`.

Coins of both experiments: `Ω × ((Rows → Dig) × (JH → Dig))`, uniform (the `JH → Dig` component `u` is
ignored by the real experiment).

* real  experiment: run `D (z ω) (H ∘ X ω) (H ∘ rec · (z ω))` against `H`;
* ideal experiment: run `D (z ω) u (H ∘ rec · (z ω))` against `H`.

## What is proved (no `sorry`, no extra axioms)

`leafHiding_real_le`, `leafHiding_ideal_le`, `leafHiding_abs` (main theorem), under the hypothesis

  (guess)  for all `i : JH`, `z0`, `σ`:   `#{ω | z ω = z0 ∧ X ω i = σ} * M ≤ e i * #{ω | z ω = z0}`
           (i.e. `Pr[X_i = σ | z = z0] ≤ e i / M`),

and the depth bound `∀ z0 a b, (D z0 a b).DepthLE q`:

  `M * |#realAccept - #idealAccept|
      ≤ (q + |JS|) * (Σ i, e i) * |Ω| * |Rows → Dig| * |JH → Dig|
        + M * #{ω | X ω not injective} * |Rows → Dig| * |JH → Dig|`.

Dividing by `M * #coins` this is exactly
`|Pr[real = 1] - Pr[ideal = 1]| ≤ (q + |J_S|) * Σ_i eps_i + delta` with `eps_i = e i / M` and
`delta = Pr_ω[the hidden rows are not pairwise distinct]`.

`leafHiding_abs_of_injective` is the special case where the hidden rows are pairwise distinct for every `ω`
(`delta = 0`).

The proof is the swap-involution proof of the synthesis: for `ω` with `X ω` injective,
`swap (X ω) (H, u) = (H[X_i ↦ u_i], (H (X_i))_i)` is an involution of the oracle coins; the real run on
`(H, u)` equals the ideal run on `swap (H, u)` unless the ideal run *touches* some `X ω i` (touched points
= the `|JS|` wrapper evaluations `rec j (z ω)` plus the at most `q` adaptive queries); the touched set of the
ideal run is a function of `(z ω, H, u)` only, so the guessing hypothesis bounds the hit count.

## What is NOT proved here / differences from the paper statement

* The distinctness term is the *unconditional* count `#{ω | X ω not injective}` (the synthesis states
  `Pr[collision | z] ≤ delta` for each view, which implies the averaged form used here).
* The distinguisher is deterministic (a randomized one is a convex combination; not formalized) and is
  bounded only in the number of oracle queries, exactly as in L5.
* The position-bound corollary (Zook Lemma B.2, hash of `(index, row)`, `max` instead of `Σ`) is not
  in this file; it is formalized separately in `HinokiZK/PositionBound.lean`.
* This is only the abstract random-oracle lemma.  Nothing here says that Hinoki's rows satisfy the guessing
  hypothesis (that is the row condition A5 / beta of the synthesis, which is OPEN), nor anything about the
  clear-view simulator (A4), the Fiat-Shamir hop, the PRG hop, or the internal Merkle nodes (post-processing,
  L6).  The file does not prove that unsalted Hinoki is zero knowledge.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace HinokiZK
namespace LeafHiding

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- A deterministic adaptive oracle algorithm with Boolean output: either it stops with an answer, or it
queries the oracle at a row and continues according to the digest it receives. -/
inductive Tree (Rows Dig : Type*) where
  | done : Bool → Tree Rows Dig
  | query : Rows → (Dig → Tree Rows Dig) → Tree Rows Dig

variable {Rows Dig : Type*}

/-- Output of the query tree when its queries are answered by the oracle `H`. -/
def Tree.run : Tree Rows Dig → (Rows → Dig) → Bool
  | .done b, _ => b
  | .query r k, H => (k (H r)).run H

/-- The set of oracle points the tree queries when run against `H`. -/
noncomputable def Tree.queries : Tree Rows Dig → (Rows → Dig) → Finset Rows
  | .done _, _ => ∅
  | .query r k, H => insert r ((k (H r)).queries H)

/-- `t.DepthLE n`: on every branch the tree makes at most `n` queries. -/
def Tree.DepthLE : Tree Rows Dig → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ k, n + 1 => ∀ d, (k d).DepthLE n

/-- A tree of depth at most `n` queries at most `n` distinct points, whatever the oracle. -/
theorem Tree.card_queries_le (t : Tree Rows Dig) (H : Rows → Dig) (n : ℕ) (h : t.DepthLE n) :
    (t.queries H).card ≤ n := by
  induction t generalizing n with
  | done b => simp [Tree.queries]
  | query r k ih =>
    cases n with
    | zero => exact absurd h (by simp [Tree.DepthLE])
    | succ n =>
      simp only [Tree.queries]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _ n (h _)))

/-- If two oracles agree on every point the tree queries when run against the second one, the two runs
give the same output. -/
theorem Tree.run_congr (t : Tree Rows Dig) (H H' : Rows → Dig)
    (h : ∀ r ∈ t.queries H', H r = H' r) : t.run H = t.run H' := by
  induction t with
  | done b => rfl
  | query r k ih =>
    simp only [Tree.queries, mem_insert, forall_eq_or_imp] at h
    simp only [Tree.run]
    rw [h.1]
    exact ih _ h.2

/-! ### The swap map on oracle coins -/

section Swap

variable {JH : Type*}

/-- `swap x (H, u) = (H with H (x i) replaced by u i, (H (x i))_i)`. -/
noncomputable def swap (x : JH → Rows) (p : (Rows → Dig) × (JH → Dig)) :
    (Rows → Dig) × (JH → Dig) :=
  (fun r => if h : ∃ i, x i = r then p.2 h.choose else p.1 r, fun i => p.1 (x i))

theorem swap_fst_of_not_mem (x : JH → Rows) (p : (Rows → Dig) × (JH → Dig)) (r : Rows)
    (hr : ∀ i, x i ≠ r) : (swap x p).1 r = p.1 r := by
  have : ¬ ∃ i, x i = r := fun ⟨i, hi⟩ => hr i hi
  simp [swap, this]

theorem swap_fst_apply (x : JH → Rows) (hx : Function.Injective x)
    (p : (Rows → Dig) × (JH → Dig)) (i : JH) : (swap x p).1 (x i) = p.2 i := by
  have h : ∃ i', x i' = x i := ⟨i, rfl⟩
  have hc : h.choose = i := hx h.choose_spec
  simp only [swap, h, ↓reduceDIte, hc]

/-- When the hidden rows are pairwise distinct, `swap` is an involution. -/
theorem swap_involutive (x : JH → Rows) (hx : Function.Injective x) :
    Function.Involutive (swap (Dig := Dig) x) := by
  intro p
  refine Prod.ext ?_ ?_
  · funext r
    by_cases h : ∃ i, x i = r
    · have h2 := h.choose_spec
      show (if h : ∃ i, x i = r then (swap x p).2 h.choose else (swap x p).1 r) = p.1 r
      simp only [h, ↓reduceDIte]
      show p.1 (x h.choose) = p.1 r
      rw [h2]
    · show (if h : ∃ i, x i = r then (swap x p).2 h.choose else (swap x p).1 r) = p.1 r
      simp only [h, ↓reduceDIte]
      exact swap_fst_of_not_mem x p r (fun i hi => h ⟨i, hi⟩)
  · funext i
    exact swap_fst_apply x hx p i

end Swap

/-! ### Counting helpers -/

theorem card_filter_comp_involutive {α : Type*} [Fintype α] (σ : α → α)
    (hσ : Function.Involutive σ) (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun a => P (σ a))).card = (univ.filter P).card := by
  refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a ha; simpa [hσ a] using ha
  · intro a _; exact hσ a
  · intro a _; exact hσ a

theorem card_filter_prod_left {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    (univ.filter (fun c : α × β => P c.1 c.2)).card = ∑ a, (univ.filter (P a)).card := by
  simp only [card_filter, Fintype.sum_prod_type]

theorem card_filter_prod_right {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    (univ.filter (fun c : α × β => P c.1 c.2)).card
      = ∑ b, (univ.filter (fun a => P a b)).card := by
  simp only [card_filter, Fintype.sum_prod_type_right]

/-! ### The experiments -/

section Main

variable {Ω Z JH JS : Type*} [Fintype Ω] [Fintype Z] [Fintype Rows] [Fintype Dig]
  [Fintype JH] [Fintype JS]

/-- Oracle coins: the random function `H` and the ideal labels `u`. -/
abbrev OCoins (Rows Dig JH : Type*) := (Rows → Dig) × (JH → Dig)

/-- Real experiment: the distinguisher gets the view, the true leaf digests `H (X ω i)` of the hidden rows
and the digests `H (rec j (z ω))` of the simulable rows, and oracle access to `H`. -/
def realAcc (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (ω : Ω) (p : OCoins Rows Dig JH) : Bool :=
  (D (z ω) (fun i => p.1 (X ω i)) (fun j => p.1 (rec j (z ω)))).run p.1

/-- Ideal experiment at view `z0`: the hidden labels are replaced by independent uniform digests `u`. -/
def idealAccZ (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (z0 : Z) (p : OCoins Rows Dig JH) : Bool :=
  (D z0 p.2 (fun j => p.1 (rec j z0))).run p.1

/-- Oracle points touched by the ideal experiment at view `z0`: the wrapper's evaluations at the
simulable rows and the distinguisher's adaptive queries.  A function of `(z0, H, u)` only. -/
noncomputable def touched (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (z0 : Z) (p : OCoins Rows Dig JH) :
    Finset Rows :=
  univ.image (fun j => rec j z0) ∪ (D z0 p.2 (fun j => p.1 (rec j z0))).queries p.1

theorem card_touched_le (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (q : ℕ)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) (z0 : Z) (p : OCoins Rows Dig JH) :
    (touched rec D z0 p).card ≤ q + Fintype.card JS := by
  unfold touched
  refine (card_union_le _ _).trans ?_
  have h1 : (univ.image (fun j => rec j z0)).card ≤ Fintype.card JS := card_image_le
  have h2 := Tree.card_queries_le (D z0 p.2 (fun j => p.1 (rec j z0))) p.1 q (hq _ _ _)
  omega

/-- Replay: if the hidden rows are pairwise distinct and the ideal run on the swapped coins touches none of
them, the real run on the original coins gives the same output. -/
theorem realAcc_eq_idealAcc_swap (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (ω : Ω) (p : OCoins Rows Dig JH)
    (hno : ∀ i, X ω i ∉ touched rec D (z ω) (swap (X ω) p)) :
    realAcc z X rec D ω p = idealAccZ rec D (z ω) (swap (X ω) p) := by
  have hagree : ∀ r ∈ touched rec D (z ω) (swap (X ω) p), p.1 r = (swap (X ω) p).1 r := by
    intro r hr
    refine (swap_fst_of_not_mem (X ω) p r ?_).symm
    intro i hi
    exact hno i (hi ▸ hr)
  have hrec : (fun j => (swap (X ω) p).1 (rec j (z ω))) = fun j => p.1 (rec j (z ω)) := by
    funext j
    refine (hagree _ ?_).symm
    unfold touched
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
  have h2 : (swap (X ω) p).2 = fun i => p.1 (X ω i) := rfl
  unfold realAcc idealAccZ
  have hq : ∀ r ∈ (D (z ω) (swap (X ω) p).2
      (fun j => (swap (X ω) p).1 (rec j (z ω)))).queries (swap (X ω) p).1,
      p.1 r = (swap (X ω) p).1 r := by
    intro r hr
    exact hagree r (by unfold touched; exact mem_union_right _ hr)
  rw [hrec, h2] at hq ⊢
  exact Tree.run_congr _ _ _ hq

/-- Per-`ω` comparison, both directions, when the hidden rows are pairwise distinct. -/
theorem per_omega (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (ω : Ω)
    (hx : Function.Injective (X ω)) :
    (univ.filter (fun p : OCoins Rows Dig JH => realAcc z X rec D ω p = true)).card
        ≤ (univ.filter (fun p : OCoins Rows Dig JH => idealAccZ rec D (z ω) p = true)).card
          + (univ.filter (fun p : OCoins Rows Dig JH =>
              ∃ i, X ω i ∈ touched rec D (z ω) p)).card ∧
    (univ.filter (fun p : OCoins Rows Dig JH => idealAccZ rec D (z ω) p = true)).card
        ≤ (univ.filter (fun p : OCoins Rows Dig JH => realAcc z X rec D ω p = true)).card
          + (univ.filter (fun p : OCoins Rows Dig JH =>
              ∃ i, X ω i ∈ touched rec D (z ω) p)).card := by
  have hinv := swap_involutive (Dig := Dig) (X ω) hx
  have e1 := card_filter_comp_involutive (swap (X ω)) hinv
    (fun p : OCoins Rows Dig JH => idealAccZ rec D (z ω) p = true)
  have e2 := card_filter_comp_involutive (swap (X ω)) hinv
    (fun p : OCoins Rows Dig JH => ∃ i, X ω i ∈ touched rec D (z ω) p)
  rw [← e1, ← e2]
  constructor
  · rw [← card_union_add_card_inter]
    refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    by_cases hh : ∃ i, X ω i ∈ touched rec D (z ω) (swap (X ω) p)
    · exact Or.inr hh
    · left
      rw [← realAcc_eq_idealAcc_swap z X rec D ω p (fun i hi => hh ⟨i, hi⟩)]
      exact hp
  · rw [← card_union_add_card_inter]
    refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    by_cases hh : ∃ i, X ω i ∈ touched rec D (z ω) (swap (X ω) p)
    · exact Or.inr hh
    · left
      rw [realAcc_eq_idealAcc_swap z X rec D ω p (fun i hi => hh ⟨i, hi⟩)]
      exact hp

/-- Guessing count: if every hidden row has conditional guessing probability at most `e i / M` given the
view, then for any view-dependent target sets `S z0` of size at most `B`, the number of `ω` for which some
hidden row lands in `S (z ω)` is at most `B * (Σ e i) / M * |Ω|`. -/
theorem hit_count (z : Ω → Z) (X : Ω → JH → Rows) (e : JH → ℕ) (M : ℕ)
    (hg : ∀ i z0 σ, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M
        ≤ e i * (univ.filter (fun ω => z ω = z0)).card)
    (S : Z → Finset Rows) (B : ℕ) (hS : ∀ z0, (S z0).card ≤ B) :
    (univ.filter (fun ω => ∃ i, X ω i ∈ S (z ω))).card * M
      ≤ B * (∑ i, e i) * Fintype.card Ω := by
  -- one hidden index
  have hone : ∀ i, (univ.filter (fun ω => X ω i ∈ S (z ω))).card * M
      ≤ B * e i * Fintype.card Ω := by
    intro i
    have hfib : ∀ z0, (univ.filter (fun ω => z ω = z0 ∧ X ω i ∈ S z0)).card * M
        ≤ B * e i * (univ.filter (fun ω => z ω = z0)).card := by
      intro z0
      have hsub : univ.filter (fun ω => z ω = z0 ∧ X ω i ∈ S z0)
          ⊆ (S z0).biUnion (fun σ => univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)) := by
        intro ω hω
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
        exact ⟨X ω i, hω.2, hω.1, rfl⟩
      calc (univ.filter (fun ω => z ω = z0 ∧ X ω i ∈ S z0)).card * M
          ≤ (∑ σ ∈ S z0, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card) * M :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ σ ∈ S z0, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M := by
            rw [sum_mul]
        _ ≤ ∑ _σ ∈ S z0, e i * (univ.filter (fun ω => z ω = z0)).card :=
            sum_le_sum (fun σ _ => hg i z0 σ)
        _ = (S z0).card * (e i * (univ.filter (fun ω => z ω = z0)).card) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ B * (e i * (univ.filter (fun ω => z ω = z0)).card) :=
            Nat.mul_le_mul_right _ (hS z0)
        _ = B * e i * (univ.filter (fun ω => z ω = z0)).card := by ring
    have hsplit : (univ.filter (fun ω => X ω i ∈ S (z ω))).card
        = ∑ z0, (univ.filter (fun ω => z ω = z0 ∧ X ω i ∈ S z0)).card := by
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
  have hsub : univ.filter (fun ω => ∃ i, X ω i ∈ S (z ω))
      ⊆ univ.biUnion (fun i => univ.filter (fun ω => X ω i ∈ S (z ω))) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  calc (univ.filter (fun ω => ∃ i, X ω i ∈ S (z ω))).card * M
      ≤ (∑ i, (univ.filter (fun ω => X ω i ∈ S (z ω))).card) * M :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i, (univ.filter (fun ω => X ω i ∈ S (z ω))).card * M := by rw [sum_mul]
    _ ≤ ∑ i, B * e i * Fintype.card Ω := sum_le_sum (fun i _ => hone i)
    _ = B * (∑ i, e i) * Fintype.card Ω := by rw [mul_sum, sum_mul]

/-- Number of coins `(ω, H, u)` on which the real experiment accepts. -/
noncomputable def realCount (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) : ℕ :=
  (univ.filter (fun c : Ω × OCoins Rows Dig JH => realAcc z X rec D c.1 c.2 = true)).card

/-- Number of coins `(ω, H, u)` on which the ideal experiment accepts. -/
noncomputable def idealCount (z : Ω → Z) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) : ℕ :=
  (univ.filter (fun c : Ω × OCoins Rows Dig JH => idealAccZ rec D (z c.1) c.2 = true)).card

/-- Number of `ω` whose hidden rows are not pairwise distinct. -/
noncomputable def collCount (X : Ω → JH → Rows) : ℕ :=
  (univ.filter (fun ω => ¬ Function.Injective (X ω))).card

/-- The error bound of L5, scaled by `M * #coins`:
`(q + |JS|) * (Σ e i) * |Ω| * |H| * |u|  +  M * #collisions * |H| * |u|`. -/
noncomputable def errBound (X : Ω → JH → Rows) (e : JH → ℕ) (M q : ℕ) (JS : Type*) [Fintype JS] : ℕ :=
  (q + Fintype.card JS) * (∑ i, e i) * Fintype.card Ω * Fintype.card (OCoins Rows Dig JH)
    + M * collCount X * Fintype.card (OCoins Rows Dig JH)

/-- Total number of hits `(ω, H, u)`: the ideal run touches some hidden row. -/
theorem total_hit_le (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (e : JH → ℕ) (M q : ℕ)
    (hg : ∀ i z0 σ, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M
        ≤ e i * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    (∑ ω, (univ.filter (fun p : OCoins Rows Dig JH =>
        ∃ i, X ω i ∈ touched rec D (z ω) p)).card) * M
      ≤ (q + Fintype.card JS) * (∑ i, e i) * Fintype.card Ω
          * Fintype.card (OCoins Rows Dig JH) := by
  rw [← card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) =>
    ∃ i, X ω i ∈ touched rec D (z ω) p), card_filter_prod_right (fun ω (p : OCoins Rows Dig JH) =>
    ∃ i, X ω i ∈ touched rec D (z ω) p), sum_mul]
  calc ∑ p : OCoins Rows Dig JH,
        (univ.filter (fun ω => ∃ i, X ω i ∈ touched rec D (z ω) p)).card * M
      ≤ ∑ _p : OCoins Rows Dig JH, (q + Fintype.card JS) * (∑ i, e i) * Fintype.card Ω :=
        sum_le_sum (fun p _ => hit_count z X e M hg (fun z0 => touched rec D z0 p) _
          (fun z0 => card_touched_le rec D q hq z0 p))
    _ = (q + Fintype.card JS) * (∑ i, e i) * Fintype.card Ω
          * Fintype.card (OCoins Rows Dig JH) := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **L5, direction real ≤ ideal + error** (synthesis section 5.2, unsalted position-free leaf hiding).
Counting form of `Pr[real accepts] ≤ Pr[ideal accepts] + (q + |J_S|) Σ_i eps_i + delta`, with
`eps_i = e i / M` the conditional guessing bound of hidden row `i` given the view and
`delta = collCount X / |Ω|` the probability that the hidden rows are not pairwise distinct. -/
theorem leafHiding_real_le (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (e : JH → ℕ) (M q : ℕ)
    (hg : ∀ i z0 σ, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M
        ≤ e i * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    M * realCount z X rec D ≤ M * idealCount z rec D + errBound (Rows := Rows) (Dig := Dig) X e M q JS := by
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
  have hhit := total_hit_le z X rec D e M q hg hq
  have hcoll : (∑ ω : Ω, (if Function.Injective (X ω) then 0
      else Fintype.card (OCoins Rows Dig JH)))
      = collCount X * Fintype.card (OCoins Rows Dig JH) := by
    unfold collCount
    rw [card_filter, sum_mul]
    refine sum_congr rfl (fun ω _ => ?_)
    by_cases hx : Function.Injective (X ω) <;> simp [hx]
  unfold realCount idealCount errBound
  rw [card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => realAcc z X rec D ω p = true),
    card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => idealAccZ rec D (z ω) p = true)]
  rw [hcoll] at hsum
  nlinarith [Nat.mul_le_mul_left M hsum]

/-- **L5, direction ideal ≤ real + error** (synthesis section 5.2).  Counting form of
`Pr[ideal accepts] ≤ Pr[real accepts] + (q + |J_S|) Σ_i eps_i + delta`. -/
theorem leafHiding_ideal_le (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (e : JH → ℕ) (M q : ℕ)
    (hg : ∀ i z0 σ, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M
        ≤ e i * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    M * idealCount z rec D ≤ M * realCount z X rec D + errBound (Rows := Rows) (Dig := Dig) X e M q JS := by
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
  have hhit := total_hit_le z X rec D e M q hg hq
  have hcoll : (∑ ω : Ω, (if Function.Injective (X ω) then 0
      else Fintype.card (OCoins Rows Dig JH)))
      = collCount X * Fintype.card (OCoins Rows Dig JH) := by
    unfold collCount
    rw [card_filter, sum_mul]
    refine sum_congr rfl (fun ω _ => ?_)
    by_cases hx : Function.Injective (X ω) <;> simp [hx]
  unfold realCount idealCount errBound
  rw [card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => realAcc z X rec D ω p = true),
    card_filter_prod_left (fun ω (p : OCoins Rows Dig JH) => idealAccZ rec D (z ω) p = true)]
  rw [hcoll] at hsum
  nlinarith [Nat.mul_le_mul_left M hsum]

/-- **L5 (unsalted position-free leaf hiding in the random-oracle model), synthesis section 5.2.**

Coins `(ω, H, u)` are uniform on `Ω × (Rows → Dig) × (JH → Dig)`.  Assume that for every hidden index `i`,
view `z0` and row `σ`, `#{ω | z ω = z0 ∧ X ω i = σ} * M ≤ e i * #{ω | z ω = z0}` (conditional guessing
probability at most `e i / M`), and that the adaptive distinguisher `D` makes at most `q` oracle queries.
Then the numbers of accepting coins of the real experiment (labels `H (X ω i)`) and of the ideal experiment
(labels `u i`), both with simulable labels `H (rec j (z ω))` and oracle access to `H`, satisfy

`M * |#real - #ideal| ≤ (q + |JS|) * (Σ i, e i) * |Ω| * #oracleCoins + M * #{ω | X ω not injective} * #oracleCoins`,

i.e. `|Pr[real = 1] - Pr[ideal = 1]| ≤ (q + |J_S|) * Σ_i eps_i + delta` after dividing by
`M * |Ω| * #oracleCoins`. -/
theorem leafHiding_abs (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (e : JH → ℕ) (M q : ℕ)
    (hg : ∀ i z0 σ, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M
        ≤ e i * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
    (M : ℤ) * |(realCount z X rec D : ℤ) - (idealCount z rec D : ℤ)|
      ≤ (errBound (Rows := Rows) (Dig := Dig) X e M q JS : ℤ) := by
  have h1 := leafHiding_real_le z X rec D e M q hg hq
  have h2 := leafHiding_ideal_le z X rec D e M q hg hq
  have h1' : (M : ℤ) * realCount z X rec D
      ≤ M * idealCount z rec D + errBound (Rows := Rows) (Dig := Dig) X e M q JS := by
    exact_mod_cast h1
  have h2' : (M : ℤ) * idealCount z rec D
      ≤ M * realCount z X rec D + errBound (Rows := Rows) (Dig := Dig) X e M q JS := by
    exact_mod_cast h2
  rcases abs_cases ((realCount z X rec D : ℤ) - (idealCount z rec D : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith

/-- **L5, all hidden rows pairwise distinct (`delta = 0`).**  If additionally `X ω` is injective for every
`ω`, then `M * |#real - #ideal| ≤ (q + |JS|) * (Σ i, e i) * |Ω| * #oracleCoins`, i.e.
`|Pr[real = 1] - Pr[ideal = 1]| ≤ (q + |J_S|) * Σ_i eps_i`. -/
theorem leafHiding_abs_of_injective (z : Ω → Z) (X : Ω → JH → Rows) (rec : JS → Z → Rows)
    (D : Z → (JH → Dig) → (JS → Dig) → Tree Rows Dig) (e : JH → ℕ) (M q : ℕ)
    (hg : ∀ i z0 σ, (univ.filter (fun ω => z ω = z0 ∧ X ω i = σ)).card * M
        ≤ e i * (univ.filter (fun ω => z ω = z0)).card)
    (hq : ∀ z0 a b, (D z0 a b).DepthLE q)
    (hinj : ∀ ω, Function.Injective (X ω)) :
    (M : ℤ) * |(realCount z X rec D : ℤ) - (idealCount z rec D : ℤ)|
      ≤ (((q + Fintype.card JS) * (∑ i, e i) * Fintype.card Ω
          * Fintype.card (OCoins Rows Dig JH) : ℕ) : ℤ) := by
  have h := leafHiding_abs z X rec D e M q hg hq
  have hc : collCount X = 0 := by
    unfold collCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ω _
    exact not_not.mpr (hinj ω)
  simpa [errBound, hc] using h

end Main

end LeafHiding
end HinokiZK

#print axioms HinokiZK.LeafHiding.leafHiding_real_le
#print axioms HinokiZK.LeafHiding.leafHiding_ideal_le
#print axioms HinokiZK.LeafHiding.leafHiding_abs
#print axioms HinokiZK.LeafHiding.leafHiding_abs_of_injective
