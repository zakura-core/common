/-
# Position-bound leaf hiding (Zook Lemma B.2 style), counting form

Self-contained (imports only Mathlib).  Independent formalisation of the oracle
machinery (adaptive query trees, lazy sampling by a swap bijection on the coins).

## What is modelled

* `H : Q → Dig` is a uniformly random function (the leaf hash, a random oracle).
* The hidden leaves are indexed by a finite type `J`.  Leaf `i` with row `σ` is
  hashed at the oracle point `enc i σ : Q`, where `enc : J → Rows → Q` is jointly
  injective (`EncInj`): `enc i σ = enc j τ → i = j ∧ σ = τ`.  This is exactly
  "the leaf index is hashed in": `Q = J × Rows`, `enc = Prod.mk` is the basic
  instance (`encInj_prodMk`); `Q` may be larger (other positions, other levels,
  other domain-separated uses of the same oracle), and the distinguisher may
  query those points freely.
* `Ω` is the prover's randomness, `z : Ω → Z` the (clear) view, `X : Ω → J → Rows`
  the hidden rows.  `ω` is uniform on `Ω` and independent of `H` and of the ideal
  labels `u : J → Dig` (this independence is built into the coin space
  `Ω × (Q → Dig) × (J → Dig)` with the uniform/counting measure).
* A distinguisher is `D : Z → (J → Dig) → Client Q Dig`: given the view and one
  digest per hidden leaf it is an adaptive query tree (`Client`), deterministic,
  with Boolean output.  `QueryBounded c q` says every root-to-leaf path of `c`
  makes at most `q` queries.
* REAL  run on coins `(ω, H, u)`: `D (z ω) (fun i => H (enc i (X ω i)))` run with `H`.
* IDEAL run on coins `(ω, H, u)`: `D (z ω) u` run with `H`.

## What is proved (all machine-checked, no `sorry`, no extra axioms)

Hypothesis (per-row conditional guessing bound, `GuessBound`): for all `z0, i, σ`
  `#{ω | z ω = z0 ∧ X ω i = σ} * Dn ≤ E * #{ω | z ω = z0}`,
i.e. `Pr[X_i = σ | z = z0] ≤ E / Dn` for every hidden leaf `i`
(`E / Dn` plays the role of `max_i eps_i`).

* `card_bad_mul_le` : `#Bad * Dn ≤ q * E * #Coins`, where `Bad` is the event that
  the IDEAL run queries some point `enc i (X_i)`.
* `position_bound_leaf_hiding` : `#RealAcc ≤ #IdealAcc + #Bad` and
  `#IdealAcc ≤ #RealAcc + #Bad` (identical-until-bad via the swap bijection).
* `position_bound_leaf_hiding_mul` / `position_bound_leaf_hiding_abs` (main):
  `|#RealAcc - #IdealAcc| * Dn ≤ q * E * #Coins`,
  i.e. `|Pr[real accepts] - Pr[ideal accepts]| ≤ q * (E / Dn)`.
  No distinctness term, no sum over leaves, no factor 2.
* `position_bound_leaf_hiding_sup` : the same with per-leaf numerators `Es i`
  and the bound `q * max_i (Es i)`.
* `guessBound_uniform` : the hypothesis is satisfiable (non-vacuity): for rows
  uniform and independent of the view it holds with `E = 1`, `Dn = |Rows|`.

## What is NOT proved here

* Nothing about Hinoki itself: that Hinoki's rows satisfy `GuessBound` (the row
  condition, hypothesis A5 of the synthesis) and the clear-view ZK (A4) are not
  addressed.  `GuessBound` is a hypothesis, to be supplied.
* The guessing bound is required for EVERY hidden leaf `i : J` and every view
  value `z0` (worst case, not on average over `z`).  Leaves that are not hidden
  (opened, or computable from the view: classes "S" of the synthesis) must be
  left out of `J`; the distinguisher (or a wrapper) computes their digests by
  oracle queries, which count towards `q`.
* The Merkle tree above the leaves, Fiat-Shamir, several proofs, and the PRG hop
  are outside this file (the tree is post-processing by a query-making wrapper
  if the node hash is a different oracle; this file has a single oracle `H`).
* Distinguishers are deterministic; a randomised one is a convex combination,
  which is not formalised.  Query bound is the worst-case path length.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace HinokiZK

namespace PositionBound

open Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ### Adaptive query trees -/

/-- A deterministic adaptive oracle algorithm with Boolean output: either stop
with an answer, or ask the oracle at a point and continue depending on the reply. -/
inductive Client (Q A : Type*) : Type _
  | done (b : Bool) : Client Q A
  | query (x : Q) (k : A → Client Q A) : Client Q A

variable {Q A : Type*}

/-- Output of the client when the oracle is the function `H`. -/
def Client.run (H : Q → A) : Client Q A → Bool
  | .done b => b
  | .query x k => (k (H x)).run H

/-- The list of oracle points queried by the client when the oracle is `H`. -/
def Client.trace (H : Q → A) : Client Q A → List Q
  | .done _ => []
  | .query x k => x :: (k (H x)).trace H

/-- Every root-to-leaf path of the client makes at most `n` queries. -/
def Client.QueryBounded : Client Q A → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ k, n + 1 => ∀ a, (k a).QueryBounded n

theorem Client.trace_length_le (H : Q → A) :
    ∀ (c : Client Q A) (n : ℕ), c.QueryBounded n → (c.trace H).length ≤ n
  | .done _, _, _ => by simp [Client.trace]
  | .query _ _, 0, h => by simp [Client.QueryBounded] at h
  | .query x k, n + 1, h => by
      have := Client.trace_length_le H (k (H x)) n (h (H x))
      simpa [Client.trace] using this

/-- Identical-until-bad, deterministic core: if `H` agrees with `H'` on every
point that the run with `H'` queries, both runs give the same output. -/
theorem Client.run_congr (H H' : Q → A) :
    ∀ c : Client Q A, (∀ x ∈ c.trace H', H x = H' x) → c.run H = c.run H'
  | .done _, _ => rfl
  | .query x k, h => by
      have hx : H x = H' x := h x (by simp [Client.trace])
      have ih := Client.run_congr H H' (k (H' x))
        (fun y hy => h y (by simp [Client.trace, hy]))
      simp [Client.run, hx, ih]

/-! ### Counting lemmas -/

theorem card_filter_le_add {α : Type*} [Fintype α] (p q b : α → Prop)
    (h : ∀ x, p x → ¬ q x → b x) :
    (univ.filter p).card ≤ (univ.filter q).card + (univ.filter b).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
  by_cases hq : q x
  · exact Or.inl hq
  · exact Or.inr (h x hx hq)

theorem card_exists_mem_list_mul_le {α β : Type*} [Fintype α] (P : β → α → Prop)
    (Dn B : ℕ) (hP : ∀ x, (univ.filter (P x)).card * Dn ≤ B) :
    ∀ L : List β, (univ.filter fun a => ∃ x ∈ L, P x a).card * Dn ≤ L.length * B
  | [] => by simp
  | x :: L => by
      have ih := card_exists_mem_list_mul_le P Dn B hP L
      have hsub : (univ.filter fun a => ∃ y ∈ x :: L, P y a) ⊆
          univ.filter (P x) ∪ univ.filter fun a => ∃ y ∈ L, P y a := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and, mem_union, List.mem_cons,
          exists_eq_or_imp] at ha ⊢
        exact ha
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := hP x
      simp only [List.length_cons]
      nlinarith [Nat.mul_le_mul_right Dn h1]

/-! ### The leaf-hiding game -/

variable {Ω Z J Rows Dig : Type*}
variable [Fintype Ω] [Fintype J] [Fintype Q] [Fintype Dig]

/-- Position binding: the oracle point of leaf `i` with row `σ` determines both
`i` and `σ`. -/
def EncInj (enc : J → Rows → Q) : Prop :=
  ∀ i j σ τ, enc i σ = enc j τ → i = j ∧ σ = τ

/-- The basic instance: hash input `(i, row)`. -/
theorem encInj_prodMk : EncInj (fun (i : J) (σ : Rows) => (i, σ)) := by
  intro i j σ τ h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The coin space: prover randomness, the random oracle, ideal labels. -/
abbrev Coins (Ω Q J Dig : Type*) := Ω × (Q → Dig) × (J → Dig)

/-- Per-row conditional guessing bound given the view:
`Pr[X_i = σ | z = z0] ≤ E / Dn` for all `z0`, hidden leaves `i`, rows `σ`. -/
def GuessBound (z : Ω → Z) (X : Ω → J → Rows) (E Dn : ℕ) : Prop :=
  ∀ z0 i σ, (univ.filter fun ω => z ω = z0 ∧ X ω i = σ).card * Dn ≤
    E * (univ.filter fun ω => z ω = z0).card

section Game

variable (D : Z → (J → Dig) → Client Q Dig) (z : Ω → Z) (X : Ω → J → Rows)
  (enc : J → Rows → Q)

/-- REAL: the distinguisher gets the view and the true leaf digests. -/
def realAcc (c : Coins Ω Q J Dig) : Prop :=
  (D (z c.1) (fun i => c.2.1 (enc i (X c.1 i)))).run c.2.1 = true

/-- IDEAL: the distinguisher gets the view and independent uniform digests. -/
def idealAcc (c : Coins Ω Q J Dig) : Prop :=
  (D (z c.1) c.2.2).run c.2.1 = true

/-- BAD: the ideal run queries the oracle at the point of some hidden leaf. -/
def bad (c : Coins Ω Q J Dig) : Prop :=
  ∃ x ∈ (D (z c.1) c.2.2).trace c.2.1, ∃ i, x = enc i (X c.1 i)

/-- The swap on (oracle, labels) for fixed hidden rows `Xω`: reprogram the oracle
at the hidden leaf points with the labels and output the old values as labels. -/
def swap (Xω : J → Rows) (p : (Q → Dig) × (J → Dig)) : (Q → Dig) × (J → Dig) :=
  (fun x => if h : ∃ i, x = enc i (Xω i) then p.2 h.choose else p.1 x,
   fun i => p.1 (enc i (Xω i)))

variable {enc}

theorem swap_swap (henc : EncInj enc) (Xω : J → Rows) (p : (Q → Dig) × (J → Dig)) :
    swap enc Xω (swap enc Xω p) = p := by
  have hch : ∀ (i : J) (h : ∃ j, enc i (Xω i) = enc j (Xω j)), h.choose = i :=
    fun i h => ((henc _ _ _ _ h.choose_spec).1).symm
  obtain ⟨H, u⟩ := p
  refine Prod.ext ?_ ?_
  · funext x
    by_cases h : ∃ i, x = enc i (Xω i)
    · simp only [swap, h, ↓reduceDIte]
      exact (congrArg H h.choose_spec).symm
    · simp only [swap, h, ↓reduceDIte]
  · funext i
    have h : ∃ j, enc i (Xω i) = enc j (Xω j) := ⟨i, rfl⟩
    simp only [swap, h, ↓reduceDIte]
    rw [hch i h]

/-- The swap as a bijection of the whole coin space (prover randomness fixed). -/
def swapCoins (enc : J → Rows → Q) (X : Ω → J → Rows) (c : Coins Ω Q J Dig) :
    Coins Ω Q J Dig :=
  (c.1, swap enc (X c.1) c.2)

theorem swapCoins_involutive (henc : EncInj enc) :
    Function.Involutive (swapCoins (Dig := Dig) enc X) := by
  intro c
  obtain ⟨ω, p⟩ := c
  simp [swapCoins, swap_swap henc]

/-- Identical until bad: the real run on coins `c` equals the ideal run on the
swapped coins, unless the ideal run on the swapped coins is bad. -/
theorem real_eq_ideal_swap (c : Coins Ω Q J Dig)
    (hnb : ¬ bad D z X enc (swapCoins enc X c)) :
    (realAcc D z X enc c ↔ idealAcc D z (swapCoins enc X c)) := by
  obtain ⟨ω, H, u⟩ := c
  simp only [realAcc, idealAcc, swapCoins, bad] at hnb ⊢
  have hlab : (swap enc (X ω) (H, u)).2 = fun i => H (enc i (X ω i)) := rfl
  rw [hlab] at hnb ⊢
  have key := Client.run_congr H (swap enc (X ω) (H, u)).1
    (D (z ω) (fun i => H (enc i (X ω i)))) (by
      intro x hx
      have hno : ¬ ∃ i, x = enc i (X ω i) := fun hi => hnb ⟨x, hx, hi⟩
      simp only [swap, hno, ↓reduceDIte])
  rw [key]

theorem card_filter_swapCoins (henc : EncInj enc) (p : Coins Ω Q J Dig → Prop) :
    (univ.filter fun c => p (swapCoins enc X c)).card = (univ.filter p).card := by
  have hinv := swapCoins_involutive (Dig := Dig) (X := X) henc
  refine card_bij (fun c _ => swapCoins enc X c) ?_ ?_ ?_
  · intro c hc
    simpa using hc
  · intro a _ b _ h
    exact hinv.injective h
  · intro c hc
    refine ⟨swapCoins enc X c, ?_, hinv c⟩
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    rwa [hinv c]

/-- **Identical-until-bad (Zook B.2 style, position-bound hash; first half of the
position-bound corollary of synthesis Lemma L5).**
The number of coins on which the real run accepts and the number on which the
ideal run accepts differ by at most the number of coins on which the ideal run
queries the oracle point `enc i (X_i)` of some hidden leaf.  Needs only that
`enc` is position-binding; no distinctness of rows, no entropy hypothesis. -/
theorem position_bound_leaf_hiding (henc : EncInj enc) :
    (univ.filter (realAcc D z X enc)).card ≤
        (univ.filter (idealAcc D z)).card + (univ.filter (bad D z X enc)).card ∧
    (univ.filter (idealAcc D z)).card ≤
        (univ.filter (realAcc D z X enc)).card + (univ.filter (bad D z X enc)).card := by
  have hI := card_filter_swapCoins (X := X) henc (idealAcc D z)
  have hB := card_filter_swapCoins (X := X) henc (bad D z X enc)
  constructor
  · rw [← hI, ← hB]
    refine card_filter_le_add _ _ _ fun c hr hni => ?_
    by_contra hnb
    exact hni ((real_eq_ideal_swap D z X c hnb).1 hr)
  · rw [← hI, ← hB]
    refine card_filter_le_add _ _ _ fun c hi hnr => ?_
    by_contra hnb
    exact hnr ((real_eq_ideal_swap D z X c hnb).2 hi)

/-- For a fixed oracle point `x` and view value `z0`, the prover randomness
with view `z0` whose hidden leaf point equals `x` has conditional probability
at most `E / Dn`.  This is where position binding gives `max` instead of a sum:
`x` can be the point of at most one leaf index. -/
theorem card_hit_point_le (henc : EncInj enc) {E Dn : ℕ}
    (hG : GuessBound z X E Dn) (z0 : Z) (x : Q) :
    (univ.filter fun ω => z ω = z0 ∧ ∃ i, x = enc i (X ω i)).card * Dn ≤
      E * (univ.filter fun ω => z ω = z0).card := by
  by_cases hx : ∃ i σ, x = enc i σ
  · obtain ⟨i, σ, rfl⟩ := hx
    refine le_trans (Nat.mul_le_mul_right Dn (card_le_card ?_)) (hG z0 i σ)
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨hz, j, hj⟩ := hω
    obtain ⟨rfl, hσ⟩ := henc _ _ _ _ hj
    exact ⟨hz, hσ.symm⟩
  · have : (univ.filter fun ω => z ω = z0 ∧ ∃ i, x = enc i (X ω i)) = ∅ := by
      refine filter_eq_empty_iff.2 fun ω _ h => hx ?_
      obtain ⟨_, i, hi⟩ := h
      exact ⟨i, X ω i, hi⟩
    rw [this]
    simp

/-- For a fixed oracle `H` and fixed ideal labels `u`, the ideal run's queries
depend on the prover randomness only through the view, so the bad event has
probability at most `q * E / Dn` over the prover randomness. -/
theorem card_bad_fixed_mul_le [Fintype Z] (henc : EncInj enc) {E Dn q : ℕ}
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) (hG : GuessBound z X E Dn)
    (H : Q → Dig) (u : J → Dig) :
    (univ.filter fun ω => bad D z X enc (ω, H, u)).card * Dn ≤
      q * E * Fintype.card Ω := by
  have hfib := card_eq_sum_card_fiberwise (s := univ.filter fun ω => bad D z X enc (ω, H, u))
    (t := (univ : Finset Z)) (f := z) (fun _ _ => mem_univ _)
  have hfibΩ := card_eq_sum_card_fiberwise (s := (univ : Finset Ω))
    (t := (univ : Finset Z)) (f := z) (fun _ _ => mem_univ _)
  rw [hfib, sum_mul, ← card_univ, hfibΩ, mul_sum]
  refine sum_le_sum fun z0 _ => ?_
  have hlen := Client.trace_length_le H (D z0 u) q (hq z0 u)
  have hlist := card_exists_mem_list_mul_le
    (fun (x : Q) (ω : Ω) => z ω = z0 ∧ ∃ i, x = enc i (X ω i)) Dn
    (E * (univ.filter fun ω => z ω = z0).card)
    (fun x => by convert card_hit_point_le z X henc hG z0 x) ((D z0 u).trace H)
  have hsub : ((univ.filter fun ω => bad D z X enc (ω, H, u)).filter fun ω => z ω = z0) ⊆
      univ.filter fun ω => ∃ x ∈ (D z0 u).trace H, z ω = z0 ∧ ∃ i, x = enc i (X ω i) := by
    intro ω hω
    rw [mem_filter, mem_filter] at hω
    rw [mem_filter]
    obtain ⟨⟨_, x, hx, hi⟩, hz⟩ := hω
    subst hz
    exact ⟨mem_univ _, x, hx, rfl, hi⟩
  have hfilt : ((univ : Finset Ω).filter fun ω => z ω = z0) =
      (univ.filter fun ω => z ω = z0) := rfl
  calc ((univ.filter fun ω => bad D z X enc (ω, H, u)).filter fun ω => z ω = z0).card * Dn
      ≤ (univ.filter fun ω => ∃ x ∈ (D z0 u).trace H,
          z ω = z0 ∧ ∃ i, x = enc i (X ω i)).card * Dn :=
        Nat.mul_le_mul_right Dn (card_le_card hsub)
    _ ≤ ((D z0 u).trace H).length * (E * (univ.filter fun ω => z ω = z0).card) := by
        convert hlist
    _ ≤ q * (E * (univ.filter fun ω => z ω = z0).card) := Nat.mul_le_mul_right _ hlen
    _ = q * E * (univ.filter fun ω => z ω = z0).card := by ring

/-- **Bound on the bad event (second half of the position-bound corollary of
synthesis Lemma L5 / Zook Lemma B.2).**
If the distinguisher makes at most `q` queries and every hidden row has
conditional guessing probability at most `E / Dn` given the view, then the
ideal run queries a hidden leaf point with probability at most `q * E / Dn`:
`#Bad * Dn ≤ q * E * #Coins`. -/
theorem card_bad_mul_le [Fintype Z] (henc : EncInj enc) {E Dn q : ℕ}
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) (hG : GuessBound z X E Dn) :
    (univ.filter (bad D z X enc)).card * Dn ≤
      q * E * Fintype.card (Coins Ω Q J Dig) := by
  have hcard : (univ.filter (bad D z X enc)).card =
      ∑ p : (Q → Dig) × (J → Dig),
        (univ.filter fun ω => bad D z X enc (ω, p)).card := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type, sum_comm]
  rw [hcard, sum_mul]
  calc ∑ p : (Q → Dig) × (J → Dig),
          (univ.filter fun ω => bad D z X enc (ω, p)).card * Dn
      ≤ ∑ _p : (Q → Dig) × (J → Dig), q * E * Fintype.card Ω :=
        sum_le_sum fun p _ => card_bad_fixed_mul_le D z X henc hq hG p.1 p.2
    _ = q * E * Fintype.card (Coins Ω Q J Dig) := by
        simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod]
        ring

/-- **Position-bound leaf hiding, counting form (natural numbers).**
Synthesis Lemma L5 in its position-bound variant (= Zook Lemma B.2).
With `H(i, row_i)` leaf digests (`EncInj`), a `q`-query adaptive distinguisher,
and `Pr[X_i = σ | view] ≤ E / Dn` for every hidden leaf, the real and ideal
acceptance counts over the coin space `Ω × (Q → Dig) × (J → Dig)` satisfy
`#Real * Dn ≤ #Ideal * Dn + q * E * #Coins` and symmetrically; that is
`|Pr[real accepts] - Pr[ideal accepts]| ≤ q * E / Dn`. -/
theorem position_bound_leaf_hiding_mul [Fintype Z] (henc : EncInj enc) {E Dn q : ℕ}
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) (hG : GuessBound z X E Dn) :
    (univ.filter (realAcc D z X enc)).card * Dn ≤
        (univ.filter (idealAcc D z)).card * Dn +
          q * E * Fintype.card (Coins Ω Q J Dig) ∧
    (univ.filter (idealAcc D z)).card * Dn ≤
        (univ.filter (realAcc D z X enc)).card * Dn +
          q * E * Fintype.card (Coins Ω Q J Dig) := by
  obtain ⟨h1, h2⟩ := position_bound_leaf_hiding D z X henc
  have hb := card_bad_mul_le D z X henc hq hG
  constructor
  · nlinarith [Nat.mul_le_mul_right Dn h1]
  · nlinarith [Nat.mul_le_mul_right Dn h2]

/-- **Main theorem: position-bound leaf hiding, absolute-value form.**
Synthesis Lemma L5, position-bound variant (Zook Lemma B.2):
`|#RealAcc - #IdealAcc| * Dn ≤ q * E * #Coins`, i.e. the distinguishing
advantage is at most `q * (E / Dn) = q * max_i eps_i`.  No distinctness term
and no sum over leaves appear. -/
theorem position_bound_leaf_hiding_abs [Fintype Z] (henc : EncInj enc) {E Dn q : ℕ}
    (hq : ∀ z0 u, (D z0 u).QueryBounded q) (hG : GuessBound z X E Dn) :
    |((univ.filter (realAcc D z X enc)).card : ℤ) -
        ((univ.filter (idealAcc D z)).card : ℤ)| * (Dn : ℤ) ≤
      (q : ℤ) * (E : ℤ) * (Fintype.card (Coins Ω Q J Dig) : ℤ) := by
  obtain ⟨h1, h2⟩ := position_bound_leaf_hiding_mul D z X henc hq hG
  have h1' : ((univ.filter (realAcc D z X enc)).card : ℤ) * Dn ≤
      ((univ.filter (idealAcc D z)).card : ℤ) * Dn +
        q * E * Fintype.card (Coins Ω Q J Dig) := by exact_mod_cast h1
  have h2' : ((univ.filter (idealAcc D z)).card : ℤ) * Dn ≤
      ((univ.filter (realAcc D z X enc)).card : ℤ) * Dn +
        q * E * Fintype.card (Coins Ω Q J Dig) := by exact_mod_cast h2
  have hD : (0 : ℤ) ≤ (Dn : ℤ) := Int.natCast_nonneg _
  rw [abs_mul_eq_of_nonneg hD]
  · rw [abs_le]
    constructor <;> nlinarith
  where
    abs_mul_eq_of_nonneg {a d : ℤ} (hd : 0 ≤ d) : |a| * d = |a * d| := by
      rw [abs_mul, abs_of_nonneg hd]

/-- **Per-leaf bounds, `max` form.**  If leaf `i` has guessing bound
`Es i / Dn` (`Pr[X_i = σ | view] ≤ eps_i`), the advantage is at most
`q * max_i (Es i) / Dn = q * max_i eps_i` (synthesis L5, position-bound variant:
`max` in place of the sum over leaves). -/
theorem position_bound_leaf_hiding_sup [Fintype Z] (henc : EncInj enc) {Dn q : ℕ} (Es : J → ℕ)
    (hq : ∀ z0 u, (D z0 u).QueryBounded q)
    (hG : ∀ z0 i σ, (univ.filter fun ω => z ω = z0 ∧ X ω i = σ).card * Dn ≤
      Es i * (univ.filter fun ω => z ω = z0).card) :
    |((univ.filter (realAcc D z X enc)).card : ℤ) -
        ((univ.filter (idealAcc D z)).card : ℤ)| * (Dn : ℤ) ≤
      (q : ℤ) * ((univ.sup Es : ℕ) : ℤ) * (Fintype.card (Coins Ω Q J Dig) : ℤ) := by
  refine position_bound_leaf_hiding_abs D z X henc hq ?_
  intro z0 i σ
  exact (hG z0 i σ).trans (Nat.mul_le_mul_right _ (le_sup (f := Es) (mem_univ i)))

end Game

/-! ### Non-vacuity of the hypothesis -/

/-- The guessing hypothesis is satisfiable: if the hidden rows are uniform and
independent of the view (`Ω = Z × (J → Rows)`), it holds with `E = 1` and
`Dn = |Rows|`, i.e. `eps = 1 / |Rows|`. -/
theorem guessBound_uniform {Z J Rows : Type*} [Fintype Z] [Fintype J] [Fintype Rows] :
    GuessBound (Ω := Z × (J → Rows)) (fun ω => ω.1) (fun ω => ω.2)
      1 (Fintype.card Rows) := by
  intro z0 i σ
  rw [one_mul, ← card_univ (α := Rows), ← card_product]
  refine card_le_card_of_injOn
    (fun p : (Z × (J → Rows)) × Rows => (p.1.1, Function.update p.1.2 i p.2)) ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    exact hp.1
  · intro p hp p' hp' h
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at hp hp'
    obtain ⟨⟨a, f⟩, r⟩ := p
    obtain ⟨⟨a', f'⟩, r'⟩ := p'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨ha, hf⟩ := h
    have hr : r = r' := by
      have := congrFun hf i
      simpa using this
    refine ⟨⟨ha, ?_⟩, hr⟩
    funext j
    by_cases hj : j = i
    · subst hj
      exact hp.2.trans hp'.2.symm
    · have := congrFun hf j
      simpa [Function.update_of_ne hj] using this

end

end PositionBound

end HinokiZK

#print axioms HinokiZK.PositionBound.position_bound_leaf_hiding
#print axioms HinokiZK.PositionBound.card_bad_mul_le
#print axioms HinokiZK.PositionBound.position_bound_leaf_hiding_mul
#print axioms HinokiZK.PositionBound.position_bound_leaf_hiding_abs
#print axioms HinokiZK.PositionBound.position_bound_leaf_hiding_sup
#print axioms HinokiZK.PositionBound.guessBound_uniform
