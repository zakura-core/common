/-
# HinokiZK.TwoTier: the two-tier composition (law of total probability), abstract form

Reference: `notes/t100-indep.md` section 7 (Theorem 2T, Corollary G), `notes/target100.md` section 3.

All experiments are uniform distributions on finite coin types; `pr P = #{c | P c} / #coins` is a
rational number.  A "distinguisher output" is a predicate on the coins, a "bad event" another one.

## What is proved (no `sorry`, no extra axioms)

* `pr_eq_add`, `pr_and_le`     `Pr[D] = Pr[D ∧ ¬E] + Pr[D ∧ E]`, `Pr[D ∧ E] ≤ Pr[E]`;
* `two_tier`                    `|Pr_r[D ∧ ¬E] - Pr_s[D ∧ ¬E]| ≤ Δ` implies
                                `|Pr_r[D] - Pr_s[D]| ≤ Δ + max (Pr_r[E]) (Pr_s[E])`;
* `two_tier_real`               the same bound for `D` and for its complement gives
                                `|Pr_r[D] - Pr_s[D]| ≤ Δ + Pr_r[E]`: only the REAL (honest-prover)
                                bad-event probability enters;
* `two_tier_real_le`            with `Pr_r[E] ≤ ε`: `≤ Δ + ε`;
* `two_tier_conditional`        `|Pr_r[D | ¬E] - Pr_s[D | ¬E]| ≤ 2Δ / Pr_r[¬E]`, hence
                                `≤ 2Δ / (1 - ε)` (`two_tier_conditional_le`);
* `averaging`, `averaging_const`  from per-public-datum bounds to the bound joint with the good
                                event: if for every good datum `p`
                                `|Pr_r[D ∧ pub = p] - Pr_s[D ∧ pub = p]| ≤ δ p * Pr_r[pub = p]`
                                then `|Pr_r[D ∧ good] - Pr_s[D ∧ good]| ≤ Σ_{p good} δ p * Pr_r[pub = p]`
                                (`≤ δ` for a constant `δ`);
* `graded`                      Corollary G: `δ p = a` on a second event `E2`, `= b` elsewhere gives
                                `≤ a * Pr_r[E2] + b`;
* `two_tier_composed`           `averaging_const` for `D` and its complement + `two_tier_real`:
                                `|Pr_r[D] - Pr_s[D]| ≤ δ + ε`;
* `hybrid_composed`             the same with further additive hop terms on both sides (triangle
                                inequality with intermediate games given by their probabilities).

## What is NOT here

Nothing connects these abstract experiments to Hinoki.  The per-datum hypothesis of `averaging` is
the conclusion of the leaf-hiding theorems (`Hybrid.lean`, `Main.lean`) for the experiment
conditioned on the public datum; that identification, and the fact that the public datum has the
same law in both games, are argued on paper.  The value of `Pr_r[E]` (Theorem L0+) is a paper result.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace HinokiZK
namespace TwoTier

open Finset
open scoped Classical

noncomputable section

variable {α β P : Type*} [Fintype α] [Fintype β] [Fintype P]

/-- Probability of the event `A` under the uniform distribution on the finite type `α`. -/
def pr (A : α → Prop) : ℚ := ((univ.filter A).card : ℚ) / (Fintype.card α : ℚ)

/-- `pr` with any decidability instance on the event. -/
theorem pr_eq_card_div (A : α → Prop) [DecidablePred A] :
    pr A = ((univ.filter A).card : ℚ) / (Fintype.card α : ℚ) := by
  unfold pr
  congr 3
  exact filter_congr_decidable _ _ _

theorem pr_nonneg (A : α → Prop) : 0 ≤ pr A := by
  unfold pr
  positivity

theorem pr_mono {A B : α → Prop} (h : ∀ c, A c → B c) : pr A ≤ pr B := by
  unfold pr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun c hc => by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact h c hc)

theorem pr_le_one (A : α → Prop) : pr A ≤ 1 := by
  unfold pr
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_le_univ _

/-- Finite additivity: `Pr[A] = Pr[A ∧ ¬E] + Pr[A ∧ E]`. -/
theorem pr_eq_add (A E : α → Prop) :
    pr A = pr (fun c => A c ∧ ¬ E c) + pr (fun c => A c ∧ E c) := by
  unfold pr
  rw [← add_div]
  congr 1
  norm_cast
  simp only [card_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun c _ => ?_)
  by_cases hA : A c <;> by_cases hE : E c <;> simp [hA, hE]

theorem pr_and_le (A E : α → Prop) : pr (fun c => A c ∧ E c) ≤ pr E :=
  pr_mono (fun _ h => h.2)

/-- `Pr[¬A ∧ ¬E] = Pr[¬E] - Pr[A ∧ ¬E]`. -/
theorem pr_not_and (A E : α → Prop) :
    pr (fun c => ¬ A c ∧ ¬ E c) = pr (fun c => ¬ E c) - pr (fun c => A c ∧ ¬ E c) := by
  have h := pr_eq_add (fun c => ¬ E c) A
  have e1 : pr (fun c => ¬ E c ∧ ¬ A c) = pr (fun c => ¬ A c ∧ ¬ E c) := by
    congr 1; funext c; exact propext and_comm
  have e2 : pr (fun c => ¬ E c ∧ A c) = pr (fun c => A c ∧ ¬ E c) := by
    congr 1; funext c; exact propext and_comm
  rw [e1, e2] at h
  linarith

theorem pr_not (E : α → Prop) (hα : 0 < Fintype.card α) : pr (fun c => ¬ E c) = 1 - pr E := by
  have h := pr_eq_add (fun _ : α => True) E
  have h1 : pr (fun _ : α => True) = 1 := by
    unfold pr
    simp only [filter_true, card_univ]
    exact div_self (by exact_mod_cast hα.ne')
  have e1 : pr (fun c : α => True ∧ ¬ E c) = pr (fun c => ¬ E c) := by
    congr 1; funext c; simp
  have e2 : pr (fun c : α => True ∧ E c) = pr E := by
    congr 1; funext c; simp
  rw [h1, e1, e2] at h
  linarith

/-! ### Two tiers -/

/-- **Two-tier composition, symmetric form.**  If the two experiments differ by at most `Δ` jointly
with the complement of the bad event, they differ by at most `Δ + max (Pr_r[E], Pr_s[E])`. -/
theorem two_tier (Dr Er : α → Prop) (Ds Es : β → Prop) (Δ : ℚ)
    (h : |pr (fun c => Dr c ∧ ¬ Er c) - pr (fun c => Ds c ∧ ¬ Es c)| ≤ Δ) :
    |pr Dr - pr Ds| ≤ Δ + max (pr Er) (pr Es) := by
  rw [pr_eq_add Dr Er, pr_eq_add Ds Es]
  have h1 := pr_and_le Dr Er
  have h2 := pr_and_le Ds Es
  have h3 := pr_nonneg (fun c => Dr c ∧ Er c)
  have h4 := pr_nonneg (fun c => Ds c ∧ Es c)
  have h5 := le_max_left (pr Er) (pr Es)
  have h6 := le_max_right (pr Er) (pr Es)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Two-tier composition, real-side form (Theorem 2T, composition step).**  Assume the tier-2
bound `Δ` jointly with the good event for the distinguisher `D` AND for its complement (the paper
theorem holds for every distinguisher).  Then

    |Pr_real[D] - Pr_sim[D]| ≤ Δ + Pr_real[E]:

only the honest-prover probability of the bad event enters (tier 1), not its probability in the
simulated experiment. -/
theorem two_tier_real (Dr Er : α → Prop) (Ds Es : β → Prop) (Δ : ℚ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hD : |pr (fun c => Dr c ∧ ¬ Er c) - pr (fun c => Ds c ∧ ¬ Es c)| ≤ Δ)
    (hnD : |pr (fun c => ¬ Dr c ∧ ¬ Er c) - pr (fun c => ¬ Ds c ∧ ¬ Es c)| ≤ Δ) :
    |pr Dr - pr Ds| ≤ Δ + pr Er := by
  have a1 := pr_eq_add Dr Er
  have a2 := pr_eq_add Ds Es
  have b1 := pr_and_le Dr Er
  have b3 := pr_nonneg (fun c => Dr c ∧ Er c)
  have b4 := pr_nonneg (fun c => Ds c ∧ Es c)
  have c1 := pr_not_and Dr Er
  have c2 := pr_not_and Ds Es
  have d1 := pr_not Er hα
  have d2 := pr_not Es hβ
  -- Pr_s[D ∧ E] ≤ Pr_s[E] = 1 - Pr_s[¬E]
  have b2 := pr_and_le Ds Es
  rw [abs_le] at hD hnD ⊢
  constructor <;> linarith [hD.1, hD.2, hnD.1, hnD.2]

/-- `two_tier_real` with the tier-1 bound `Pr_real[E] ≤ ε` inserted. -/
theorem two_tier_real_le (Dr Er : α → Prop) (Ds Es : β → Prop) (Δ ε : ℚ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hD : |pr (fun c => Dr c ∧ ¬ Er c) - pr (fun c => Ds c ∧ ¬ Es c)| ≤ Δ)
    (hnD : |pr (fun c => ¬ Dr c ∧ ¬ Er c) - pr (fun c => ¬ Ds c ∧ ¬ Es c)| ≤ Δ)
    (hE : pr Er ≤ ε) :
    |pr Dr - pr Ds| ≤ Δ + ε :=
  (two_tier_real Dr Er Ds Es Δ hα hβ hD hnD).trans (by linarith)

/-- **Conditional form.**  If the joint probabilities differ by at most `Δ` for `D` and for the
trivial distinguisher (`|Pr_r[¬E] - Pr_s[¬E]| ≤ Δ`), and `Δ < Pr_r[¬E]`, then

    |Pr_r[D | ¬E] - Pr_s[D | ¬E]| ≤ 2Δ / Pr_r[¬E]. -/
theorem two_tier_conditional (Dr Er : α → Prop) (Ds Es : β → Prop) (Δ : ℚ)
    (hD : |pr (fun c => Dr c ∧ ¬ Er c) - pr (fun c => Ds c ∧ ¬ Es c)| ≤ Δ)
    (h1 : |pr (fun c => ¬ Er c) - pr (fun c => ¬ Es c)| ≤ Δ)
    (hΔ : Δ < pr (fun c => ¬ Er c)) :
    |pr (fun c => Dr c ∧ ¬ Er c) / pr (fun c => ¬ Er c)
        - pr (fun c => Ds c ∧ ¬ Es c) / pr (fun c => ¬ Es c)|
      ≤ 2 * Δ / pr (fun c => ¬ Er c) := by
  set a := pr (fun c => Dr c ∧ ¬ Er c)
  set b := pr (fun c => Ds c ∧ ¬ Es c)
  set u := pr (fun c => ¬ Er c)
  set v := pr (fun c => ¬ Es c)
  have hb0 : 0 ≤ b := pr_nonneg _
  have hbv : b ≤ v := pr_and_le Ds (fun c => ¬ Es c)
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hD
  have hu : 0 < u := lt_of_le_of_lt hΔ0 hΔ
  have hv : 0 < v := by
    rw [abs_le] at h1
    linarith [h1.1, h1.2]
  rw [abs_le] at hD h1
  have key : a / u - b / v = ((a - b) * v + b * (v - u)) / (u * v) := by
    field_simp
    ring
  have hbound : |(a - b) * v + b * (v - u)| ≤ 2 * Δ * v := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hD.2 hv.le, mul_le_mul_of_nonneg_right hD.1 hv.le,
        mul_nonneg hb0 hΔ0, mul_nonneg (sub_nonneg.mpr hbv) hΔ0,
        mul_le_mul_of_nonneg_left h1.2 hb0, mul_le_mul_of_nonneg_left h1.1 hb0]
    · nlinarith [mul_le_mul_of_nonneg_right hD.2 hv.le, mul_le_mul_of_nonneg_right hD.1 hv.le,
        mul_nonneg hb0 hΔ0, mul_nonneg (sub_nonneg.mpr hbv) hΔ0,
        mul_le_mul_of_nonneg_left h1.2 hb0, mul_le_mul_of_nonneg_left h1.1 hb0]
  rw [key, abs_div, abs_of_pos (mul_pos hu hv), div_le_div_iff₀ (mul_pos hu hv) hu]
  calc |(a - b) * v + b * (v - u)| * u ≤ 2 * Δ * v * u :=
        mul_le_mul_of_nonneg_right hbound hu.le
    _ = 2 * Δ * (u * v) := by ring

/-- The conditional form with the tier-1 bound: `Pr_r[E] ≤ ε < 1 - Δ` gives `≤ 2Δ / (1 - ε)`. -/
theorem two_tier_conditional_le (Dr Er : α → Prop) (Ds Es : β → Prop) (Δ ε : ℚ)
    (hα : 0 < Fintype.card α)
    (hD : |pr (fun c => Dr c ∧ ¬ Er c) - pr (fun c => Ds c ∧ ¬ Es c)| ≤ Δ)
    (h1 : |pr (fun c => ¬ Er c) - pr (fun c => ¬ Es c)| ≤ Δ)
    (hE : pr Er ≤ ε) (hε : Δ < 1 - ε) :
    |pr (fun c => Dr c ∧ ¬ Er c) / pr (fun c => ¬ Er c)
        - pr (fun c => Ds c ∧ ¬ Es c) / pr (fun c => ¬ Es c)|
      ≤ 2 * Δ / (1 - ε) := by
  have hu : 1 - ε ≤ pr (fun c => ¬ Er c) := by
    rw [pr_not Er hα]
    linarith
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hD
  refine (two_tier_conditional Dr Er Ds Es Δ hD h1 (lt_of_lt_of_le hε hu)).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) hu

/-! ### Averaging over the public datum -/

/-- `Pr[A ∧ good (pub)] = Σ_{p good} Pr[A ∧ pub = p]`. -/
theorem pr_and_good (A : α → Prop) (pub : α → P) (good : P → Prop) :
    pr (fun c => A c ∧ good (pub c))
      = ∑ p ∈ univ.filter good, pr (fun c => A c ∧ pub c = p) := by
  unfold pr
  rw [← sum_div]
  congr 1
  norm_cast
  rw [card_eq_sum_card_fiberwise (f := pub) (t := univ.filter good)]
  · refine sum_congr rfl (fun p hp => ?_)
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    constructor
    · rintro ⟨⟨hA, _⟩, rfl⟩
      exact ⟨hA, rfl⟩
    · rintro ⟨hA, rfl⟩
      exact ⟨⟨hA, hp⟩, rfl⟩
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    exact hc.2

/-- **Averaging (step (c) of the hop G2 -> G3, abstract).**  `pubr`, `pubs` are the public data of
the two experiments.  If for every good public datum `p` the experiments restricted to `pub = p`
differ by at most `δ p * Pr_r[pub = p]`, then jointly with the good event they differ by at most
`Σ_{p good} δ p * Pr_r[pub = p]`. -/
theorem averaging (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (good : P → Prop) (δ : P → ℚ)
    (h : ∀ p, good p →
      |pr (fun c => Dr c ∧ pubr c = p) - pr (fun c => Ds c ∧ pubs c = p)|
        ≤ δ p * pr (fun c => pubr c = p)) :
    |pr (fun c => Dr c ∧ good (pubr c)) - pr (fun c => Ds c ∧ good (pubs c))|
      ≤ ∑ p ∈ univ.filter good, δ p * pr (fun c => pubr c = p) := by
  rw [pr_and_good Dr pubr good, pr_and_good Ds pubs good, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => h p ?_)
  simpa using hp

/-- **Averaging with one bound `δ ≥ 0` for all good public data:** the joint difference is at most
`δ * Pr_r[good] ≤ δ`. -/
theorem averaging_const (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (good : P → Prop) (δ : ℚ) (hδ : 0 ≤ δ)
    (h : ∀ p, good p →
      |pr (fun c => Dr c ∧ pubr c = p) - pr (fun c => Ds c ∧ pubs c = p)|
        ≤ δ * pr (fun c => pubr c = p)) :
    |pr (fun c => Dr c ∧ good (pubr c)) - pr (fun c => Ds c ∧ good (pubs c))| ≤ δ := by
  refine (averaging Dr Ds pubr pubs good (fun _ => δ) h).trans ?_
  rw [← mul_sum]
  have h1 : ∑ p ∈ univ.filter good, pr (fun c => pubr c = p) = pr (fun c => good (pubr c)) := by
    have := pr_and_good (fun _ : α => True) pubr good
    simp only [true_and] at this
    exact this.symm
  rw [h1]
  calc δ * pr (fun c => good (pubr c)) ≤ δ * 1 :=
        mul_le_mul_of_nonneg_left (pr_le_one _) hδ
    _ = δ := mul_one δ

/-- **Graded averaging (Corollary G of `notes/target100.md`, arithmetic core).**  Good event
`¬E1`.  If the per-datum bound is `a` on the data in `E2` and `b` on the others (`0 ≤ a`, `0 ≤ b`),
the joint difference is at most `a * Pr_r[E2] + b`. -/
theorem graded (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (E1 E2 : P → Prop) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p, ¬ E1 p →
      |pr (fun c => Dr c ∧ pubr c = p) - pr (fun c => Ds c ∧ pubs c = p)|
        ≤ (if E2 p then a else b) * pr (fun c => pubr c = p)) :
    |pr (fun c => Dr c ∧ ¬ E1 (pubr c)) - pr (fun c => Ds c ∧ ¬ E1 (pubs c))|
      ≤ a * pr (fun c => E2 (pubr c)) + b := by
  refine (averaging Dr Ds pubr pubs (fun p => ¬ E1 p) (fun p => if E2 p then a else b) h).trans ?_
  refine le_trans (sum_le_sum (g := fun p => a * pr (fun c => pubr c = p ∧ E2 p)
      + b * pr (fun c => pubr c = p)) ?_) ?_
  · intro p _
    by_cases hp : E2 p
    · simp only [hp, ite_true, and_true]
      linarith [mul_nonneg hb (pr_nonneg (fun c => pubr c = p))]
    · simp only [hp, ite_false]
      linarith [mul_nonneg ha (pr_nonneg (fun c => pubr c = p ∧ False))]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsub : ∀ (s : Finset P) (f : P → ℚ), (∀ p, 0 ≤ f p) →
      ∑ p ∈ s, f p ≤ ∑ p, f p := fun s f hf =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hf p)
  have h1 : ∑ p, pr (fun c => pubr c = p ∧ E2 p) = pr (fun c => E2 (pubr c)) := by
    have := pr_and_good (fun _ : α => True) pubr E2
    simp only [true_and] at this
    rw [this, sum_filter]
    refine sum_congr rfl (fun p _ => ?_)
    by_cases hp : E2 p
    · simp only [hp, ite_true, and_true]
    · simp only [hp, ite_false, and_false]
      unfold pr
      simp
  have h2 : ∑ p, pr (fun c => pubr c = p) = pr (fun _ : α => True) := by
    have := pr_and_good (fun _ : α => True) pubr (fun _ => True)
    simp only [true_and, filter_true] at this
    exact this.symm
  have s3 := pr_le_one (fun _ : α => True)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha) ?_
  · rw [← h1]
    exact hsub _ _ (fun p => pr_nonneg _)
  · refine le_trans (mul_le_mul_of_nonneg_left (hsub _ _ (fun p => pr_nonneg _)) hb) ?_
    rw [h2]
    exact (mul_le_mul_of_nonneg_left s3 hb).trans (le_of_eq (mul_one b))

/-! ### The composed two-tier statement -/

/-- **Two tiers composed with the averaging.**  Public datum `pub`, bad event `E` a function of the
public datum.  Assume

* (tier 2, per datum) for every public datum `p` outside `E`, the outputs of the distinguisher AND
  of its complement differ by at most `δ * Pr_r[pub = p]` on `pub = p`;
* (tier 1) `Pr_real[E] ≤ ε`.

Then `|Pr_real[D] - Pr_sim[D]| ≤ δ + ε`. -/
theorem two_tier_composed (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (E : P → Prop) (δ ε : ℚ) (hδ : 0 ≤ δ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hD : ∀ p, ¬ E p →
      |pr (fun c => Dr c ∧ pubr c = p) - pr (fun c => Ds c ∧ pubs c = p)|
        ≤ δ * pr (fun c => pubr c = p))
    (hnD : ∀ p, ¬ E p →
      |pr (fun c => ¬ Dr c ∧ pubr c = p) - pr (fun c => ¬ Ds c ∧ pubs c = p)|
        ≤ δ * pr (fun c => pubr c = p))
    (hE : pr (fun c => E (pubr c)) ≤ ε) :
    |pr Dr - pr Ds| ≤ δ + ε :=
  two_tier_real_le Dr (fun c => E (pubr c)) Ds (fun c => E (pubs c)) δ ε hα hβ
    (averaging_const Dr Ds pubr pubs (fun p => ¬ E p) δ hδ hD)
    (averaging_const (fun c => ¬ Dr c) (fun c => ¬ Ds c) pubr pubs (fun p => ¬ E p) δ hδ hnD)
    hE

/-- **Shape of the hybrid's theorem (arithmetic of the game sequence).**  Acceptance probabilities
`g0` (real), `g2`, `g3`, `g4` (simulated) of four games.  The hops `g0 -> g2` (PRG and collision
hops) and `g3 -> g4` (Fiat-Shamir, clear-view simulation) cost `e02` and `e34`; the leaf hop
`g2 -> g3` is given in the two-tier form by two experiments with `pr D2 = g2`, `pr D3 = g3`.  Then

    |g0 - g4| ≤ e02 + (δ + ε) + e34. -/
theorem hybrid_composed (D2 : α → Prop) (D3 : β → Prop) (pubr : α → P) (pubs : β → P)
    (E : P → Prop) (g0 g4 e02 e34 δ ε : ℚ) (hδ : 0 ≤ δ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (h02 : |g0 - pr D2| ≤ e02) (h34 : |pr D3 - g4| ≤ e34)
    (hD : ∀ p, ¬ E p →
      |pr (fun c => D2 c ∧ pubr c = p) - pr (fun c => D3 c ∧ pubs c = p)|
        ≤ δ * pr (fun c => pubr c = p))
    (hnD : ∀ p, ¬ E p →
      |pr (fun c => ¬ D2 c ∧ pubr c = p) - pr (fun c => ¬ D3 c ∧ pubs c = p)|
        ≤ δ * pr (fun c => pubr c = p))
    (hE : pr (fun c => E (pubr c)) ≤ ε) :
    |g0 - g4| ≤ e02 + (δ + ε) + e34 := by
  have h23 := two_tier_composed D2 D3 pubr pubs E δ ε hδ hα hβ hD hnD hE
  rw [abs_le] at h02 h34 h23 ⊢
  constructor <;> linarith [h02.1, h02.2, h34.1, h34.2, h23.1, h23.2]

end

end TwoTier
end HinokiZK

#print axioms HinokiZK.TwoTier.two_tier
#print axioms HinokiZK.TwoTier.two_tier_real
#print axioms HinokiZK.TwoTier.two_tier_real_le
#print axioms HinokiZK.TwoTier.two_tier_conditional
#print axioms HinokiZK.TwoTier.two_tier_conditional_le
#print axioms HinokiZK.TwoTier.averaging
#print axioms HinokiZK.TwoTier.averaging_const
#print axioms HinokiZK.TwoTier.graded
#print axioms HinokiZK.TwoTier.two_tier_composed
#print axioms HinokiZK.TwoTier.hybrid_composed
