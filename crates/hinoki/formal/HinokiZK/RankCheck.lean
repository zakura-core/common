/-
# HinokiZK.RankCheck: the rejection-sampling core of the checked prover's zero-knowledge theorem

Reference: `notes/clearview.md` sections 3 and 9 (Theorem RED; the prover-side check),
`notes/rankstmt.md` section 8, and the note of this file (`rc-lean.md`).  The consolidated
statement of the checked prover (predicate, redraw rule, cap, bound per pinned circuit, and which
part of it is this file) is `notes/rankcheck.md`.

Setting, in the finite counting style of `TwoTier.lean` (`pr P = #{c | P c} / #coins`, a rational
number).  One ATTEMPT of the real prover has coins `α`, one attempt of the simulator coins `β`.
`pubr : α → P`, `pubs : β → P` are the public data of an attempt (mixer seed, coins, positions,
claim vector); `sel` / `check : P → Prop` is the predicate the prover evaluates before releasing;
`cv : P → Prop` the property that makes the view simulatable.  Distinguisher events are predicates
`Dr`, `Ds` on the coins (the paper composes a predicate on the view with the view maps).

"Per-datum closeness" is stated without division, in cross-multiplied form:

    |Pr_r[D ∧ pub = p] * Pr_s[pub = p] - Pr_s[D ∧ pub = p] * Pr_r[pub = p]|
        ≤ κ p * Pr_r[pub = p] * Pr_s[pub = p]

(conditional distance given `pub = p` at most `κ p`; `κ p = 0` is equality of conditional laws).
"Datum laws within `δ`" is `∀ S, |Pr_r[pub ∈ S] - Pr_s[pub ∈ S]| ≤ δ`.

## What is proved (no `sorry`, no extra axioms; `#print axioms` at the end)

Conditioning.
* `cond_sub_le`, `cond_close`   if `|Pr_r[D ∧ G] - Pr_s[D ∧ G]| ≤ Δ` for `D` and for `¬D`, then
                                `|Pr_r[D | G] - Pr_s[D | G]| ≤ Δ / Pr_r[G]`.  (Sharper than
                                `TwoTier.two_tier_conditional` by the factor 2; attained, see the
                                last example.)
* `joint_sum_le`, `joint_le`    per-datum closeness `κ p` on the selected data + datum laws
                                within `δ` give
                                `|Pr_r[D ∧ sel] - Pr_s[D ∧ sel]| ≤ Σ_{p ∈ sel} κ p Pr_r[pub = p] + δ`.
* `checked_close`               hence `|Pr_r[D | sel] - Pr_s[D | sel]| ≤ (Σ κ p Pr_r[p] + δ) / Pr_r[sel]`;
  `checked_close_const`         with one `κ`: `≤ κ + δ / Pr_r[sel]`.
* `joint_exact`, `checked_exact`  exact version: equal conditional views on every selected datum
                                and equal datum laws give `Pr_r[D | sel] = Pr_s[D | sel]`.
* `checked_sufficient`          the prover tests `check`, closeness is known on `check ∧ cv` only,
                                `Pr_r[check ∧ ¬cv] ≤ ε`:  `≤ κ + (δ + ε) / Pr_r[check]`;
  `checked_sound_exact`         `check → cv`, exact: equality.

The loop (coins `Fin n → α`: at most `n` independent attempts).
* `pr_pi`, `pr_prefix`          product formulas for independent attempts.
* `pr_stopAt`                   `Pr[stop at k, D] = Pr[¬sel]^k * Pr[D ∧ sel]`.
* `pr_retry`                    `Pr[retry count = k] = Pr[¬sel]^k * Pr[sel]`  (geometric).
* `retry_view_factorise`        `Pr[retry = k ∧ D] * Pr[sel] = Pr[retry = k] * Pr[D ∧ sel]`.
* `pr_history`, `history_eq`    the joint law of (public data of the discarded attempts, retry
                                count, released view) is a product, and is THE SAME in both worlds
                                in the exact case; `retry_law_eq`, `stopAt_eq`.
* `pr_released`, `released_cond`  for every `n ≥ 1`:
                                `Pr[released, D] / Pr[released] = Pr[D ∧ sel] / Pr[sel]`: the
                                output of the loop given termination is the conditional law.
* `pr_abort`, `released_partition`  `Pr[abort] = Pr[¬sel]^n`; the three outcomes sum to 1.
* `trunc_le`, `released_close`, `released_or_abort_close`
                                the loops capped at `n` attempts differ by at most `n * Δ` on
                                every event of (released view or abort), with NO division by
                                `Pr[sel]` and no liveness hypothesis.
* `trunc_seq_le`, `pr_releasedAt`, `releasedAt_close`
                                the same `n * Δ` bound for events on (retry count, released
                                view) jointly: the timing of the loop is covered.
* `pr_prefix_shared`, `pr_stopAt_shared`  a prover that keeps secret coins across attempts (and
                                redraws only coins the check depends on) has the same
                                (retry count, released view) law as one that redraws everything.

Composition.
* `joint_sufficient`            exact views on `check ∧ cv`, datum laws within `epre`, residual
                                `eres`:  `|Pr_r[D ∧ check] - Pr_s[D ∧ check]| ≤ epre + eres`.
* `checked_composed`            `|g0 - g4| ≤ e0 + (epre + eres) / (1 - efail) + e4`.
* `capped_composed`             `|g0 - g4| ≤ e0 + n * (epre + eres) + e4`.
* `arith_*`                     parametric arithmetic of the two middle terms;
  `arith_wallet_capped`, `arith_wallet_uncapped`, `arith_exact_capped`
                                the arithmetic of the three forms quoted in
                                `notes/rankcheck.md` (cap 16): `2^-111`, `2^-106`, `2^-244`.

Instantiation with `ClearView.CV`.
* `pad_event_eq`, `opening_perdatum`  `CV` at a datum gives equal view laws for two data vectors
                                with the same claim value (event form of `CV.card_fibre_eq`).
* `opening_checked_exact`, `opening_loop_exact`  fixed data: a check that implies `CV` makes the
                                released (datum, view) law identical for real and stand-in data.
* `opening_mixture`             random data: given a good datum the view is distributed as the
                                view of any fixed data vector with the datum's claim value.
* `opening_composed`            abstract Theorem RED for the checked prover:
                                `|Pr_real[E | check] - Pr_sim[E | check]| ≤ epre / Pr_real[check]`;
                                there is no `eps_CV` term.
* `ex_*`                        a two-datum opening over GF(2): `CV` holds at one datum and fails
                                at the other; unchecked, the data are distinguished (1/4 against
                                3/4); checked, the released views have the same law.

## What is NOT here

Nothing connects these experiments to Hinoki's code.  Paper only: (a) that one attempt of the
checked prover in the game G_int is such an experiment, with the pads uniform and independent of
everything the datum and the data depend on ((A2), (H-noread), Lemma PC of `clearview.md`), and
that attempts are independent; (b) that the opening's view is the linear map `V_ω (ι D + G_ω r)`
((H-lin)) and the claim value is a function of the datum; (c) (PRE): the datum laws are within
`eps_pre`; (d) that the predicate the prover's code evaluates implies `CV` for that datum (or
fails to with probability `eres`), for every position set; (e) any lower bound on `Pr[check]`;
(f) the outer hops `e0`, `e4` (ideal hash, PRG, digests of unopened leaves, programming);
(g) the unbounded loop as the limit `n → ∞` of `released_cond`; (h) that timing or any other
side channel of the discarded attempts reveals at most their public data.  The numbers in
`arith_uncapped`, `arith_capped` and their `_sound` forms are illustrations of the parametric
form; `arith_wallet_*` and `arith_exact_capped` use the constants of `notes/rankcheck.md`, which
enter as hypotheses and are paper quantities.  (i) Every retry of the loop must redraw every
coin the rejected view depends on (pads, inner masks, mixer seed): a retry that keeps them and
only takes another proof-of-work nonce is not an independent attempt and is not covered.
-/
import HinokiZK.TwoTier
import HinokiZK.ClearView

set_option linter.unusedSectionVars false

namespace HinokiZK
namespace RankCheck

open Finset TwoTier
open scoped Classical

noncomputable section

variable {α β P : Type*} [Fintype α] [Fintype β] [Fintype P]

/-! ## 1. Elementary facts about `pr` -/

/-- `Pr[G] = Pr[D ∧ G] + Pr[¬D ∧ G]`. -/
theorem pr_split (D G : α → Prop) :
    pr G = pr (fun c => D c ∧ G c) + pr (fun c => ¬ D c ∧ G c) := by
  have h := pr_eq_add G D
  have e1 : pr (fun c => G c ∧ ¬ D c) = pr (fun c => ¬ D c ∧ G c) := by
    congr 1; funext c; exact propext and_comm
  have e2 : pr (fun c => G c ∧ D c) = pr (fun c => D c ∧ G c) := by
    congr 1; funext c; exact propext and_comm
  rw [e1, e2] at h
  linarith

/-- `Pr[S (pub)] = Σ_{p ∈ S} Pr[pub = p]`. -/
theorem pr_pub_eq_sum (pub : α → P) (S : P → Prop) :
    pr (fun c => S (pub c)) = ∑ p ∈ univ.filter S, pr (fun c => pub c = p) := by
  have := pr_and_good (fun _ : α => True) pub S
  simpa only [true_and] using this

theorem pr_true (hα : 0 < Fintype.card α) : pr (fun _ : α => True) = 1 := by
  unfold pr
  simp only [filter_true, card_univ]
  exact div_self (by exact_mod_cast hα.ne')

/-! ## 2. Conditioning: the algebra -/

/-- **Conditioning lemma (algebra).**  `a, a'` are the real probabilities of `D ∧ G`, `¬D ∧ G`,
`b, b'` the simulated ones.  If both differ by at most `Δ`, the conditional probabilities
`a / (a + a')` and `b / (b + b')` differ by at most `Δ / (a + a')`.  No factor 2, and no positivity
of the simulated `Pr[G]` is needed (division by zero is zero in `ℚ`, and the bound still holds). -/
theorem cond_sub_le (a a' b b' Δ : ℚ) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hu : 0 < a + a') (h1 : |a - b| ≤ Δ) (h2 : |a' - b'| ≤ Δ) :
    |a / (a + a') - b / (b + b')| ≤ Δ / (a + a') := by
  rcases (add_nonneg hb hb').eq_or_lt with hv | hv
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1 ⊢
    rw [zero_div, sub_zero, abs_div, abs_of_pos hu]
    rw [sub_zero] at h1
    exact div_le_div_of_nonneg_right h1 hu.le
  · have key : a / (a + a') - b / (b + b')
        = ((a - b) * b' - (a' - b') * b) / ((a + a') * (b + b')) := by
      field_simp
      ring
    have hbound : |(a - b) * b' - (a' - b') * b| ≤ Δ * (b + b') := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_right h1.1 hb', mul_le_mul_of_nonneg_right h1.2 hb',
          mul_le_mul_of_nonneg_right h2.1 hb, mul_le_mul_of_nonneg_right h2.2 hb]
    rw [key, abs_div, abs_of_pos (mul_pos hu hv), div_le_div_iff₀ (mul_pos hu hv) hu]
    calc |(a - b) * b' - (a' - b') * b| * (a + a') ≤ Δ * (b + b') * (a + a') :=
          mul_le_mul_of_nonneg_right hbound hu.le
      _ = Δ * ((a + a') * (b + b')) := by ring

/-- **Conditioning lemma for two experiments.**  If the two experiments differ by at most `Δ`
jointly with the selection event, for `D` and for its complement, then

    |Pr_r[D | sel] - Pr_s[D | sel]| ≤ Δ / Pr_r[sel]. -/
theorem cond_close (Dr Gr : α → Prop) (Ds Gs : β → Prop) (Δ : ℚ)
    (hu : 0 < pr Gr)
    (hD : |pr (fun c => Dr c ∧ Gr c) - pr (fun c => Ds c ∧ Gs c)| ≤ Δ)
    (hnD : |pr (fun c => ¬ Dr c ∧ Gr c) - pr (fun c => ¬ Ds c ∧ Gs c)| ≤ Δ) :
    |pr (fun c => Dr c ∧ Gr c) / pr Gr - pr (fun c => Ds c ∧ Gs c) / pr Gs| ≤ Δ / pr Gr := by
  rw [pr_split Dr Gr] at hu ⊢
  rw [pr_split Ds Gs]
  exact cond_sub_le _ _ _ _ Δ (pr_nonneg _) (pr_nonneg _) hu hD hnD

/-! ## 3. From per-datum closeness and closeness of the datum laws to the joint bound -/

/-- Per-datum algebra: from the cross-multiplied conditional closeness to a conditional
probability `c ∈ [0, 1]` of the simulated experiment. -/
theorem perdatum (a μ b ν κ : ℚ) (ha : 0 ≤ a) (haμ : a ≤ μ) (hb : 0 ≤ b) (hbν : b ≤ ν)
    (hκ : 0 ≤ κ) (h : |a * ν - b * μ| ≤ κ * (μ * ν)) :
    ∃ c : ℚ, 0 ≤ c ∧ c ≤ 1 ∧ b = c * ν ∧ |a - c * μ| ≤ κ * μ := by
  rcases (hb.trans hbν).eq_or_lt with hν | hν
  · have hb0 : b = 0 := by linarith
    rcases (ha.trans haμ).eq_or_lt with hμ | hμ
    · refine ⟨0, le_refl _, zero_le_one, by rw [hb0]; ring, ?_⟩
      have ha0 : a = 0 := by linarith
      rw [ha0, ← hμ]; simp
    · refine ⟨a / μ, div_nonneg ha hμ.le, (div_le_one hμ).mpr haμ, by rw [hb0, ← hν]; ring, ?_⟩
      rw [div_mul_cancel₀ _ hμ.ne', sub_self, abs_zero]
      exact mul_nonneg hκ hμ.le
  · refine ⟨b / ν, div_nonneg hb hν.le, (div_le_one hν).mpr hbν,
      (div_mul_cancel₀ _ hν.ne').symm, ?_⟩
    have e : a - b / ν * μ = (a * ν - b * μ) / ν := by
      field_simp
    rw [e, abs_div, abs_of_pos hν, div_le_iff₀ hν]
    calc |a * ν - b * μ| ≤ κ * (μ * ν) := h
      _ = κ * μ * ν := by ring

/-- Weighted sums of a difference of two weight functions are bounded by the positive part. -/
theorem sum_weighted_le {P : Type*} (s : Finset P) (c μ ν : P → ℚ) (hc0 : ∀ p, 0 ≤ c p) (hc1 : ∀ p, c p ≤ 1) :
    ∑ p ∈ s, c p * (μ p - ν p) ≤ ∑ p ∈ s.filter (fun p => ν p < μ p), (μ p - ν p) := by
  rw [sum_filter]
  refine sum_le_sum (fun p _ => ?_)
  by_cases h : ν p < μ p
  · simp only [h, ite_true]
    nlinarith [hc0 p, hc1 p]
  · simp only [h, ite_false]
    rw [not_lt] at h
    nlinarith [hc0 p, hc1 p]

/-- Abstract form of the joint bound, on a finite set of data. -/
theorem joint_sum_le {P : Type*} (s : Finset P) (a b μ ν κ : P → ℚ) (δ : ℚ)
    (ha : ∀ p, 0 ≤ a p) (haμ : ∀ p, a p ≤ μ p) (hb : ∀ p, 0 ≤ b p) (hbν : ∀ p, b p ≤ ν p)
    (hκ0 : ∀ p, 0 ≤ κ p)
    (hκ : ∀ p ∈ s, |a p * ν p - b p * μ p| ≤ κ p * (μ p * ν p))
    (hpub : ∀ t : Finset P, t ⊆ s → |∑ p ∈ t, μ p - ∑ p ∈ t, ν p| ≤ δ) :
    |∑ p ∈ s, (a p - b p)| ≤ ∑ p ∈ s, κ p * μ p + δ := by
  have hex : ∀ p, ∃ c : ℚ, 0 ≤ c ∧ c ≤ 1 ∧
      (p ∈ s → b p = c * ν p ∧ |a p - c * μ p| ≤ κ p * μ p) := by
    intro p
    by_cases hp : p ∈ s
    · obtain ⟨c, h0, h1, h2, h3⟩ := perdatum (a p) (μ p) (b p) (ν p) (κ p) (ha p)
        (haμ p) (hb p) (hbν p) (hκ0 p) (hκ p hp)
      exact ⟨c, h0, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, le_refl _, zero_le_one, fun h => absurd h hp⟩
  choose c hc0 hc1 hc using hex
  have hsplit : ∑ p ∈ s, (a p - b p)
      = ∑ p ∈ s, (a p - c p * μ p) + ∑ p ∈ s, c p * (μ p - ν p) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun p hp => ?_)
    rw [(hc p hp).1]
    ring
  have h1 : |∑ p ∈ s, (a p - c p * μ p)| ≤ ∑ p ∈ s, κ p * μ p :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => (hc p hp).2)
  have hup : ∑ p ∈ s, c p * (μ p - ν p) ≤ δ := by
    have h := sum_weighted_le s c μ ν hc0 hc1
    rw [sum_sub_distrib] at h
    exact h.trans ((le_abs_self _).trans (hpub _ (filter_subset _ _)))
  have hlo : -δ ≤ ∑ p ∈ s, c p * (μ p - ν p) := by
    have h := sum_weighted_le s c ν μ hc0 hc1
    rw [sum_sub_distrib] at h
    have h3 := hpub (s.filter (fun p => μ p < ν p)) (filter_subset _ _)
    have h4 : ∑ p ∈ s, c p * (ν p - μ p) = - ∑ p ∈ s, c p * (μ p - ν p) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun p _ => by ring)
    rw [h4] at h
    have h5 := (abs_le.mp h3).1
    linarith
  rw [hsplit]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **Joint bound.**  `pubr`, `pubs` are the public data of the two experiments, `sel` the
selection predicate on public data (the prover's check).  Assume

* (per datum) for every selected datum `p` the conditional probabilities of the distinguisher's
  event given `pub = p` differ by at most `κ p` (cross-multiplied form, so no division:
  `|Pr_r[D ∧ pub = p] Pr_s[pub = p] - Pr_s[D ∧ pub = p] Pr_r[pub = p]|
     ≤ κ p * Pr_r[pub = p] * Pr_s[pub = p]`);
* (datum laws) for every set `S` of public data, `|Pr_r[pub ∈ S] - Pr_s[pub ∈ S]| ≤ δ`
  (statistical distance of the datum laws at most `δ`).

Then `|Pr_r[D ∧ sel] - Pr_s[D ∧ sel]| ≤ Σ_{p ∈ sel} κ p * Pr_r[pub = p] + δ`. -/
theorem joint_le (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) (κ : P → ℚ) (δ : ℚ) (hκ0 : ∀ p, 0 ≤ κ p)
    (hκ : ∀ p, sel p →
      |pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
          - pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p)|
        ≤ κ p * (pr (fun c => pubr c = p) * pr (fun c => pubs c = p)))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ δ) :
    |pr (fun c => Dr c ∧ sel (pubr c)) - pr (fun c => Ds c ∧ sel (pubs c))|
      ≤ ∑ p ∈ univ.filter sel, κ p * pr (fun c => pubr c = p) + δ := by
  rw [pr_and_good Dr pubr sel, pr_and_good Ds pubs sel, ← sum_sub_distrib]
  refine joint_sum_le (univ.filter sel) _ _ _ _ κ δ (fun p => pr_nonneg _)
    (fun p => pr_and_le _ _) (fun p => pr_nonneg _) (fun p => pr_and_le _ _) hκ0
    (fun p hp => hκ p (by simpa using hp)) ?_
  intro t _
  have e1 := pr_pub_eq_sum pubr (fun p => p ∈ t)
  have e2 := pr_pub_eq_sum pubs (fun p => p ∈ t)
  have h := hpub (fun p => p ∈ t)
  rw [e1, e2] at h
  simpa using h

omit [Fintype P] in
/-- The per-datum hypothesis for `D` gives the same hypothesis for the complement of `D`. -/
theorem perdatum_compl (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P) (p : P) :
    pr (fun c => ¬ Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        - pr (fun c => ¬ Ds c ∧ pubs c = p) * pr (fun c => pubr c = p)
      = -(pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        - pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p)) := by
  have h1 := pr_split Dr (fun c => pubr c = p)
  have h2 := pr_split Ds (fun c => pubs c = p)
  have e1 : pr (fun c => ¬ Dr c ∧ pubr c = p)
      = pr (fun c => pubr c = p) - pr (fun c => Dr c ∧ pubr c = p) := by linarith
  have e2 : pr (fun c => ¬ Ds c ∧ pubs c = p)
      = pr (fun c => pubs c = p) - pr (fun c => Ds c ∧ pubs c = p) := by linarith
  rw [e1, e2]
  ring

/-! ## 4. The checked prover: conditional closeness -/

/-- **Checked prover, general form.**  Under the hypotheses of `joint_le` (per-datum conditional
closeness `κ p` on the selected data, datum laws within `δ`), the law of the released view of
"sample until `sel`, then release" (the conditional law given `sel`) satisfies, for every event,

    |Pr_r[D | sel] - Pr_s[D | sel]| ≤ (Σ_{p ∈ sel} κ p * Pr_r[pub = p] + δ) / Pr_r[sel]. -/
theorem checked_close (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) (κ : P → ℚ) (δ : ℚ) (hκ0 : ∀ p, 0 ≤ κ p)
    (hκ : ∀ p, sel p →
      |pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
          - pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p)|
        ≤ κ p * (pr (fun c => pubr c = p) * pr (fun c => pubs c = p)))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ δ)
    (hu : 0 < pr (fun c => sel (pubr c))) :
    |pr (fun c => Dr c ∧ sel (pubr c)) / pr (fun c => sel (pubr c))
        - pr (fun c => Ds c ∧ sel (pubs c)) / pr (fun c => sel (pubs c))|
      ≤ (∑ p ∈ univ.filter sel, κ p * pr (fun c => pubr c = p) + δ)
          / pr (fun c => sel (pubr c)) := by
  refine cond_close Dr (fun c => sel (pubr c)) Ds (fun c => sel (pubs c)) _ hu
    (joint_le Dr Ds pubr pubs sel κ δ hκ0 hκ hpub)
    (joint_le (fun c => ¬ Dr c) (fun c => ¬ Ds c) pubr pubs sel κ δ hκ0 ?_ hpub)
  intro p hp
  rw [perdatum_compl, abs_neg]
  exact hκ p hp

/-- **Checked prover, uniform per-datum bound `κ`:**

    |Pr_r[D | sel] - Pr_s[D | sel]| ≤ κ + δ / Pr_r[sel]. -/
theorem checked_close_const (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) (κ δ : ℚ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ p, sel p →
      |pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
          - pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p)|
        ≤ κ * (pr (fun c => pubr c = p) * pr (fun c => pubs c = p)))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ δ)
    (hu : 0 < pr (fun c => sel (pubr c))) :
    |pr (fun c => Dr c ∧ sel (pubr c)) / pr (fun c => sel (pubr c))
        - pr (fun c => Ds c ∧ sel (pubs c)) / pr (fun c => sel (pubs c))|
      ≤ κ + δ / pr (fun c => sel (pubr c)) := by
  refine (checked_close Dr Ds pubr pubs sel (fun _ => κ) δ (fun _ => hκ0) hκ hpub hu).trans ?_
  rw [← mul_sum, ← pr_pub_eq_sum pubr sel, add_div, mul_div_assoc, div_self hu.ne', mul_one]

/-- **Exact joint law.**  If for every selected datum the conditional laws of the view agree
(cross-multiplied form) and the datum has the same law in both experiments, then
`Pr_r[D ∧ sel] = Pr_s[D ∧ sel]` for every event. -/
theorem joint_exact (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop)
    (hcond : ∀ p, sel p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (fun c => Dr c ∧ sel (pubr c)) = pr (fun c => Ds c ∧ sel (pubs c)) := by
  have h := joint_le Dr Ds pubr pubs sel (fun _ => 0) 0 (fun _ => le_refl _)
    (fun p hp => by rw [hcond p hp, sub_self, abs_zero, zero_mul])
    (fun S => by
      rw [pr_pub_eq_sum pubr S, pr_pub_eq_sum pubs S, sum_congr rfl (fun p _ => hlaw p),
        sub_self, abs_zero])
  simp only [zero_mul, sum_const_zero, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- The selection event has the same probability in both experiments when the datum laws agree. -/
theorem pr_sel_eq (pubr : α → P) (pubs : β → P) (sel : P → Prop)
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (fun c => sel (pubr c)) = pr (fun c => sel (pubs c)) := by
  rw [pr_pub_eq_sum pubr sel, pr_pub_eq_sum pubs sel]
  exact sum_congr rfl (fun p _ => hlaw p)

/-- **Checked prover, exact version (perfect simulation).**  Same hypotheses as `joint_exact`:
the released view of "sample until `sel`" has the same law in both experiments,
`Pr_r[D | sel] = Pr_s[D | sel]` for every event `D`.  No positivity hypothesis is needed. -/
theorem checked_exact (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop)
    (hcond : ∀ p, sel p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (fun c => Dr c ∧ sel (pubr c)) / pr (fun c => sel (pubr c))
      = pr (fun c => Ds c ∧ sel (pubs c)) / pr (fun c => sel (pubs c)) := by
  rw [joint_exact Dr Ds pubr pubs sel hcond hlaw, pr_sel_eq pubr pubs sel hlaw]

/-! ## 5. A sufficient check with a residual -/

/-- The trivial per-datum bound (conditional distance at most 1). -/
theorem perdatum_trivial (a μ b ν : ℚ) (ha : 0 ≤ a) (haμ : a ≤ μ) (hb : 0 ≤ b) (hbν : b ≤ ν) :
    |a * ν - b * μ| ≤ 1 * (μ * ν) := by
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha (hb.trans hbν), mul_nonneg hb (ha.trans haμ),
    mul_le_mul_of_nonneg_right haμ (hb.trans hbν), mul_le_mul_of_nonneg_right hbν (ha.trans haμ)]

/-- **Sufficient check with a residual.**  The prover tests `check`; the property that makes the
view simulatable is `cv`.  Per-datum closeness `κ` is assumed only on data with `check ∧ cv`.
The residual event "`check` passes and `cv` fails" has real probability at most `ε`.  Then

    |Pr_r[D | check] - Pr_s[D | check]| ≤ κ + (δ + ε) / Pr_r[check].

With `check → cv` (a sound check) take `ε = 0`; a probabilistic check has `ε > 0`. -/
theorem checked_sufficient (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (check cv : P → Prop) (κ δ ε : ℚ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ p, check p → cv p →
      |pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
          - pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p)|
        ≤ κ * (pr (fun c => pubr c = p) * pr (fun c => pubs c = p)))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ δ)
    (hres : pr (fun c => check (pubr c) ∧ ¬ cv (pubr c)) ≤ ε)
    (hu : 0 < pr (fun c => check (pubr c))) :
    |pr (fun c => Dr c ∧ check (pubr c)) / pr (fun c => check (pubr c))
        - pr (fun c => Ds c ∧ check (pubs c)) / pr (fun c => check (pubs c))|
      ≤ κ + (δ + ε) / pr (fun c => check (pubr c)) := by
  have h := checked_close Dr Ds pubr pubs check (fun p => if cv p then κ else 1) δ
    (fun p => by by_cases hp : cv p <;> simp [hp, hκ0])
    (fun p hp => by
      by_cases hc : cv p
      · simp only [hc, ite_true]; exact hκ p hp hc
      · simp only [hc, ite_false]
        exact perdatum_trivial _ _ _ _ (pr_nonneg _) (pr_and_le _ _) (pr_nonneg _) (pr_and_le _ _))
    hpub hu
  refine h.trans ?_
  have hsum : ∑ p ∈ univ.filter check, (if cv p then κ else 1) * pr (fun c => pubr c = p)
      ≤ κ * pr (fun c => check (pubr c)) + pr (fun c => check (pubr c) ∧ ¬ cv (pubr c)) := by
    rw [pr_pub_eq_sum pubr check, pr_pub_eq_sum pubr (fun p => check p ∧ ¬ cv p), mul_sum,
      sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum (fun p _ => ?_)
    have h0 : 0 ≤ pr (fun c => pubr c = p) := pr_nonneg _
    have h1 : 0 ≤ κ * pr (fun c => pubr c = p) := mul_nonneg hκ0 h0
    by_cases hc : cv p <;> by_cases hk : check p <;> simp [hc, hk, h1]
  rw [div_le_iff₀ hu]
  have e : (κ + (δ + ε) / pr (fun c => check (pubr c))) * pr (fun c => check (pubr c))
      = κ * pr (fun c => check (pubr c)) + (δ + ε) := by
    field_simp
  rw [e]
  linarith

/-- **Sound check, exact version.**  If `check p → cv p`, the conditional views agree on every
datum with `cv`, and the datum laws agree, then the checked prover is perfectly simulated. -/
theorem checked_sound_exact (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (check cv : P → Prop) (hsound : ∀ p, check p → cv p)
    (hcond : ∀ p, cv p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (fun c => Dr c ∧ check (pubr c)) / pr (fun c => check (pubr c))
      = pr (fun c => Ds c ∧ check (pubs c)) / pr (fun c => check (pubs c)) :=
  checked_exact Dr Ds pubr pubs check (fun p hp => hcond p (hsound p hp)) hlaw

/-! ## 6. The loop "sample until the check passes", with at most `n` independent attempts

Coins of the loop: `Fin n → α`, attempt `i` uses the coins `c i` (independent, same law). -/

/-- Product formula: independent attempts. -/
theorem pr_pi {n : ℕ} (A : Fin n → α → Prop) :
    pr (fun c : Fin n → α => ∀ i, A i (c i)) = ∏ i, pr (A i) := by
  rw [pr_eq_card_div (fun c : Fin n → α => ∀ i, A i (c i))]
  have h : (univ.filter fun c : Fin n → α => ∀ i, A i (c i))
      = Fintype.piFinset (fun i => univ.filter (A i)) := by
    ext c; simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  rfl

/-- Attempts before `k` satisfy `A i`, attempt `k` satisfies `B`, later attempts are free. -/
theorem pr_prefix {n : ℕ} (k : Fin n) (A : Fin n → α → Prop) (B : α → Prop) :
    pr (fun c : Fin n → α => (∀ i, i < k → A i (c i)) ∧ B (c k))
      = (∏ i ∈ univ.filter (fun i => i < k), pr (A i)) * pr B := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have h0 : ∀ (γ : Type _) [Fintype γ] [IsEmpty γ] (E : γ → Prop), pr E = 0 := by
      intro γ _ _ E
      unfold pr
      simp
    have : IsEmpty (Fin n → α) := ⟨fun c => hα.elim (c k)⟩
    rw [h0 (Fin n → α), h0 α B, mul_zero]
  · have hcard : 0 < Fintype.card α := Fintype.card_pos
    have hev : (fun c : Fin n → α => (∀ i, i < k → A i (c i)) ∧ B (c k))
        = (fun c : Fin n → α =>
            ∀ i, (fun i x => if i < k then A i x else if i = k then B x else True) i (c i)) := by
      funext c
      apply propext
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i < k
        · simp only [hi, ite_true]; exact h1 i hi
        · by_cases hik : i = k
          · subst hik; simp only [lt_irrefl, ite_false, ite_true]; exact h2
          · simp only [hi, hik, ite_false]
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i
          simpa only [hi, ite_true] using this
        · have := h k
          simpa only [lt_irrefl, ite_false, ite_true] using this
    rw [hev, pr_pi (fun i x => if i < k then A i x else if i = k then B x else True)]
    have hA : ∀ i : Fin n,
        pr ((fun i x => if i < k then A i x else if i = k then B x else True) i)
          = if i < k then pr (A i) else if i = k then pr B else 1 := by
      intro i
      by_cases hi : i < k
      · simp only [hi, ite_true]
      · by_cases hik : i = k
        · simp only [hik, ite_false, ite_true, lt_irrefl]
        · simp only [hi, hik, ite_false]
          exact pr_true hcard
    rw [prod_congr rfl (fun i _ => hA i), prod_ite, prod_ite_eq']
    simp

theorem card_filter_lt {n : ℕ} (k : Fin n) : (univ.filter (fun i : Fin n => i < k)).card = k := by
  have : univ.filter (fun i : Fin n => i < k) = Iio k := by
    ext i; simp
  rw [this, Fin.card_Iio]

/-- The loop stops at attempt `k` (attempts `0..k-1` fail the check, attempt `k` passes) and the
released coins satisfy `D`. -/
def stopAt (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (D : α → Prop)
    (c : Fin n → α) : Prop :=
  (∀ i, i < k → ¬ sel (pub (c i))) ∧ (D (c k) ∧ sel (pub (c k)))

/-- The retry count is `k`. -/
def retry (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (c : Fin n → α) : Prop :=
  (∀ i, i < k → ¬ sel (pub (c i))) ∧ sel (pub (c k))

/-- The loop discards attempts with public data `d 0, .., d (k-1)` and then releases coins
satisfying `D` at attempt `k`.  (When some `d i` passes the check this is not a loop history; the
formula below holds anyway.) -/
def history (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (d : Fin n → P) (D : α → Prop)
    (c : Fin n → α) : Prop :=
  (∀ i, i < k → pub (c i) = d i) ∧ (D (c k) ∧ sel (pub (c k)))

/-- `Pr[stop at k, D] = Pr[¬sel]^k * Pr[D ∧ sel]`. -/
theorem pr_stopAt (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (D : α → Prop) :
    pr (stopAt pub sel k D)
      = pr (fun c => ¬ sel (pub c)) ^ (k : ℕ) * pr (fun c => D c ∧ sel (pub c)) := by
  unfold stopAt
  rw [pr_prefix k (fun _ x => ¬ sel (pub x)) (fun x => D x ∧ sel (pub x)), prod_const,
    card_filter_lt]

/-- **Law of the retry count: geometric.**  `Pr[retry count = k] = Pr[¬sel]^k * Pr[sel]`.  It
depends on the experiment only through `Pr[sel]`, a function of the law of the public datum. -/
theorem pr_retry (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) :
    pr (retry (n := n) pub sel k)
      = pr (fun c => ¬ sel (pub c)) ^ (k : ℕ) * pr (fun c => sel (pub c)) := by
  unfold retry
  rw [pr_prefix k (fun _ x => ¬ sel (pub x)) (fun x => sel (pub x)), prod_const, card_filter_lt]

/-- `Pr[history d, release D at k] = (Π_{i<k} Pr[pub = d i]) * Pr[D ∧ sel]`. -/
theorem pr_history (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (d : Fin n → P)
    (D : α → Prop) :
    pr (history pub sel k d D)
      = (∏ i ∈ univ.filter (fun i => i < k), pr (fun c => pub c = d i))
          * pr (fun c => D c ∧ sel (pub c)) := by
  unfold history
  rw [pr_prefix k (fun i x => pub x = d i) (fun x => D x ∧ sel (pub x))]

/-- **Factorisation: retry count and released view are independent.**
`Pr[retry = k ∧ D] * Pr[sel] = Pr[retry = k] * Pr[D ∧ sel]`, i.e.
`Pr[retry = k ∧ D] = Pr[retry = k] * Pr[D | sel]`. -/
theorem retry_view_factorise (pub : α → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (D : α → Prop) :
    pr (stopAt pub sel k D) * pr (fun c => sel (pub c))
      = pr (retry (n := n) pub sel k) * pr (fun c => D c ∧ sel (pub c)) := by
  rw [pr_stopAt, pr_retry]
  ring

/-- **The retry count has the same law in both worlds** when the datum laws agree. -/
theorem retry_law_eq (pubr : α → P) (pubs : β → P) (sel : P → Prop) {n : ℕ} (k : Fin n)
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (retry (n := n) pubr sel k) = pr (retry (n := n) pubs sel k) := by
  rw [pr_retry, pr_retry, pr_sel_eq pubr pubs sel hlaw,
    pr_sel_eq pubr pubs (fun p => ¬ sel p) hlaw]

/-- **Exact two-world statement for the whole loop history.**  If the conditional views agree on
every selected datum and the datum laws agree, then the joint law of (public data of the
discarded attempts, retry count, released view) is the same in both worlds. -/
theorem history_eq (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) {n : ℕ} (k : Fin n) (d : Fin n → P)
    (hcond : ∀ p, sel p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (history pubr sel k d Dr) = pr (history pubs sel k d Ds) := by
  rw [pr_history, pr_history, joint_exact Dr Ds pubr pubs sel hcond hlaw]
  congr 1
  exact prod_congr rfl (fun i _ => hlaw (d i))

/-- `stopAt` version of `history_eq`: joint law of (retry count, released view). -/
theorem stopAt_eq (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) {n : ℕ} (k : Fin n)
    (hcond : ∀ p, sel p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hlaw : ∀ p, pr (fun c => pubr c = p) = pr (fun c => pubs c = p)) :
    pr (stopAt pubr sel k Dr) = pr (stopAt pubs sel k Ds) := by
  rw [pr_stopAt, pr_stopAt, joint_exact Dr Ds pubr pubs sel hcond hlaw,
    pr_sel_eq pubr pubs (fun p => ¬ sel p) hlaw]

/-- Additivity over an exclusive family of events. -/
theorem pr_exists_disjoint {γ ι : Type*} [Fintype γ] [Fintype ι] (E : ι → γ → Prop)
    (hdisj : ∀ i j c, E i c → E j c → i = j) :
    pr (fun c => ∃ i, E i c) = ∑ i, pr (E i) := by
  rw [pr_eq_card_div (fun c => ∃ i, E i c)]
  have h : (univ.filter fun c => ∃ i, E i c) = univ.biUnion (fun i => univ.filter (E i)) := by
    ext c; simp
  rw [h, card_biUnion]
  · unfold pr
    rw [← sum_div]
    push_cast; rfl
  · intro i _ j _ hij
    show Disjoint (univ.filter (E i)) (univ.filter (E j))
    rw [disjoint_filter]
    intro c _ hi hj
    exact hij (hdisj i j c hi hj)

/-- The loop terminates within `n` attempts and the released coins satisfy `D`. -/
def released (pub : α → P) (sel : P → Prop) (n : ℕ) (D : α → Prop) (c : Fin n → α) : Prop :=
  ∃ k : Fin n, stopAt pub sel k D c

theorem stopAt_unique (pub : α → P) (sel : P → Prop) {n : ℕ} (D : α → Prop) (i j : Fin n)
    (c : Fin n → α) (hi : stopAt pub sel i D c) (hj : stopAt pub sel j D c) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.2.2 (hj.1 i h)
  · exact h
  · exact absurd hj.2.2 (hi.1 j h)

/-- `Pr[released, D] = Pr[D ∧ sel] * Σ_{k < n} Pr[¬sel]^k`. -/
theorem pr_released (pub : α → P) (sel : P → Prop) (n : ℕ) (D : α → Prop) :
    pr (released pub sel n D)
      = pr (fun c => D c ∧ sel (pub c)) * ∑ k ∈ range n, pr (fun c => ¬ sel (pub c)) ^ k := by
  unfold released
  rw [pr_exists_disjoint _ (stopAt_unique pub sel D), mul_sum,
    ← Fin.sum_univ_eq_sum_range
      (fun k => pr (fun c => D c ∧ sel (pub c)) * pr (fun c => ¬ sel (pub c)) ^ k) n]
  refine sum_congr rfl (fun k _ => ?_)
  rw [pr_stopAt]
  ring

/-- **The loop's output given termination is the conditional law.**  For every `n ≥ 1` and every
event `D`: `Pr[released, D] / Pr[released] = Pr[D ∧ sel] / Pr[sel]`.  This is the statement
"the output of sample-until-good is distributed as one sample conditioned on good", for every
truncation `n` of the loop. -/
theorem released_cond (pub : α → P) (sel : P → Prop) (n : ℕ) (hn : 0 < n) (D : α → Prop) :
    pr (released pub sel n D) / pr (released pub sel n (fun _ => True))
      = pr (fun c => D c ∧ sel (pub c)) / pr (fun c => sel (pub c)) := by
  rw [pr_released, pr_released]
  have e : pr (fun c : α => True ∧ sel (pub c)) = pr (fun c => sel (pub c)) := by
    congr 1; funext c; simp
  rw [e]
  have hG : (∑ k ∈ range n, pr (fun c : α => ¬ sel (pub c)) ^ k) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ ∑ k ∈ range n, pr (fun c : α => ¬ sel (pub c)) ^ k := by
      have := single_le_sum (f := fun k => pr (fun c : α => ¬ sel (pub c)) ^ k)
        (fun k _ => pow_nonneg (pr_nonneg _) k) (mem_range.mpr hn)
      simpa using this
    linarith
  exact mul_div_mul_right _ _ hG

/-- No attempt passes: the loop aborts.  `Pr[abort] = Pr[¬sel]^n`. -/
theorem pr_abort (pub : α → P) (sel : P → Prop) (n : ℕ) :
    pr (fun c : Fin n → α => ∀ i, ¬ sel (pub (c i))) = pr (fun c => ¬ sel (pub c)) ^ n := by
  rw [pr_pi (fun _ x => ¬ sel (pub x)), prod_const, card_univ, Fintype.card_fin]

/-! ### Two worlds, truncated loop: a bound without division -/

/-- Algebra of the truncated loop.  `a, a'` (`b, b'`) are the probabilities of `D ∧ sel`,
`¬D ∧ sel` for one real (simulated) attempt, `x`, `y` the failure probabilities.  The
probabilities that the `n`-attempt loops release a view in `D` differ by at most `n * Δ`. -/
theorem trunc_le (a a' b b' x y Δ : ℚ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hx : x = 1 - (a + a')) (hy : y = 1 - (b + b')) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (h1 : |a - b| ≤ Δ) (h2 : |a' - b'| ≤ Δ) (n : ℕ) :
    |a * ∑ k ∈ range n, x ^ k - b * ∑ k ∈ range n, y ^ k| ≤ n * Δ := by
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ, geom_sum_succ]
    set L := a * ∑ k ∈ range n, x ^ k with hL
    set L' := b * ∑ k ∈ range n, y ^ k with hL'
    have hG0 : 0 ≤ ∑ k ∈ range n, x ^ k := sum_nonneg (fun k _ => pow_nonneg hx0 k)
    have hL0 : 0 ≤ L := mul_nonneg ha hG0
    have hL1 : L ≤ 1 := by
      have h3 : (1 - x) * ∑ k ∈ range n, x ^ k = 1 - x ^ n := mul_neg_geom_sum x n
      have h4 : a ≤ 1 - x := by linarith
      have h5 : L ≤ (1 - x) * ∑ k ∈ range n, x ^ k := mul_le_mul_of_nonneg_right h4 hG0
      have h6 : 0 ≤ x ^ n := pow_nonneg hx0 n
      linarith
    have hy1 : y ≤ 1 := by linarith
    have key : a * (x * ∑ k ∈ range n, x ^ k + 1) - b * (y * ∑ k ∈ range n, y ^ k + 1)
        = (1 - L) * (a - b) - L * (a' - b') + y * (L - L') := by
      rw [hL, hL', hx, hy]
      ring
    rw [key]
    have t1 : |(1 - L) * (a - b)| ≤ (1 - L) * Δ := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 - L)]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have t2 : |L * (a' - b')| ≤ L * Δ := by
      rw [abs_mul, abs_of_nonneg hL0]
      exact mul_le_mul_of_nonneg_left h2 hL0
    have t3 : |y * (L - L')| ≤ n * Δ := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |L - L'| ≤ 1 * |L - L'| := mul_le_mul_of_nonneg_right hy1 (abs_nonneg _)
        _ = |L - L'| := one_mul _
        _ ≤ n * Δ := ih
    have t4 := abs_add_le ((1 - L) * (a - b) - L * (a' - b')) (y * (L - L'))
    have t5 := abs_sub ((1 - L) * (a - b)) (L * (a' - b'))
    push_cast
    linarith

/-- **Truncated loop, two worlds, no division.**  If one attempt of the two experiments differs
by at most `Δ` jointly with the check, for `D` and for its complement, then the `n`-attempt loops
differ by at most `n * Δ` on the event "released, and the released view is in `D`".  No lower
bound on `Pr[sel]` is used. -/
theorem released_close (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) (Δ : ℚ) (n : ℕ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hD : |pr (fun c => Dr c ∧ sel (pubr c)) - pr (fun c => Ds c ∧ sel (pubs c))| ≤ Δ)
    (hnD : |pr (fun c => ¬ Dr c ∧ sel (pubr c)) - pr (fun c => ¬ Ds c ∧ sel (pubs c))| ≤ Δ) :
    |pr (released pubr sel n Dr) - pr (released pubs sel n Ds)| ≤ n * Δ := by
  rw [pr_released, pr_released]
  refine trunc_le _ (pr (fun c => ¬ Dr c ∧ sel (pubr c))) _ (pr (fun c => ¬ Ds c ∧ sel (pubs c)))
    _ _ Δ (pr_nonneg _) (pr_nonneg _) (pr_nonneg _) (pr_nonneg _) ?_ ?_ (pr_nonneg _)
    (pr_nonneg _) hD hnD n
  · rw [pr_not (fun c => sel (pubr c)) hα, pr_split Dr (fun c => sel (pubr c))]
  · rw [pr_not (fun c => sel (pubs c)) hβ, pr_split Ds (fun c => sel (pubs c))]

/-- `Pr[released, D] + Pr[released, ¬D] + Pr[abort] = 1`: the three outcomes of the truncated
loop. -/
theorem released_partition (D : α → Prop) (pub : α → P) (sel : P → Prop) (n : ℕ)
    (hα : 0 < Fintype.card α) :
    pr (released pub sel n D) + pr (released pub sel n (fun c => ¬ D c))
      + pr (fun c : Fin n → α => ∀ i, ¬ sel (pub (c i))) = 1 := by
  rw [pr_released, pr_released, pr_abort, ← add_mul, ← pr_split D (fun c => sel (pub c))]
  have h := mul_neg_geom_sum (pr (fun c : α => ¬ sel (pub c))) n
  rw [pr_not (fun c => sel (pub c)) hα] at h ⊢
  rw [sub_sub_cancel] at h
  linarith

/-- **Truncated loop with the abort symbol in the distinguisher's event.**  The event "the loop
aborts, or releases a view in `D`" also differs by at most `n * Δ` between the worlds.  Together
with `released_close` this covers every event on (released view or abort). -/
theorem released_or_abort_close (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (sel : P → Prop) (Δ : ℚ) (n : ℕ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hD : |pr (fun c => Dr c ∧ sel (pubr c)) - pr (fun c => Ds c ∧ sel (pubs c))| ≤ Δ)
    (hnD : |pr (fun c => ¬ Dr c ∧ sel (pubr c)) - pr (fun c => ¬ Ds c ∧ sel (pubs c))| ≤ Δ) :
    |(pr (released pubr sel n Dr) + pr (fun c : Fin n → α => ∀ i, ¬ sel (pubr (c i))))
        - (pr (released pubs sel n Ds) + pr (fun c : Fin n → β => ∀ i, ¬ sel (pubs (c i))))|
      ≤ n * Δ := by
  have h1 := released_partition Dr pubr sel n hα
  have h2 := released_partition Ds pubs sel n hβ
  have h3 := released_close (fun c => ¬ Dr c) (fun c => ¬ Ds c) pubr pubs sel Δ n hα hβ hnD
    (by simpa only [not_not] using hD)
  have e : (pr (released pubr sel n Dr) + pr (fun c : Fin n → α => ∀ i, ¬ sel (pubr (c i))))
        - (pr (released pubs sel n Ds) + pr (fun c : Fin n → β => ∀ i, ¬ sel (pubs (c i))))
      = -(pr (released pubr sel n (fun c => ¬ Dr c)) - pr (released pubs sel n (fun c => ¬ Ds c))) := by
    linarith
  rw [e, abs_neg]
  exact h3

/-! ### Events on (retry count, released view) jointly -/

/-- Algebra of the truncated loop with an event that depends on the retry count: `a k` (`b k`) is
the real (simulated) probability of `D k ∧ sel` for one attempt. -/
theorem trunc_seq_le (a b : ℕ → ℚ) (u v x y Δ : ℚ) (ha : ∀ k, 0 ≤ a k) (hau : ∀ k, a k ≤ u)
    (hx : x = 1 - u) (hy : y = 1 - v) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : ∀ k, |a k - b k| ≤ Δ) (h2 : ∀ k, |(u - a k) - (v - b k)| ≤ Δ) (n : ℕ) :
    ∀ m : ℕ, |∑ k ∈ range n, x ^ k * a (m + k) - ∑ k ∈ range n, y ^ k * b (m + k)| ≤ n * Δ := by
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    have hstep : ∀ (z : ℚ) (f : ℕ → ℚ), ∑ k ∈ range (n + 1), z ^ k * f (m + k)
        = f m + z * ∑ k ∈ range n, z ^ k * f (m + 1 + k) := by
      intro z f
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, one_mul, add_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl (fun k _ => ?_)
      rw [pow_succ, show m + (k + 1) = m + 1 + k by ring]
      ring
    rw [hstep x a, hstep y b]
    set L := ∑ k ∈ range n, x ^ k * a (m + 1 + k) with hL
    set L' := ∑ k ∈ range n, y ^ k * b (m + 1 + k) with hL'
    have hL0 : 0 ≤ L := sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hx0 k) (ha _))
    have hL1 : L ≤ 1 := by
      have h3 : (1 - x) * ∑ k ∈ range n, x ^ k = 1 - x ^ n := mul_neg_geom_sum x n
      have h4 : L ≤ ∑ k ∈ range n, x ^ k * u :=
        sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hau _) (pow_nonneg hx0 k))
      rw [← sum_mul] at h4
      have h6 : 0 ≤ x ^ n := pow_nonneg hx0 n
      have h7 : (∑ k ∈ range n, x ^ k) * u = (1 - x) * ∑ k ∈ range n, x ^ k := by
        rw [hx]; ring
      linarith
    have key : a m + x * L - (b m + y * L')
        = (1 - L) * (a m - b m) - L * ((u - a m) - (v - b m)) + y * (L - L') := by
      rw [hx, hy]
      ring
    rw [key]
    have t1 : |(1 - L) * (a m - b m)| ≤ (1 - L) * Δ := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 - L)]
      exact mul_le_mul_of_nonneg_left (h1 m) (by linarith)
    have t2 : |L * ((u - a m) - (v - b m))| ≤ L * Δ := by
      rw [abs_mul, abs_of_nonneg hL0]
      exact mul_le_mul_of_nonneg_left (h2 m) hL0
    have t3 : |y * (L - L')| ≤ n * Δ := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |L - L'| ≤ 1 * |L - L'| := mul_le_mul_of_nonneg_right hy1 (abs_nonneg _)
        _ = |L - L'| := one_mul _
        _ ≤ n * Δ := ih (m + 1)
    have t4 := abs_add_le ((1 - L) * (a m - b m) - L * ((u - a m) - (v - b m))) (y * (L - L'))
    have t5 := abs_sub ((1 - L) * (a m - b m)) (L * ((u - a m) - (v - b m)))
    push_cast
    linarith

/-- The loop terminates and (retry count, released coins) satisfy `D`. -/
def releasedAt (pub : α → P) (sel : P → Prop) (n : ℕ) (D : Fin n → α → Prop)
    (c : Fin n → α) : Prop :=
  ∃ k : Fin n, stopAt pub sel k (D k) c

/-- `Pr[released, D (retry count)] = Σ_k Pr[¬sel]^k * Pr[D k ∧ sel]`. -/
theorem pr_releasedAt (pub : α → P) (sel : P → Prop) (n : ℕ) (D : Fin n → α → Prop) :
    pr (releasedAt pub sel n D)
      = ∑ k : Fin n, pr (fun c => ¬ sel (pub c)) ^ (k : ℕ) * pr (fun c => D k c ∧ sel (pub c)) := by
  unfold releasedAt
  rw [pr_exists_disjoint]
  · exact sum_congr rfl (fun k _ => pr_stopAt pub sel k (D k))
  · intro i j c hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hi.2.2 (hj.1 i h)
    · exact h
    · exact absurd hj.2.2 (hi.1 j h)

/-- **Capped loop, events on (retry count, released view).**  If one attempt of the two
experiments differs by at most `Δ` jointly with the check, for each `D k` and its complement,
then the capped loops differ by at most `n * Δ` on the event "released at some attempt `k` with
view in `D k`".  So the retry count (timing) together with the released view is covered. -/
theorem releasedAt_close (pubr : α → P) (pubs : β → P) (sel : P → Prop) (Δ : ℚ) (n : ℕ)
    (Dr : Fin n → α → Prop) (Ds : Fin n → β → Prop)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hD : ∀ k, |pr (fun c => Dr k c ∧ sel (pubr c)) - pr (fun c => Ds k c ∧ sel (pubs c))| ≤ Δ)
    (hnD : ∀ k, |pr (fun c => ¬ Dr k c ∧ sel (pubr c)) - pr (fun c => ¬ Ds k c ∧ sel (pubs c))|
      ≤ Δ) :
    |pr (releasedAt pubr sel n Dr) - pr (releasedAt pubs sel n Ds)| ≤ n * Δ := by
  rw [pr_releasedAt, pr_releasedAt]
  cases n with
  | zero => simp
  | succ m =>
    let idx : ℕ → Fin (m + 1) := fun k => ⟨min k m, by omega⟩
    have hidx : ∀ k : Fin (m + 1), idx k = k := by
      intro k
      apply Fin.ext
      show min (k : ℕ) m = k
      have := k.isLt
      omega
    have h := trunc_seq_le
      (fun k => pr (fun c => Dr (idx k) c ∧ sel (pubr c)))
      (fun k => pr (fun c => Ds (idx k) c ∧ sel (pubs c)))
      (pr (fun c => sel (pubr c))) (pr (fun c => sel (pubs c)))
      (pr (fun c => ¬ sel (pubr c))) (pr (fun c => ¬ sel (pubs c))) Δ
      (fun k => pr_nonneg _) (fun k => pr_and_le _ _)
      (pr_not _ hα) (pr_not _ hβ) (pr_nonneg _) (pr_nonneg _) (pr_le_one _)
      (fun k => hD (idx k))
      (fun k => by
        have e1 := pr_split (Dr (idx k)) (fun c => sel (pubr c))
        have e2 := pr_split (Ds (idx k)) (fun c => sel (pubs c))
        have e3 : pr (fun c => sel (pubr c)) - pr (fun c => Dr (idx k) c ∧ sel (pubr c))
              - (pr (fun c => sel (pubs c)) - pr (fun c => Ds (idx k) c ∧ sel (pubs c)))
            = pr (fun c => ¬ Dr (idx k) c ∧ sel (pubr c))
              - pr (fun c => ¬ Ds (idx k) c ∧ sel (pubs c)) := by linarith
        rw [e3]
        exact hnD (idx k))
      (m + 1) 0
    simp only [zero_add] at h
    rw [← Fin.sum_univ_eq_sum_range
        (fun k => pr (fun c => ¬ sel (pubr c)) ^ k * pr (fun c => Dr (idx k) c ∧ sel (pubr c))),
      ← Fin.sum_univ_eq_sum_range
        (fun k => pr (fun c => ¬ sel (pubs c)) ^ k * pr (fun c => Ds (idx k) c ∧ sel (pubs c)))]
      at h
    simp only [hidx] at h
    exact h

/-! ### Variant: the prover keeps secret coins across attempts

Coins `ρ × (Fin n → γ)`: `r : ρ` is drawn once and used by every attempt, `g i : γ` is fresh for
attempt `i`.  The check may depend on the fresh coins only. -/

/-- Fubini for the uniform law on a product. -/
theorem pr_prod {ρ δ : Type*} [Fintype ρ] [Fintype δ] (Q : ρ → δ → Prop) :
    pr (fun c : ρ × δ => Q c.1 c.2) = (∑ r, pr (Q r)) / (Fintype.card ρ : ℚ) := by
  have hcard : ((univ.filter fun c : ρ × δ => Q c.1 c.2).card : ℚ)
      = ∑ r, ((univ.filter (Q r)).card : ℚ) := by
    rw [card_filter, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl (fun r _ => ?_)
    rw [card_filter]
    push_cast
    rfl
  rw [pr_eq_card_div (fun c : ρ × δ => Q c.1 c.2), hcard, Fintype.card_prod]
  unfold pr
  rw [← sum_div]
  push_cast
  rw [div_div, mul_comm]

/-- An event on the second component only. -/
theorem pr_snd {ρ δ : Type*} [Fintype ρ] [Fintype δ] (hρ : 0 < Fintype.card ρ) (Q : δ → Prop) :
    pr (fun c : ρ × δ => Q c.2) = pr Q := by
  rw [pr_prod (fun _ => Q), sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hρ.ne')

/-- Shared secret coins: attempts before `k` satisfy `A i` (events on the fresh coins), attempt
`k` satisfies `B` (an event on the shared and the fresh coins). -/
theorem pr_prefix_shared {ρ γ : Type*} [Fintype ρ] [Fintype γ] {n : ℕ} (k : Fin n)
    (A : Fin n → γ → Prop) (B : ρ → γ → Prop) :
    pr (fun c : ρ × (Fin n → γ) => (∀ i, i < k → A i (c.2 i)) ∧ B c.1 (c.2 k))
      = (∏ i ∈ univ.filter (fun i => i < k), pr (A i)) * pr (fun x : ρ × γ => B x.1 x.2) := by
  rw [pr_prod (fun r (g : Fin n → γ) => (∀ i, i < k → A i (g i)) ∧ B r (g k)),
    pr_prod (fun r (g : γ) => B r g), sum_congr rfl (fun r _ => pr_prefix k A (B r)), ← mul_sum,
    mul_div_assoc]

/-- **Keeping the secret coins changes nothing.**  The probability that the loop with shared
secret coins stops at attempt `k` and releases coins in `D` equals the same probability for the
loop that redraws everything (`pr_stopAt` on the single-attempt coin space `ρ × γ`). -/
theorem pr_stopAt_shared {ρ γ : Type*} [Fintype ρ] [Fintype γ] (hρ : 0 < Fintype.card ρ)
    (pub : γ → P) (sel : P → Prop) {n : ℕ} (k : Fin n) (D : ρ → γ → Prop) :
    pr (fun c : ρ × (Fin n → γ) =>
        (∀ i, i < k → ¬ sel (pub (c.2 i))) ∧ (D c.1 (c.2 k) ∧ sel (pub (c.2 k))))
      = pr (stopAt (α := ρ × γ) (fun x => pub x.2) sel k (fun x => D x.1 x.2)) := by
  rw [pr_stopAt, pr_prefix_shared k (fun _ g => ¬ sel (pub g)) (fun r g => D r g ∧ sel (pub g)),
    prod_const, card_filter_lt, pr_snd hρ (fun g => ¬ sel (pub g))]

/-! ## 7. Composition -/

/-- **Joint bound for a sufficient check, exact conditional views.**  If the conditional views
agree on every datum with `check ∧ cv`, the datum laws are within `δ`, and the residual event
"`check` passes, `cv` fails" has real probability at most `ε`, then
`|Pr_r[D ∧ check] - Pr_s[D ∧ check]| ≤ δ + ε`. -/
theorem joint_sufficient (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (check cv : P → Prop) (δ ε : ℚ)
    (hcond : ∀ p, check p → cv p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ δ)
    (hres : pr (fun c => check (pubr c) ∧ ¬ cv (pubr c)) ≤ ε) :
    |pr (fun c => Dr c ∧ check (pubr c)) - pr (fun c => Ds c ∧ check (pubs c))| ≤ δ + ε := by
  have h := joint_le Dr Ds pubr pubs check (fun p => if cv p then 0 else 1) δ
    (fun p => by by_cases hp : cv p <;> simp [hp])
    (fun p hp => by
      by_cases hc : cv p
      · simp only [hc, ite_true]
        rw [hcond p hp hc, sub_self, abs_zero, zero_mul]
      · simp only [hc, ite_false]
        exact perdatum_trivial _ _ _ _ (pr_nonneg _) (pr_and_le _ _) (pr_nonneg _) (pr_and_le _ _))
    hpub
  refine h.trans ?_
  have hsum : ∑ p ∈ univ.filter check, (if cv p then (0 : ℚ) else 1) * pr (fun c => pubr c = p)
      ≤ pr (fun c => check (pubr c) ∧ ¬ cv (pubr c)) := by
    rw [pr_pub_eq_sum pubr (fun p => check p ∧ ¬ cv p), sum_filter, sum_filter]
    refine sum_le_sum (fun p _ => ?_)
    have h0 : 0 ≤ pr (fun c => pubr c = p) := pr_nonneg _
    by_cases hc : cv p <;> by_cases hk : check p <;> simp [hc, hk]
  linarith

/-- **The checked prover's theorem, composed (unbounded loop = conditional law).**

Named hypotheses:
* `hcond`  (EXACT): for every public datum with `check ∧ cv` the conditional laws of the released
  view agree in the real and the simulated experiment;
* `hpub`   (PRE): the laws of the public datum are within `epre`;
* `hres`   (RES): `Pr_real[check ∧ ¬cv] ≤ eres` (`0` for a sound check);
* `hlive`  (LIVE): `Pr_real[check] ≥ 1 - efail`, `efail < 1`;
* `h0`, `h4`: outer hops (`g0`: the distinguisher's acceptance probability on the deployed checked
  prover, `g4`: on the final simulator), costing `e0` and `e4`.

Conclusion: `|g0 - g4| ≤ e0 + (epre + eres) / (1 - efail) + e4`. -/
theorem checked_composed (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (check cv : P → Prop) (g0 g4 e0 e4 epre eres efail : ℚ)
    (hcond : ∀ p, check p → cv p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ epre)
    (hres : pr (fun c => check (pubr c) ∧ ¬ cv (pubr c)) ≤ eres)
    (hlive : 1 - efail ≤ pr (fun c => check (pubr c))) (hfail : efail < 1)
    (h0 : |g0 - pr (fun c => Dr c ∧ check (pubr c)) / pr (fun c => check (pubr c))| ≤ e0)
    (h4 : |pr (fun c => Ds c ∧ check (pubs c)) / pr (fun c => check (pubs c)) - g4| ≤ e4) :
    |g0 - g4| ≤ e0 + (epre + eres) / (1 - efail) + e4 := by
  have hu : 0 < pr (fun c => check (pubr c)) := by linarith
  have hcond' : ∀ p, check p → cv p →
      pr (fun c => ¬ Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => ¬ Ds c ∧ pubs c = p) * pr (fun c => pubr c = p) := by
    intro p hp hc
    have := perdatum_compl Dr Ds pubr pubs p
    rw [hcond p hp hc, sub_self, neg_zero] at this
    exact sub_eq_zero.mp this
  have hmid := cond_close Dr (fun c => check (pubr c)) Ds (fun c => check (pubs c)) (epre + eres) hu
    (joint_sufficient Dr Ds pubr pubs check cv epre eres hcond hpub hres)
    (joint_sufficient (fun c => ¬ Dr c) (fun c => ¬ Ds c) pubr pubs check cv epre eres hcond'
      hpub hres)
  have hnum : 0 ≤ epre + eres := by
    have h1 := (abs_nonneg _).trans (hpub (fun _ => True))
    have h2 := (pr_nonneg (fun c => check (pubr c) ∧ ¬ cv (pubr c))).trans hres
    linarith
  have hle : (epre + eres) / pr (fun c => check (pubr c)) ≤ (epre + eres) / (1 - efail) :=
    div_le_div_of_nonneg_left hnum (by linarith) hlive
  rw [abs_le] at h0 h4 hmid ⊢
  constructor <;> linarith [h0.1, h0.2, h4.1, h4.2, hmid.1, hmid.2]

/-- **The checked prover's theorem, composed (loop capped at `n` attempts; no liveness
hypothesis).**  Same (EXACT), (PRE), (RES).  The probabilities that the capped loops release a
view in `D` differ by at most `n * (epre + eres)`; with outer hops `e0`, `e4`:
`|g0 - g4| ≤ e0 + n * (epre + eres) + e4`.  The same bound holds for events containing the abort
symbol (`released_or_abort_close`). -/
theorem capped_composed (Dr : α → Prop) (Ds : β → Prop) (pubr : α → P) (pubs : β → P)
    (check cv : P → Prop) (n : ℕ) (g0 g4 e0 e4 epre eres : ℚ)
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hcond : ∀ p, check p → cv p →
      pr (fun c => Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => Ds c ∧ pubs c = p) * pr (fun c => pubr c = p))
    (hpub : ∀ S : P → Prop, |pr (fun c => S (pubr c)) - pr (fun c => S (pubs c))| ≤ epre)
    (hres : pr (fun c => check (pubr c) ∧ ¬ cv (pubr c)) ≤ eres)
    (h0 : |g0 - pr (released pubr check n Dr)| ≤ e0)
    (h4 : |pr (released pubs check n Ds) - g4| ≤ e4) :
    |g0 - g4| ≤ e0 + n * (epre + eres) + e4 := by
  have hcond' : ∀ p, check p → cv p →
      pr (fun c => ¬ Dr c ∧ pubr c = p) * pr (fun c => pubs c = p)
        = pr (fun c => ¬ Ds c ∧ pubs c = p) * pr (fun c => pubr c = p) := by
    intro p hp hc
    have := perdatum_compl Dr Ds pubr pubs p
    rw [hcond p hp hc, sub_self, neg_zero] at this
    exact sub_eq_zero.mp this
  have hmid := released_close Dr Ds pubr pubs check (epre + eres) n hα hβ
    (joint_sufficient Dr Ds pubr pubs check cv epre eres hcond hpub hres)
    (joint_sufficient (fun c => ¬ Dr c) (fun c => ¬ Ds c) pubr pubs check cv epre eres hcond'
      hpub hres)
  rw [abs_le] at h0 h4 hmid ⊢
  constructor <;> linarith [h0.1, h0.2, h4.1, h4.2, hmid.1, hmid.2]

/-! ### Arithmetic (parametric; the inputs are paper quantities, see the notes) -/

/-- If `epre ≤ 2^-253`, the residual of the check is at most `2^-120` and the check fails with
probability at most `1/2`, the middle term of `checked_composed` is at most `2^-118`. -/
theorem arith_uncapped (epre eres efail : ℚ) (h1 : epre ≤ 1 / 2 ^ 253) (h2 : eres ≤ 1 / 2 ^ 120)
    (h3 : efail ≤ 1 / 2) :
    (epre + eres) / (1 - efail) ≤ 1 / 2 ^ 118 := by
  rw [div_le_iff₀ (by linarith)]
  have h4 : (1 : ℚ) / 2 ^ 118 * (1 - efail) ≥ 1 / 2 ^ 118 * (1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : (1 : ℚ) / 2 ^ 253 + 1 / 2 ^ 120 ≤ 1 / 2 ^ 118 * (1 / 2) := by norm_num
  linarith

/-- With a sound check (`eres = 0`) and failure probability at most `2^-16` the middle term is
at most `2^-252`. -/
theorem arith_uncapped_sound (epre efail : ℚ) (h1 : epre ≤ 1 / 2 ^ 253)
    (h3 : efail ≤ 1 / 2 ^ 16) :
    (epre + 0) / (1 - efail) ≤ 1 / 2 ^ 252 := by
  have hf : efail ≤ 1 / 2 := h3.trans (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have h4 : (1 : ℚ) / 2 ^ 252 * (1 - efail) ≥ 1 / 2 ^ 252 * (1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : (1 : ℚ) / 2 ^ 253 + 0 ≤ 1 / 2 ^ 252 * (1 / 2) := by norm_num
  linarith

/-- Capped loop: at most `2^16` attempts, `epre ≤ 2^-253`, `eres ≤ 2^-120` give at most
`2^-103`; with a sound check (`eres = 0`) at most `2^-237`. -/
theorem arith_capped (n : ℕ) (epre eres : ℚ) (hn : n ≤ 2 ^ 16) (h0 : 0 ≤ epre + eres)
    (h1 : epre ≤ 1 / 2 ^ 253) (h2 : eres ≤ 1 / 2 ^ 120) :
    (n : ℚ) * (epre + eres) ≤ 1 / 2 ^ 103 := by
  have hn' : (n : ℚ) ≤ 2 ^ 16 := by exact_mod_cast hn
  calc (n : ℚ) * (epre + eres) ≤ 2 ^ 16 * (epre + eres) := mul_le_mul_of_nonneg_right hn' h0
    _ ≤ 2 ^ 16 * (1 / 2 ^ 253 + 1 / 2 ^ 120) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 / 2 ^ 103 := by norm_num

theorem arith_capped_sound (n : ℕ) (epre : ℚ) (hn : n ≤ 2 ^ 16) (h0 : 0 ≤ epre)
    (h1 : epre ≤ 1 / 2 ^ 253) :
    (n : ℚ) * (epre + 0) ≤ 1 / 2 ^ 237 := by
  have hn' : (n : ℚ) ≤ 2 ^ 16 := by exact_mod_cast hn
  calc (n : ℚ) * (epre + 0) ≤ 2 ^ 16 * (epre + 0) :=
        mul_le_mul_of_nonneg_right hn' (by linarith)
    _ ≤ 2 ^ 16 * (1 / 2 ^ 253 + 0) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 / 2 ^ 237 := by norm_num

theorem arith_target : (1 : ℚ) / 2 ^ 103 ≤ 1 / 2 ^ 100 ∧ (1 : ℚ) / 2 ^ 118 ≤ 1 / 2 ^ 100
    ∧ (1 : ℚ) / 2 ^ 237 ≤ 1 / 2 ^ 100 ∧ (1 : ℚ) / 2 ^ 252 ≤ 1 / 2 ^ 100 := by
  norm_num

/-! ### Arithmetic of the three forms quoted in `notes/rankcheck.md` (cap of 16 attempts)

The inputs are hypotheses.  None of them is proved in Lean: `epre` is Theorem L of
`notes/clearview.md` (`n_P * 2^-260.99`, with `n_P = 29` measured for the wallet circuit and
`n_P ≤ 4096` assumed for the others), `4746 / (2^128 - 1)` is the paper residual of the
positional check RC13 (`notes/rc-cheap.md`, constant of `notes/rp-ks13.md`), `31 / 2^128` the
term for a vanishing factor of the claim scalar (repair of Lemma G0, `notes/rc-review.md`), and
`2^-9` a round lower bound implied by the paper pass-rate bound `2^-8.05` of Lemma PASS. -/

/-- Wallet circuit, capped loop: at most 16 attempts, `epre ≤ 2^-253`,
`eres ≤ 4746 / (2^128 - 1) + 31 / 2^128` give at most `2^-111`. -/
theorem arith_wallet_capped (n : ℕ) (epre eres : ℚ) (hn : n ≤ 16) (h0 : 0 ≤ epre + eres)
    (h1 : epre ≤ 1 / 2 ^ 253) (h2 : eres ≤ 4746 / (2 ^ 128 - 1) + 31 / 2 ^ 128) :
    (n : ℚ) * (epre + eres) ≤ 1 / 2 ^ 111 := by
  have hn' : (n : ℚ) ≤ 16 := by exact_mod_cast hn
  calc (n : ℚ) * (epre + eres) ≤ 16 * (epre + eres) := mul_le_mul_of_nonneg_right hn' h0
    _ ≤ 16 * (1 / 2 ^ 253 + (4746 / (2 ^ 128 - 1) + 31 / 2 ^ 128)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 / 2 ^ 111 := by norm_num

/-- Wallet circuit, unbounded loop: the same `epre`, `eres` and a pass probability of at least
`2^-9` (`efail ≤ 1 - 2^-9`) give at most `2^-106` for the middle term of `checked_composed`. -/
theorem arith_wallet_uncapped (epre eres efail : ℚ) (h1 : epre ≤ 1 / 2 ^ 253)
    (h2 : eres ≤ 4746 / (2 ^ 128 - 1) + 31 / 2 ^ 128) (h3 : efail ≤ 1 - 1 / 2 ^ 9) :
    (epre + eres) / (1 - efail) ≤ 1 / 2 ^ 106 := by
  have hpos : (0 : ℚ) < 1 - efail := by
    have : (0 : ℚ) < 1 / 2 ^ 9 := by positivity
    linarith
  rw [div_le_iff₀ hpos]
  have h4 : (1 : ℚ) / 2 ^ 106 * (1 - efail) ≥ 1 / 2 ^ 106 * (1 / 2 ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : (1 : ℚ) / 2 ^ 253 + (4746 / (2 ^ 128 - 1) + 31 / 2 ^ 128)
      ≤ 1 / 2 ^ 106 * (1 / 2 ^ 9) := by norm_num
  linarith

/-- Exact check, capped loop: at most 16 attempts and `epre ≤ 2^-248` (`= 4096 / 2^260`: at most
4,096 Pallas messages) give at most `2^-244`. -/
theorem arith_exact_capped (n : ℕ) (epre : ℚ) (hn : n ≤ 16) (h0 : 0 ≤ epre)
    (h1 : epre ≤ 1 / 2 ^ 248) :
    (n : ℚ) * (epre + 0) ≤ 1 / 2 ^ 244 := by
  have hn' : (n : ℚ) ≤ 16 := by exact_mod_cast hn
  calc (n : ℚ) * (epre + 0) ≤ 16 * (epre + 0) :=
        mul_le_mul_of_nonneg_right hn' (by linarith)
    _ ≤ 16 * (1 / 2 ^ 248 + 0) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 / 2 ^ 244 := by norm_num

end

/-! ## 8. Instantiation with the clear-view condition (`ClearView.CV`) -/

section Opening

open scoped Classical

variable {K R Dt M Y Ω : Type*} [Field K]
  [AddCommGroup R] [Module K R] [AddCommGroup Dt] [Module K Dt]
  [AddCommGroup M] [Module K M] [AddCommGroup Y] [Module K Y]
  [Fintype R] [Fintype Ω]

/-- **Per-datum exactness from `CV`.**  The public datum is `ω : Ω` (it determines the view map
`V ω`, the pad map `G ω` and the claim functional `q ω`); the pads `r : R` are uniform and
independent of `ω`.  If `CV` holds at `ω` and the two data vectors have the same claim value
there, then every event on (datum, view) has the same probability jointly with `datum = ω`. -/
theorem opening_perdatum (V : Ω → M →ₗ[K] Y) (G : Ω → R →ₗ[K] M) (ι : Dt →ₗ[K] M)
    (q : Ω → Dt →ₗ[K] K) (D₁ D₂ : Dt) (E : Ω → Y → Prop) (ω : Ω)
    (hcv : ClearView.CV (V ω) (G ω) ι (q ω)) (hq : q ω D₁ = q ω D₂) :
    pr (fun c : Ω × R => E c.1 (V c.1 (ι D₁ + G c.1 c.2)) ∧ c.1 = ω)
      = pr (fun c : Ω × R => E c.1 (V c.1 (ι D₂ + G c.1 c.2)) ∧ c.1 = ω) := by
  obtain ⟨ρ, hρ⟩ := hcv (D₁ - D₂) (by rw [map_sub, hq, sub_self])
  have key : ∀ r : R, V ω (ι D₁ + G ω r) = V ω (ι D₂ + G ω (r + ρ)) := by
    intro r
    have h1 : ι D₁ = ι D₂ + ι (D₁ - D₂) := by rw [map_sub]; abel
    rw [h1, map_add, map_add, hρ, map_add, map_add, map_add]
    abel
  unfold pr
  congr 2
  refine Finset.card_bij' (fun c _ => (c.1, c.2 + ρ)) (fun c _ => (c.1, c.2 - ρ)) ?_ ?_ ?_ ?_
  · rintro ⟨w, r⟩ hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    obtain ⟨hE, rfl⟩ := hc
    exact ⟨by rw [← key r]; exact hE, rfl⟩
  · rintro ⟨w, r⟩ hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    obtain ⟨hE, rfl⟩ := hc
    exact ⟨by rw [key (r - ρ), sub_add_cancel]; exact hE, rfl⟩
  · rintro ⟨w, r⟩ _; simp
  · rintro ⟨w, r⟩ _; simp

/-- **The checked opening is perfectly simulatable (abstract opening).**  If the prover's check
implies `CV` and the stand-in data vector `D₂` has the same claim value as the real one on every
datum that passes, then the released (datum, view) has exactly the same law for `D₁` and for
`D₂`: `Pr[E | check]` agree for every event `E`. -/
theorem opening_checked_exact (V : Ω → M →ₗ[K] Y) (G : Ω → R →ₗ[K] M) (ι : Dt →ₗ[K] M)
    (q : Ω → Dt →ₗ[K] K) (D₁ D₂ : Dt) (check : Ω → Prop)
    (hsound : ∀ ω, check ω → ClearView.CV (V ω) (G ω) ι (q ω))
    (hq : ∀ ω, check ω → q ω D₁ = q ω D₂) (E : Ω → Y → Prop) :
    pr (fun c : Ω × R => E c.1 (V c.1 (ι D₁ + G c.1 c.2)) ∧ check c.1)
        / pr (fun c : Ω × R => check c.1)
      = pr (fun c : Ω × R => E c.1 (V c.1 (ι D₂ + G c.1 c.2)) ∧ check c.1)
        / pr (fun c : Ω × R => check c.1) :=
  checked_exact (fun c : Ω × R => E c.1 (V c.1 (ι D₁ + G c.1 c.2)))
    (fun c : Ω × R => E c.1 (V c.1 (ι D₂ + G c.1 c.2))) Prod.fst Prod.fst check
    (fun p hp => by rw [opening_perdatum V G ι q D₁ D₂ E p (hsound p hp) (hq p hp)])
    (fun _ => rfl)

/-- The same for the loop: joint law of (retry count, released (datum, view)). -/
theorem opening_loop_exact (V : Ω → M →ₗ[K] Y) (G : Ω → R →ₗ[K] M) (ι : Dt →ₗ[K] M)
    (q : Ω → Dt →ₗ[K] K) (D₁ D₂ : Dt) (check : Ω → Prop)
    (hsound : ∀ ω, check ω → ClearView.CV (V ω) (G ω) ι (q ω))
    (hq : ∀ ω, check ω → q ω D₁ = q ω D₂) (E : Ω → Y → Prop) {n : ℕ} (k : Fin n) :
    pr (stopAt (α := Ω × R) Prod.fst check k (fun c => E c.1 (V c.1 (ι D₁ + G c.1 c.2))))
      = pr (stopAt (α := Ω × R) Prod.fst check k (fun c => E c.1 (V c.1 (ι D₂ + G c.1 c.2)))) :=
  stopAt_eq (fun c : Ω × R => E c.1 (V c.1 (ι D₁ + G c.1 c.2)))
    (fun c : Ω × R => E c.1 (V c.1 (ι D₂ + G c.1 c.2))) Prod.fst Prod.fst check k
    (fun p hp => by rw [opening_perdatum V G ι q D₁ D₂ E p (hsound p hp) (hq p hp)])
    (fun _ => rfl)

/-! ### Random data: the abstract form of Theorem RED for the checked prover

Real coins `T × R`: `t : T` is everything except the pads (witness, inner masks, pre-opening
coins and messages, mixer seed, opening coins), `r : R` the pads, uniform and independent of `t`.
The public datum is `pub t : Ω`, the committed data vector `dat t : Dt`.  The claim value is a
function `τ` of the public datum.  The simulated experiment has its own coins `T' × R`. -/

theorem pr_false {γ : Type*} [Fintype γ] : pr (fun _ : γ => False) = 0 := by
  unfold pr
  simp

/-- An event on the first component only. -/
theorem pr_fst {ρ δ : Type*} [Fintype ρ] [Fintype δ] (hδ : 0 < Fintype.card δ) (Q : ρ → Prop) :
    pr (fun c : ρ × δ => Q c.1) = pr Q := by
  rw [pr_prod (fun r (_ : δ) => Q r), pr_eq_card_div Q, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl (fun r _ => ?_)
  by_cases h : Q r
  · simp only [h, ite_true]
    exact pr_true hδ
  · simp only [h, ite_false]
    exact pr_false

/-- Under `CV`, the law of the view over uniform pads is the same for two data vectors with the
same claim value (event form of `ClearView.CV.card_fibre_eq`). -/
theorem pad_event_eq (V : M →ₗ[K] Y) (G : R →ₗ[K] M) (ι : Dt →ₗ[K] M) (q : Dt →ₗ[K] K)
    (hcv : ClearView.CV V G ι q) {D₁ D₂ : Dt} (hq : q D₁ = q D₂) (E : Y → Prop) :
    pr (fun r : R => E (V (ι D₁ + G r))) = pr (fun r : R => E (V (ι D₂ + G r))) := by
  obtain ⟨ρ, hρ⟩ := hcv (D₁ - D₂) (by rw [map_sub, hq, sub_self])
  have key : ∀ r : R, V (ι D₁ + G r) = V (ι D₂ + G (r + ρ)) := by
    intro r
    have h1 : ι D₁ = ι D₂ + ι (D₁ - D₂) := by rw [map_sub]; abel
    rw [h1, map_add, map_add, hρ, map_add, map_add, map_add]
    abel
  unfold pr
  congr 2
  refine Finset.card_bij' (fun r _ => r + ρ) (fun r _ => r - ρ) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← key r]; exact hr
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [key (r - ρ), sub_add_cancel]; exact hr
  · intro r _; simp
  · intro r _; simp

/-- **The view given a good datum does not depend on how the data are distributed.**  If `CV`
holds at the datum `ω` and every `t` with `pub t = ω` has claim value `τ ω`, then jointly with
`pub = ω` the view is distributed as the view of ANY fixed data vector `Dstar` with claim value
`τ ω`:  `Pr[E ∧ pub = ω] = Pr[pub = ω] * Pr_r[E (ω, V_ω (ι Dstar + G_ω r))]`. -/
theorem opening_mixture {T : Type*} [Fintype T] (V : Ω → M →ₗ[K] Y) (G : Ω → R →ₗ[K] M)
    (ι : Dt →ₗ[K] M) (q : Ω → Dt →ₗ[K] K) (pub : T → Ω) (dat : T → Dt) (τ : Ω → K)
    (E : Ω → Y → Prop) (ω : Ω) (hcv : ClearView.CV (V ω) (G ω) ι (q ω))
    (Dstar : Dt) (hstar : q ω Dstar = τ ω) (hcl : ∀ t, pub t = ω → q ω (dat t) = τ ω) :
    pr (fun c : T × R => E (pub c.1) (V (pub c.1) (ι (dat c.1) + G (pub c.1) c.2)) ∧ pub c.1 = ω)
      = pr (fun t : T => pub t = ω) * pr (fun r : R => E ω (V ω (ι Dstar + G ω r))) := by
  rw [pr_prod (fun t r => E (pub t) (V (pub t) (ι (dat t) + G (pub t) r)) ∧ pub t = ω)]
  have h : ∀ t : T, pr (fun r : R => E (pub t) (V (pub t) (ι (dat t) + G (pub t) r)) ∧ pub t = ω)
      = if pub t = ω then pr (fun r : R => E ω (V ω (ι Dstar + G ω r))) else 0 := by
    intro t
    by_cases ht : pub t = ω
    · simp only [ht, ite_true, and_true]
      exact pad_event_eq (V ω) (G ω) ι (q ω) hcv ((hcl t ht).trans hstar.symm) (E ω)
    · simp only [ht, ite_false, and_false]
      exact pr_false
  rw [sum_congr rfl (fun t _ => h t), sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    pr_eq_card_div (fun t : T => pub t = ω)]
  ring

/-- **Abstract Theorem RED for the checked prover.**  Real experiment: coins `T × R`, public
datum `pubr t`, data `datr t`.  Simulated experiment: coins `T' × R`, public datum `pubs t'`,
stand-in data `dats t'`.  Hypotheses:

* (SOUND) the check implies `CV` at the datum;
* (CLAIM) in both experiments the data vector has the claim value `τ (datum)` whenever the check
  passes;
* (PRE) the laws of the public datum are within `epre`.

Then for every event `E` on (datum, view),
`|Pr_real[E | check] - Pr_sim[E | check]| ≤ epre / Pr_real[check]`.
There is no `eps_CV` term. -/
theorem opening_composed {T T' : Type*} [Fintype T] [Fintype T'] (V : Ω → M →ₗ[K] Y)
    (G : Ω → R →ₗ[K] M) (ι : Dt →ₗ[K] M) (q : Ω → Dt →ₗ[K] K)
    (pubr : T → Ω) (pubs : T' → Ω) (datr : T → Dt) (dats : T' → Dt) (τ : Ω → K)
    (check : Ω → Prop) (epre : ℚ)
    (hsound : ∀ ω, check ω → ClearView.CV (V ω) (G ω) ι (q ω))
    (hclr : ∀ t, check (pubr t) → q (pubr t) (datr t) = τ (pubr t))
    (hcls : ∀ t, check (pubs t) → q (pubs t) (dats t) = τ (pubs t))
    (hpub : ∀ S : Ω → Prop, |pr (fun t => S (pubr t)) - pr (fun t => S (pubs t))| ≤ epre)
    (hu : 0 < pr (fun t => check (pubr t))) (E : Ω → Y → Prop) :
    |pr (fun c : T × R => E (pubr c.1) (V (pubr c.1) (ι (datr c.1) + G (pubr c.1) c.2))
            ∧ check (pubr c.1)) / pr (fun t => check (pubr t))
        - pr (fun c : T' × R => E (pubs c.1) (V (pubs c.1) (ι (dats c.1) + G (pubs c.1) c.2))
            ∧ check (pubs c.1)) / pr (fun t => check (pubs t))|
      ≤ epre / pr (fun t => check (pubr t)) := by
  have hR : 0 < Fintype.card R := Fintype.card_pos
  have h := checked_close_const
    (fun c : T × R => E (pubr c.1) (V (pubr c.1) (ι (datr c.1) + G (pubr c.1) c.2)))
    (fun c : T' × R => E (pubs c.1) (V (pubs c.1) (ι (dats c.1) + G (pubs c.1) c.2)))
    (fun c => pubr c.1) (fun c => pubs c.1) check 0 epre (le_refl _) ?_ ?_ ?_
  · rw [pr_fst hR (fun t => check (pubr t)), pr_fst hR (fun t => check (pubs t)), zero_add] at h
    exact h
  · intro p hp
    rw [zero_mul]
    refine le_of_eq (abs_eq_zero.mpr ?_)
    by_cases hex : ∃ Dstar : Dt, q p Dstar = τ p
    · obtain ⟨Dstar, hstar⟩ := hex
      rw [opening_mixture V G ι q pubr datr τ E p (hsound p hp) Dstar hstar
          (fun t ht => by have := hclr t (ht ▸ hp); rw [ht] at this; exact this),
        opening_mixture V G ι q pubs dats τ E p (hsound p hp) Dstar hstar
          (fun t ht => by have := hcls t (ht ▸ hp); rw [ht] at this; exact this),
        pr_fst hR (fun t => pubr t = p), pr_fst hR (fun t => pubs t = p)]
      ring
    · have hno : ∀ t : T, pubr t ≠ p := by
        intro t ht
        exact hex ⟨datr t, by have := hclr t (ht ▸ hp); rw [ht] at this; exact this⟩
      have e1 : (fun c : T × R => E (pubr c.1) (V (pubr c.1) (ι (datr c.1) + G (pubr c.1) c.2))
          ∧ pubr c.1 = p) = fun _ => False := by
        funext c; simp [hno c.1]
      have e2 : (fun c : T × R => pubr c.1 = p) = fun _ => False := by
        funext c; simp [hno c.1]
      rw [e1, e2, pr_false]
      ring
  · intro S
    rw [pr_fst hR (fun t => S (pubr t)), pr_fst hR (fun t => S (pubs t))]
    exact hpub S
  · rw [pr_fst hR (fun t => check (pubr t))]
    exact hu

end Opening

/-! ## 9. Non-vacuity

A two-datum opening over `GF(2)`: datum `true` has pad map `id` (`CV` holds), datum `false` has
pad map `0` (`CV` fails: the view is the data).  Claim functional `0`, data `0` versus `1`. -/

section Examples

def exV : Bool → (ZMod 2 →ₗ[ZMod 2] ZMod 2) := fun _ => LinearMap.id
def exG : Bool → (ZMod 2 →ₗ[ZMod 2] ZMod 2) := fun ω => if ω then LinearMap.id else 0
def exq : Bool → (ZMod 2 →ₗ[ZMod 2] ZMod 2) := fun _ => 0
def exι : ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.id

theorem ex_cv_true : ClearView.CV (exV true) (exG true) exι (exq true) :=
  fun δ _ => ⟨δ, by simp [exV, exG, exι]⟩

theorem ex_cv_false : ¬ ClearView.CV (exV false) (exG false) exι (exq false) := by
  intro h
  obtain ⟨ρ, hρ⟩ := h 1 (by simp [exq])
  simp [exV, exG, exι] at hρ

/-- The check "datum = true" is sound for `CV`, passes with probability `1/2`, and the checked
prover's released view has the same law for the data `0` and `1`. -/
theorem ex_checked (E : Bool → ZMod 2 → Prop) :
    pr (fun c : Bool × ZMod 2 => E c.1 (exV c.1 (exι (0 : ZMod 2) + exG c.1 c.2))
          ∧ c.1 = true) / pr (fun c : Bool × ZMod 2 => c.1 = true)
      = pr (fun c : Bool × ZMod 2 => E c.1 (exV c.1 (exι (1 : ZMod 2) + exG c.1 c.2))
          ∧ c.1 = true) / pr (fun c : Bool × ZMod 2 => c.1 = true) :=
  opening_checked_exact exV exG exι exq 0 1 (fun ω => ω = true)
    (by rintro ω rfl; exact ex_cv_true) (by intro ω _; simp [exq]) E

theorem ex_check_prob : pr (fun c : Bool × ZMod 2 => c.1 = true) = 1 / 2 := by
  rw [pr_eq_card_div]
  have h : (Finset.univ.filter fun c : Bool × ZMod 2 => c.1 = true).card = 2 := by decide
  have h2 : Fintype.card (Bool × ZMod 2) = 4 := by decide
  rw [h, h2]
  norm_num

/-- Without the check the same two data vectors are distinguished: the event "view = 1" has
probability `1/4` for the data `0` and `3/4` for the data `1`. -/
theorem ex_unchecked_leak :
    pr (fun c : Bool × ZMod 2 => (0 : ZMod 2) + (if c.1 then c.2 else 0) = 1) = 1 / 4
    ∧ pr (fun c : Bool × ZMod 2 => (1 : ZMod 2) + (if c.1 then c.2 else 0) = 1) = 3 / 4 := by
  have h2 : Fintype.card (Bool × ZMod 2) = 4 := by decide
  constructor
  · rw [pr_eq_card_div]
    have h : (Finset.univ.filter fun c : Bool × ZMod 2 =>
        (0 : ZMod 2) + (if c.1 then c.2 else 0) = 1).card = 1 := by decide
    rw [h, h2]
    norm_num
  · rw [pr_eq_card_div]
    have h : (Finset.univ.filter fun c : Bool × ZMod 2 =>
        (1 : ZMod 2) + (if c.1 then c.2 else 0) = 1).card = 3 := by decide
    rw [h, h2]
    norm_num

/-- The events of `ex_unchecked_leak` are the view events of the example opening. -/
theorem ex_view (d : ZMod 2) (c : Bool × ZMod 2) :
    exV c.1 (exι d + exG c.1 c.2) = d + (if c.1 then c.2 else 0) := by
  rcases c with ⟨w, r⟩
  cases w <;> simp [exV, exG, exι]

/-- The conditioning bound `Δ / Pr_r[good]` of `cond_sub_le` is attained: the division by the
probability of the good event cannot be removed. -/
example : |(1 / 2 : ℚ) / (1 / 2 + 0) - (1 / 4) / (1 / 4 + 1 / 4)| = (1 / 4) / (1 / 2 + 0)
    ∧ |(1 / 2 : ℚ) - 1 / 4| ≤ 1 / 4 ∧ |(0 : ℚ) - 1 / 4| ≤ 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_of_nonneg, abs_of_nonpos]

end Examples

end RankCheck
end HinokiZK

#print axioms HinokiZK.RankCheck.pr_split
#print axioms HinokiZK.RankCheck.cond_sub_le
#print axioms HinokiZK.RankCheck.cond_close
#print axioms HinokiZK.RankCheck.perdatum
#print axioms HinokiZK.RankCheck.joint_sum_le
#print axioms HinokiZK.RankCheck.joint_le
#print axioms HinokiZK.RankCheck.checked_close
#print axioms HinokiZK.RankCheck.checked_close_const
#print axioms HinokiZK.RankCheck.joint_exact
#print axioms HinokiZK.RankCheck.checked_exact
#print axioms HinokiZK.RankCheck.checked_sufficient
#print axioms HinokiZK.RankCheck.checked_sound_exact
#print axioms HinokiZK.RankCheck.pr_pi
#print axioms HinokiZK.RankCheck.pr_prefix
#print axioms HinokiZK.RankCheck.pr_stopAt
#print axioms HinokiZK.RankCheck.pr_retry
#print axioms HinokiZK.RankCheck.pr_history
#print axioms HinokiZK.RankCheck.retry_view_factorise
#print axioms HinokiZK.RankCheck.retry_law_eq
#print axioms HinokiZK.RankCheck.history_eq
#print axioms HinokiZK.RankCheck.stopAt_eq
#print axioms HinokiZK.RankCheck.pr_released
#print axioms HinokiZK.RankCheck.released_cond
#print axioms HinokiZK.RankCheck.pr_abort
#print axioms HinokiZK.RankCheck.trunc_le
#print axioms HinokiZK.RankCheck.released_close
#print axioms HinokiZK.RankCheck.released_partition
#print axioms HinokiZK.RankCheck.released_or_abort_close
#print axioms HinokiZK.RankCheck.pr_prefix_shared
#print axioms HinokiZK.RankCheck.pr_stopAt_shared
#print axioms HinokiZK.RankCheck.joint_sufficient
#print axioms HinokiZK.RankCheck.checked_composed
#print axioms HinokiZK.RankCheck.capped_composed
#print axioms HinokiZK.RankCheck.arith_uncapped
#print axioms HinokiZK.RankCheck.arith_uncapped_sound
#print axioms HinokiZK.RankCheck.arith_capped
#print axioms HinokiZK.RankCheck.arith_capped_sound
#print axioms HinokiZK.RankCheck.arith_target
#print axioms HinokiZK.RankCheck.arith_wallet_capped
#print axioms HinokiZK.RankCheck.arith_wallet_uncapped
#print axioms HinokiZK.RankCheck.arith_exact_capped
#print axioms HinokiZK.RankCheck.opening_perdatum
#print axioms HinokiZK.RankCheck.opening_checked_exact
#print axioms HinokiZK.RankCheck.opening_loop_exact
#print axioms HinokiZK.RankCheck.ex_cv_true
#print axioms HinokiZK.RankCheck.ex_cv_false
#print axioms HinokiZK.RankCheck.ex_checked
#print axioms HinokiZK.RankCheck.ex_check_prob
#print axioms HinokiZK.RankCheck.ex_unchecked_leak
#print axioms HinokiZK.RankCheck.ex_view
#print axioms HinokiZK.RankCheck.pad_event_eq
#print axioms HinokiZK.RankCheck.opening_mixture
#print axioms HinokiZK.RankCheck.opening_composed
#print axioms HinokiZK.RankCheck.trunc_seq_le
#print axioms HinokiZK.RankCheck.pr_releasedAt
#print axioms HinokiZK.RankCheck.releasedAt_close
