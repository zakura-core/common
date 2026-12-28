# rc-lean: the rejection-sampling core of the checked prover's ZK theorem, machine-checked

Line "lean" of the prover-side rank check round. File:
`/home/user/common/crates/hinoki/formal/HinokiZK/RankCheck.lean` (1,410 lines, new) plus one import line in
`/home/user/common/crates/hinoki/formal/HinokiZK.lean`. Nothing else in the repository was touched; nothing
was committed. `lake build`: "Build completed successfully (6731 jobs)". 53 `#print axioms` lines in the
file, every one `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide`, new axiom
(`decide` is used in three GF(2) examples only). Logs and the independent brute-force check:
`/tmp/claude-0/s/819529963963/scratchpad/rc/lean/` (`lake_build.log`, `axioms.log`, `check.py`, `check.log`,
`RankCheck.lean.copy`).

Status words as in `rulep.md`: MACHINE-CHECKED = a Lean theorem of this file, counting for exactly its
statement; PAPER = argued in a note, not in Lean; OPEN.

**One-line verdict.** The abstract statement "sample until a public predicate holds, then release" is
MACHINE-CHECKED in three forms (conditional law with the division by Pr[check]; exact zero; loop capped at n
attempts with NO division), together with the geometric law of the retry count, its independence from the
released view, the sufficient-check version with a residual, and an abstract Theorem RED for the checked
prover in which the term eps_CV is absent. **No Lean statement is about Hinoki's code.** Every identification
of these experiments with the prover is PAPER (section 4). The paper lines of this round had produced no
notes when this was written, so the arithmetic is parametric; the numbers in `arith_*` are illustrations.

---------------------------------------------------------------------------------------------------
## 1. Setting (what the Lean objects are)

Finite counting style of `TwoTier.lean`: `pr A = #{c | A c} / #coins`, a rational, uniform coins.

* `α` coins of ONE attempt of the real prover; `β` coins of one attempt of the simulator.
* `P` finite type of public data; `pubr : α → P`, `pubs : β → P`.
* `sel` / `check : P → Prop` the predicate the prover evaluates; `cv : P → Prop` the property that makes
  the view simulatable ((CV) for that transcript).
* A distinguisher event is a predicate `Dr : α → Prop` and `Ds : β → Prop` (in the paper: one predicate on
  the view, composed with the two view maps; the Lean statements hold for every pair, in particular for
  those).
* Per-datum closeness, without division:
  `|Pr_r[D ∧ pub = p] Pr_s[pub = p] − Pr_s[D ∧ pub = p] Pr_r[pub = p]| ≤ κ(p) Pr_r[pub = p] Pr_s[pub = p]`.
  For `κ(p) = 0` this is equality of the conditional laws given `pub = p` (the shape of
  `ClearView.card_fibre_eq`).
* Datum laws within δ: `∀ S, |Pr_r[pub ∈ S] − Pr_s[pub ∈ S]| ≤ δ` (statistical distance ≤ δ).
* The loop: coins `Fin n → α`, attempt i uses `c i`; attempts independent with the same law.
  `stopAt k D`: attempts 0..k−1 fail `sel`, attempt k passes and its coins satisfy D. `retry k`: the retry
  count is k. `history k d D`: the discarded attempts have public data d_0..d_{k−1}, attempt k is released
  with D. `released n D`: some attempt k < n is released with D. `releasedAt n D`: the same with an event
  D_k that may depend on the retry count k. Abort: no attempt among n passes.

---------------------------------------------------------------------------------------------------
## 2. Theorems, in words, and the paper step each discharges

### 2.1 Conditioning (task items 1, 2)

| Lean | statement | discharges |
|---|---|---|
| `cond_sub_le`, `cond_close` | If `|Pr_r[D∧G] − Pr_s[D∧G]| ≤ Δ` for D and for ¬D, then `|Pr_r[D|G] − Pr_s[D|G]| ≤ Δ / Pr_r[G]`. Needs `Pr_r[G] > 0` only (if the simulated `Pr_s[G]` is 0 the bound still holds, with 0/0 = 0). | "conditioning on the check costs a factor 1/Pr[check]". Sharper by the factor 2 than `TwoTier.two_tier_conditional`. The bound is attained (last `example` of the file; `check.log` `tight_cond = 1.0`): the division cannot be removed for the unbounded loop. |
| `joint_sum_le`, `joint_le` | Per-datum closeness κ(p) on selected data and datum laws within δ give `|Pr_r[D∧sel] − Pr_s[D∧sel]| ≤ Σ_{p∈sel} κ(p) Pr_r[pub=p] + δ`. | the averaging step when the datum laws are NOT equal (`TwoTier.averaging` takes the per-datum bound in the form `|Pr_r[D∧p] − Pr_s[D∧p]| ≤ δ(p) Pr_r[p]`, which already contains the comparison of the datum laws; here the two are separate hypotheses). Only δ, not 2δ, appears (positive-part argument). |
| `checked_close` | `|Pr_r[D|sel] − Pr_s[D|sel]| ≤ (Σ_{p∈sel} κ(p) Pr_r[p] + δ) / Pr_r[sel]`. | item 2, general |
| `checked_close_const` | one κ: `≤ κ + δ / Pr_r[sel]`. | item 2 |
| `joint_exact`, `checked_exact` | Equal conditional views on every selected datum and equal datum laws: `Pr_r[D∧sel] = Pr_s[D∧sel]` and `Pr_r[D|sel] = Pr_s[D|sel]`, for every D; no positivity hypothesis. | item 2, exact-zero version ("eps_CV = 0 for the checked prover", `clearview.md` section 9) |

### 2.2 Sufficient check (task item 4)

| Lean | statement |
|---|---|
| `checked_sufficient` | The prover tests `check`. Closeness κ is assumed only on data with `check ∧ cv`. `Pr_r[check ∧ ¬cv] ≤ ε`. Then `|Pr_r[D|check] − Pr_s[D|check]| ≤ κ + (δ + ε) / Pr_r[check]`. The residual enters as ε / Pr[check], additively. |
| `checked_sound_exact` | `check → cv`, exact views on `cv`, equal datum laws: equality. |
| `joint_sufficient` | exact views on `check ∧ cv`: `|Pr_r[D∧check] − Pr_s[D∧check]| ≤ δ + ε`. |

Only the REAL residual probability enters (as in `two_tier_real`). A check that draws its own coins
(for instance a random claim-preserving direction) is covered by putting those coins into the datum type
`P`: then `check` is a function of the datum, `cv` does not depend on the extra coins, and
ε = Pr[check passes ∧ (CV) fails] is over (transcript, check coins). That the check coins are independent
of the secrets, and the value of ε, are PAPER.

### 2.3 The loop (task item 3)

| Lean | statement |
|---|---|
| `pr_pi`, `pr_prefix` | product formulas for n independent attempts |
| `pr_stopAt` | `Pr[stop at k, D] = Pr[¬sel]^k · Pr[D∧sel]` |
| `pr_retry` | `Pr[retry count = k] = Pr[¬sel]^k · Pr[sel]`: geometric, a function of the law of the public datum only |
| `retry_law_eq` | equal datum laws ⇒ the retry count has the same law in both worlds |
| `retry_view_factorise` | `Pr[retry = k ∧ D] · Pr[sel] = Pr[retry = k] · Pr[D∧sel]`: retry count and released view are independent |
| `pr_history` | `Pr[discarded data = d_0..d_{k−1}, release D at k] = Π_{i<k} Pr[pub = d_i] · Pr[D∧sel]` |
| `history_eq`, `stopAt_eq` | exact case: the joint law of (public data of all discarded attempts, retry count, released view) is the same in both worlds |
| `pr_released`, `released_cond` | for every n ≥ 1: `Pr[released, D] / Pr[released] = Pr[D∧sel] / Pr[sel]`. The output of the loop given termination IS the conditional law, for every cap n. This is the link between the loop and section 2.1. |
| `pr_abort`, `released_partition` | `Pr[abort] = Pr[¬sel]^n`; released-in-D, released-in-¬D and abort sum to 1 |
| `trunc_le`, `released_close` | loop capped at n attempts: if one attempt differs by ≤ Δ jointly with the check (for D and ¬D), the loops differ by ≤ n·Δ on "released with view in D". **No division by Pr[sel], no liveness hypothesis.** Attained for some instances (`tight_trunc = 1.0`). |
| `released_or_abort_close` | the same n·Δ for events that contain the abort symbol; with the previous line: every event on (released view or abort) |
| `trunc_seq_le`, `pr_releasedAt`, `releasedAt_close` | the same n·Δ for events on (retry count, released view) jointly: the timing of the loop together with the view |
| `pr_prefix_shared`, `pr_stopAt_shared` | a prover that draws some secret coins once and reuses them in every attempt, redrawing only coins on which the check depends, has the same (retry count, released view) law as one that redraws everything |

What "the retry count is a function of the public data of discarded attempts only" means in Lean: the
event `retry k` is defined through `sel (pub (c i))` alone, its probability is `pr_retry`, and by
`pr_history` the discarded data are independent of the released attempt. What a side channel of the real
device reveals about discarded attempts is not modelled (PAPER / implementation: section 4, item h).

### 2.4 Composition (task item 5)

`checked_composed` (unbounded loop = conditional law). Named hypotheses:
* (EXACT) `hcond`: for every datum with `check ∧ cv`, equal conditional views;
* (PRE) `hpub`: datum laws within `epre`;
* (RES) `hres`: `Pr_real[check ∧ ¬cv] ≤ eres` (0 for a sound check);
* (LIVE) `hlive`: `Pr_real[check] ≥ 1 − efail`, `efail < 1`;
* outer hops `h0`, `h4` with costs `e0`, `e4`.

Conclusion: **`|g0 − g4| ≤ e0 + (epre + eres) / (1 − efail) + e4`.** In the task's notation
eps_pre' = eps_pre / (1 − efail), residual' = eres / (1 − efail).

`capped_composed` (loop capped at n attempts): same (EXACT), (PRE), (RES), no (LIVE):
**`|g0 − g4| ≤ e0 + n · (epre + eres) + e4`.**

Arithmetic (parametric; inputs are hypotheses of the lemmas): `arith_uncapped`
(epre ≤ 2^-253, eres ≤ 2^-120, efail ≤ 1/2 ⇒ middle term ≤ 2^-118), `arith_uncapped_sound`
(eres = 0, efail ≤ 2^-16 ⇒ ≤ 2^-252), `arith_capped` (n ≤ 2^16 ⇒ ≤ 2^-103), `arith_capped_sound`
(⇒ ≤ 2^-237), `arith_target` (all four ≤ 2^-100). The value 2^-253 is the figure `clearview.md` reports for
eps_pre on the three circuits it measured (n_P · 2^-260.99; the other five "follow the same formulas and
were not measured"); 2^-120, 1/2, 2^-16 and 2^16 are placeholders. None of these inputs is proved here.

### 2.5 Instantiation with `ClearView.CV`

| Lean | statement |
|---|---|
| `pad_event_eq` | under `CV V G ι q`, two data vectors with the same claim value give the same law of `V(ιD + G r)`, r uniform (event form of `CV.card_fibre_eq`) |
| `opening_perdatum`, `opening_checked_exact`, `opening_loop_exact` | datum ω ∈ Ω determines (V_ω, G_ω, q_ω); pads uniform, independent of ω; fixed real data D₁ and stand-in D₂. If `check ω → CV at ω` and `q_ω D₁ = q_ω D₂` on passing data, the released (datum, view) has the same law for D₁ and D₂; also jointly with the retry count. |
| `opening_mixture` | random data: coins T × R, datum `pub t`, data `dat t`, claim value τ(datum). If CV holds at ω, then `Pr[E ∧ pub = ω] = Pr[pub = ω] · Pr_r[E(ω, V_ω(ι D* + G_ω r))]` for ANY fixed D* with claim value τ(ω). This is the step "conditioning on (U, c_pre) fixes D, q, t; on (CV) the two conditional laws are identical" of Theorem RED, including the averaging over the data. |
| `opening_composed` | **abstract Theorem RED for the checked prover.** Real coins T × R, simulated T' × R. (SOUND) check ⇒ CV at the datum; (CLAIM) in both experiments the data vector has claim value τ(datum) when the check passes; (PRE) datum laws within epre. Then for every event E on (datum, view): `|Pr_real[E|check] − Pr_sim[E|check]| ≤ epre / Pr_real[check]`. There is no eps_CV term and no supremum over q: q is part of the datum. |

Compare Theorem RED without the check: eps_pre + eps_CV. With the check eps_CV leaves the ZK error and
survives only as (part of) the restart probability, i.e. in the factor 1/Pr[check] or in the cap n.

### 2.6 Non-vacuity

* `ex_cv_true`, `ex_cv_false`, `ex_view`, `ex_unchecked_leak`, `ex_check_prob`, `ex_checked`: an opening over
  GF(2) with two data (pad map id at datum `true`, 0 at `false`; claim functional 0; data 0 against 1).
  CV holds at one datum and fails at the other; the check "datum = true" passes with probability exactly
  1/2; without the check the event "view = 1" has probability 1/4 against 3/4; with the check the
  released views have the same law. So the hypotheses of `opening_checked_exact` are satisfiable with a
  check that really rejects, and the conclusion is false without the check.
* last `example`: the bound Δ / Pr_r[G] of `cond_sub_le` is attained (a = 1/2, a' = 0, b = b' = 1/4,
  Δ = 1/4).

---------------------------------------------------------------------------------------------------
## 3. Independent exact check (own code)

`rc/lean/check.py`, exact rationals, brute-force enumeration of all loop coin tuples: 400 random pairs of
experiments (one in four with identical laws), every event D on the view, random selection predicates:
joint bound 2,396 cases, conditional bound 2,288, sufficient-check bound 2,288, exact case 580,
`Pr[stop at k, D]`, geometric retry law, factorisation, abort probability and `released_cond` on 2,396
loops (n ≤ 3), capped bound n·Δ with and without abort 2,396, events on (retry count, view) 8,108,
shared-secret loop 60 instances. 0 violations. Tightness ratios 1.0 for the conditional and the capped
bound. This checks that the Lean statements say what is intended on small instances; it is not evidence
about Hinoki.

---------------------------------------------------------------------------------------------------
## 4. What remains paper (nothing below is machine-checked)

a. **One attempt is such an experiment.** In the game G_int the pads r are uniform and independent of
   everything the datum and the data depend on ((A2), (H-noread), Lemma PC of `clearview.md`); the datum
   Ω must be defined to contain the whole public part: pre-opening coins and messages, mixer seed, opening
   coins, positions (so q and t are functions of it). Then E in `opening_composed` ranges over the whole
   clear view.
b. **Attempts are independent with the same law.** True if every seed of an attempt is fresh. If the
   implementation derives the seeds of attempt i from a master seed and a counter, that is a PRG / ideal
   hash step (inside e0). If it keeps secrets across attempts, `pr_stopAt_shared` covers only secrets on
   which the datum does not depend. The claim vector q depends on the inner masks; so reusing the inner
   masks while redrawing pre-opening coins is NOT covered by any theorem here. Reusing the pads and
   redrawing the mixer seed is covered in G_int only (in the real protocol the opening coins are hashes of
   a commitment that depends on the pads; that is the ideal-hash hop).
c. (H-lin): the opening view is `V_ω(ιD + G_ω r)`; (CLAIM): real data and the simulator's stand-in
   `t e_A` both have claim value t = τ(ω).
d. (PRE): the datum laws are within eps_pre (Theorem L of `cv-layers.md` plus public-coin independence of
   the opening coins). Inherited.
e. **(SOUND) / (RES): the predicate the prover's code evaluates implies (CV) for that transcript, for
   every position set including the low / aliased ones, or fails to with probability eres.** This is the
   business of the design lines; Lean has only `check → cv` as a hypothesis.
f. (LIVE): any lower bound on Pr_real[check]. With an exact (CV) check, 1 − efail = 1 − Pr[(CV) fails]:
   proved ≥ 1 − 2^-17.12 / 1 − 2^-16.87 for seven circuits at 3,072 pads (stock mixer), nothing proved at
   N = 2^13 and nothing at 2,048 pads. For a cheaper sufficient check efail is the failure rate of THAT
   check. `capped_composed` needs no such bound: for the hardware-wallet circuit the capped form gives a
   ZK statement with no liveness assumption (liveness then is only availability: the prover may abort).
g. The unbounded loop as the limit n → ∞ of `released_cond` (the conditional law for every finite n is
   machine-checked; "terminates with probability 1 when Pr[check] > 0" is not).
h. Side channels: that the device reveals about discarded attempts at most a function of their public
   data (in the model: at most the retry count, covered by `releasedAt_close` / `history_eq`). A discarded
   attempt whose commitment or partial transcript is observable to the host is outside the model.
i. The simulator must run the same check; its efficiency is that of the check. Outer hops e0, e4 (ideal
   hash, PRG, digests of unopened leaves, programming): inherited, `clearview.md` section 3.4.
j. Honest verifier, one proof. Several proofs: not addressed.

---------------------------------------------------------------------------------------------------
## 5. Remarks for the design lines (consequences of the machine-checked statements)

1. For the unbounded loop the correct middle term is (eps_pre + eres) / Pr_real[check], and it is tight:
   a statement of the form "eps_pre + eres" without the division is false in general.
2. The capped loop trades the division for the factor n and needs no bound on Pr[check]. With
   eps_pre ≈ 2^-253 a cap of 2^16 attempts costs nothing visible; this is the form that fits N = 2^13,
   where no bound on the failure probability of any check is proved.
3. The retry count leaks nothing about the witness in the exact case (`history_eq`) and at most n·Δ in
   general (`releasedAt_close`), PROVIDED the check is a function of public data of the attempt (plus
   independent check coins). A check that reads secret data (for instance one that uses the actual pads or
   the witness to shortcut the rank computation) breaks hypothesis `sel (pub c)` and none of the theorems
   applies.
4. Only the real-world residual probability enters; nothing is needed about the simulated world beyond
   (PRE).
