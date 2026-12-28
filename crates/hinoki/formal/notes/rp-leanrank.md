# rp-leanrank: Lean check of the chain "matching -> rank -> (CV)" used by Corollaries P / P16 / P17

Task: machine-check the algebraic and probabilistic skeleton that the paper proofs of Corollary P,
P16, P17 (`rs-mixer.md` section 5; `rankstmt.md` 3.4) use AFTER the matching of Theorem P exists.
Rule P_80 itself is NOT in the code, was never compiled or run; nothing here changes that.

Files.
* `/home/user/common/crates/hinoki/formal/HinokiZK/RuleP.lean` (new, 788 lines; namespace `HinokiZK.RuleP`).
* `/home/user/common/crates/hinoki/formal/HinokiZK.lean`: one line added, `import HinokiZK.RuleP`.
* Scratch: `/tmp/claude-0/s/819529963963/scratchpad/rp/leanrank/` (`nums.py`, `nums.log`: exact
  rational recomputation of the eight numbers; `NonVacuous.lean`, `nonvacuous.log`: satisfiability of the
  hypotheses of the composition theorem; `lake_build.log`; `rulep_axioms.log`).
Nothing under `crates/*/src` or docs was touched; nothing committed.

Build. `lake build`: "Build completed successfully (6709 jobs)". No `sorry`, `admit`, `native_decide`,
`axiom` in `RuleP.lean`. `#print axioms` for `lemma2_transversal`, `matching_card_rank_lt_le`, `lemmaU`,
`rowCV_imp_CV`, `eps_cv_le`, `eps_cv_le_rho`, `headline_30916`, `headline_3692`: propext,
Classical.choice, Quot.sound only.

---------------------------------------------------------------------------------------------------
## 0. Verdict, negative part first

1. **No statement in `RuleP.lean` is about Hinoki.** There is no encoder, fold, Merkle tree,
   `Layout::visit`, pad-selection law or GF(2^128) in it. What is machine-checked is: IF objects with
   the stated structure satisfy the named hypotheses H_F, H_51, H_P, H_C and the three probability
   bounds, THEN the rank statement and (CV) fail with probability at most the sum of the terms. The truth
   of every hypothesis for Hinoki's matrices is paper / inherited / conditional, exactly as before
   (table in section 3).
2. **Theorem P is not machine-checked here** (it is the hypothesis H_P plus the number `p`); neither is
   p_priv computed in Lean (a sum over about 10^8 index triples; the Lean arithmetic takes
   `p <= 2^-311 / 2^-310 / 2^-319` as a hypothesis).
3. **The rank-deficit form C(r,d) rho^d of Lemma 1 (a) for d >= 2, and Lemma 2 with positive deficiency,
   are NOT machine-checked.** Only d = 1 and deficiency 0, which is all that Corollaries P16 / P17 / P13
   and the 2^-110.90 figure use ("def = 0 outside p_priv", then k rho). The d >= 2 form is used by the
   stock-mixer statements (Proposition R, Theorem C, Theorem 13 with d > 1), not by rule P.
4. The N = 2^13 number 2^-110.90 remains CONDITIONAL on H51 (it is the hypothesis `h51` of the Lean
   theorem; unproved for that geometry, and false for explicit position sets by `rp-ks13.md`); N = 2^17 remains a TRANSFER. Lean changes neither label.
5. Proposition IND (real Fiat-Shamir experiment vs. product experiment) is outside the Lean model: the
   model IS a product experiment in the scales (section 2.3).

What is achieved: the logical skeleton of the paper proof, i.e. Lemma 2 (def 0), Lemma 1 (a) (d = 1,
by Schwartz-Zippel on the nonzero grid), Lemma U (both parts) and its link to the compensation form of
(CV), the Fubini / union-bound composition, and the arithmetic of all eight headline numbers, is
machine-checked with no gap between the pieces: `eps_cv_le` calls the other lemmas.

---------------------------------------------------------------------------------------------------
## 1. What each Lean theorem says, and does not say

Notation of the file: `n` pads, `σ` mixed positions (one scale variable each), `U = n ⊕ σ`,
`π : σ → n` pad selection, `rep π` = representative pad of a coordinate. Generators of the scale-free
space T: `ΦP : Matrix m n F` (coefficients on pads), `ΦM : Matrix m σ F` (on mixed positions);
`T G(s)` is `GenericRank.padMatrix ΦP ΦM π` evaluated at the scales (existing file).

### 1.1 Lemma 2 and Lemma 1 (a)

* `IsReqSystem Φ R Gr r`: for every choice `c` of one coordinate in each group of `Gr`, `Φ` restricted
  to the columns `Σ* = R ∪ c(Gr)` has rank >= r. (The note's definition with r = r_T(U). Group shapes,
  disjointness, "outside R" are not assumed; they are not needed for the algebra.)
* `IsSatMatching π R Gr c`: `c g ∈ g`, the pads `rep (c g)` are pairwise distinct and outside R. This is
  a saturating matching of the graph H(pi; R, Gr) of the note (a mixed coordinate whose pad is in R is
  not an edge).
* `rep_injOn_sigmaStar`: then Σ* is a partial transversal.
* **`lemma2_transversal`** (Lemma 2, deficiency 0): requirement system + saturating matching ==> there
  are r rows, r pairwise distinct pads and for each either the pad coordinate or a mixed position of
  its cluster such that the scale-free r x r matrix has nonzero determinant.
* `lemma2_minor`: for such a transversal the r x r minor of the pad matrix is a nonzero polynomial in
  the scales of total degree <= r (uses `transversal_minor_ne_zero`, `totalDegree_det_le`, existing).
* **`matching_card_rank_lt_le`** (Lemma 2 + Lemma 1 (a), d = 1 = Theorem R+ for d = 1): at most
  r (|F|-1)^(|σ|-1) of the (|F|-1)^|σ| scale vectors with all coordinates nonzero give
  rank(T G(s)) < r. I.e. Pr_s[rank < r] <= r/(|F|-1) = r rho: exactly the form "k rho" of the notes.
Does NOT say: that a requirement system exists for Hinoki's T (Theorem F / system (W)), that a matching
exists (Theorem P), anything for d >= 2.

### 1.2 Lemma U

Rows `α ⊕ β` (α = nc rows, β = coefficient rows, |β| = 14 in Hinoki), `P = V_q G`, `D = V_q ι`.
`rankM P D` := rank of the nc rows of `[P | D]` (= rank_M(nc)). `RowCV P D q`: every row combination
killing P has data part c • q.
* `leftker_core`: the dimension count on left kernels (rank-nullity), the core of the paper proof.
* `rank_add_one_le`: rank(V G) + 1 <= rank(V_nc G) + |β|.
* `lemmaU_rank_le`: rank(V G) + 1 <= rank_M(nc) + |β|.
* `lemmaU_rowCV`: if rank(V G) + 1 = rank_M(nc) + |β| then RowCV.
* `rankM_le_rankU`: if the nc rows of [P | D] equal `ncU * E` (they factor through F^U) then
  rank_M(nc) <= rank(ncU) = rank_U(nc).
* **`lemmaU`**: with both, rank(V G) + 1 <= rank_U(nc) + |β| always, and equality implies RowCV.
  With |β| = 14 this is Lemma U of `rankstmt.md` section 2 verbatim ("+13").
* **`rowCV_imp_CV`**: RowCV implies `ClearView.CV` (compensation form) for the maps `P.mulVecLin`,
  `D.mulVecLin`; with the existing `ClearView.CV.card_fibre_eq` this gives identical view distributions
  for data with equal claim. (The converse is the existing `CV.row_form`.) New: the notes had this
  direction "on paper only" (`ClearView.lean` header).
Hypotheses of Lemma U in Lean = the claim relation: a vector `lam` with `lam P = 0`,
`lam D = c_ext • q`, and a nonzero coefficient on some coefficient row. For Hinoki this is the claim
chain (I5 of `rankstmt.md` 1.3; "coefficient 1 on c0_6", re-derived by the reviewer) - NOT checked here.

### 1.3 The experiment and the composition

`prob w S A := Σ_ω w(ω) · #{θ ∈ S^σ : A ω θ} / |S|^|σ|`: ω ranges over a finite type with an ARBITRARY
weight w >= 0, Σ w <= 1 (joint law of pad selection, positions, challenges; no independence among them
assumed), and independently θ is uniform on S^σ, S = F \ {0}. Lemmas `prob_mono`, `prob_or_le`,
`prob_const` (an ω-only event has the weight of its marginal), `prob_slice_le` (Fubini step).

**`eps_cv_le`.** Data, all functions of ω (and of θ where written): π, ΦP, ΦM, R, Gr; Pd ω θ = V_q G,
Dt ω θ = V_q ι; ncU ω; E ω θ; lam ω θ, cext ω θ; events Ech ω, Em ω, Ed ω θ; numbers k, pch, pm, pd.
Conclusion:

    prob[ rank(V G) + 1 ≠ rank_U(nc) + |β|  or  not RowCV ]  <=  pch + pm + k/(|F| - 1) + pd.

**`eps_cv_le_rho`**: the same with |F| = 2^128, pch <= c_ch rho, pd <= c_d rho, pm <= p:
bound (c_ch + k + c_d) rho + p (the shape "(c_P + 1,437 + 13) rho + p_priv").

Does NOT say: that the bound holds for the real prover (hypotheses); that it holds simultaneously for
all q (q is fixed, as in `rankstmt.md` section 2 point 3); anything when the scales are not independent
of ω or not uniform on (F \ {0})^σ.

Non-vacuity: `NonVacuous.lean` (scratch, not in the repo) instantiates every hypothesis of `eps_cv_le`
in a trivial instance (F = ZMod 2, empty T) and compiles: the hypotheses are jointly satisfiable. This
says nothing about Hinoki.

### 1.4 Arithmetic (`headline_*`)

`le_rpow_of_pow_hundred_le`, `rho_step`, `headline_core`: for natural c < 2^64 and real p <= 2^-300,
c/(2^128 - 1) + p <= (c + 1)/2^128, and (c+1)^100 <= 2^(12800 - t) gives <= 2^(-t/100) (real power).

| theorem | N, data | c (sum of constants) | hypothesis on p | conclusion | exact log2 at p = bound (`nums.py`) |
|---|---|---|---|---|---|
| `headline_30916` | 2^16, 30,916 | 28,769 + 1,437 + 13 = 30,219 | p <= 2^-311 | <= 2^-113.11 | -113.1168 |
| `headline_34525` | 2^16, 34,525 | 27,089 + 1,437 + 13 = 28,539 | p <= 2^-311 | <= 2^-113.19 | -113.1994 |
| `headline_51931` | 2^16, 51,931 | 18,929 + 1,437 + 13 = 20,379 | p <= 2^-311 | <= 2^-113.68 | -113.6852 |
| `headline_62280` | 2^16, 62,280 | 14,069 + 1,437 + 13 = 15,519 | p <= 2^-311 | <= 2^-114.07 | -114.0783 |
| `headline_69332` | 2^17, 69,332 | 41,793 + 1,953 + 13 = 43,759 | p <= 2^-310 | <= 2^-112.58 | -112.5827 |
| `headline_100656` | 2^17, 100,656 | 27,093 + 1,953 + 13 = 29,059 | p <= 2^-310 | <= 2^-113.17 | -113.1733 |
| `headline_114581` | 2^17, 114,581 | 20,553 + 1,953 + 13 = 22,519 | p <= 2^-310 | <= 2^-113.54 | -113.5411 |
| `headline_3692` | 2^13, 3,692 (CONDITIONAL H51) | 7,469 + 132,780 = 140,249 | p <= 2^-319 | <= 2^-110.90 | -110.9024 |

`headline_constants` checks the eight sums. Each threshold is sharp to the second decimal (`nums.py`:
the next hundredth fails in all eight cases). Seven numbers are below 2^-112.5; the 2^13 one is not
(2^-110.90) and is conditional. p stands for (1 + 2^-36) p_priv: the notes give log2 p_priv = -313.829,
-313.513, -312.336, -311.811 (2^16), -311.502, -310.426, -310.051 (2^17), -319.956 (2^13) (rw = 80;
CERTIFIED float sums of the author, recomputed by reviewer and audit), so the hypotheses on p hold with
those values; this is NOT checked in Lean. The constants c_P, 1,437 / 1,953, 13, 7,469, 132,780 are
INPUTS from the notes.

---------------------------------------------------------------------------------------------------
## 2. Exact split: machine-checked / paper / inherited / conditional

### 2.1 Machine-checked (Lean, this file plus the existing `GenericRank.lean`, `RankGeneric.lean`, `ClearView.lean`)
(a) Lemma 2 for deficiency 0. (b) Lemma 1 (a) for d = 1 on the nonzero scale grid (Schwartz-Zippel from
Mathlib, transversal minor from `GenericRank.lean`). (c) Lemma U, both parts, from the claim relation and
the factorisation through F^U; row form ==> compensation form ==> equal fibre counts. (d) The composition:
union bound over E_ch, E_m, E_d and the scale event, with the Fubini step (the transversal is a function
of ω only, the scales are independent of ω). (e) The arithmetic of the eight numbers from the constants.

### 2.2 Hypotheses of `eps_cv_le` (the complete list; every one is unchecked for Hinoki)

| Lean hypothesis | meaning | Hinoki statement behind it | who proved it on paper, where | review status |
|---|---|---|---|---|
| `hw`, `hw1` | w is a (sub)probability weight on ω | the law of (pi, positions, challenges) | definition | - |
| model: θ uniform on (F\{0})^σ, independent of ω | product experiment in the scales | **Proposition IND** (I1): the honest prover's public datum in G_int is within eps_coll of the product experiment; scales uniform nonzero | `t100-indep.md` (INHERITED) | not re-derived in the rank-statement round, by reviewer or audit (`rankstmt.md` 1.3, 11.6) |
| `hF2`, `hσ` | |F| >= 2, at least one mixed position | F = GF(2^128), B >= 29 mixed blocks | trivial | - |
| structure: T G(s) = `padMatrix ΦP ΦM π` | generators of T do not depend on the scales; one scale per mixed position; pad j enters its own coordinate with coefficient 1 | T := span(nc) + span(O_s), "scale-free space" | `r3k-rederive.md` section 2 (INHERITED, I2) | read line by line by reviewer and audit, not redone; row models agree with the prover's pad matrix entrywise for two models (`rankstmt.md` 1.1, 11.4) |
| `hfac` (S1) | nc rows of [V G | V ι] factor through the coordinates of U | nc rows are functionals on F^U; honest messages lie in F^U | by construction (`rankstmt.md` section 2, definition of M) | part of Lemma U, re-derived by reviewer and audit |
| `hclaim` (S2) | claim relation lam: lam V G = 0, lam V ι = c_ext q, nonzero coefficient on a coefficient row, for ALL (ω, θ) | lam_claim with coefficient 1 on c0_6 | claim chain I5 (INHERITED); Lemma U `rs-special.md` 6.2 | "RE-DERIVED: lam_claim has coefficient 1 on c0_6 for all challenge values" (`rs-review.md` l.137); the claim chain itself inherited |
| `hF` (H_F) | outside E_ch, (R, Gr) is a requirement system for T with target r_T(U) | N = 2^16 / 2^17: **Theorem F**, system (F) (reserve [0,1024), 128 pad words, the words of K_mix, one group per other block), needs (N), (A) (in E_ch). N = 2^13: system (W) (reserve [0,1280), all words), needs (N), (A_80) | Theorem F: `r3k-rederive.md`, restated `rs-geoms.md` section 4; (W): `rs-mixer.md` section 2 | Theorem F: PROVED, re-derived by reviewer and by the audit (11.2). (W): one author, reviewed in `rs-review.md`; the degree constant 8,453 of (A_80) is a TRANSFER, not recomputed by the audit |
| `h51` (H_51) | outside E_ch, rank_U(T) >= rank_U(nc) + |β| - 1 (= +13) | **Lemma 5.1** of `r3k-rederive.md` (the 13 O_s independent modulo nc on F^U; uses (A), (B7)) | `r3k-rederive.md` (INHERITED, I2) | N = 2^16: read line by line by reviewer and audit, not redone; 30,916 model-checked by its author, the three larger sizes "by-product, not separately model-checked". N = 2^17: TRANSFER (parameters checked by the audit, not re-derived). **N = 2^13: OPEN (H51)**; via Lemma G it would cost c_T rho inside E_ch |
| `hP` (H_P) | outside E_m, the graph H(pi; R, Gr) has a saturating matching | **Theorem P**: under rule P_80 some admissible system fails with probability <= p_priv; the systems (F), (W) are admissible (kmax 128 / 96 / 29) | `rs-mixer.md` 5.1 | PROVED on paper; re-derived by the reviewer, all 16 table entries recomputed; audit: arithmetic only. Not machine-checked by this task (another task of this round may) |
| `hC` (H_C) | outside E_d (nonzero scales), rank(V G) >= rank(T G) | **Proposition C** (delta_d = 0), in the form of `cv-rank.md` section 2 | `r3k-rederive.md` (INHERITED, I2) | read, not redone; at 2^17 TRANSFER; its bad event depends on q |
| `hk` | rank_U(T) <= k | T has n - 1 generators: k = 1,437 / 1,953 / 1,343 | counting (`rankstmt.md` 1.1: n = 1,438 / 1,954 / 1,344) | recomputed by reviewer and audit; in Lean automatic with k = number of rows (`Matrix.rank_le_card_height`) |
| `hpch` | Pr[E_ch] <= p_ch | E_ch = (N), (A), (B7), (C), (D2), (D3), G_5, g': c_P rho, c_P = 28,769 / 27,089 / 18,929 / 14,069; 2^17: 41,793 / 27,093 / 20,553; 2^13: 138,893 = 13 + 3,318 + 2,738 + 44 + 132,780 (my split of the 140,249 of `rs-geoms.md` section 8 into c_ch + k + c_d) | `r3k-rederive.md` 10.2-10.4; `rs-mixer.md` 5.3; `rs-geoms.md` section 8 | 30,916: re-derived term by term; larger 2^16 sizes: by-product; 2^17: formulas, TRANSFER; 2^13: c_T from `nums.py` of rs-geoms, degree sum recomputed by reviewer |
| `hpm` | Pr[E_m] <= p | (1 + 2^-36) p_priv <= 2^-311 / 2^-310 / 2^-319; sampler vs ideal law (I4) | `rs-mixer.md` 5.1, 6.1 | float log-sums with margins, leading term exact; recomputed by reviewer and audit; I4 inherited; rule P's sampler was never run |
| `hpd` | Pr[E_d] <= p_d | 13/2^128 <= 13 rho | Proposition C (I2) | read, not redone |

Correspondence of the events: E_ch and E_m must be functions of ω only (not of the scales): true for
the challenge conditions and for the matching. The requirement system (R ω, Gr ω) may depend on ω in
any way (this is the "universal" use of Theorem P: K_mix depends on positions and challenges).

### 2.3 What the composition theorem does not cover
* The hop real experiment -> product experiment (Proposition IND, eps_coll) and Theorem RED
  (eps_int <= eps_pre + eps_CV): outside.
* "sup over q": the theorem is for one fixed q; uniformity in q is by inspection of the bound.
* Under rule P the claim "nothing else in the reduction changes" (`extend_weights` keeps
  <ext(q), G r> = 0) is a paper claim about code that does not exist yet.

---------------------------------------------------------------------------------------------------
## 3. Checks done outside Lean
* `nums.py` (exact `fractions.Fraction`): the eight values (c rho + p at p = the hypothesis bound):
  -113.1168, -113.1994, -113.6852, -114.0783, -112.5827, -113.1733, -113.5411, -110.9024; x^100 <=
  2^-t holds and fails for t + 1 in all eight cases; (c+1)^100 <= 2^(12800 - t) holds (the inequality
  Lean checks). Agrees with `rs-mixer.md` 6.4 and `rankstmt.md` 11.3 to every printed digit.
* Constant bookkeeping: 28,769 + 1,437 + 13 = 30,219 etc.; 7,469 = 13 + 3,318 + 2,738 + 44 + 1,343 + 13.

## 4. Gaps
1. Theorem P, Theorem F / (W), Lemma 5.1 / H51, Proposition C, the degree counts, Proposition IND:
   hypotheses, not checked (section 2.2).
2. Deficit form (d >= 2) and positive deficiency: not formalized.
3. p_priv not computed in Lean.
4. No Lean object models Hinoki's actual matrices; that the real T, V, G, ι have the assumed shape is
   a paper statement plus entrywise agreement of two row models with prover dumps on the pad side.
5. `NonVacuous.lean` is a trivial instance only.
6. (Added after review, `rp-review.md` repair 1.) The sibling file `PrivateReserve.lean` machine-checks
   Theorem P for an abstract model under the ideal law, but no Lean lemma derives the hypothesis `hP`
   (`IsSatMatching`) of `eps_cv_le` from "not `PrivateReserve.Bad`": the two files use different types.
   The junction is a two-line paper argument (R := the 1,280 private pads; an injective choice of
   neighbours gives the saturating matching; the pad words [64,80) of system (F) are inside R). The
   hypothesis on `p` of `headline_*` is met by `PrivateReserve.table_*` times the sampler factor
   (1 + 2^-36), a paper remark.
7. (Added after `rp-ks13.md`.) `headline_3692` is arithmetic for a figure whose hypothesis H51 is false
   on explicit position sets at N = 2^13; it is not a bound on eps_CV for key-switch authorization.
