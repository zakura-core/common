# rp-review: adversarial review of the six rule-P notes (leanhall, leanrank, impl, hybrid, system, ks13)

Reviewer line of the round "formally prove the mixer rule change, and tell me its impacts on the rest of
the system". Rule P_80: `PAD_WORDS` = 3,072 and in `Layout::visit` the candidate list of final lane lam is
{pad in [1280, 3072) : pad mod final_lanes != lam}. Everything of mine is under
`R = /tmp/claude-0/s/819529963963/scratchpad/rp/review/` (section 9). I modified nothing under
`/home/user/common` (no source, no Lean, no doc), committed nothing. The rule is still NOT in the crate
(`compact_mask.rs` l.18: `PAD_WORDS = 2048`, stock candidate list).

Status words: MACHINE-CHECKED (Lean, rebuilt by me), RE-DERIVED (paper, by me), RECOMPUTED (own code),
RUN (own run, log named), READ (read, not re-derived), INHERITED (not examined by me), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

No claimed theorem of the six notes was found wrong. Nothing in the Lean files is vacuous or mis-stated,
but neither Lean file is about Hinoki's code or matrices: they are an abstract matching bound and an
abstract composition, and three bridges between them and the crate are paper only (section 1.3).
The implemented diff realises exactly the rule the proofs assume (exact comparison, 27 layouts x seeds,
0 mismatches, section 2). All certificates and headline numbers were reproduced with my own code
(sections 3, 4). Five repairs (section 8), one new finding about leaks (section 7), one about the
`Policy::new` guard (section 6).

What the user gets, stated exactly:
* "The mixer rule change is formally proved" is TRUE only for this: under the ideal per-lane law of rule
  P_80, the Hall/matching failure probability is at most 2^-310 (2^-311 at N = 2^16, 2^-319 at N = 2^13).
  That statement is machine-checked for an abstract model, and I checked by exact comparison that the
  patched `visit` realises the model's candidate lists and selection.
* eps_CV <= 2^-113.11 .. 2^-114.07 (N = 2^16) and 2^-112.58 .. 2^-113.54 (N = 2^17) is a paper theorem
  whose logical skeleton is machine-checked and whose algebraic inputs (Theorem F, Lemma 5.1,
  Proposition C, Proposition IND, the degree constants) are paper proofs of earlier rounds.
* For N = 2^13 (key-switch authorization, the hardware-wallet circuit) there is NO eps_CV bound under
  rule P. The conditional figure holds per position pair satisfying a predicate (H51(pos) <=> W51(pos))
  that is false on explicit position sets; nothing bounds the probability of those sets.

---------------------------------------------------------------------------------------------------
## 1. (i) The Lean files

### 1.1 Build and hygiene (RUN)

* `lake build` in `/home/user/common/crates/hinoki/formal`: "Build completed successfully (6727 jobs)",
  exit 0 (`R/lake.log`; cached). Forced re-elaboration from source of both new files with
  `lake env lean HinokiZK/RuleP.lean` (3 s) and `lake env lean HinokiZK/PrivateReserve.lean` (38 s): exit 0,
  no error (`R/recheck_rulep.log`, `R/recheck_pr.log`).
* grep for `sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|opaque|csimp` in both files: the
  only hits are two comment lines saying they are not used.
* `#print axioms` (own file `R/Ax.lean`) on `theoremP`, `theoremP_P80_310/311/319`, `table_114581`,
  `table_3692`, `fyPick_candList_reserve`, `lead_le_pPriv`, `bad_nonvacuous`, `eps_cv_le`, `eps_cv_le_rho`,
  `lemma2_transversal`, `lemma2_minor`, `matching_card_rank_lt_le`, `lemmaU`, `rowCV_imp_CV`:
  `[propext, Classical.choice, Quot.sound]` in every case; `candList_length_P80`: no axioms.
* `git status`: only `HinokiZK.lean` modified (two import lines), the two new files untracked.

### 1.2 What the statements say (READ, every headline statement)

`PrivateReserve.theoremP`. For finite types PW (non-reserved pad words), B (mixed blocks), any candidate
sets `cand : Lane -> Finset (PW x Fin 16)` with Lane = Fin 8 x Fin 16, any CAND > 0 with
CAND <= |cand lam| for all lam, any kmax: #{mixers with Bad} / #{mixers} <= pPriv(|PW|, |B|, kmax, CAND),
a mixer being one injection B -> cand(lam) per lane, Bad meaning "some finite family of groups (pad
words, mixed words in at most kmax blocks, blocks containing none of those words) has no injective choice
of a neighbouring pad". This is Theorem P of `rs-mixer.md` 5.1 for the ideal law. Verdict: CORRECT, says
what the note claims. Checks I made on the statement:
* Not vacuous: the hypotheses are satisfiable for the real parameters (PW = 112 words, 1,792 pads,
  1,778 per lane), `Bad` is satisfiable (`bad_nonvacuous`), and the bound is far below 1.
* Degenerate case: if B has more elements than a candidate set there are no mixers and the left side is
  0/0 = 0; the statement is then true and empty. Not relevant for the pinned sizes (B <= 896 < 1,778).
* `pPriv` is the paper's sum term by term (index ranges enforced by vanishing binomials; I compared the
  definition with the formula and with my own evaluation, section 3).
* The model has exactly 128 final lanes. Layouts with 256 final lanes (the crate's 8,192-word tests with
  `final_lanes: 256`) are outside the theorem. All eight pinned circuits have 128.

`theoremP_P80_310 / 311 / 319`: the same with |PW| = 112, >= 1,778 candidates, and (|B| <= 896, kmax <= 96),
(|B| <= 487, kmax <= 128), (|B| <= 29, kmax <= 96): bound 2^-310, 2^-311, 2^-319. CORRECT.

`fyPick_candList_reserve`, `candList_length_P80`: for an abstract partial Fisher-Yates over
`(R..P).filter(p % lanes != lane)` every output p has R <= p < P and p % lanes != lane; for (1280, 3072,
128) each list has 1,778 elements. CORRECT, and WEAKER than "the code samples a uniform injection":
distinctness and uniformity of the outputs are not stated (they are the hypothesis "Mixer = injections,
uniform law"). The note says so.

`RuleP.eps_cv_le`, `eps_cv_le_rho`: abstract finite experiment; omega has an arbitrary sub-probability law,
the scales are uniform on (F \ {0})^sigma independently; from hypotheses hfac, hclaim, H_F, H_51, H_P,
H_C, hk and three probability bounds: Pr[rank(V G) + 1 != rank_U(nc) + |beta| or row-(CV) fails]
<= p_ch + p_m + k/(|F| - 1) + p_d. CORRECT as stated; every Hinoki-specific fact is a hypothesis. The
hypotheses are the right ones: I matched each to the chain of `rankstmt.md` section 3 (H_F = Theorem F
with target rank r_T(U); H_51 = Lemma 5.1; H_P = Theorem P; H_C = Proposition C; hk = rank_U(T) <= n - 1).

`RuleP.headline_*`: pure arithmetic: for p below 2^-311 / 2^-310 / 2^-319, c rho + p <= 2^(-t/100) for the
eight (c, t). CORRECT; the constants c are inputs.

### 1.3 The three bridges that are NOT machine-checked (my finding; none is a defect of a proof)

B1. Code -> model. That the patched `visit` draws, per final lane, an injection of the lane's positions
    into the 1,778-element candidate list, uniformly up to the sampler bias. Evidence: section 2 (exact
    equality of the selection with my own implementation; per-lane injectivity; no pad below 1,280).
    The law (uniformity) is the standard Fisher-Yates argument; RE-DERIVED on paper, not in Lean.
B2. `PrivateReserve.Bad` -> `RuleP.IsSatMatching`. The two files use different types (PW x Fin 16 and
    B x Lane against n and sigma) and no Lean lemma connects "not Bad" to "exists c, IsSatMatching".
    RE-DERIVED on paper: take R := all 1,280 private pads, Gr := the 112 selectable pad words, the words
    of K_mix, the other mixed blocks. An injective choice f(g) in nbr(g) gives c(g) := a coordinate of g
    whose pad is f(g); the representatives are distinct selectable pads, hence outside R. The pad words
    [64,80) of system (F) are inside R with all lanes, which only enlarges Sigma*. This step is two
    lines but it is the junction of the two files and it is paper.
B3. Real sampler and seed. The factor (1 + 2^-36) and "the seed's XOF stream is uniform" are outside both
    files. RECOMPUTED: 128 * 896 draws, at most 1,778 remaining: exp(114,688 * 1,778 / 2^64) = 1 + 2^-36.40;
    for N = 2^13: 1 + 2^-41.35. Hence (1 + 2^-36) * 2^-310.051 < 2^-310, (1 + 2^-36) * 2^-311.810 < 2^-311,
    (1 + 2^-41) * 2^-319.956 < 2^-319: the hypotheses `p <= 1/2^310` etc. of `headline_*` are met by
    `table_*` plus this paper remark.

---------------------------------------------------------------------------------------------------
## 2. (ii) Does the implemented diff realise the rule the proofs assume?

Diff: `/tmp/claude-0/s/819529963963/scratchpad/rp/impl/rule_p80.diff`. READ in full:
`available.extend((RESERVE_WORDS..PAD_WORDS).filter(|i| i % self.final_lanes != lane))` with
`RESERVE_WORDS = 1280`, `PAD_WORDS = 3072`; the partial Fisher-Yates loop, the stream and the scales are
untouched; `Policy::new` uses `selectable_pads_per_lane = 1792 - ceil(1792 / final_lanes)` (1,778 / 1,785).
`mask` and `extend_weights` both go through the one `visit`. This is the candidate list of Theorem P.

Exact comparison (RUN, own code):
* Fresh copy of the repository (`git archive HEAD`) in `R/ws`, diff applied with `patch -p1` (applies
  cleanly), plus one test of mine that writes every (position, pad, scale) of `visit` to a file.
* `R/mixmodel.py`: my own implementation of the rule from the specification: own BLAKE2s compression
  (checked against `hashlib`), BLAKE2Xs stream, domain string, per-lane partial Fisher-Yates over
  [1280, 3072) minus the lane's residue class, scale rejection of zero.
* 9 layouts (the eight pinned data sizes with 128 final lanes, one 8,192-word layout with 256 final
  lanes) x 3 seeds = 27 cases, 1,463,424 triples in all: **0 mismatches** in position, pad and scale
  (`R/mixmodel.log`). Minimum selected pad 1,280 or 1,281. Control: my model with reserve 0 disagrees with
  the patched code on 3,697 of 3,712 and 5,089 of 5,120 entries, so the comparison discriminates.
* `cargo test -p zakura-hinoki --release` on that tree with the repository's fixtures: 207 passed,
  6 failed, 1 ignored (`R/cargo_all.log`); all six failures are `key.verify` of a stored proof. This
  reproduces the impl note's count (their 212 + my one extra test - 6).
* The repository's `private_reserve_rule.diff` does not apply ("malformed patch at line 22"): confirmed.

Layout check. `Policy::new` refuses when ceil(data / final_lanes) > 1,778 (128 lanes). The number of mixed
blocks equals ceil(data / 128) (N is a multiple of 128), so `visit` never runs out of candidates for an
accepted policy. Verdict on "the diff realises the rule": CORRECT.
What the guard does NOT check: section 6.

---------------------------------------------------------------------------------------------------
## 3. (iii) Theorem P and the corollaries, re-derived and recomputed

Theorem P, RE-DERIVED. Minimal Hall violator S: |N(S)| = |S| - 1 and every pad of N(S) has two neighbours
in S. With i pad words, j mixed words, h blocks: T = N(S) contains the 16 i own pads, tau = i + j + h - 1,
sum of neighbourhood sizes >= 2 tau gives 16 i + E >= 2 tau with E = 16 j + 128 h; the E coordinates are
distinct because H avoids the blocks of J; per lane a uniform injection into >= CAND candidates of which
<= tau lie in T; lanes independent; counting C(112, i) C(8 NMB, j) C(NMB - ceil(j/8), h)
C(1792 - 16 i, tau - 16 i). No gap found. It needs every mixed coordinate to be an edge, which is exactly
what the rule provides.

RECOMPUTED (`R/ppriv.py`, float log-sum over the full index set, exact rational leading term;
`R/ppriv.log`), rw = 80: log2 p_priv = -319.95618, -313.82893, -313.51295, -312.33568, -311.81073,
-311.50195, -310.42570, -310.05140 for the eight rows; rw = 64: -325.92818 .. -316.02340. The largest term
is (i, j, h) = (0, 2, 0) in every row. Agreement with `table_*` (Lean) and with the notes to the digits.

Findings on Theorem P:
* leanhall finding 1 CONFIRMED: six printed entries of the rw = 80 column of `rs-mixer.md` 5.1 are
  round-to-nearest and exceed the true value in the fourth decimal (e.g. -313.82893 printed as -313.829).
  No downstream number uses them at that precision.
* leanhall finding 4 CONFIRMED and sharpened: the sum is small only while the number of groups stays
  below the lane capacity, 112 + 8 kmax + (NMB - kmax) - 1 < 1,778. My evaluation gives log2 p_priv > 0
  (the bound is void) for (NMB, kmax) = (896, 128), (896, 896), (487, 487) and (1000, 96). So "kmax <= 96"
  at N = 2^17 is a real restriction, and the Lean bound `pPriv_le_310` stops at NMB = 896.

Corollaries, RECOMPUTED as exact rationals (`R/nums.py`, `R/nums.log`):
* c_P = 13 + deg(A) + 60 (kb + kappa - 1) + 74 with deg(A) = 62 * 121 = 7,502 (N = 2^16), 63 * 122 = 7,686
  (2^17): 28,769 / 27,089 / 18,929 / 14,069 and 41,793 / 27,093 / 20,553. Agree.
* (c_P + 1,437 + 13) rho + (1 + 2^-36) 2^-311.8 = 2^-113.1168 / -113.1994 / -113.6852 / -114.0783.
* (c_P + 1,953 + 13) rho + 2^-310 = 2^-112.5827 / -113.1733 / -113.5411.
* N = 2^13: 140,249 rho + 2^-319 = 2^-110.9024 (under H51(pos)); 16,791 rho + 2^-319 = 2^-113.9646
  (under W51(pos), Theorem KS13).
Corollary P16, RE-DERIVED at the level of the chain: system (F) has its reserve (words [0,64)) inside the
private region; the groups are an admissible family with kmax >= 84; Theorem F gives the requirement
property; B2 gives the transversal; Lemma 1 (a) with d = 1 costs k rho, k <= n - 1 = 1,437. CORRECT modulo
the INHERITED items (section 8.2). Corollary P17: same chain, TRANSFER qualifier unchanged (nobody
re-derived Lemma 5.1 and Proposition C for the sample counts [6,6,6,6,6,5,5]; I did not either).

---------------------------------------------------------------------------------------------------
## 4. (iv) Hybrid tier-1 numbers under the rule

RECOMPUTED (`R/nums.py`): worst circuit (IronwoodJoinSplit<5>, 69,332 words, N = 2^17): c_P rho =
2^-112.649; Pr[E_0] <= c_P rho + (1 + 2^-36) p_1^P + Q_11 = 2^-112.649; the bound is the same up to
d_x <= 10 and becomes Q_1 = 2^-98.05 at d_x <= 11. 30,916: 2^-113.188, Q_1 = 2^-99.48. 114,581: 2^-113.673.
N = 2^13: c_K = 7 + 79 * 107 + 18 + 9 = 8,487, c_K rho = 2^-114.949, Pr[E_0] <= 2^-114.949 up to d_x <= 8,
2^-104.53 at d_x <= 9. p_1^KS as an exact rational: 2^-319.956183, equal to its leading term
C(232, 2) * 1792 / 1778^32 to six decimals. All agree with `rp-hybrid.md`.

Checks of the argument:
* Theorem U_P for t = 1 is the sum pPriv with kmax = kappa; pPriv is monotone in kmax (non-negative
  terms; `bound_mono` in Lean). So for the seven pinned circuits p_1^P <= 2^-310 (2^-311 at N = 2^16) and
  p_1^KS <= 2^-319 are covered by the MACHINE-CHECKED `pPriv_le_310 / 311 / 319`. The hybrid note's own
  figure "<= 2^-307" (integer certificate) is weaker than what Lean now gives. REPAIR 4.
* The data-size-free statement at N = 2^17 (up to B = 1,000 mixed blocks) is NOT covered by Lean
  (NMB <= 896 there) and rests on the hybrid author's float sum 2^-309.7 alone.
* Theorem KS_P with A0 = [0,80): I re-read Steps 4 and 5 of `r3k-circuits.md` 5.3. Step 4 uses (A) on the
  words a < 80 and that all 16 lanes of those words are in Sigma*: holds. Step 5 case (ii) needs the
  evaluation vectors at <= 59 distinct points to be independent on the reserve prefix: holds for 80 >= 59
  words. Only the refinement "dim Lam_x = 1 outside E_D(x)" needs an 81st word, as the note says. CORRECT.
  Zero slack: 1,280 = 16 * nu for this profile.
* Theorem KS_P does not use H51: CORRECT (it is a statement about unopened rows through T'', not about
  the 13 coefficient directions). It is a tier-1 statement of the hybrid, not an eps_CV bound.
Verdict: CORRECT. Everything in the hybrid line is paper, one author, and inherits Proposition IND and
the challenge-side lemmas.

---------------------------------------------------------------------------------------------------
## 5. (v) The ks13 line, attacked

Reproduction (RUN). I compiled `ks13.c` myself (`R/ks/ks13r`) and re-ran the fixed failing pair 934:
"targets=7 rank+=6 ... W51 FAILS at this point", as claimed.

Adversarial grid of mine (`R/ks/grid.sh`, `R/ks/grid.log`; 1,222 word-level instances): position sets with
much HIGHER honest probability than the failing family, chosen to find a failing family above 2^-105:
* all 58 level-0 positions below 2^9, 2^10, 2^11, 2^12 (probability 2^-236.55, 2^-176.08, 2^-116.88,
  2^-58.29) against twelve level-1 families;
* uniform level-0 positions against all 33 level-1 positions below 2^5 .. 2^12, [0,32), [16,32), [32,64),
  the lowest and the highest 33;
* 30 to 57 level-0 positions in [0,256), [0,128), [0,64), or 32 in [0,32) plus more in [0,256), against
  eight level-1 families;
* affine subspaces, cosets [256,512), [4096,4352), [7936,8192), multiples of 32 and 64.
Result: 1,217 certified, 5 not certified. All 5 are in the family the note describes (56 or 57 level-0
positions below 128 with [16,32) inside the level-1 set). No new failing family; in particular W51 was
certified for every instance with all level-0 positions below 2^9 .. 2^12 or all level-1 positions in a
small range. This is evidence for those 1,217 instances only; it does not bound Pr_positions[not W51].

Probabilities RECOMPUTED (exact hypergeometric tails, `R/nums.py`): Pr[>= 56 of 58 below 256] = 2^-278.49;
Pr[>= 16 of 33 level-1 below 32] = 2^-104.49; product 2^-382.98; Pr[>= 56 of 58 below 128] = 2^-345.67. Agree.

"The rank statement survives on the failing sets" extended (RUN): on one of MY failing instances
(seed 7003220, 57 level-0 positions below 128, level-1 set containing [16,32)): rank_U(nc) = 1,280,
rank_U(V_0) = 1,293 = +13 (`R/ks/vfull_7003220.log`); and on a second one (seed 7002900, 56 below 128):
rank_U(nc) = 1,281, rank_U(V_0) = 1,294 = +13 (`R/ks/vfull_7002900.log`). Four instances in all now (two of
the author, two of mine), q = 0, on U.

Step-by-step reading of the proofs:
* (A_80) degree 79 * 107 = 8,453 and 79 * 42 = 3,318 after substitution: RECOMPUTED, agree.
* Lemma F2: dim S_other <= 53 + 264 + 58 + 7 + 30 + 5 + 1 - 33 = 385 < 424; the entries X_(2a)(z) have
  distinct degrees 2a <= 1,022; the point occurs only in its own rows. CORRECT.
* Proposition RED (H51 <=> W51 <=> W5): the directions are as stated; the "not W51 => not H51" direction
  uses the converse part of Lemma S1' (lifting). READ, no gap found; not re-derived line by line.
* Degree c_W: 7 * 511 + 10 * 255 + 10 * 128 + 10 * 65 + 53 * 3 + 2 * 1,022 + 2 * 510 + 3 * 255 = 12,045. RECOMPUTED.
* Theorem KS13: constants 13 + 3,318 + 15 + 12,045 + 44 + 1,343 + 13 = 16,791; 44 = (D2) 15 + (D3) 18 +
  D_s 9 + 2 is what Proposition C needs (`r3k-rederive.md` l.366); the 13 conditions (C) of Lemma 5.1 are
  replaced by (C_lo) and the W51 minor. A nonzero minor of [S_w; targets] of size (generic rank of S_w) + 7
  at the actual challenges gives independence of the targets modulo S_w at that point. CORRECT as a
  CONDITIONAL statement per position pair.
Verdict: CORRECT. The line's negative result stands: no unconditional theorem at N = 2^13.
Dependence I could not remove: the word-level model is the author's code (validated by the author against
four prover dumps); I recompiled and re-ran it, I did not write a second implementation of the rows.

---------------------------------------------------------------------------------------------------
## 6. (vi) Impacts the system line missed or understated

M1. **The `Policy::new` guard of the diff does not enforce the preconditions of the proofs.** It checks
    only "mixed blocks <= 1,778". The proofs need, in addition:
    (a) 16 nu <= 1,280, nu = (level-0 queries) + 2 + s_0 + s_1 + s_2 + s_3. nu = 63 / 64 / 80 for the three
        pinned profiles: zero slack at the 4-7~12-11 profile. Any policy with nu > 80 (more level-0
        queries or DEEP points) is accepted by the guard and is outside Corollary P13 / Theorem KS_P.
    (b) (number of groups) <= 1,792: 112 + 8 kappa + (B - kappa) for system (F), 112 + 8 B for system (W).
        The system line found the N = 2^18 case; the general statement is this inequality.
    (c) at the 6-8~14-10 profile, B >= kappa = 84 mixed blocks for (B7) / Lemma 5.1. A circuit with fewer
        than 10,752 data words at this profile is accepted and has no eps_CV statement.
    None of this is a defect for the eight pinned circuits. It means "rule P" is analysed for those eight
    Policies only, and `RESERVE_WORDS = 1280` is a constant tied to them. Recommendation, not a proof:
    refuse in `Policy::new` what the analysis does not cover, or document the covered set next to the
    constant.
M2. **Capacity relative to the repository as it is (2,048 pads).** The rule comes with 3,072 pads. The
    system line compares with stock-3072 and finds no change for N <= 2^17; against the repository the
    largest data size per N drops by 1,024 words (`mod.rs` l.90). The payment first-key circuit has
    62,280 + 3,072 = 65,352 of 65,536: 184 words of room before N doubles. The diff already moves two
    test thresholds for this reason (30,000 -> 29,000 words; 1,725,824 -> 1,594,752 bits). Not caused by
    the rule itself; it is part of what shipping it means.
M3. Soundness. I re-read the path: `prepare_message` draws the seed, the seed is absorbed with the root
    (`mod.rs` l.37, l.256) before the opening challenges; `extend_weights` is linear for every seed. Under
    the rule the coordinates [0,1280) get weight 0 for every q, so the first 1,280 message words are
    unconstrained by the opening. That is harmless: the data D = U_seed(m) does not depend on unselected
    pads, exactly as for pads that happen to be unselected under the stock rule. The system line's
    "unchanged" is CORRECT relative to the crate's existing analysis; nobody re-proved soundness.
M4. Device path: only `compact_mask.rs` and `mod.rs` contain the candidate list (grep over the crates); the
    low-memory prover has no second copy. Nothing found. No run on a device (as the impl note says).
Nothing else found that gets worse. The system line's numbers that I recomputed agree: 1,778 / 1,785
candidates, mean pad load 114,688 / 1,792 = 64.0, lane fill 896 / 1,778 = 0.504, N = 2^18 limit
1,778 * 128 = 227,584 against 259,072; group counts at (2,048, 1,280) with kappa = 92 (934 for 30,916).

---------------------------------------------------------------------------------------------------
## 7. (vii) Leaks and (CV) failures under rule P with generic challenges

Honest instances (RUN, my compile `R/forced/rf3` of the impl line's exact model, fresh seeds, reserve
1,280, ideal rule-P law, uniform positions and challenges): 30 at N = 2^13 and 12 at N = 2^16 / 2^17
(30,916, 62,280, 69,332, 114,581, 3 each): rank on pads = n - k*, leak dimension 0, (CV)(q = 0) holds in
all 42 (`R/forced/honest.log`). Evidence for 42 instances.

Forced pad collapses (RUN, `R/forced/shapes13.log`, `shapesW.log`, `shapes1617.log`; one mode added by me
to a scratch copy of the model, `rf3.c`):

| shape at N = 2^13, 3,692 words, rule P | result (2 seeds each) |
|---|---|
| b whole blocks on c pads: (7,8), (8,9), (9,12), (10,12), (12,16), (20,30) | leak 4, 11, 16, 24, 36, 86 |
| (6,7) | holds |
| j words, at most c per level-1 lane group, on c pads: (52,7), (56,8), (59,8) | leak 1, 4, 7 |
| (51,7), (50,7), (49,7), (47,6), (39,5) | holds |
| 8 words of one block on 2 pads; 29 words of one lane group on 30 pads | holds |

All 13 leaking and 8 holding fully instantiated shapes fit one rule: **leak dimension =
max(0, j - 44 - c)** for j mixed words whose coordinates all lie on c pads (a fit to these runs, not a
theorem; 44 = 50 - 6, k* minus the dimension of the part of the annihilator carried by the pad blocks).

NEW FINDING. The impl note's TB(7,8) (7 whole blocks on 8 pads) is not the cheapest pad-collapse leak
under rule P. **W(52,7): 52 mixed words in distinct blocks, at most 7 per level-1 lane group, with all
832 coordinates on 7 pads, leaks one dimension** with generic challenges and generic positions
(2 of 2 seeds; 51 words on 7 pads holds). Honest probabilities (exact per-lane injection probabilities,
`R/nums.py`):
* W(52,7): one fixed configuration 2^-7485.1; crude union over my balanced sub-family <= 2^-7262.9.
* TB(7,8): one fixed configuration 2^-7736.8; union over all C(29,7) C(1792,8) configurations
  <= 2^-7645.1. (The impl note's 2^-6894 is a valid but loose bound: it uses (8/1778)^896 instead of the
  falling factorials of an injection.)
Both events are Hall violators inside the event bounded by Theorem P (2^-319.956), so they contradict
nothing; they show that the 2^-320 union bound is loose by thousands of bits against the known leaks.

N = 2^16 and 2^17 (30,916, 62,280, 114,581): b whole blocks on b + 1 pads for b = 8, 16, 27, 28, 29, 30, 40,
80: no leak, rank correct, in all 24 runs. I found no generic-challenge leak at these geometries under
the rule.

No leak that is not a pad collapse was found. Position-special sets: on the four failing sets of
section 5 the rank on U is still rank_U(nc) + 13. What is NOT excluded by anything: a position-dependent
(CV) failure at N = 2^13 on sets where W51 fails; none was observed.

Honest probability of the cheapest (CV) failure known under rule P_80 with generic challenges:
N = 2^13: at most 2^-7262 (W(52,7) sub-family; the full family of 52-word collapses was not enumerated);
N = 2^16, 2^17: none known.

---------------------------------------------------------------------------------------------------
## 8. Verdicts, repairs, and the composed statement

### 8.1 Verdict per claim

| note | claim | verdict |
|---|---|---|
| leanhall | `theoremP` = Theorem P for the abstract model, ideal law | CORRECT (machine-checked; rebuilt) |
| leanhall | numerics 2^-310 / 2^-311 / 2^-319 and eight table rows | CORRECT (machine-checked; recomputed) |
| leanhall | six printed table entries of rs-mixer 5.1 are not upper bounds | CORRECT (confirmed) |
| leanhall | N = 2^17 rows need kmax <= 96 | CORRECT; sharpened in section 3 |
| leanhall | `fyPick` models `visit` | CORRECT WITH REPAIR 1 (range only; bridges B1-B3 are paper) |
| leanrank | Lemma 2 (deficiency 0), Lemma 1 (a) (d = 1), Lemma U, row-(CV) => (CV) | CORRECT (machine-checked, abstract) |
| leanrank | `eps_cv_le` composition | CORRECT (abstract; all Hinoki facts are hypotheses) |
| leanrank | headline arithmetic | CORRECT; REPAIR 1 for how its hypothesis on p is met |
| impl | diff realises rule P_80; 6 fixture failures; repository patch malformed | CORRECT (reproduced) |
| impl | all eight circuits prove and verify; cost; key digests unchanged | not re-run by me (READ) |
| impl | TB(7,8) leaks under both rules, 6 on 7 holds | CORRECT (reproduced) |
| impl | TB probability 2^-6894 under rule P | CORRECT WITH REPAIR 2 (loose; and TB is not the cheapest) |
| hybrid | Theorems U_P, G_P, KS_P, the eight tier-1 numbers | CORRECT (recomputed; chain read); REPAIR 4 |
| hybrid | KS_P needs no H51; zero slack at 80 reserved words | CORRECT |
| hybrid | tier 2 (Lemma K_P, Delta_rel unchanged) | not reviewed beyond reading |
| system | completeness, soundness unchanged; support inclusion; capacity; N = 2^18 | CORRECT; REPAIR 5 (guard), M2 |
| system | malicious-verifier variants, (2048, 1280) grid | not re-run by me |
| ks13 | H51 false on explicit sets; H51 <=> W51 <=> W5; Lemma F2 | CORRECT (reproduced; read) |
| ks13 | Theorem KS13: 2^-113.96 per position pair with W51(pos) | CORRECT as conditional |
| ks13 | no unconditional bound at N = 2^13 | CORRECT |

No claim is WRONG.

### 8.2 Repairs

1. State the Lean split with its bridges. "Theorem P is machine-checked" must read: machine-checked for
   an abstract model under the ideal law; that the patched `visit` realises the model (B1), that "not
   Bad" yields the saturating matching used by `eps_cv_le` (B2), and the sampler factor (B3) are paper.
   The hypothesis `p <= 1/2^310` (311, 319) of `headline_*` is met by `table_114581` (`table_62280`,
   `table_3692`) times (1 + 2^-36); that product is a paper remark.
2. `rp-impl.md` section on TB: replace "2^-6894" by "at most 2^-7645 (exact injection probabilities)" and
   add that W(52,7) is cheaper in coordinates and leaks one dimension (at most 2^-7262 for the balanced
   sub-family); the empirical rule is leak = max(0, j - 44 - c).
3. `rs-mixer.md` 5.1, rw = 80 column: print -313.828, -313.512, -312.335, -311.810, -311.501, -310.425 or
   mark the column as rounded to nearest.
4. `rp-hybrid.md` 3.3: for the seven pinned circuits and circuit 8 cite the machine-checked bounds
   (2^-310, 2^-311, 2^-319) instead of the integer certificate 2^-307; keep 2^-307 / the float value only
   for the B = 1,000 statement, which Lean does not cover.
5. `rp-system.md` item 7 and the diff: the guard "blocks <= 1,778" is necessary for `visit`, not sufficient
   for the analysis; add the conditions (a), (b), (c) of M1 as documentation or as checks.
6. `rankstmt.md` section 0 table, row key-switch authorization, column RULE CHANGE: replace
   "2^-110.90 under H51" by "no bound; per position pair with W51(pos): 2^-113.96 (2^-110.90 by the
   older route); W51 is false on explicit sets of probability at most 2^-278.49 each family found;
   Pr_positions[not W51] unbounded". And 3.5: "H51 is OPEN for every position set" is false as a target.

### 8.3 The composed statement per pinned circuit, rule P_80, 3,072 pads

Experiment: product experiment of Proposition IND (one honest proof, honest verifier); eps_CV = sup over
q of Pr[(CV)(q) fails]; every bound is "for every pair of position sets and every fixed q".

| circuit | N | data | eps_CV bound I stand behind | status |
|---|---|---|---|---|
| IronwoodJoinSplit<2> recovery | 2^16 | 30,916 | 30,219 rho + (1+2^-36) p_priv <= 2^-113.11 | paper theorem, skeleton machine-checked |
| OrchardRecovery | 2^16 | 34,525 | 28,539 rho + .. <= 2^-113.19 | same |
| SaplingRecovery | 2^16 | 51,931 | 20,379 rho + .. <= 2^-113.68 | same |
| payment, first key | 2^16 | 62,280 | 15,519 rho + .. <= 2^-114.07 | same |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | 43,759 rho + .. <= 2^-112.58 | same, plus TRANSFER |
| payment, second key | 2^17 | 100,656 | 29,059 rho + .. <= 2^-113.17 | same, plus TRANSFER |
| key-switch validity | 2^17 | 114,581 | 22,519 rho + .. <= 2^-113.54 | same, plus TRANSFER |
| key-switch authorization | 2^13 | 3,692 | **none**. Per position pair with W51(pos): 16,791 rho + 2^-319.9 = 2^-113.96 | CONDITIONAL; Pr_positions[not W51] OPEN |

MACHINE-CHECKED (Lean, no sorry, standard axioms only; rebuilt by me):
* the matching term: fraction of bad mixers <= 2^-311 (N = 2^16), 2^-310 (2^17), 2^-319 (2^13), for the
  abstract model under the ideal law (`theoremP_P80_*`); the eight table values;
* matching => full-rank transversal (deficiency 0) => at most k (|F|-1)^(|sigma|-1) bad scale vectors;
* Lemma U and row-(CV) => (CV);
* the union bound / Fubini composition from named hypotheses; the arithmetic of the eight numbers.
PAPER, examined in this review (RE-DERIVED or RECOMPUTED or RUN):
* the patched code realises the model (27 exact comparisons; reading of the diff);
* bridges B2, B3; the sampler factor; the constants c_P, 1,437 / 1,953 / 1,343, 16,791 and all sums;
* that the groups of systems (F) and (W) are admissible families with reserve inside the private region.
PAPER, earlier rounds, READ but not re-derived by me:
* Theorem F / system (F) and (W) (the requirement property); Lemma S1', Lemma F2, Proposition RED and
  Theorem KS13 of the ks13 line (one author).
INHERITED, not examined by me:
* Proposition IND (ideal-hash model; real experiment vs product experiment, adds eps_coll);
* Lemma 5.1 of `r3k-rederive.md` (proved for N = 2^16; TRANSFER at 2^17; FALSE as a for-every-position
  statement at 2^13); Proposition C and its conditions; Theorem R+ as applied to Hinoki's T (scale-free);
  the claim chain (I5); the row model of the opening and its degree counts.
OPEN: eps_CV at N = 2^13; a bound on Pr_positions[not W51(pos)]; a proof device that keeps the "rest"
terms of Proposition C. NOT DONE by anyone: the rule in the crate; a Lean statement about Hinoki's actual
matrices; a run on a device.

---------------------------------------------------------------------------------------------------
## 9. Files (`/tmp/claude-0/s/819529963963/scratchpad/rp/review/`)

| file | content |
|---|---|
| `lake.log`, `recheck_rulep.log`, `recheck_pr.log`, `Ax.lean` | Lean build, re-elaboration, axioms |
| `ws/` | fresh repository copy + `rule_p80.diff` + my dump test (scratch only) |
| `visits/`, `mixmodel.py`, `mixmodel.log` | exact comparison of `visit` with my own model of the rule |
| `cargo_cm.log`, `cargo_all.log` | hinoki tests on that tree |
| `ppriv.py`, `ppriv.log` | p_priv, both columns, and the stress rows |
| `nums.py`, `nums.log` | corollaries, hybrid tier-1, p_1^KS exact, position probabilities, leak probabilities |
| `ks/ks13r`, `ks/grid.sh`, `ks/grid.log`, `ks/vfull_*.log` | ks13 reproduction and my adversarial grid |
| `forced/rf3.c`, `forced/shapes13.log`, `shapesW.log`, `shapes1617.log`, `honest.log` | forced collapses and honest runs under the rule |

## 10. Limits of this review

* The exact row models (`rforceP.c`, `ks13.c`) are the other lines' code, recompiled and run by me with
  my own instances; I wrote no second implementation of the view rows. My independent code covers the
  mixer, all sums and all probabilities.
* I did not re-run the orchard / halo2_gadgets suites, the timings, the kernel transcripts, the
  malicious-verifier runs or the (2,048, 1,280) grid.
* Tier 2 of the hybrid note was read, not checked.
* The rule "leak = max(0, j - 44 - c)" is a fit to 21 forced shapes at one data size.
* Forty-two honest instances and 1,217 certified position sets say nothing at the 2^-100 level.
