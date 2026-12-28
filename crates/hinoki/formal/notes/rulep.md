# rulep: the mixer rule change P_80 ("private reserve"): what is proved, how, and what it does to the rest of the system

Consolidation of the round "formally prove the mixer rule change, and tell me its impacts on the rest of
the system". Line notes, same directory: `rp-leanhall.md` (Theorem P in Lean), `rp-leanrank.md` (the chain
matching -> rank -> (CV) in Lean), `rp-impl.md` (the rule compiled, tested, timed, attacked),
`rp-hybrid.md` (the unsalted level-0 results under the rule), `rp-system.md` (everything else),
`rp-ks13.md` (key-switch authorization, N = 2^13), and the adversarial review `rp-review.md`. Where this
note and one of those differ, this note is the corrected version; section 9 lists every repair and cut.
It continues `rankstmt.md` (section 3.4 there) and corrects it in four places (section 9).

**The rule is NOT in the crate.** `crates/hinoki/src/pcs/beep/compact_mask.rs` has `PAD_WORDS = 2048` and
the stock candidate list. Everything that was compiled or run in this round used scratch copies. Nothing
under `crates/*/src` was changed; nothing was committed.

Status words. MACHINE-CHECKED: a named Lean 4 + Mathlib theorem, no `sorry`, `admit`, `native_decide` or
new axiom, standard axioms only; it counts for exactly what its statement says. PAPER: complete written
proof in the named note; "examined" = re-derived, recomputed or re-run by the reviewer of this round.
INHERITED: paper statement of an earlier round, used as it stands. TRANSFER: an inherited statement
written for N = 2^16 and used at N = 2^17 with only its parameter-dependent inputs re-derived.
CONDITIONAL: holds under a named hypothesis that is not proved. MEASURED: exact computation on finitely
many instances; evidence for those instances only. OPEN: neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

Negative part first.

1. **"The rule change is formally proved" is true only in this sense.** The combinatorial heart of the
   rule, Theorem P (under the ideal per-lane law of rule P_80 every admissible family of pad words, mixed
   words and mixed blocks has a saturating matching into the selectable pads, except with probability
   2^-310, 2^-311 at N = 2^16, 2^-319 at N = 2^13), is MACHINE-CHECKED for an abstract model. So is the
   logical skeleton that turns a matching into the rank statement and into (CV), from named hypotheses.
   **No Lean statement is about Hinoki's code or Hinoki's matrices.** Three bridges between the Lean files
   and the crate are paper only (section 3.2), and the algebraic inputs of the chain (Theorem F, Lemma
   5.1, Proposition C, Proposition IND, the degree counts) are paper proofs of earlier rounds.
2. **Seven circuits: a paper theorem with a machine-checked skeleton.** eps_CV <= 2^-113.11 .. 2^-114.07
   (N = 2^16) and 2^-112.58 .. 2^-113.54 (N = 2^17; TRANSFER of two inherited lemmas that nobody
   re-derived for that geometry).
3. **Key-switch authorization (N = 2^13, the hardware-wallet circuit): NO bound on eps_CV under the
   rule.** The earlier figure "2^-110.90 under H51" is withdrawn as a statement about eps_CV: H51 (Lemma
   5.1 at that geometry) is FALSE for explicit position sets. What holds is a per-position-pair
   statement, 2^-113.96 for every pair of position sets satisfying a public predicate W51(pos); nothing
   bounds the probability that honest positions violate W51. The prover-side check stays necessary for
   this circuit.
4. **The rule was implemented and run only on scratch copies**, never on a device, and it changes every
   proof while leaving every key digest unchanged (a silent incompatibility unless the rule is bound into
   the frame or key digest).
5. Soundness was not re-proved; the statement is that nothing the crate's existing soundness analysis
   uses is touched (section 5).

Positive part.

* The diff `rule_p80.diff` (section 4) compiles in every feature configuration tried, passes the hinoki
  suite after 5 proof fixtures are regenerated, and all eight pinned circuits prove and verify with it.
  The patched `Layout::visit` was compared with an independent implementation of the rule written from
  the specification: 27 layout x seed cases, 1,463,424 (position, pad, scale) triples, 0 mismatches.
* The hybrid (level-0 salts removed, level-1 salts kept) keeps all its tier-1 and tier-2 numbers under
  the rule, with a much larger margin in the mixer part and a simpler proof; nothing was found that gets
  worse for it (section 5).
* No leak was found under the rule on any honest instance, and the families that leaked under the stock
  rule cannot be instantiated. The leaks known under the rule with generic challenges are pad collapses
  at N = 2^13 (c + 45 or more mixed words on c pads); the event that one occurs has honest probability
  at most 2^-6672 (union bound; corrected by the final audit, section 12, from "2^-7262", which covered
  one sub-family); none is known at N = 2^16 / 2^17 (section 6).

---------------------------------------------------------------------------------------------------
## 1. The rule, exactly

Stock (repository): `PAD_WORDS = 2048`; in `Layout::visit` the candidate list of final lane lam is
{pad in [0, PAD_WORDS) : pad mod final_lanes != lam}; per final lane a partial Fisher-Yates over that
list, driven by the public per-proof mixer seed (stream `Halo2 BEEP compact mixer v1`, 8 bytes per
selection `u64 % remaining`, 16 bytes per scale, zero scales redrawn), assigns one pad to each position
of the lane at or above `first_block`; `mask` adds scale * pad there.

Rule P_80:

    PAD_WORDS      = 3072
    RESERVE_WORDS  = 1280                                  (= 16 * 80: the pad words [0, 80))
    candidate list of final lane lam  =  { pad in [1280, 3072) : pad mod final_lanes != lam }
    Policy::new refuses a layout when  ceil(data_words / final_lanes) > S - ceil(S / final_lanes),  S = 1792

Nothing else changes: the stream, its domain string, the order of the lanes, the Fisher-Yates step, the
scales, `mask`, `extend_weights`, the frame, the key digest. Consequences read off the code:

* 1,792 selectable pads (pad words [80, 192)); every final lane has exactly 1,778 candidates with 128
  final lanes (1,785 with 256); the number of draws per lane is the number B of mixed blocks,
  B = ceil(data / 128): 29 (3,692 data words); 242, 270, 406, 487 (N = 2^16); 542, 787, 896 (N = 2^17).
* A pad below 1,280 is never selected: it masks its own message word and occurs nowhere else. The
  extended opening weights vanish on the coordinates [0, 1280) for every claim vector.
* Support inclusion: every selection the rule can output is a selection the stock rule at 3,072 pads can
  output. Every statement "for every pad selection obeying the two mixer rules" holds verbatim; only
  statements about the LAW of the selection can change.

Pinned Policies (the analysis is for these and no others): N = 2^13:
`Policy::new(13, [4,7], 13, 3, 3692, Some([12,11]))` (key-switch authorization); N = 2^16 and 2^17:
`Policy::new(15|16|17, [6,8], 18, 3, data, Some([14,10]))` with data = 30,916 / 34,525 / 51,931 / 62,280
and 69,332 / 100,656 / 114,581 (packed_log = max(argument, ceil_log2(data + PAD_WORDS))). All have 128
final lanes.

---------------------------------------------------------------------------------------------------
## 2. The theorem, per pinned circuit

Notation: F = GF(2^128), rho := 1/(2^128 - 1). V = V_q the matrix of the opening's view (n = 1,344 /
1,438 / 1,954 rows for N = 2^13 / 2^16 / 2^17), G the pad map of the mixer, nc the view rows other than the
14 fold-coefficient rows, U the pad and mixed coordinates. (CV)(q): V iota(ker q) inside V G (F^3072).
eps_CV := sup over claim vectors q of Pr[(CV)(q) fails].

**Experiment.** One honest proof, honest verifier, stock prover path, in the product experiment of
Proposition IND: the pad selection pi has the ideal law of rule P_80 (per final lane a uniform injection
of the lane's B positions into its 1,778 candidates, independent across lanes) up to the sampler factor
1 + 2^-36; the scales are independent, uniform on F \ {0}; the field challenges are independent and
uniform given the positions. Every bound is "for every pair of position sets and every fixed q".

### 2.1 Theorem (seven circuits; PAPER with MACHINE-CHECKED skeleton)

Under the hypotheses H1-H8 below,

    Pr[ rank(V_q G) != rank_U(nc) + 13 ]  <=  (c_P + k + 13) rho + (1 + 2^-36) p_priv ,

and on the complement (CV)(q) holds. c_P = 13 + deg(A) + 60 (kb + kappa - 1) + 74 with deg(A) = 7,502,
kappa = 84 (N = 2^16) and 7,686, 86 (N = 2^17), kb = first_block / 128; k = n - 1.

| circuit | N | data words | B | kb | c_P | k | c_P + k + 13 | log2 p_priv (machine-checked upper bound) | eps_CV <= | qualifier |
|---|---|---|---|---|---|---|---|---|---|---|
| IronwoodJoinSplit<2>, recovery | 2^16 | 30,916 | 242 | 270 | 28,769 | 1,437 | 30,219 | -313.828 | **2^-113.11** | - |
| OrchardRecovery | 2^16 | 34,525 | 270 | 242 | 27,089 | 1,437 | 28,539 | -313.512 | **2^-113.19** | - |
| SaplingRecovery | 2^16 | 51,931 | 406 | 106 | 18,929 | 1,437 | 20,379 | -312.335 | **2^-113.68** | - |
| payment, first key | 2^16 | 62,280 | 487 | 25 | 14,069 | 1,437 | 15,519 | -311.810 | **2^-114.07** | - |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | 542 | 482 | 41,793 | 1,953 | 43,759 | -311.501 | **2^-112.58** | TRANSFER |
| payment, second key | 2^17 | 100,656 | 787 | 237 | 27,093 | 1,953 | 29,059 | -310.425 | **2^-113.17** | TRANSFER |
| key-switch validity | 2^17 | 114,581 | 896 | 128 | 20,553 | 1,953 | 22,519 | -310.051 | **2^-113.54** | TRANSFER |

Exact values of the totals (rationals; recomputed by the author lines, the reviewer and this
consolidation, `models/rp/consolidate/check.py`): 2^-113.1168, -113.1994, -113.6852, -114.0783;
2^-112.5827, -113.1733, -113.5411. The mixer term is 197 bits below the challenge term: the numbers are
the degree counts of the challenge-side lemmas.

**Hypotheses, all of them.**

| | hypothesis | status |
|---|---|---|
| H1 | The protocol is the crate with `PAD_WORDS` = 3,072 and rule P_80 as in section 1, the Policy of the row; honest prover, one proof, fresh independent seeds, honest verifier, stock prover path | definition; the code exists as a scratch diff only |
| H2 | Proposition IND: the real experiment is within eps_coll of the product experiment (ideal-hash model) | INHERITED (`t100-indep.md`; restated for the real schedule in `r3k-tier2.md` section 4, one author); not re-derived in this round. Under the rule only its sampler constant changes (it improves) |
| H3 | Row model: every opening value is a linear functional of the message; the scale-free space T = span(nc) + span(O_s) with one scale per mixed position; nc rows factor through F^U; the claim relation has a nonzero coefficient on a coefficient row for all challenges | INHERITED (`r3k-rederive.md` section 2; claim chain I5). Pad side compared with the executing rule-P prover entry by entry (section 4.3); data side never compared |
| H4 | Theorem F: outside the challenge event E_ch, system (F) (reserve = pad words [0,64), groups = the other pad words, the words of the blocks of K_mix, one group per other mixed block) is a requirement system for T with target r_T(U) | INHERITED, PAPER (`r3k-rederive.md`; `rs-geoms.md` section 4); re-derived by the reviewer and the audit of the previous round; READ, not re-derived, by the reviewer of this round |
| H5 | Lemma 5.1: outside E_ch, rank_U(T) = rank_U(nc) + 13 | INHERITED, PAPER for N = 2^16; **TRANSFER at N = 2^17**; false as a for-every-position statement at N = 2^13 (section 2.2) |
| H6 | Proposition C: outside an event of probability <= 13 rho over the batching scalars, rank(V G) >= rank(T G) | INHERITED, PAPER for N = 2^16; **TRANSFER at N = 2^17**; its bad event depends on q |
| H7 | Degree counts: Pr[E_ch] <= c_P rho | INHERITED; 30,916 re-derived term by term in the previous round; arithmetic of all seven recomputed here |
| H8 | Theorem P for the patched code: outside probability (1 + 2^-36) p_priv over the mixer seed, every admissible family has a saturating matching into the selectable pads; the groups of system (F) are an admissible family (at most kmax = 128 / 96 blocks carry mixed words) whose reserve lies inside the private region | MACHINE-CHECKED for the abstract model under the ideal law (`PrivateReserve.theoremP_P80_311`, `_310`, `table_*`); bridges B1-B3 of section 3.2 PAPER, examined |

**Proof (the chain).** Outside E_ch (H7), outside the matching event (H8) and outside the scale and
batching events:

    rank(V G) <= rank_U(nc) + 13                 Lemma U                            MACHINE-CHECKED (abstract), from H3
    rank(V G) >= rank(T G)                       Proposition C                      H6
    rank(T G) >= r_T(Sigma), Sigma a partial     Lemma 2 (deficiency 0) and         MACHINE-CHECKED (abstract): costs k rho
        transversal with r_T(Sigma) = r_T(U)     Lemma 1 (a) (d = 1), from the
                                                 requirement system (H4) and the
                                                 saturating matching (H8)
    r_T(U) = rank_U(nc) + 13                     Lemma 5.1                          H5
    equality  =>  row form of (CV)  =>  (CV)     Lemma U, `rowCV_imp_CV`            MACHINE-CHECKED (abstract)

The union bound with the Fubini step over the scales is `RuleP.eps_cv_le` / `eps_cv_le_rho`; the
arithmetic is `RuleP.headline_30916` .. `headline_114581`. QED modulo H1-H8.

What the theorem does not say: nothing "for every q simultaneously" (one bad event depends on q); nothing
for a prover that chooses its seeds, several proofs under one oracle, a malicious verifier; nothing about
2,048 pads or 256 final lanes; nothing for another Policy (section 5, row "admission").

Consequence for A4 (clear-view zero knowledge of the salted protocol), by Theorem RED of `clearview.md`
(INHERITED; rule-agnostic by reading, `rp-system.md` section 3): under the rule eps_int <= eps_pre +
eps_CV with eps_pre <= n_P 2^-260.99, so for the seven circuits A4 would hold on paper with error
2^-112.58 or better in the ideal-transcript game, with all the qualifiers above. For key-switch
authorization A4 stays unproved.

### 2.2 Key-switch authorization, N = 2^13, 3,692 data words: no theorem; a conditional statement

**Negative result (`rp-ks13.md` section 5; REFUTED modulo Schwartz-Zippel; reproduced by the reviewer).**
H51(pos), "the 13 functionals O_s are independent modulo span(nc) on F^U", fails for explicit pairs of
position sets (20 pairs found, defect exactly 1: rank_U(T) = rank_U(nc) + 12; one pair at 7 independent
challenge points). Every failing pair found has at least 56 of its 58 level-0 positions below 256, an
event of honest probability 2^-278.49 (2^-382.98 together with the level-1 condition that 18 of the 20
share). They were found by search: there is no classification of the failing sets and **no upper bound
on Pr_positions[H51 fails]**. H51 does not involve the mixer, so no mixer rule can repair it.

The failure is one of the proof device, not of the rank statement, on the instances computed: on four
failing position pairs (two of the author, two of the reviewer; q = 0; on U) rank_U(V_0) = rank_U(nc) +
13 still holds.

**Reduction (PAPER, `rp-ks13.md` section 3; READ by the reviewer).** H51(pos) <=> W51(pos) <=> W5(pos),
where W51 is a statement about 381 x 424 word-level matrices; 8 of the 13 sources are independent for
every position set (Lemma S1' with the re-derived condition (A_80), Lemma F2); the remaining 5 are where
the statement fails on special sets.

**Theorem KS13 (CONDITIONAL on W51(pos); PAPER modulo inherited items; one author, read step by step by
the reviewer, constants recomputed).** Rule P_80, product experiment as above. For every pair of position
sets with W51(pos) and every fixed q:

    Pr[ rank(V_q G) != rank_U(nc) + 13 ]  <=  (13 + 3,318 + 15 + 12,045 + 44 + 1,343 + 13) rho + (1 + 2^-41) 2^-319.956
                                           =   16,791 rho + 2^-319.9  =  2^-113.96 ,

and on the complement (CV)(q) holds. (By the older route of `rs-geoms.md` section 8: 140,249 rho =
2^-110.90 under H51(pos).) Terms: (N) 13; (A_80) 3,318; (C_lo) 15; the W51 minor 12,045; conditions of
Proposition C 44; Theorem R+ 1,343; Proposition C 13; Theorem P with 29 mixed blocks.
Hypotheses: W51(pos); H1, H2, H3 as above; Theorem R+, statement 5.1 and Proposition C of
`r3k-rederive.md` read for this profile and not re-derived (the constant 44 taken from `rs-geoms.md`);
system (W) (reserve = pad words [0,80), groups = pad words [80,192) and all 232 mixed words; re-derived in
`rp-ks13.md`); Theorem P (`PrivateReserve.theoremP_P80_319`, `table_3692`, with bridges B1-B3).

    eps_CV(N = 2^13, rule P_80)  <=  2^-113.96 + Pr_positions[ not W51(pos) ] ,   second term OPEN.

MEASURED: W51 certified on 6,000 of 6,000 uniform position pairs and on 1,217 of the reviewer's 1,222
structured sets chosen to have much higher honest probability than the failing family (all 5 failures in
the known family); rank(T G) = 1,294 = rank_U(nc) + 13 under the ideal law of the rule in 80 of 80
uniform full-model instances. This says nothing at the 2^-100 level.

---------------------------------------------------------------------------------------------------
## 3. The split

### 3.1 Statement by statement

Lean files: `HinokiZK/PrivateReserve.lean` (namespace `HinokiZK.PrivateReserve`, about 1,300 lines)
and `HinokiZK/RuleP.lean` (namespace `HinokiZK.RuleP`, about 800 lines). `lake build`: 6,727 jobs,
success (re-run in this consolidation after two comment-only header edits). `#print axioms` on the
headline theorems: `propext`, `Classical.choice`, `Quot.sound` only (`candList_length_P80`: none).

| statement | MACHINE-CHECKED (Lean theorem) | PAPER (this round) | INHERITED | CONDITIONAL on | MEASURED |
|---|---|---|---|---|---|
| Under the rule no mixed coordinate has its pad below 1,280 | for an abstract per-lane loop: `fyPick_candList_reserve` (range only) | the abstract loop is the Rust loop (B1) | - | - | patched `visit` vs independent implementation: 27 cases, 0 mismatches, minimum pad 1,280; 11 (impl) + 89 (hybrid) + 4 (ks13) prover dumps |
| 1,778 candidates per final lane | `candList_length_P80` (the list `(1280..3072).filter(p % 128 != lane)`, all 128 lanes) | - | - | - | `layout.py`; unit test of the diff |
| Hall: no saturating matching => minimal violator with \|N(S)\| = \|S\| - 1, every pad of N(S) with two neighbours; 2 tau - 16 i <= E | `exists_minimal_violator`, `two_mul_card_biUnion_le`, `bad_imp_viol` | - | Hall's theorem (Mathlib) | - | - |
| One lane: Pr <= (tau/CAND)^m for a uniform injection; lanes independent | `lane_exact`, `lane_bound`, `card_into_le` | - | - | - | - |
| **Theorem P**: fraction of mixers with some admissible family without matching <= pPriv | `theoremP` (every finite model with 128 lanes; ideal law = uniform on per-lane injections) | model = code (B1); real sampler and seed stream (B3) | - | - | Monte Carlo of the graphs: deficiency 0 in 28,000 samples (cannot see 2^-307) |
| pPriv = leading term C(8B,2) 1792/1778^32 up to 113 (8 kmax + 1)(B + 1)/2^400 < 2^-373; <= 2^-310 (B <= 896, kmax <= 96), 2^-311 (B <= 487, kmax <= 128), 2^-319 (B <= 29) | `pPriv_le_lead`, `lead_le_pPriv`, `pPriv_le_310`, `pPriv_le_311`, `pPriv_le_319`, `theoremP_P80_310/311/319` | Lean's `pPriv` = the paper's sum (term by term; script on 7 small parameter sets) | - | - | three independent recomputations of all eight values |
| The eight table values 2^-319.956, -313.828, -313.512, -312.335, -311.810, -311.501, -310.425, -310.051 | `table_3692` .. `table_114581` (as upper bounds) | - | - | - | exact leading terms -319.95618 .. -310.05140 |
| Data-size-free tail at N = 2^17, up to 1,000 mixed blocks: 2^-309.7 | **no** (Lean stops at 896 blocks) | float sum and integer certificate < 2^-307 (`rp-hybrid.md` 3.3), one author | - | - | - |
| Matching + requirement system => full-rank transversal; at most k (\|F\|-1)^(\|sigma\|-1) bad scale vectors (Lemma 2, deficiency 0; Lemma 1 (a), d = 1) | `lemma2_transversal`, `lemma2_minor`, `matching_card_rank_lt_le` (abstract matrices) | "not Bad" gives the saturating matching (B2) | Theorem R+ as a statement about Hinoki's T (structure H3) | - | - |
| Lemma U: rank(V G) <= rank_U(nc) + 13, equality => row form of (CV) => (CV) | `lemmaU`, `lemmaU_rank_le`, `lemmaU_rowCV`, `rowCV_imp_CV` (abstract) | - | the claim relation and the factorisation through F^U for Hinoki (H3) | - | 32 kernel tests on the rule-P prover |
| Composition: Pr[rank statement or (CV) fails] <= p_ch + p_m + k rho + p_d | `eps_cv_le`, `eps_cv_le_rho` (abstract experiment; every Hinoki fact is a hypothesis) | the hypotheses match the chain one for one (reviewer) | H2-H7 | - | - |
| Arithmetic of the eight numbers | `headline_30916` .. `headline_114581`, `headline_3692`, `headline_constants` | the hypothesis on p is met by `table_*` x (1 + 2^-36) (remark) | constants c_P, k | - | exact rationals, three recomputations |
| eps_CV <= 2^-113.11 .. 2^-114.07, four circuits of N = 2^16 | skeleton only (rows above) | Corollary P16 (`rs-mixer.md` 5.3); chain re-derived at the level of the composition by the reviewer | H2-H7 | - | no failure on any honest instance |
| eps_CV <= 2^-112.58 .. 2^-113.54, three circuits of N = 2^17 | skeleton only | Corollary P17 | H2-H7 with **TRANSFER** of Lemma 5.1 and Proposition C | - | the same |
| N = 2^13, mixer part: Pr[rank(T G) != rank_U(T)] small for every position set (Corollary P13) | Theorem P part only | system (W) re-derived (`rp-ks13.md`) | Theorem R+ | - | 80 of 80 |
| N = 2^13: 2^-113.96 (Theorem KS13); 2^-110.90 (older route) | arithmetic of the older figure only (`headline_3692`) | Lemma S1', Lemma F2, Proposition RED, the degree 12,045 (one author; read by the reviewer) | Proposition C, 5.1, R+ read for this profile | **W51(pos)**, false on explicit position sets | 6,000 + 1,217 certified position pairs; 4 failing pairs keep the rank statement |
| eps_CV at N = 2^13 | no | no | - | - | **OPEN** |
| Hybrid tier 1 under the rule (Theorems U_P, G_P, KS_P), tier 2 (Lemma K_P) | matching tail of the pinned circuits only (`pPriv_le_310/311/319`, monotone in kmax); the abstract leaf hop and composition of earlier rounds (`HybridReal`, `TwoTier`) are unaffected | `rp-hybrid.md` (one author); tier 1 recomputed and its chain read by the reviewer; tier 2 read only | Proposition IND, row model, challenge-side lemmas, hop structure | absolute form of tier 2: A4 | 65 honest transcripts, 29 forced |
| Completeness <ext(q), G r> = 0 under the rule | no | `rp-system.md` section 1 (holds for any selection function) | - | - | 13 layouts x 3 seeds; all eight circuits prove and verify |
| Soundness unchanged | no | `rp-system.md` section 2, relative to the crate's own analysis; code path re-read by the reviewer | the crate's soundness analysis | - | cross-rule proofs rejected both ways |

### 3.2 The three bridges that are paper only (reviewer's finding; none is a defect of a proof)

B1. **Code -> model.** The patched `visit` draws, per final lane, an injection of the lane's positions
    into the 1,778-element candidate list, uniform under an ideal stream. The Lean file proves only that
    every output of the abstract loop lies in the list, and the length of the list; distinctness and
    uniformity are the hypothesis "a mixer is a tuple of injections with the uniform law". Paper:
    standard partial Fisher-Yates argument (Lemma 1_P of `rp-hybrid.md` 1.2). Evidence: exact equality of
    the selection with an independent implementation (section 4.2).
B2. **`PrivateReserve.Bad` -> `RuleP.IsSatMatching`.** The two files use different types and no Lean lemma
    connects them. Paper (two lines, re-derived by the reviewer): take R := the 1,280 private pads and
    the groups of the requirement system; if the family is not Bad there is an injective choice f(g) of a
    neighbouring pad for every group; c(g) := a coordinate of g whose pad is f(g); the representatives are
    distinct selectable pads, hence outside R. The pad words [64,80) of system (F) lie inside R with all
    their lanes, which only enlarges Sigma*.
B3. **Real sampler and seed.** `u64 % remaining` against the uniform draw: likelihood ratio at most
    exp(128 B 1,778 / 2^64) = 1 + 2^-36.40 at B = 896 (1 + 2^-41.35 at B = 29); that the seed's XOF stream
    is uniform is part of Proposition IND. Hence (1 + 2^-36) 2^-310.051 < 2^-310, (1 + 2^-36) 2^-311.810 <
    2^-311, (1 + 2^-41) 2^-319.956 < 2^-319: the hypotheses `p <= 1/2^310` (311, 319) of `headline_*` are
    met by `table_114581` (`table_62280`, `table_3692`) times the factor. That product is a paper remark.

### 3.3 Limits of the Lean statements

* 128 final lanes only (`Lane = Fin 8 x Fin 16`). The crate's 256-lane layouts are outside; no pinned
  circuit uses them.
* The sum pPriv is small only while the number of groups stays below the lane capacity,
  112 + 8 kmax + (B - kmax) - 1 < 1,778. It is void (log2 > 0) at (B, kmax) = (896, 128), (896, 896),
  (487, 487), (1000, 96). "kmax <= 96 at N = 2^17" is a real restriction.
* Lemma 1 (a) for rank deficit d >= 2 and Lemma 2 with positive deficiency are not formalised; rule P
  does not use them.
* `eps_cv_le` is for one fixed q, a product experiment in the scales, and arbitrary (sub)probability
  weights on everything else. Proposition IND and Theorem RED are outside it.
* `headline_3692` is arithmetic for a figure that is not a bound on eps_CV (section 2.2).

---------------------------------------------------------------------------------------------------
## 4. The implementation and what running it showed

### 4.1 The diff

`formal/experiments/models/rp/impl/rule_p80.diff` (against the repository at HEAD 449d3e2; 3 source
files, 218 lines; **not applied**). The older `models/rs/mixer/private_reserve_rule.diff` does not apply
(malformed second hunk; confirmed twice); its content is what was implemented.

* `compact_mask.rs`: `PAD_WORDS` 2048 -> 3072; `RESERVE_WORDS = 1280` with a compile-time assertion
  (multiple of 256, below `PAD_WORDS`); `selectable_pads_per_lane(final_lanes)`; the candidate range in
  `visit`; tests (the in-crate replay of the stream uses the new list; two new tests: reserve pads mask
  only their own word and the extended weights vanish on [0, 1280); a lane refuses the 1,779th block).
* `mod.rs`: `Policy::new` uses `selectable_pads_per_lane`; test-constant edits that 3,072 pads need.
* `proof/tests/binary_circuit.rs`: boundary constants (a consequence of 3,072 pads, not of the rule).
* The rule alone is 2 changed lines of non-test code in `visit`, 1 in `Policy::new`, and the constant
  with its helper. Binary fixtures are not in the text diff (5 hinoki proofs, 3 orchard files; their
  regenerated copies were not copied into the repository).

**The guard is necessary for `visit`, not sufficient for the analysis** (section 5, row "admission").

### 4.2 Does the diff realise the rule the proofs assume? (examined by the reviewer)

Fresh `git archive HEAD` + the diff; the reviewer's own implementation of the rule from the specification
(own BLAKE2s compression, BLAKE2Xs stream, per-lane partial Fisher-Yates over [1280, 3072) minus the lane
class); eight pinned data sizes and one 256-lane layout, 3 seeds each: 1,463,424 (position, pad, scale)
triples, **0 mismatches**; a control with reserve 0 disagrees on 3,697 of 3,712 entries. Minimum selected
pad 1,280.

### 4.3 What running it showed (all on scratch builds; MEASURED / RUN; no probability content)

| what | result | note |
|---|---|---|
| hinoki suite, diff + 5 regenerated fixtures | 212 passed, 0 failed, 1 ignored; `cargo fmt --check` clean; clippy silent on the changed files; with `device-key,device-prover`: 233 passed and the `device_key` integration test | `rp-impl.md` 2.1 |
| hinoki suite, diff + repository fixtures | 6 failures, all at `verify` of a stored proof (207 passed with one extra dump test; reproduced by the reviewer) | no failure by a bug or by a constant |
| orchard `--lib recovery`, `join_split`, `key_switch_device` | 119 passed / 2 failed; 3 passed; 0 passed / 1 failed. The 3 failures: 2 stored proofs, 1 pinned digest of the deterministic device proof; after regenerating those 3 files all pass | not re-run by the reviewer |
| all eight pinned circuits | prove and verify (2 to 12 real proofs each); no policy refused; every pinned key digest unchanged | `rp-impl.md` 3.4 |
| `halo2_gadgets`, hinoki tests | 53 passed | |
| bare-metal builds (`thumbv7em-none-eabihf`, the two CI commands), no_std check | compile | no device, no emulator |
| exact q = 0 kernel tests on the executing rule-P prover | 32 transcripts, all eight sizes: pad rank n - k* (1,294; 1,158 / 1,186 / 1,322 / 1,403; 1,462 / 1,707 / 1,816), leak dimension 0, left kernel = structural identities + claim relation | same ranks as under the stock rule |
| row model against the rule-P prover, entry by entry | 11 dumps, 57,047,040 entries, 0 mismatches; no selected pad below 1,280 | pad side only |
| level-0 row ranks (hybrid harness) | 65 honest transcripts, 17.2 million unopened level-0 rows: d_x = 16 in every row; 29 forced position sets: minimum 15 | |
| forced-failure families of the stock rule (SH, NEG, CAP, BOOL, dead words; 47 instances) | leak under the stock rule on the same seeds; **not instantiable under the rule** (their target pads are below 1,280); translated to the first selectable pads: hold | an argument about these families only |
| pad collapses (many words on few pads) | still leak under the rule (section 6) | inside the event Theorem P bounds |
| cross-rule verification | rule-P proof under stock verifier and stock proof under rule-P verifier: all rejected | by the opening equation, not by domain separation |
| hybrid diff on top of the rule | applies cleanly; 18 proofs over the eight geometries verify; corruptions rejected | functional test only |

Not run by anyone: a device or emulator; a proper benchmark; `halo2_proofs` with `unstable-hinoki`,
`orchard-legacy`, `zcash_proofs`, the benches, orchard tests outside the filter `recovery`.

---------------------------------------------------------------------------------------------------
## 5. Impact on the rest of the system

"Stock-3072" = the crate with only `PAD_WORDS` = 3,072. "Repository" = the crate as it is (2,048 pads).

| area | effect of rule P_80 | status / evidence | residual |
|---|---|---|---|
| **Rank statement (CV), A4 of the salted protocol**, seven large circuits | eps_CV from 2^-17.12 / 2^-16.87 (stock-3072, Theorem U) to 2^-113.11 .. 2^-114.07 / 2^-112.58 .. 2^-113.54 | section 2.1 | TRANSFER at 2^17; inherited lemmas; A4 also needs Theorem RED, Theorem L, Proposition IND |
| the same, key-switch authorization | removes the mixer loss and the stock failure families (the 2^-35.21 shell family is impossible); **no bound** | section 2.2 | Pr_positions[not W51] OPEN; prover-side check still needed |
| **Hybrid tier 1** (some unopened level-0 row has d_x <= 1), per circuit | numbers unchanged to three decimals: 2^-113.188 / -113.275 / -113.792 / -114.220 (N = 2^16); 2^-112.649 / -113.274 / -113.673 (2^17); 2^-114.949 (2^13, Theorem KS_P, no use of H51). Matching part from 2^-163 .. 2^-184 (and 2^-127.18 at 2^13) to 2^-310 or below. The same bound now holds for d_x <= 10 (circuits 1-7; stock: 7) and d_x <= 8 (circuit 8; stock: 1) | PAPER (`rp-hybrid.md`, one author); recomputed and chain read by the reviewer; matching tails of the pinned circuits MACHINE-CHECKED (abstract) | Proposition IND; inherited challenge-side lemmas; N = 2^17 has no table-level model check; stock prover path only. Zero slack at 2^13: Theorem KS_P needs 80 reserved words and has exactly 80; the E_D refinement of Theorem KS (needs 81) is lost and not needed at 3,072 pads |
| **Hybrid tier 2**, relative to the salted protocol with the same rule, per geometry | unchanged to four decimals: 2^-172.2 / -136.2 / -108.2 (2^16), 2^-171.2 / -135.2 / -107.2 (2^17), 2^-176.8 / -140.8 / -112.8 (2^13) at 2^64 / 2^100 / 2^128 queries, position-free leaf. Two terms become deterministic: every level-0 row has pad-rank 16 and every pair has pair rank 16 for every selection of the rule and all scales (Lemma K_P); delta_0 from 2^-850 to at most 2^-2011 | PAPER, one author; **read, not checked, by the reviewer** | absolute form CONDITIONAL on A4; the measured transcript envelope was not re-measured under the rule |
| Level-1 floor (2^-65.70 for the stand-in) | not moved: its cause is positional | upper-bound half PAPER (law-free); lower half MEASURED (two rows with d = 1 at all three N) | the hybrid keeps the level-1 salts; "both trees unsalted" stays impossible on this evidence |
| **Soundness** | unchanged: the verifier checks <q, U_seed m> for a linear map defined for every committed m and every seed; the seed is absorbed with the root before the challenges; no Security parameter depends on the rule. The first 1,280 message words get opening weight 0 for every q; harmless (the opened data does not depend on unselected pads) | PAPER relative to the crate's existing analysis (`rp-system.md` 2); code path re-read by the reviewer | soundness itself not re-proved |
| **Completeness** | unchanged: <ext(q), iota(D) + G r> = <q, D> holds for any selection function | PAPER; 13 layouts x 3 seeds; all eight circuits prove and verify | - |
| Layers before the opening, Theorem RED, simulator | unchanged; the simulator must call the same `visit` (it does) | PAPER / INHERITED by reading | - |
| Proposition IND, sampler bias | proof unchanged, constant improves: 1 + 2^-36.70 -> 1 + 2^-37.74 (worst circuit, exact) | NUMERIC | the proof itself is INHERITED |
| **Performance** | none resolved: prover, verifier, peak memory and proof size agree with stock-3072 and with the repository within the scatter of the runs (5 to 25%; 4 to 12 proofs per cell). Mask step 0.7 to 8.5 ms, not slower than at 2,048 pads | MEASURED on a shared 4-core machine; no benchmark harness | differences under about 20% are not resolved |
| Proof size | unchanged (same distribution; pads are never sent) | MEASURED | - |
| **Capacity** | against stock-3072: identical accepted data sizes for N <= 2^17 in every profile; N = 2^18 with 128 final lanes: 259,072 -> 227,584. Against the repository: 1,024 fewer data words per N (this is the cost of 3,072 pads, with or without the rule); payment first key has 62,280 + 3,072 = 65,352 of 65,536: **184 words of room** before its N doubles | MEASURED by scanning `Policy::new`; arithmetic | at N = 2^18 the admission check is not sufficient for the analysis: a counting bound forces a rank deficit from 1,669 blocks on (PAPER, conditional on the k* formula; not measured) |
| **Admission (`Policy::new`)** | the guard "mixed blocks <= 1,778" is necessary for `visit`; it does NOT enforce what the proofs need: (a) 16 nu <= 1,280, nu = level-0 queries + 2 + s_0 + s_1 + s_2 + s_3 = 63 / 64 / 80 for the pinned profiles (zero slack at 4-7~12-11); (b) number of groups <= 1,792, i.e. 112 + 8 kappa + (B - kappa) for system (F), 112 + 8 B for system (W); (c) at the 6-8~14-10 profile at least 84 mixed blocks (10,752 data words) | reviewer's finding M1 | **rule P_80 is analysed for the eight pinned Policies only**; `RESERVE_WORDS = 1280` is tied to them. Document next to the constant, or refuse in `Policy::new` what the analysis does not cover |
| **Compatibility** | every proof changes: old-rule proofs are rejected by a rule-P verifier and conversely, by the opening equation. **Frames, key digests, device keys and the mixer's domain string are bit-identical.** A version mismatch is indistinguishable from an invalid proof | MEASURED both directions; code reading | bind `PAD_WORDS` and the reserve bound (or a version byte) into the frame or key digest; that changes every pinned key digest once. Not implemented |
| **Tests and fixtures** | no test-constant edit beyond those of 3,072 pads. To regenerate: 5 hinoki proof fixtures, 2 orchard stored proofs, 1 orchard pinned device-proof digest; the same 8 files that 3,072 pads alone change. No key-digest file changes | RUN on scratch copies | fixtures were not copied into the repository |
| **2,048 pads** | the rule does not make sense there: with a 1,280-pad reserve 768 pads are selectable; `Policy::new` rejects 100,656 and 114,581; the matching of Theorem P cannot exist for five more circuits (934 to 1,248 groups against 768 pads). Smallest pad count (step 128) with a Hall certificate for all eight circuits and a 1,280 reserve: 2,944 | NUMERIC, one author's certificate code; (2048, 1280) grid not re-run by the reviewer | certificate only; the rest of the chain was not re-derived at other pad counts |
| **Device path** | one implementation of the selection (`Layout::visit`) serves `mask` and `extend_weights`, prover and verifier, std and no_std; no second copy in the low-memory prover or another crate. The device code path (std build) made a proof under the rule that the phone-side verifier accepts; the pinned device-proof digest changes | code reading (two readers); RUN | **no run on a device or emulator**; the device and low-memory prover paths are outside every theorem (as before). A device that keeps the stock list produces proofs that do not verify |
| Malicious interactive verifier (all fold challenges 1) | the row-0 and low-level-0-row variants become impossible; the low-level-1-row variant **persists** (leak 5 and 2 in the two forced runs) | MEASURED, one line, not re-run by the reviewer | the rule is not a fix for that leak; honest-verifier statements only (2^-890 under Fiat-Shamir) |
| Pad reuse statistics | worse by 3072/1792 = 1.71: mean load of a selectable pad 64.0 at 114,581 words (37.3), lane fill 0.504 (0.294), Hall free pads 850 / 182 at 30,916 / 114,581 | NUMERIC, confirmed on the real mixer | every Hall-type event among selectable pads gets likelier (up to (3048/1778)^E); Theorem P is the bound that accounts for it |

---------------------------------------------------------------------------------------------------
## 6. Failures of (CV) known under the rule

* **Removed**: every family that leaked under the stock rule with an honest verifier (dead words; SH,
  NEG, CAP, BOOL). Each needs mixed coordinates whose pads are below 512; probability exactly 0 under the
  rule (from the candidate list).
* **Remaining, pad collapses** (pure pad-selection events; Hall violators, inside the event bounded by
  Theorem P). At N = 2^13, 3,692 data words, generic challenges and positions, in the exact row model:
  j mixed words with all 16 j coordinates on c selectable pads lose max(0, j - 44 - c) dimensions in
  every forced shape run: 21 shapes of the reviewer (2 seeds each; e.g. 52 words, 7 in each of seven
  level-1 lane groups and 3 in the eighth, on 7 pads leak one dimension and 51 on 7 hold; 7 whole blocks
  on 8 pads leak 4 and 6 on 7 hold) and 13 of the final audit (52 words as 7,7,7,7,6,6,6,6 on 7 pads; 53
  on 8; 56 on 11; 65 on 20; 7 blocks on 11 pads; 8 blocks on 19: leak 1; one word or one pad fewer resp.
  more: hold). c ranges from 2 to 30. This is a fit, not a theorem; it is the shape Lemma 1 (b) of
  `rs-mixer.md` predicts (a deterministic loss when the functionals supported on a cluster set outnumber
  its pads). Honest probabilities under the ideal law (per-lane injection probabilities,
  `models/rp/audit/collapse.py`): Pr[some c + 45 mixed words lie on some c pads, any c] <= 2^-6672.7
  (union bound over all c, all word sets and all pad sets); the most probable single configurations are
  near c = 15 (at most 2^-6975.9), and among those run the most probable is 8 blocks on 19 pads (at most
  2^-7019.6). The reviewer's figures (52-on-7 in the shape 7 x 7 + 3: one configuration 2^-7485, that
  sub-family at most 2^-7263; 7 blocks on 8 pads at most 2^-7645) are correct for those sub-families and
  were quoted in an earlier version of this note as if they bounded the cheapest known leak; they do
  not. At N = 2^16 / 2^17: b whole blocks on b + 1 pads, b = 8 .. 80, at three sizes: no leak in 24 runs;
  **none known**.
* The largest term of Theorem P's union bound ("two words with all 32 coordinates on one pad") loses no
  rank in the instances run: the 2^-310 is loose by more than 6,000 bits against the known leaks.
* Not excluded by anything: a position-dependent (CV) failure at N = 2^13 on sets where W51 fails. None
  was observed (four such sets keep the rank statement).

---------------------------------------------------------------------------------------------------
## 7. Open, in order of leverage

1. **eps_CV for key-switch authorization (N = 2^13).** Either a bound below 2^-105 on
   Pr_positions[not W51(pos)] (needs a classification of the failing sets; only a search-found family is
   known), or a proof device that keeps the "rest" terms of Proposition C, on which the rank statement
   survived in every failing instance computed. Until then: the prover-side check. Under the rule a
   word-level check (424 x 424 field elements, about 2.9 MB instead of about 66 MB) would cover the
   unproved part, leaving 2^-115.79; DESIGN OPTION of `rp-ks13.md` section 8, not implemented, not
   analysed beyond one paragraph, not reviewed.
2. **The inherited inputs.** Proposition IND for the real transcript schedule; Lemma 5.1 and Proposition C
   re-derived line by line at N = 2^17 (the only thing behind the label TRANSFER on three circuits); the
   degree counts of the three larger N = 2^16 sizes (by-products).
3. **The Lean junctions.** (B2) a lemma from "not `PrivateReserve.Bad`" to `RuleP.IsSatMatching`; (B1)
   distinctness and uniformity of the abstract loop; (B3) the sampler factor. Each is elementary; together
   they would make "Theorem P => the matching hypothesis of the composition" one Lean statement. A Lean
   statement about Hinoki's actual matrices (Theorem F, Lemma 5.1) is a different order of work.
4. **The rule in the code**: binding into frame or key digest; the admission conditions (a)-(c); N = 2^18;
   fixtures; a device run; a real benchmark.
5. **Hybrid under the rule**: a second reader for Theorems U_P, G_P, KS_P and Lemma K_P; tier 2 checked,
   not only read; the device and low-memory paths for the hardware-wallet circuit.
6. The malicious-verifier variant that survives the rule; the unexplained excess of its measured leak
   over the prediction (minor).

---------------------------------------------------------------------------------------------------
## 8. Recommendation

1. **Adopt rule P_80 together with `PAD_WORDS` = 3,072 if clear-view zero knowledge of the seven large
   circuits is to rest on a proof.** It is the only route found that takes eps_CV from 2^-17 to below
   2^-112 without new field mathematics; it costs no proof bytes and no measurable time, changes 3 lines
   of non-test code, and removes every leak family that was found under the stock rule. Its combinatorial
   core is machine-checked; the rest is a reviewed paper proof with named inherited inputs.
2. **Do not present it as a proof for the hardware-wallet circuit.** For key-switch authorization keep (or
   add) the prover-side check of the rank condition; the rule makes a much smaller check sufficient, which
   is worth designing for the device (item 1 of section 7).
3. **Ship it only with**: the rule and the pad count bound into the frame or key digest (one deliberate
   change of every pinned key digest, instead of a silent proof incompatibility); the admission
   conditions (a)-(c) documented at `RESERVE_WORDS` or enforced in `Policy::new`, and N = 2^18 with
   128-lane final blocks refused until analysed; the 8 regenerated fixture files; a layout test that pins
   message size and number of mixed blocks per circuit (payment first key has 184 words of room); a run
   on the device; a benchmark on an idle machine.
4. **For the hybrid** the rule is compatible and improves margins; it is not needed for the hybrid's
   tier 1, which already holds on paper at stock-3072. If both ship, ship them as one protocol version.
5. Before relying on the three N = 2^17 bounds, have Lemma 5.1 and Proposition C re-derived at that
   geometry.

---------------------------------------------------------------------------------------------------
## 9. Repairs applied and claims cut in this consolidation

Reviewer's verdict (`rp-review.md` 8.1): no claim of the six notes is wrong. Repairs, all applied:

1. `rp-leanhall.md`, `rp-leanrank.md` and the headers of both Lean files: "Theorem P is machine-checked"
   reads "for an abstract model under the ideal law"; bridges B1-B3 stated as paper; how the hypothesis
   on p of `headline_*` is met. (Lean: comment-only edits; `lake build` re-run, 6,727 jobs, success.)
2. `rp-impl.md`: the pad-collapse probability "2^-6894" replaced by "at most 2^-7645"; the cheaper
   52-on-7 collapse and the fitted leak rule added.
3. `rs-mixer.md` 5.1: six entries of the rw = 80 column were round-to-nearest and not upper bounds;
   now -313.828, -313.512, -312.335, -311.810, -311.501, -310.425. No downstream number is affected.
4. `rp-hybrid.md` 3.3: for the pinned circuits the matching tail is cited from the machine-checked bounds
   (2^-310 / 2^-311 / 2^-319), which are stronger than the note's integer certificate 2^-307; the
   certificate is kept only for the data-size-free statement at 1,000 blocks, which Lean does not cover.
5. `rp-system.md` section 7: the guard is necessary, not sufficient; conditions (a)-(c); the capacity
   change against the repository's 2,048 pads. The diff itself was not changed (its guard is correct for
   what it claims; the conditions are documentation in this note and in the README of `models/rp/`).
6. `rankstmt.md` section 0 table, 3.4, 3.5 and the table of section 8: "2^-110.90 under H51" for
   key-switch authorization replaced by "no bound; per position pair with W51(pos): 2^-113.96"; "H51 is
   OPEN for every position set" replaced by "certified on every random set tried, false on explicit
   special sets".

Cut: the sentence "all four items are machine-checked in full" (leanhall); the figure 2^-110.90 as a
conditional headline for the hardware-wallet circuit (kept only as arithmetic of the older route); the
premise "close H51" as an open problem (it is false as stated).

Differences between the lines that are not errors: `rp-system.md` applied the rule by string replacement
and reports the in-crate replay test as failing; `rule_p80.diff` updates that test and it passes.
`rp-system.md` quotes 2^-6858 for a pad-collapse union term at 896 blocks; it is a different
configuration from the reviewer's 2^-7645 at 29 blocks and equally immaterial.

---------------------------------------------------------------------------------------------------
## 10. Who checked what

* Reviewer (one adversarial reader, `rp-review.md`): rebuilt the Lean project and re-elaborated both new
  files from source; read every headline statement; axiom audit; own implementation of the rule against
  the patched code; own recomputation of p_priv (both columns), every corollary, the hybrid tier-1
  numbers, the position and leak probabilities; reproduced the failing position pair and ran an
  adversarial grid of 1,222 position sets; forced collapses and 42 honest model instances. NOT re-run by
  the reviewer: orchard and gadgets suites, timings, the 32 kernel transcripts, the malicious-verifier
  runs, the (2,048, 1,280) grid. Tier 2 of the hybrid: read only. The row models are the author lines'
  code, recompiled; no second implementation of the view rows was written.
* This consolidation: re-ran `lake build`; recomputed with its own script the eight leading terms, the
  seven totals and their constants, c_K, the N = 2^13 figures, the group counts, the candidate counts,
  the capacity figures, the sampler factor and the three position probabilities (exact rationals;
  `models/rp/consolidate/check.py`, `check.log`); no difference from the notes. It re-ran no prover, no
  model and no test suite.
* Nobody: a second derivation of Theorems U_P, G_P, KS_P, KS13; Lemma 5.1 / Proposition C at N = 2^17;
  Proposition IND; soundness; a device.

## 11. Files

Lean: `formal/HinokiZK/PrivateReserve.lean`, `formal/HinokiZK/RuleP.lean` (two import lines in
`formal/HinokiZK.lean`). Notes: this file and `rp-*.md`. Sources, diffs and logs:
`formal/experiments/models/rp/` (its README lists what was left out). The rule itself:
`formal/experiments/models/rp/impl/rule_p80.diff`, not applied.
Final audit: `formal/experiments/models/rp/audit/` (scripts and logs of section 12).

---------------------------------------------------------------------------------------------------
## 12. Final audit (a reader who wrote none of sections 0 to 11, of the line notes, the Lean files or the diff)

Everything of the audit ran on scratch copies under `/tmp/claude-0/s/819529963963/scratchpad/rp/audit/`;
scripts and logs are in `formal/experiments/models/rp/audit/`. Nothing under `crates/*/src` was touched;
nothing was committed. Status words as at the top; RE-RUN = run by the audit, fresh seeds.

### 12.1 Verdict

No theorem of this note was found wrong and no headline number changed. One claim was wrong as worded
(the probability of the cheapest known leak, section 6 and section 0) and is corrected; six smaller
corrections to the document (12.6). The split of section 3 stands exactly as stated: **the only
machine-checked statements are about an abstract matching model and an abstract composition; for every
circuit the bound on eps_CV is a paper theorem with inherited inputs, and for key-switch authorization
there is no bound.**

### 12.2 Lean (RE-RUN)

`lake build`: "Build completed successfully (6727 jobs)". Both new files re-elaborated from source with
`lake env lean` (exit 0; only exponent-threshold warnings). Search for `sorry|admit|native_decide|axiom|
unsafe|implemented_by|extern|opaque|csimp` in both files: comment lines only. The numeric certificates
use `decide +kernel` (kernel evaluation; no compiler trust, no axiom). `#print axioms` on 46 theorems
(`audit/Ax.lean`, `audit/ax.log`): `[propext, Classical.choice, Quot.sound]` for 44, `[propext]` for
`headline_constants`, none for `candList_length_P80`.

What each headline theorem proves, in one sentence, and whether the document says more:

| theorem | what it proves | what it does not say | document |
|---|---|---|---|
| `PrivateReserve.theoremP` | For finite sets of pad words and blocks and 128 lanes with at least CAND candidates each, the fraction of tuples of per-lane injections for which some admissible family of groups has no injective choice of neighbouring pads is at most the explicit sum `pPriv`. | Nothing about `Layout::visit`, a seed, a sampler or a rank. | says no more |
| `theoremP_P80_310 / _311 / _319` | The same fraction is at most 2^-310 (112 pad words, at least 1,778 candidates, at most 896 blocks, kmax <= 96), 2^-311 (at most 487 blocks, kmax <= 128), 2^-319 (at most 29 blocks, kmax <= 96). | Not valid for kmax = 128 at 896 blocks (the sum is then void); not for 256 lanes. | says no more (the kmax restriction is stated) |
| `table_3692` .. `table_114581` | `pPriv^1000 <= 2^-k` for the eight (blocks, kmax) pairs, k = 319,956 .. 310,051. | Upper bounds only. | says no more |
| `pPriv_le_A`, `pPriv_le_B`, `lead_le_pPriv` | `pPriv` lies between its term (0,2,0) and that term plus 113 (8 kmax + 1)(B + 1)/2^400. | - | the document said "up to 2^-400"; corrected to 2^-373 |
| `fyPick_candList_reserve`, `candList_length_P80` | Every output of an abstract list-based partial Fisher-Yates lies in its candidate list (so is at least 1,280, below 3,072 and not in the lane's residue class); each of the 128 lists has 1,778 elements. | Not that the outputs are distinct or uniform; not that the Rust loop is this function. | says no more |
| `RuleP.lemma2_transversal`, `matching_card_rank_lt_le` | For abstract matrices: a requirement system with target rank r and a saturating matching give a nonzero r x r transversal minor, and at most r (\|F\| - 1)^(\|sigma\| - 1) nonzero scale vectors give pad rank below r. | Not that Hinoki's T has such a system (Theorem F), nor that a matching exists (Theorem P plus B2). | says no more |
| `RuleP.lemmaU`, `rowCV_imp_CV` | For abstract matrices with a claim relation and nc rows factoring through U: rank(P) + 1 <= rank(ncU) + \|beta\|, equality implies the row form of (CV), and the row form implies `ClearView.CV`. | Not that Hinoki's view has that structure. | says no more |
| `RuleP.eps_cv_le`, `eps_cv_le_rho` | In an abstract finite experiment with independent uniform nonzero scales, from hypotheses hfac, hclaim, hF, h51, hP, hC, hk and three probability bounds, the rank statement or row-(CV) fails with probability at most p_ch + p_m + k/(\|F\| - 1) + p_d. | Every fact about Hinoki is a hypothesis; one fixed q; no Proposition IND. | says no more ("skeleton", "every fact about Hinoki is a hypothesis") |
| `RuleP.headline_*` | Real arithmetic: c/(2^128 - 1) + p <= 2^(-t/100) for the eight (c, t) when p <= 2^-311 / 2^-310 / 2^-319. | Not that c or p are the right constants; `headline_3692` is not a bound on eps_CV. | says no more |

### 12.3 The composed theorem, re-derived (PAPER, by the audit)

Worst circuit of N = 2^16 (30,916 data words: N/128 = 512 blocks, kb = 270, B = 242, n = 1,438) and worst
of N = 2^17 (69,332: 1,024 blocks, kb = 482, B = 542, n = 1,954). Fixed position sets, fixed q; product
experiment of H2.

1. Lemma U (all challenges, all scales): rank(V G) <= rank_U(nc) + 13, with equality implying (CV)(q).
   Machine-checked in abstract form; that the claim relation exists with a nonzero coefficient on a
   coefficient row is 5.1 of `r3k-rederive.md` (read: the chain L_f, H_f; INHERITED).
2. E_ch, probability over the challenges given the positions at most c_P rho with
   c_P = 13 [(N): rho for x_0, 2/2^128 for each of x_1..x_6] + deg(A) [62 * 121 = 7,502; 63 * 122 = 7,686]
   + deg(B7) [60 (kb + kappa - 1), kappa = 84 / 86: 21,180; 34,020] + 39 [(C)] + 15 [(D2)] + 18 [(D3)]
   + 2 [G_5, g'] = 28,769 / 41,793. (With the substitution of 6.3 of `r3k-rederive.md` deg(A) would be
   3,038 / 3,150; the note uses the larger value, which is conservative.)
3. Outside E_ch: Theorem F with A0 = pad words [0,64) (nu = 63 / 64 slice vectors independent there by
   (A)), K1 = [0,24) u K_mix, |K_mix| <= kappa mixed blocks (needs B >= kappa: 242 >= 84, 542 >= 86).
   Proof re-derived from the tensor form of the generators (f = e0 (x) g by (A) and (N); g = 0 on every
   covered word; block stage through D1 -> F^K1 injective). Under the rule take R := all 1,280 private
   pads (it contains the pads of A0) and Gr := the 112 pad words [80,192), the 8 words of each block of
   K_mix, one group per other mixed block: 112 + 8 * 84 + 158 = 942, resp. 112 + 8 * 86 + 456 = 1,256
   groups, at most 1,792. For every choice of one coordinate per group, R and the chosen coordinates
   satisfy (a), (b), (c) of Theorem F, so (R, Gr) is a requirement system with target r_T(U) in the sense
   of `RuleP.IsReqSystem` (which does not need the groups to avoid R).
4. Matching event E_m: Gr is admissible with kmax = 84 <= 128, resp. 86 <= 96 (the block groups contain
   none of the K_mix words). Under the rule every mixed coordinate has its pad among the 1,792 selectable
   ones, so every coordinate of a group is an edge. Theorem P (re-derived: minimal violator, 2 tau <=
   16 i + E, per-lane injection bound, count of (I, J, H, T); the same as the Lean statement) gives an
   injective choice f(g) of neighbouring pads outside probability p_priv under the ideal law; c(g) := a
   coordinate of g with pad f(g) is a saturating matching in the sense of `RuleP.IsSatMatching` (bridge
   B2). Real sampler: each `u64 % r` draw has point probabilities at most (1/r)(1 + r/2^64), r <= 1,778,
   128 B draws: factor at most exp(128 B 1,778 / 2^64) = 1 + 2^-38.3 / 1 + 2^-37.1 (bridge B3). K_mix may
   depend on positions and challenges: Theorem P is uniform over admissible families.
5. Scale event, given (pi, positions, challenges) outside E_ch and E_m: Sigma := R u c(Gr) is a partial
   transversal chosen without the scales, r_T(Sigma) = r_T(U) =: r <= n - 1 (T has n - 14 + 13 generators);
   Pr_s[rank(T G) < r] <= r rho <= 1,437 rho / 1,953 rho (machine-checked in abstract form; needs the
   scales independent of everything else, H2).
6. Proposition C (proof read; the row x of its statement is not needed here): given everything but the
   13 chosen batching scalars, outside E_ch, Pr[rank(V G) < rank(T G)] <= 13/2^128 <= 13 rho.
7. Lemma 5.1 (proof read for N = 2^16 against its tensor table; at N = 2^17 only its inputs (A), (B7),
   110 block slices were checked: TRANSFER): outside E_ch, r_T(U) = rank_U(nc) + 13.
8. Outside the four events: rank_U(nc) + 13 >= rank(V G) >= rank(T G) = r_T(U) = rank_U(nc) + 13, hence
   equality and (CV)(q). Total (c_P + (n - 1) + 13) rho + (1 + 2^-36) p_priv = 30,219 rho + .. = 2^-113.1168
   and 43,759 rho + .. = 2^-112.5827.

N = 2^13 (3,692 data words: 64 blocks, kb = 35, B = 29, n = 1,344), for a pair of position sets with
W51(pos): (N) 13; (A_80) 79 * 42 = 3,318 (80 slice vectors independent on the words [0,80)); (C_lo) 15
one-value conditions; the minor of the W51 certificate at the actual challenges, a nonzero polynomial
of degree at most 12,045 (row degrees 7 * 511 + 10 * 255 + 10 * 128 + 10 * 65 + 53 * 3 + 2 * 1,022 +
2 * 510 + 3 * 255); the conditions of Proposition C 44 = 15 + 18 + 9 + 2; scales 1,343 = n - 1; Proposition
C 13. Requirement system (W): R = the pads of words [0,80) = the whole private region (zero slack),
groups = 112 pad words and all 232 mixed words (344 groups, kmax = 29), re-derived as in step 3 without
the block stage. Sum 16,791 rho + (1 + 2^-41) 2^-319.956 = 2^-113.9646. The step "W51(pos) and Lemma S1'
give r_T(U) = rank_U(nc) + 13 at the actual challenges" was read, not re-derived; the word-level model
and the searches behind "W51 holds / fails" were not re-run. **No bound on eps_CV follows**, as stated.

Not re-derived by the audit: the tensor row table (H3), Proposition IND (H2), Lemma 5.1 and Proposition
C beyond reading, anything at N = 2^17 beyond the parameter-dependent inputs.

### 12.4 Numbers RECOMPUTED (`audit/audit_nums.py`, `audit_nums.log`; own code)

Candidates per final lane: 1,778 for all 128 lanes (1,785 for 256). Layouts of the eight Policies (N, kb,
B, room: 184 words for 62,280). p_priv: the sum of Lean's `pPriv` over its full index set in float64
log-sums and the leading term and Lean's upper bound (leading term + 113 (8 kmax + 1)(B + 1)/2^400) in
exact rationals: -319.95618, -313.82893, -313.51295, -312.33568, -311.81073, -311.50195, -310.42570,
-310.05140; each `table_*` inequality re-checked in exact integers. Void cases (896, 128) and (1000, 96)
confirmed. Sampler factor 2^-36.40 / 2^-37.28 / 2^-41.35. c_P and totals in exact rationals: 2^-113.1168,
-113.1994, -113.6852, -114.0783, -112.5827, -113.1733, -113.5411; each printed two-decimal bound holds
and the next hundredth does not. N = 2^13: 16,791 rho + .. = 2^-113.9646; 140,249 rho + .. = 2^-110.9024.
Hybrid tier-1 constants c_P rho = 2^-113.188 .. 2^-112.649 and c_K = 8,487, 2^-114.949. Position
probabilities 2^-278.49, 2^-104.49, 2^-382.98, 2^-345.67. Capacity and reuse figures of section 5.
No difference from this note in any printed digit.

### 12.5 Runs (RE-RUN; fresh seeds; logs in `audit/logs/`)

* Fresh `git archive HEAD` (449d3e2) + `impl/rule_p80.diff` (applies with `patch -p1`).
  `cargo test -p zakura-hinoki --release`: with the repository's fixtures 206 passed, 6 failed (the six
  tests that verify a stored proof), 1 ignored; the new tests of the diff pass. With the 5 fixtures the
  impl line regenerated (copied from its scratch directory; not regenerated by the audit): 212 passed,
  0 failed, 1 ignored.
* Replay harness (sources of the impl line's scratch copy) built against that tree; the copied
  `compact_mask.rs` in its build directory contains the rule. `mode=x6-run q=zero`, fresh seeds
  28129013 / 28129016 / 28129017: N = 2^13 (2 transcripts): a = 1,294, k = 50, LEAK = 0; N = 2^16, 30,916:
  a = 1,158, k = 280, LEAK = 0; N = 2^17, 69,332: a = 1,462, k = 492, LEAK = 0; in all four the proof
  verifies, the replayed values equal the proof, and the left kernel is the structural identities plus
  the claim relation.
* Row model `impl/model/rforceP.c` against one fresh dump of the patched prover (N = 2^13, seed 28129201):
  1,344 x 3,072 entries, 0 mismatches, no selected pad below 1,280.
* Formerly leaking forced configurations, in the row model (they cannot be forced in the prover: the
  patched `visit` never outputs such a selection): SH at N = 2^13 (one word with all 16 pads in [0,64),
  seed 28129101) and CAP at N = 2^16, 30,916 (one block captured into [0,64), seed 28129102). Stock list
  (`res=0`): leak dimension 1, (CV)(q = 0) fails, in both. Rule (`res=1280`): not instantiable, (CV)
  holds. Translated to the first selectable pads [1280,1344) under the rule: (CV) holds, rank correct.
* Pad collapses at N = 2^13 (`audit/shape/`, a 2-line change of the reviewer's `rf3.c` that reads the
  words per lane group from the environment): 13 shapes, all as leak = max(0, j - 44 - c) (section 6).

### 12.6 Corrections made by the audit

In this note: section 0 and section 6 (the leak probability: "at most 2^-7262" was the union bound of one
sub-family of one shape, not of the cheapest known leak; the event "some c + 45 mixed words on c pads"
has probability at most 2^-6672.7, and more probable instances than the quoted one leak in the model;
the wording "52 mixed words in distinct blocks" was impossible with 29 blocks); the table of 3.1
("up to 2^-400-size terms" is 113 (8 kmax + 1)(B + 1)/2^400 < 2^-373).
In `docs/zk-unsalted.md`: (1) §10.4 "Failures found": the same correction; (2) §10.4 "the sum equals
its largest term up to 2^-400": 2^-373; (3) §1 "no cost was measured": the measurements resolve no
difference; (4) §8.3 "one constant": with a helper function and a compile-time assertion; (5) §10.8 "at
no cost in proof bytes or measured time, and its combinatorial core is machine-checked": no difference
that the measurements resolve; machine-checked for an abstract model; (6) §10.9 the sentence of the
previous round "the rule changes exist only as a patch that was not compiled" is dated; (7) "three
readers" -> four; (8) a paragraph on this audit in §10.9. No status mark was changed.

### 12.7 Not verified by the audit

Proposition IND; Theorem RED; the tensor row table and the data side of the row models; Lemma 5.1 and
Proposition C beyond a reading at N = 2^16; everything at N = 2^17 except parameter-dependent inputs,
numbers and one kernel test; the word-level model `ks13.c`, the 6,000 + 1,222 position pairs and the
failing pairs (only the constants and probabilities were recomputed); Theorems U_P, G_P, KS_P and Lemma
K_P of the hybrid (only the first-tier constants were recomputed); the orchard and gadgets suites, the
real circuits, the timings, memory, bare-metal builds, cross-rule verification and malicious-verifier
runs; the regeneration of the fixtures; the reviewer's independent implementation of the mixer (its log
was read, not re-run); soundness; anything on a device. The harness and the row model are the earlier
lines' code; the audit wrote no second implementation of the view rows. Four kernel transcripts, one
dump and a handful of forced runs are evidence for those instances only.

