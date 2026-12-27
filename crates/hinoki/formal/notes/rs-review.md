# rs-review: adversarial review of rs-cross, rs-mixer, rs-special, rs-geoms, rs-force (rank statement, PAD_WORDS = 3072)

Reviewer's own code and logs: `/tmp/claude-0/s/819529963963/scratchpad/rs/review/` (section 8). Nothing under
`/home/user/common` was modified; nothing committed. `PAD_WORDS = 3072` exists only in scratch models (the
crate constant is 2,048, `compact_mask.rs` l.18, READ).

Status words. RECOMPUTED: number reproduced with my own code. RE-DERIVED: proof re-done by me on paper from
the row table and the code. READ: proof read line by line, no error found, not re-done. RUN: exact
computation on finitely many instances (evidence for those instances only). INHERITED: used by the notes,
not re-derived by them nor by me.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**The target (eps_CV <= 2^-100 for every pinned circuit, current rules, complete proof) is NOT reached by
any of the five notes, and I could not close it.** No claimed theorem was found wrong. Three statements
need repair (section 3), one of them because I found a cheaper (CV) failure with generic challenges than
the one rs-force calls the cheapest (section 4).

What I can stand behind, per circuit, 3,072 pads, honest verifier, product experiment of Proposition IND
(INHERITED), eps_CV = sup over q of Pr[(CV) fails]:

| circuit | N | data | current rules (stock `Layout::visit`) | with a change of the public mixer rule ("mixed positions never select pads below 1,280") |
|---|---|---|---|---|
| IronwoodJoinSplit<2> | 2^16 | 30,916 | **2^-17.12** | 2^-113.1 |
| OrchardRecovery | 2^16 | 34,525 | **2^-17.12** | 2^-113.2 |
| SaplingRecovery | 2^16 | 51,931 | **2^-17.12** | 2^-113.7 |
| payment, first key | 2^16 | 62,280 | **2^-17.12** | 2^-114.0 |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | **2^-16.87** | 2^-112.6 |
| payment, second key | 2^17 | 100,656 | **2^-16.87** | 2^-113.2 |
| key-switch validity | 2^17 | 114,581 | **2^-16.87** | 2^-113.5 |
| key-switch authorization | 2^13 | 3,692 | **no bound** | no unconditional bound (2^-110.90 under the unproved positional hypothesis H51) |

All entries are "proved on paper modulo the inherited lemmas" (list in section 6), not machine-checked.
The N = 2^17 column additionally rests on Lemma 5.1 / Proposition C of `r3k-rederive.md` being read for the
fold-sample counts [6,6,6,6,6,5,5], with only their parameter-dependent inputs re-derived (section 2.4).
The rule change is not in the code, not compiled, not run through the prover.

Exact remaining obstruction (section 7), in one line each:
* N = 2^16 / 2^17, current rules: the proof must cover 672 (688) designated mixed words by a transversal
  that contains a rigid reserve of 973 (982) pads; a designated word with all 16 pads in the reserve has
  probability 2^-17.13 (2^-16.88). Removing it needs a statement about fixed field constants (cross-family
  independence of the two basis towers: d_pos >= 7, or (XF), or theta_j), which is OPEN, or a reserve chosen
  after the mixer (design sketched in rs-cross section 7, probability not computed).
* N = 2^13: in addition Lemma 5.1 (the "+13" of the fold-coefficient rows on U) has no proof, with or
  without a rule change; and for the stock mixer a bound of the form "for every position set" below
  2^-35.2 is FALSE (section 4).

---------------------------------------------------------------------------------------------------
## 1. What I did

1. Read `clearview.md`, `cv-rank.md`, the five notes in full, `r3k-rederive.md` sections 0-9 (Lemma P, T,
   Theorem R+, 5.1-5.3, Proposition C, 6, Lemma 5.1, Theorem F, 9); `compact_mask.rs` `Layout::visit` / `mask`
   / `extend_weights`, `commitment.rs` `NovelBasis`, `evaluate_rows`, `beep/mod.rs` `Policy::new`,
   `positions`, the x_0 = 0 rejection. Not read: `cv-review.md`, `cv-reduce.md`, `cv-geoms.md`,
   `cv-redteam.md`, `docs/zk-unsalted.md` section 10 beyond their consolidation in `clearview.md`;
   `r3k-rederive.md` sections 10-13.
2. Recomputed every matching tail and constant with my own code (`tails.c`, `tails2.c`, `exact.py`,
   `capprob.py`, `shellprob.py`).
3. Checked the field facts with my own GF(2^128) code (`gfchk.py`, bit-serial multiplication, basis as in
   `NovelBasis::new`).
4. Reproduced every reported generic-challenge (CV) failure on an exact model, crossing the authors
   (rs-mixer's Proposition NEG on rs-force's model, which has the coefficient rows and the data side), with
   controls; and ran one new family of my own. Tool: a scratch copy of `force.c` (`rforce.c`) with two
   added position families and one option; its pad side was validated by its author against the executing
   prover (15 dumps, 0 mismatches); I did not repeat that validation.

---------------------------------------------------------------------------------------------------
## 2. Verdict per claimed statement

### 2.1 rs-geoms

| statement | verdict | basis |
|---|---|---|
| Layout table (start, first_block, kb, Z, B), k*, n - k* | CORRECT | RECOMPUTED from `Layout::visit` (`exact.py`) |
| Degrees (A) 3,038 / 3,150 / 3,318, (A7) 2,508 / 2,508 / 2,738, (B7) 60(kb+83) / 60(kb+85), c_E, c_U | CORRECT | RECOMPUTED by formula; (A), (A7), (B7) nonzero for every position set: RE-DERIVED (Vandermonde on an initial segment of pad words, then Lemma 4.4 one point at a time, span so far smaller than the column count) |
| Reserve sizes 973 / 982 / 1,245; at most 966 / 975 / 1,236 reserved candidates per final lane | CORRECT | RE-DERIVED (each residue class mod 128 holds 7 or 8, resp. 9 or 10, reserve pads) |
| Lemma S1 for general (nu, nu7) | CORRECT | RE-DERIVED (the O_s of level <= 3 have fold-0..2 slices only; fold-3 lane vectors lie in eps_0 (x) eps_1 (x) eps_2 (x) F^2, so eta kills them on lanes 1..7) |
| Theorem F (K1 any block set on which D1 is injective) | CORRECT | RE-DERIVED |
| p_fix = 2^-17.1211 (2^16), 2^-16.8711 (2^17), dominant terms 2^-17.1320 / 2^-16.8840 | CORRECT | RECOMPUTED to 4 decimals for all seven B |
| Theorem U (every position set, current rules, 2^16 / 2^17) | CORRECT modulo INHERITED (IND, 5.1, Proposition C, Theorem R+, Lemma 5.1) | RE-DERIVED: K_mix is a function of (positions, challenges), pi is independent of it, so one fixed-K tail suffices; no hidden union |
| Lemma N1, N2, tails p_nul, p_big <= 2^-221, p_IH <= 2^-200 | CORRECT | RE-DERIVED; RECOMPUTED (p_nul[1,6,7,8] for all seven, p_big -221.8 .. -274.3, p_IH -200.4 .. -204.2) |
| Theorem C (d_pos >= d), table at d = 7 | CORRECT as a conditional statement | RE-DERIVED: B_ex depends on pi only, S' on (pi, positions), (B*) conditional on both, Lemma N2 uniform in K_mix; constants 187,300 and 120,136 RECOMPUTED. The hypothesis is OPEN |
| Theorem R (rule change), p_rule 2^-316.6 / 2^-316.6 / 2^-319.9 (uniform rule), 2^-323.9 / 2^-323.7 / 2^-320.8 | CORRECT modulo INHERITED | RECOMPUTED (-316.66, -316.59, -319.93; -323.94, -323.68, -320.80) |
| Theorem 13 (2^13, under H51 and HW_d), c_T = 132,780, p_def table | CORRECT as a conditional statement | degree sum RECOMPUTED by hand (100,259 + 32,521); p_def[1..8] RECOMPUTED. HW_2 is FALSE for some position sets (Proposition NEG and section 4), so it is a genuine restriction |
| "equivalently (CV) fails" (section 0) | REPAIR | only "rank(V G) = rank_U(nc) + 13 implies (CV)" holds in general (already in `clearview.md` 5.1); harmless |

### 2.2 rs-mixer

| statement | verdict | basis |
|---|---|---|
| Lemma 1(b), Lemma 2, systems (S1F), (W) | CORRECT | RE-DERIVED |
| Theorem S (stock, 2^16, 2^-17.12) | CORRECT modulo INHERITED | same statement as Theorem U of rs-geoms, independently obtained |
| Floor 2^-15.9671 (1,024 reserve), dead term 2^-17.132, tails of 6.2 | CORRECT | RECOMPUTED (exact rational -15.96709; all four rows of 6.2 to 3 decimals) |
| Proposition NEG | CORRECT | RE-DERIVED; field facts RECOMPUTED; RUN on rs-force's model: leak 1, (CV) fails for q = 0 and q random (`logs/shell13.log`). Probability 2^-38.552 RECOMPUTED |
| "the supremum over position sets is at least 2^-38.55"; Remark 4 | CORRECT, NOT SHARP: REPAIR | the partner block need not be a revealed pad block: with level-1 rows [32,64) the zero-region blocks 24..31 are partners of the mixed blocks 56..63, so 64 more words qualify and the level-0 set only has to make pads clear. Supremum >= 2^-35.21 (section 4). The conclusion "no analogue at 2^16 / 2^17" stands (section 4.3) |
| Proposition R and corollary | CORRECT modulo Theorem M; theta_j OPEN | RE-DERIVED |
| Theorem P, table of 5.1 | CORRECT | RE-DERIVED (minimal violator, tau >= 1, all E coordinates into T); RECOMPUTED all 16 entries to 3 decimals; leading terms exact (-310.0514, -316.0234, -319.9562, -325.9282) |
| Corollary P16 | CORRECT modulo INHERITED | constants RECOMPUTED (-113.117 / -113.199 / -113.685 / -114.078) |
| Corollary P17 | CORRECT at the level of a transfer (author's own label) | see 2.4 |
| Corollary P13 (mixer part) | CORRECT | RE-DERIVED; (CV) at 2^13 stays open, as the note says |
| Rule P_g table | NOT CHECKED | |
| "on the complement (CV) holds for every q" (also in rs-geoms, rs-cross, cv-rank) | REPAIR (wording) | the event delta_d of Proposition C depends on q. Correct form: for every fixed q the probability bound holds, uniformly in q. This is what eps_CV needs |

### 2.3 rs-cross

| statement | verdict | basis |
|---|---|---|
| Theorem M' (under (XF), (R)) | CORRECT as a conditional statement | RE-DERIVED all three steps; Step 3 uses Proposition W, which I RE-DERIVED for kb = 270 (windows 288 + 32(u-1) + [0,28) lie in the mixed region) |
| Lemma R (i) | CORRECT | RE-DERIVED. (ii) READ only |
| Theorem CV-rank' numbers 2^-110.48, 2^-66.99, Pr[m >= 2] = 2^-5.7 | CORRECT | RECOMPUTED |
| "dead-word set is a function of pi alone" | CORRECT | trivial |
| Section 4, tail coincidences: kernel dimension exactly 2w + 1 for every w, three geometries | CORRECT | RECOMPUTED with own code (`gfchk.py`: F_2 elimination on S_b(x^i), S_{b+3}(x^(j+3))) |
| Corollary S (t(pi) = 0, every position set, 184,642 rho = 2^-110.506) | CORRECT modulo INHERITED | RE-DERIVED: Theorem M with t = 0 needs no positional input. Consistent with the forced failures: a captured block has 8 dead words |
| Seed rule | CORRECT as stated; rule change, 30,916 words only | |
| Section 7 design | NOT A THEOREM (author says so) | see section 7 below |

### 2.4 Inherited statements as used at other geometries (item (v) of the task)

* Lemma 5.1 of `r3k-rederive.md` uses the geometry only through (A), (B7) and the tensor table; READ for
  2^16 with kb = 242 / 106 / 25 (K' = [0,24) u [kb, kb + 84), dim S' <= 101 < 108) and for 2^17 (44 + 66 =
  110 block slices, dim S' <= 103, K' of 110 blocks). No step uses kb = 270. Its stage 1 is valid for every
  set of distinct positions. I did not re-derive the row table at N = 2^17; rs-geoms and rs-force report
  entrywise agreement with the executing prover on dumps at 2^17.
* Proposition W of `cv-rank.md` is proved for kb = 270 only and is used only by Theorem M' and by the
  30,916 line. Nobody uses it elsewhere.
* The reserve of `cv-rank.md` was reused by rs-force at other sizes (flagged there). It is contained in
  the 2^13 reserve of rs-geoms, so "dead" in those runs is dead for the larger reserve too.

### 2.5 rs-special

| statement | verdict | basis |
|---|---|---|
| Theorem K (a) | CORRECT | RE-DERIVED (dimension of W_pos); the formula gives 1,145 and 1,281 for generic positions and 7 d1 + dx = 114 / 66 / 38 for the lowest positions, matching rs-force's independent runs |
| Theorem K (b), (d) | READ, no error found | not load-bearing for any bound |
| Proposition F, Lemma D, Lemma LP | CORRECT | RE-DERIVED (LP), READ (D, F); constants of section 7 RECOMPUTED (0x116, 0x117, 0x1177c .., 0x10116, 0x10117) |
| Lemma U, Theorem SZ'' (bound D/(2^128 - 1), no extra 2^-128 event) | CORRECT given the inherited claim chain and degree bound D | RE-DERIVED: lam_claim has coefficient 1 on c0_6 for all challenge values |
| Probabilities F_0 u F_1 = 2^-11.133 / 2^-20.945 / 2^-22.945 | CORRECT | RECOMPUTED exactly |
| eps_O'' | not bounded (author says so) | |

### 2.6 rs-force

| statement | verdict | basis |
|---|---|---|
| Lemma R (Rado form) | CORRECT | RE-DERIVED (multilinear expansion, distinct monomials, defect form) |
| Proposition CAP, BOOL(g, b) | CORRECT | RE-DERIVED; RUN on fresh seeds: 30,916 b = 2 leak 1 / 127 lanes holds; 62,280 b = 5 leak 1 / 127 lanes holds; 3,692 b = 3 leak 1 |
| Probabilities with generic challenges: 2^-569.97, 2^-660.33, 2^-659.32, 2^-675.17, 2^-674.44 | CORRECT | RECOMPUTED exactly |
| Probabilities with two Boolean folds: 2^-453.72, 2^-476.00 .. | CORRECT for the union over the four Boolean patterns of (x_5, x_6); REPAIR of the text | section 4 of the note defines F(g, b) with the last g challenges "equal to 0"; that single pattern has 2^-455.72 / 2^-478.41 / 2^-477.40 / 2^-481.24 / 2^-480.52 (RECOMPUTED). The published numbers are the union over {0,1}^g, which is the event of the variant BOOL |
| Family TB (7 blocks on 8 pads leak 4, 6 on 7 hold, at 3,692) | CORRECT on a fresh seed | RUN. The loss is in the coefficient rows: rank(nc G) = rank_M(nc) = 1,281, rank(V G) = 1,290 |
| Verdict 1: "Nothing the current proof charges ever costs rank" | REPAIR | true for the instances run; FALSE as a general sentence: at N = 2^13 one dead word leaks for the position sets of Proposition NEG and of section 4 below. rs-force's forced-position families did not include a fully opened level-1 shell |
| Section 4, "cheapest failure found", "no proof can give eps_CV below 2^-453.7 at 3,692", and the reasoning "a level-0 opened lane is the only functional that can be supported on few coordinates" | SUPERSEDED at N = 2^13 | section 4 below: 2^-405.27 with generic challenges (against 2^-569.97 generic there) |
| Random run (3,200 / 1,375 / 210 samples, 0 failures) | evidence only, as the note says | not repeated |

---------------------------------------------------------------------------------------------------
## 3. The task's seven attack questions

(i) Positional claims verified on samples but stated for all position sets: none found among the
    statements labelled PROVED. d_pos >= 7, (XF), theta_j, H51, HW_d are all labelled open or hypothesis.
(ii) Adaptive reserve or order outside the union bound: none. Theorem U / S: K_mix depends on (positions,
    challenges), independent of pi. Theorem C: B_ex is a function of pi; Lemma N2 is uniform over K_mix.
    Theorem P is uniform over the whole admissible class. Proposition R: B(pi) fixed before the positions.
(iii) Quantifier order: every bound is "for every fixed q and every fixed position set, probability over
    (pi, scales, challenges)". The sentence "on the complement (CV) holds for every q" is loose (2.2).
(iv) Special position sets: not excluded. Theorem U, Theorem R, Corollary S, P16 are stated with
    rank_U(nc), whatever it is; (A), (A7), (B7) are nonzero polynomials for every set of distinct positions.
(v) One geometry reused for another: section 2.4.
(vi) Forced experiments that do not realise their event: the partial forcings are flagged by rs-force
    (ok=0). rs-geoms' "forced dead words in K_mix" does not test Theorem U's bad event: the model drops
    the affected blocks and rebuilds K_mix, i.e. it exercises the design of Theorem C. rs-cross' dead-word
    runs are on the positional core without challenge slices. Both are flagged by their authors.
(vii) (CV) failures with generic challenges: section 4.

---------------------------------------------------------------------------------------------------
## 4. (CV) failures with generic challenges: reproduced, extended, honest probabilities

### 4.1 Family SH(b) at N = 2^13 (new; PROVED; RUN)

Geometry: key-switch authorization, 64 blocks, pads = blocks [0,24), zero region = blocks [24,35), mixed
blocks [35,64); 58 level-0 and 33 level-1 queries.

**Claim.** Let the level-1 position set contain [32,64), the level-0 position set contain [0, 2^b)
(0 <= b <= 5), and let (k, l') be a mixed word with 56 <= k <= 63 whose 16 pads pi(128 k + 16 l' + l), l < 16,
are all below 16 * 2^b. Then for all challenges with (N) and all scales a combination of nc rows cancels
all pads and equals D -> sum_l e0[l] D[128 k + 16 l' + l - start], a nonzero functional of 16 data words.
(CV) fails for every q that is not a multiple of it.

Proof. S_5 is F_2-linear with kernel span(1, .., x^4) and S_5(x^5) = 1, so S_5(beta_q) = 1 on [32,64) and
V_q = (v_q, v_q) on blocks [0,32) u [32,64), with (v_q) a basis of F^32 (32 distinct points, deg X_j = j).
The span of lane l' of these 32 rows contains e0 (x) delta_l' (x) (delta_j + delta_{j+32}) for every j < 32.
For 24 <= j < 32 block j is in the zero region, so on every honest message this is the word functional
sum_l e0[l] m[128 (j + 32) + 16 l' + l]. Level-0 rows [0, 2^b) put the pads below 16 * 2^b in the clear
(invertible 2^b x 2^b evaluation matrix). Subtract the 16 scaled pads. QED

Proposition NEG of rs-mixer is the case j = 3, b = 5 (partner = the revealed pad block 3).

RUN (`logs/shell13.log`, rs-force's model with my two position families, seed 77, exact path):

| level 0 contains | level 1 contains | forced | result |
|---|---|---|---|
| [0,4) | [32,64) | nothing | holds, 7 data-free identities |
| [0,4) | [32,64) | word (60, 3): 16 pads in [0,64) | **FAILS, leak 1** (q = 0 and q random) |
| {0} | [32,64) | word (57, 6): 16 pads in [0,16) | **FAILS, leak 1** |
| [0,4) | [32,64) | word (40, 3) in [0,64) (control: partner block 8 is a pad block, not clear) | holds |
| [0,4) | [32,64) | word (35, 3) in [0,64) (control: partner pad block 3 not clear at b = 2) | holds |
| [0,4) | [32,64) | 15 of the 16 coordinates of word (60, 3) | holds |
| random | [32,64) | word (60, 3) in [0,64) | holds, 4 identities |
| [0,4) | random | word (60, 3) in [0,64) | holds |
| [0,32) | [32,64) | word (35, 3) in [0,512) (Proposition NEG) | **FAILS, leak 1** |

Every prediction is met.

### 4.2 Probabilities (exact rationals, ideal mixer law, uniform distinct positions; `shellprob.py`)

Pr[level-1 set contains [32,64)] = 2^-293.20.

| b | Pr[level-0 set contains [0, 2^b)] | Pr over pi [some qualifying word captured] | joint (honest verifier) |
|---|---|---|---|
| 0 | 2^-7.14 | 2^-115.30 | 2^-415.65 |
| 1 | 2^-14.31 | 2^-99.33 | 2^-406.84 |
| 2 | 2^-28.72 | 2^-83.35 | **2^-405.27** |
| 3 | 2^-57.86 | 2^-67.36 | 2^-418.42 |
| 4 | 2^-117.54 | 2^-51.36 | 2^-462.11 |
| 5 | 2^-243.95 | **2^-35.21** (71 words: 64 and the 7 of block 35) | 2^-572.37 |

Consequences.
* **eps_CV >= 2^-405.27 at 3,692 data words, with fully generic challenges**, for every q that is not a
  multiple of a single-word functional. This replaces rs-force's 2^-453.72 (two Boolean folds) and
  2^-569.97 (generic). It is 305 bits below the target, so the target is not refuted. Minimality is not
  proved.
* For the stock mixer at N = 2^13, **sup over position sets of Pr over the mixer >= 2^-35.21**
  (rs-mixer: 2^-38.55). No per-position-set theorem can go below that; any 2^-100 statement at 2^13 under
  current rules must use the joint law of positions and mixer.
* Under the rule "no pad below 1,280 is selected" the hypothesis is impossible.

### 4.3 No analogue at N = 2^16 / 2^17 (RE-DERIVED; RUN)

A fully opened level-1 shell [2^s, 2^(s+1)) needs 2^s <= 28, so s <= 4 and the pairs are (j, j + 16), j < 16.
The partner j + 16 <= 31. A word-level functional of a mixed word alone needs j in the zero region, i.e.
j >= 24: impossible. A pair "pad word + mixed word" exists only at 62,280 data words (kb = 25, blocks
25..31 with pad blocks 9..15); its pad word consists of pads 1,152 and above, which no set of 38 level-0
positions puts in the clear, and the lane rule (pad mod 128 != lane) forbids the mixed word from
cancelling the pad word. RUN at 62,280 (`logs/shell16.log`): level 0 containing [0,32), level 1 containing
[16,32), word (27, 3) captured in [0,512): holds; lowest 38 + 28 positions with word (25, 5) captured: holds;
7 blocks confined to [0,2048): holds; CAP(5) leaks 1, as it must.

### 4.4 The other known families (reproduced; `logs/repro.log`)

CAP(b), BOOL(g, b), TB as in section 2.6. Honest probabilities at N = 2^16 / 2^17 stay at rs-force's
values: 2^-476.0 .. 2^-475.0 and 2^-478.8 .. 2^-478.1 (two Boolean last folds, union over patterns),
2^-660.3 .. and 2^-675.2 .. with generic challenges.

None of these events contradicts a claimed upper bound: in each, a designated word is dead for the
reserve of the proof (captured block: 8 dead words), or the rule change makes it impossible, or it lies
among the events of Theorem P (TB).

---------------------------------------------------------------------------------------------------
## 5. Numbers recomputed (own code; all agree with the notes to the printed digits)

* `cv-rank.md` p_1..p_8: -15.5742, -32.1904, -49.3873, -66.9980, -84.9303, -103.1259, -121.5442, -140.1557.
* p_fix: -17.1211 (B = 242, 270, 406, 487), -16.8711 (B = 542, 787, 896). (S1F) t = 1..8 and (F) at 2^16, (F) at
  2^17 t = 1, 2, (W) and p_def at 2^13 t = 1..8: as in rs-mixer 6.2 and rs-geoms section 8.
* Rule P universal sum: rw = 64 / 80: -325.928 / -319.956 (29 blocks), -319.801 / -313.829, -319.485 / -313.513,
  -318.308 / -312.336, -317.783 / -311.811, -317.474 / -311.502, -316.398 / -310.426, -316.023 / -310.051.
* Theorem C: p_nul[7] = -121.544, -120.436, -116.307, -114.465, -111.880, -108.102, -106.787.
* Exact rationals: dead-word terms -15.6054, -121.5528, -17.1320, -16.8840, -106.8235; floor -15.96709;
  NEG -38.5520; position events -243.951, -293.205; L4 -11.1329, -20.9454, -22.9451; 184,642 rho = 2^-110.5056;
  187,300 rho = 2^-110.4850; (7,469 + 132,780) rho = 2^-110.902; Schwartz-Zippel (D + 1) rho = 2^-110.275,
  2^-107.198, 2^-106.189 (the notes' -110.27, -107.19, -106.18 are upper roundings).
* Field: S_b(x^i) = 0 for i < b, S_b(x^b) = 1 (b < 19); additivity; zero / one pattern exhaustive for
  q < 2^13, b < 13; tail-coincidence kernels of dimension 2w + 1 at all three geometries.

---------------------------------------------------------------------------------------------------
## 6. Hypotheses of the composed bounds (named)

Policy parameters: `Policy::new(15 or 16, [6,8], 18, 3, data, Some([14,10]))` (N = 2^16),
`Policy::new(17, [6,8], 18, 3, data, Some([14,10]))` (N = 2^17), `4-7~12-11`, grinding 13 (N = 2^13);
PAD_WORDS = 3072; first fold 4, second fold 3; 38 / 28 queries (58 / 33 at 2^13).

INHERITED, re-derived by none of the five authors nor by me:
1. Proposition IND: the honest prover's public datum is within eps_coll of the product experiment (pi,
   scales, positions, challenges independent; challenges uniform, x_0 != 0).
2. That (D3) is a nonzero polynomial (sample-point argument of `r3k-rederive.md`), and the degree counts
   15, 18, 39 of (D2), (D3), (C).
3. The degree bound D of Theorem SZ' / SZ'' (not used by the table of section 0).
4. The real sampler against the ideal per-lane injection (factor 1 + 2^-35.6 at most).
READ by me without finding an error, not re-done: Lemma P, Lemma T, Theorem R+, 5.1 - 5.3, Proposition C,
Lemma 5.1 of `r3k-rederive.md`.
For the rule-change column additionally: the rule is not implemented; every earlier measurement, and
every other part of the security analysis that counts on pad reuse, is about the stock candidate list.

Composition used for the table: current rules = Theorem U of rs-geoms (= Theorem S of rs-mixer at 2^16);
rule change = Corollary P16 / P17 of rs-mixer (rule P_80, system (F), universal Theorem P), whose constants
are slightly weaker than Theorem R of rs-geoms and need no (A7).
Alternative rule at 30,916 data words only: seed rule of rs-cross (Corollary S), 2^-110.5.

---------------------------------------------------------------------------------------------------
## 7. The exact remaining obstruction

1. **N = 2^16 / 2^17, current rules.** Every available proof passes through one partial transversal that
   contains a rigid reserve (Lemma S1 needs lanes {0, 8..15} of 63 / 64 pad words and lanes 1..7 of 58).
   The 8 kappa = 672 / 688 words of a column basis K_mix must each have a pad outside the reserve.
   Pr[some designated word is dead] = 2^-17.13 / 2^-16.88, and this is the whole bound. Three ways out,
   none closed:
   * tolerate d - 1 dead words: needs "no nonzero combination of the 38 level-0 block slices
     X_{8k}(alpha_p) and 28 level-1 block slices X_k(beta_q) is supported on fewer than d mixed blocks"
     (d = 7 gives 2^-106.7 .. 2^-111.8), or (XF) of rs-cross, or the averaged form theta_j of rs-mixer.
     These are statements about fixed constants of two different subspace-polynomial towers. Proved:
     single family only (Proposition W, kb = 270), and the absence of tensor-type coincidences above the
     tower bottom (rs-cross section 4, recomputed). The best available tool (degree count) gives about
     2^-9 per position where 2^-85 is needed;
   * a reserve chosen after seeing pi (three aligned pad windows per level-0 lane): the algebra uses
     single-family statements only, but the failure probability needs a union bound over covers of the
     3^15 choices; a first-moment argument gives nothing (the expected number of blocked choices is
     again 2^-17). Not proved by anyone;
   * a public rule change (table of section 0), or the prover-side rank check of `clearview.md` section 9.
2. **N = 2^13.** (a) Lemma 5.1 (the 13 functionals O_s independent modulo span(nc) on F^U) has no proof:
   its block-level stage needs 108 blocks and K_U has 53. At word level the level-0 and level-1
   generators already span 210 of the 212 dimensions of the odd lanes, so the missing statement is
   again a cross-family rank statement about fixed constants (a Khatri-Rao matrix of the vectors
   xbar_p (x) V'_p against the level-1 lanes), needed for all but 2^-100 of the honest position sets.
   H51 failing would not by itself be a (CV) failure; it is a hypothesis of the proof. (b) For the stock
   mixer every mixed word is designated (232 words, reserve 1,245 pads): 2^-12.81, and by section 4 a
   per-position-set bound below 2^-35.2 is false.
3. Truth versus proof. The cheapest failures known have honest probability 2^-405 (2^13), 2^-476 (2^16),
   2^-479 (2^17). Nothing found suggests that the true eps_CV is anywhere near 2^-100; what is missing is
   a proof.

---------------------------------------------------------------------------------------------------
## 8. Files (`/tmp/claude-0/s/819529963963/scratchpad/rs/review/`)

* `tails.c`, `tails2.c`, `logs/tails.log`, `logs/tails2.log`: matching tails (long double log-sums; no
  outward rounding: they are a check of the authors' certified sums, not certificates).
* `exact.py`, `logs/exact.log`: exact rational constants, layouts, degrees.
* `capprob.py`, `logs/capprob.log`: CAP / BOOL probabilities (single Boolean pattern).
* `shellprob.py`, `logs/shellprob.log`: family SH(b).
* `gfchk.py`, `logs/gfchk.log`: own GF(2^128) and novel-basis checks, tail coincidences.
* `rforce.c` (scratch copy of `rs/force/force.c` plus position families 30, 31 and option `wordblock=`),
  `gf_force.h`, binary `rforce`; `logs/shell13.log`, `logs/shell16.log`, `logs/repro.log`.
  Example: `./rforce n=13 data=3692 exact=1 seed=77 pos=30 posarg=2 posarg2=32 wordcap=2 wordblock=60 wordlq=3`.

Not done by me: an independent row model (the exact runs use rs-force's model); any run on the executing
prover; the rule-P_g table; Lemma R (ii) of rs-cross and Theorem K (b) beyond a reading; a check of
Proposition IND; anything at 2,048 pads.
