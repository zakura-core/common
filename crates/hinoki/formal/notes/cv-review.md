# cv-review: adversarial review of the five clear-view notes (salted protocol, PAD_WORDS = 3,072)

Reviewed: `cv-reduce.md`, `cv-layers.md`, `cv-rank.md`, `cv-geoms.md`, `cv-redteam.md` (same directory).
Scope: clear-view zero knowledge (A4) of the SALTED Hinoki protocol with `PAD_WORDS = 3072` only, pinned
geometries (Recovery `6-8~14-10`, recursive_k 3, grinding 18: N = 2^16 and 2^17; key-switch authorization
`4-7~12-11`, grinding 13: N = 2^13). Honest-verifier, one proof, stock prover path. Nothing under
`/home/user/common` was edited by me (I ran `lake build HinokiZK.ClearView` once; it only writes build
artefacts). No commit. Everything of mine: `/tmp/claude-0/s/819529963963/scratchpad/cv/review/`.

Status words: CONFIRMED (re-derived or recomputed by me), READ (read in the source by me), RUN (my run,
log named), INHERITED (not re-derived by anyone in this round), PAPER (argument in this note, not
machine-checked), NOT DONE.

---------------------------------------------------------------------------------------------------
## 0. Verdict

1. **No break of honest-verifier zero knowledge was found by me either.** No claimed theorem is WRONG.
   Two need repair (section 3), one hypothesis is new (section 3.1), one arithmetic slip (138 coins, not
   140).
2. **(A4) is NOT proved with a cryptographically small error at any geometry.** What is proved:
   * the reduction (A4) <= eps_pre + eps_CV is correct (two independent derivations agree; linear core in
     Lean, builds);
   * eps_pre <= n_P * 2^-260.99 for the pre-opening layers (paper proof by code reading; I did not re-read
     those 5,000 lines; supported by the forcing runs of `cv-layers.md`);
   * for the opening, the only unconditional bound is eps_CV <= 2^-15.57, and only for N = 2^16 with
     30,916 data words, modulo inherited lemmas (`cv-rank.md`). That is a proof-technique limit, not a
     measured failure rate, but it is all that is proved.
3. **The exact obstruction is one statement about (mixer seed, position sets)**, (O') in section 6:
   outside probability eps_O' the generic rank of the view on the pads equals its rank on the message
   space minus the claim. Given (O'), the opening error is eps_O' + 2^-106.18 at worst, for EVERY claim
   vector q (section 3.1). eps_O' is unknown. My runs add 0 failures in 152 + 57 = 209 fresh honest
   (seed, positions) samples, each certified for all q at once (section 2.2); that bounds nothing below
   about 2^-4 per geometry.
4. **The red team's malicious-verifier leak is real and reproduced; it is outside the model** (section 4).
   Under Fiat-Shamir its probability is at most 2^-890.
5. New structural facts found in this review:
   * (CV) is false for suitably chosen q at any fixed public datum (paper argument, 5.1 item N1); so a
     measurement or a Schwartz-Zippel certificate at one q does not transfer to another q. The transfer
     is repaired by measuring at q = 0 (Theorem SZ', section 3.1).
   * Honest position sets are NOT in "general position" with probability about 2^-11.1 (N = 2^13),
     2^-20.9 (2^16), 2^-22.9 (2^17): a level-0 position below 8 together with level-1 position 0 (or
     8..15 with 1) creates an extra identity, because the two basis towers agree at the bottom
     (S_3(x^3) = 1 = S_0(1)). It is data-free (RUN), so it is not a leak, but any bound that goes through
     "rank = n - k*" cannot be better than these numbers (section 3.2).

---------------------------------------------------------------------------------------------------
## 1. What I checked and how

READ by me (repository at HEAD, unmodified): `pcs/beep/mod.rs` l.120-163 (`Policy::new` guard,
`view_count`), l.205-232, l.425-440 (`commit` salts both trees), l.505-760 (sampling, `final_rows`,
`batch_weights`, `bind_low`), l.760-1005 (`prove_or_verify`, all of it); `pcs/beep/compact_mask.rs`
l.1-125 (`visit`, `mask`, `extend_weights`); `transcript/mod.rs` l.60-110 (`field` = 16 fresh bytes,
uniform on F); `pcs/commitment.rs` l.200-330 (`NovelBasis`, `evaluate_rows`);
`pcs/ring_switch/trace_packing.rs` l.80-160; `pcs/mod.rs` l.340-400 (`Opening::prove`).
Not read by me: `gkr/`, `binary_sumcheck.rs`, `pallas_gate_sumcheck/`, `masked_pallas.rs`,
`fp64_bit_sumcheck.rs`, `bitz/mod.rs` (the basis of Theorem L).

Own code (`cv/review/`):
* `gfr.h`: my GF(2^128) arithmetic (Karatsuba on pclmul, shift reduction; self-test against a bit-serial
  reference on 20,000 products, inverse, X^128 = X^7 + X^2 + X + 1) and Gaussian elimination.
* `rv.c`: reads a dump of the executing prover's pad map V G (extracted by finite differences of real
  proofs under replayed coins, earlier round) and recomputes ranks with my arithmetic.
* `dpos.c`: my own novel-basis code (from `NovelBasis::new` / `scaled_at`) and positional-distance
  certificate for N = 2^16, 30,916 data words.
* `nums.py`: matching tails p_t, Schwartz-Zippel degree D, probabilities. `mixer_bool.py`, `advq.py`.

Existing binaries, my runs (their code, my seeds and arguments; logs in `cv/review/logs/`):
* slow path of the `cv-geoms` harness (real `commit_salted`, `bind`, `prove`, `verify`; exact kernel,
  full classification of K V iota) with q = 0 on fresh honest transcripts: `qz_*.log`, `qz2_*.log`;
* the 3,072-pad lab `r3-inst` for the Boolean-fold and low-position runs: `rt_*.log`.

---------------------------------------------------------------------------------------------------
## 2. Results of my computations

### 2.1 Own linear algebra on the executing prover's pad map (RUN `logs_rv.txt`)

Three dumps (N = 2^16, 30,916 data words, 3,072 pads, seeds 7101, 7102 trial 0 and 1): with my
arithmetic rank(V G) = 1,158, kernel 280, rank(nc G) = 1,145, the 14 coefficient rows add 13; mixer list:
0 rule violations, every pad used, largest cluster 22 to 23; 138 challenges in the opening's challenge
log. Agrees with the harness and with `cv-rank.md` 10.1 on every number.

### 2.2 q = 0 certificates on fresh honest transcripts, all five geometries (RUN)

Why q = 0: section 3.1. Each line is a fresh mixer seed and fresh Fiat-Shamir positions and challenges,
real prover, exact left kernel, every kernel vector classified on all data coordinates.

| geometry | transcripts (batch 1 + batch 2) | rank(V G) / kernel | = n - k* | kernel = structural identities + claim chain | data-seeing directions |
|---|---|---|---|---|---|
| ks13, N = 2^13, 3,692 | 40 + 16 | 1,294 / 50 | all | all | 0 |
| js2, N = 2^16, 30,916 | 40 + 0 | 1,158 / 280 | all | all | 0 |
| pay16, N = 2^16, 62,280 | 40 + 0 | 1,403 / 35 | all | all | 0 |
| k69, N = 2^17, 69,332 | 16 + 24 | 1,462 / 492 | all | all | 0 |
| ksv17, N = 2^17, 114,581 | 16 + 17 | 1,816 / 138 | all | all | 0 |

Batch 1: 152 transcripts, all finished (`qz_*.log`, EXIT 0). Batch 2 (`qz2_*.log`): k69 finished (24);
ks13 and ksv17 were stopped by me at 16 and 17 completed transcripts to close the review (their logs have
no EXIT line); pay16 never started. Total 209 transcripts, 0 exceptions.

### 2.3 Recomputed numbers (RUN `logs/nums.log`)

* Matching tails of `cv-rank.md` section 4: log2 p_t = -15.5742, -32.1904, -49.3873, -66.9980, -84.9303,
  -103.1259, -121.5442, -140.1557 (t = 1..8); largest term always "t dead words", equal to the exact
  rational C(1936, t)(966/3048)^(16 t). Identical to the note to 4 decimals. CONFIRMED.
* Degree of Theorem SZ: my sum gives D <= 216,676 / 1,828,066 / 3,678,448 (N = 2^13 / 2^16 / 2^17); the
  note has 216,750 / 1,828,146 / 3,678,532 (rounded up). 2^-110.27 / 2^-107.19 / 2^-106.18. CONFIRMED.
* Field coins of one opening: 2 + 3 + (2 * 38 + 14) + 2 + 41 = **138**, binding points included (challenge
  log: 138). `cv-reduce.md` says 140: arithmetic slip, immaterial.

### 2.4 Positional distance d_pos, own code (RUN `logs/dpos_*.log`)

d_pos >= 7 is the hypothesis of the strong line of Theorem CV-rank. My independent implementation:

| position sets | sets | certified d_pos >= |
|---|---|---|
| uniform random | 700 | 10 (limit of the certificate): all |
| level-0 classes = level-1 positions (p >> 3 = q), 28 consecutive | 150 | 8: all |
| two 16-cosets of level-0 classes + one 16-coset of level-1 positions | 150 | 10: 149, 8: 1 |
| full 32-coset of level-0 classes + level-1 positions 0..15 (family 17) | 20 | 7: all; removing the 7 mixed blocks = 0 (or 13) mod 32 drops the rank by one, restoring any one of them does not: **d_pos = 7 exactly**, 20 of 20 (in one of the 20 sets the 66 slices have rank 65 before any removal; same behaviour relative to 65) |
| full 32-coset of level-0 classes, level 1 random (family 18) | 20 | 8: all; 8 blocks = 24 mod 32 carry a codeword |
| full 32-coset of level-0 classes + 28 points of one aligned 32-coset at level 1 (my attempt at 6) | 40 | 7: all; no codeword on (blocks = kappa mod 32) minus one, any kappa |

So "d_pos = 7 is attained, nothing below 7 found" is CONFIRMED with independent code. Why my attempt at
6 fails (PAPER, heuristic): a weight-6 word needs delta_kappa(k mod 32) v(k >> 5) from the level-1 side
too, i.e. a coefficient-extraction functional supported on at most 28 points of a 32-coset; the
butterfly twiddles of a coset with base >= 256 are not in F_2, so that functional has full support.

### 2.5 Boolean fold challenges (RUN `logs/rt_bool_*.log`, `rt_gen_*.log`, `mixer_bool.py`)

Seven fresh lab instances, N = 2^16, 30,916 data words, real mixer, all seven folds = 1, level-0
position 0 forced: leak dimension 0, 1, 1, 2, 0, >= 4, 1 (the test has 4 directions). Prediction from the
mechanism: number of mixed blocks b with pi(128 b + 127) < 16 is about Poisson(16 * 242 / 3048 = 1.27),
so a leak with probability 0.72; 5 of 7 observed. On the three real-prover mixer lists: 0, 0 and 2 such
blocks. Two controls with generic folds and level-0 position 0: leak 0, deficit 0.

### 2.6 Low-position coincidences (RUN `logs/rt_low_*.log`; prediction made before the run)

| level-0 position, level-1 positions (others random) | predicted extra identities | measured deficit | leak |
|---|---|---|---|
| 5; 0 | 1 | 1 | 0 |
| 9; 0 | 0 | 0 | 0 |
| 9; 0 and 1 | 1 | 1 | 0 |
| 8; 1 | 0 (my first prediction) | **1** | 0 |

The last line corrected my derivation: the e0-fold of level-0 row p is sum_l' X_l'(alpha_p) sum_k
m_4[8k + l'] X_8k(alpha_p), and for p in [8,16) the slice X_8k(alpha_p) is (1, 1, 0, ..) = the level-1
slice of q = 1, because S_3(x^3) = 1 = S_0(1). Section 3.2.

---------------------------------------------------------------------------------------------------
## 3. Review of the claimed theorems

### 3.0 Table

| claim | verdict | remarks |
|---|---|---|
| `cv-reduce` Lemma PC (coins have a fixed law, aborts are coin events) | CORRECT for the opening (READ: every challenge is 16 fresh bytes = uniform on F; positions by rejection of repeats; only x_0 = 0 aborts). Pre-opening loops: not re-read by me | field-coin count is 138 |
| `cv-reduce` Lemma 5.1 (four forms of (CV)) | CORRECT | Lean file builds (6,670 jobs here), no sorry |
| `cv-reduce` Lemma 5.3 ((CV') + (K0) + (NZ) => (CV)) | CORRECT (re-derived) | |
| `cv-reduce` claim combination c* | CORRECT (re-derived from l.799-800, 873, 880-883, 984-987) | c* has coefficient gamma_0^(6) on the constant coefficient of the last fold |
| `cv-reduce` Theorem RED | CORRECT as a reduction in the ideal-transcript game | all weight is on (PRE), (CV) and the INHERITED hash wrapper; (CV-res) is settled negatively by `cv-layers` Remark 4: the inner masks are determined by witness and transcript up to a 2^128 fibre and dead bits, so a (CV) failure is a real leak |
| `cv-reduce` Proposition 7.1, Lemma RT | CORRECT | |
| `cv-layers` Lemma 1, Lemma 1' | CORRECT | |
| `cv-layers` Theorem L (pre-opening messages uniform, any challenge value) | CORRECT given its reading of the code; I did not re-read those files | evidence: byte accounting and forced-target runs on 3 circuits; not machine-checked; mask streams are PRG output |
| `cv-layers` Theorem C | CORRECT; same statement as RED | (H-noread) READ by me in `Opening::prove` |
| `cv-rank` upper bound, identities (Z), (L1), (D6) | CORRECT | rank numbers reproduced with my arithmetic (2.1) |
| `cv-rank` Lemma S1, Theorem M | CORRECT given the inherited tensor forms (logic re-derived: reserve 973 = 63*9 + 58*7; eta kills e0 (x) g; psi-argument) | |
| `cv-rank` tail p_t | CORRECT (recomputed) | |
| `cv-rank` Proposition W | CORRECT (re-derived) | |
| `cv-rank` Theorem CV-rank | CORRECT modulo INHERITED (Proposition IND, Lemma 5.1, Proposition C, Theorem R+, E_ch of `r3k-rederive.md`) | uniform in q: Proposition C puts the q-term into a fixed "rest" (I read 5.3 of `r3k-rederive.md`); unconditional content only 2^-15.57, one geometry |
| `cv-rank` section 8 (34,525 / 51,931 / 62,280) | NOT a theorem as written: the fixed block set does not give d_sel >= 1 (the note says so) | treat as unproved |
| `cv-geoms` Lemma 1, structural identities, (*) | CORRECT | |
| `cv-geoms` Lemma T | CORRECT WITH REPAIR | as stated it treats V as scale-free; the 14 coefficient rows contain ext(q), which is linear in the scales. True for the nc rows, or for q = 0. Not used in Theorem SZ |
| `cv-geoms` Theorem SZ | CORRECT WITH REPAIR (3.1) | as stated it is per (pi, P, **q**): a measurement at a synthetic q says nothing about the ring-switch q. (H-unif) holds (READ). lambda != 0 is not needed, only gamma_0^(6) != 0 |
| `cv-redteam` Lemma 1, certificate principle | CORRECT (same as above) | degree "2^22.5" is superseded by the exact count 2^20.8 |
| `cv-redteam` Proposition D (final words alone) | CORRECT (re-derived) | subsumed by (CV); matching over the seed unproved |
| `cv-redteam` malicious-verifier attack | CONFIRMED, outside the model (section 4) | |

### 3.1 Repair of Theorem SZ: one certificate for every claim vector (PAPER; hypothesis RUN)

Problem. (CV) depends on q through the 14 fold-coefficient rows. All measurements of the round used
synthetic q (random, unit, equality table), and Theorem SZ fixes q before choosing the minor. The real
q is a structured vector fixed by the earlier transcript. A nonzero minor for one q can vanish
identically for another.

Fact (READ l.799-808, 880-883, 984-988): w_0 = gamma[0] * ext(q) + gamma[1] B(z_1) + gamma[2] B(z_2);
later updates multiply the running weights by a leading scalar and add q-free vectors. So every entry
of V is (q-free polynomial) + gamma_0^(0) * (polynomial depending on q), and only in the 14 coefficient
rows. Hence V_q at gamma_0^(0) = 0 equals V_0 (the view matrix for q = 0) for every q.

**Theorem SZ'.** Fix a geometry, a pad selection pi and position sets P. Suppose that at ONE point
(s*, ch*) the exact computation with q = 0 gives rank(V_0 G) = n - k*, k* = q1 + 5 + Z + 1. Then for
EVERY q in F^A, with scales uniform on F \ {0}, challenges uniform on F (x_0 on F \ {0}), independent:

    Pr_{s, ch}[ (CV)(pi, s, ch, P; q) fails ]  <=  (D + 1) / (2^128 - 1),

D as in Theorem SZ (2^-110.27 / 2^-107.19 / 2^-106.18).
Proof. Let Phi_q(s, ch) be the (n - k*)-minor of V_q G on the rows and columns of a minor that is
nonzero at (s*, ch*) for q = 0. Phi_q is a polynomial of degree <= D (same count; the q-part has no
larger degree). Put ch' := ch* with gamma_0^(0) replaced by 0. V_0 does not depend on gamma_0^(0), so
Phi_q(s*, ch') = Phi_0(s*, ch') = Phi_0(s*, ch*) != 0: Phi_q is not the zero polynomial. Where
Phi_q != 0, dim leftker(V_q G) <= k*. The k* - 1 identities (1)-(3) are in the kernel and independent
for every challenge value (each has a view coordinate of its own); the claim chain c0 is in the kernel
and has coefficient gamma_0^(6) on the constant coefficient of the last fold, a row that (1)-(3) do
not touch. So if also gamma_0^(6) != 0 (probability 2^-128) the kernel is exactly their span, and all of
them have data part in F q. Schwartz-Zippel on product sets of size >= 2^128 - 1. QED

Consequences. (i) Gap G2 of `cv-geoms.md` (synthetic q) is closed per (pi, P): section 2.2 supplies the
hypothesis on 209 fresh honest (pi, P) (0 exceptions). (ii) The earlier measurements with q != 0 do
NOT supply it (they certify their own q only). (iii) The supremum over q in eps_CV costs nothing.
(iv) For position sets with extra identities (3.2) the theorem does not apply; there one needs the
form "rank(V_0 G) = rank_M(nc) + 13" with rank_M(nc) evaluated at a point drawn with one's own
randomness (a Monte-Carlo certificate with error D/2^128); nobody ran that.

Remark N1 (why the order of quantifiers matters; PAPER, not executed end to end). For a fixed public
datum the first coefficient row is c0_0 = <w_0 even part, m even part>, whose pad part is, on pad p,
(q-free term) + gamma_0 * sum over data positions pos of the parity opposite to p with pi(pos) = p of
s_pos q_pos. On the three real mixers all but 17, 17, 24 of the 3,072 pads have such a position
(`advq.py`), so q can be chosen to cancel the pad part of c0_0 on about 3,050 pads, and a combination
with nc rows can cancel the rest (I did not compute that last step). The resulting pad-free combination
has data part not in F q. So "for this datum, (CV) holds for every q" is false; "for every q, (CV) holds
for all but a negligible set of data" is the right shape, and it needs q independent of
(gamma^(0), later coins). For the honest prover in the ideal-transcript game that holds (q is a
function of earlier messages; sigma and the binding points are fixed before q, but q's coins are fresh).
No attack follows.

### 3.2 Non-general position sets are not rare (PAPER + RUN 2.6)

For level-0 position p, sum_l e0[l] (row p, lane l) = sum_{l'} X_l'(alpha_p) sum_k m_4[8k + l'] X_8k(alpha_p).
For p < 8 the slice k -> X_8k(alpha_p) is delta_0, for 8 <= p < 16 it is (1, 1, 0, ...) since
S_3(x^3) = 1. The level-1 slices of q = 0 and q = 1 are the same two vectors (S_0(1) = 1). So if level-1
row 0 is opened, every opened level-0 row below 8 gives one identity among view elements valid for
every message; likewise rows 8..15 with level-1 row 1. Probability for honest positions (union of the
two events, `nums.py` style computation): **2^-11.1 (N = 2^13; 58 of 2^13 and 33 of 2^13 rows), 2^-20.9
(N = 2^16), 2^-22.9 (N = 2^17)**. A full octet of level-0 positions (one more identity through the final
words) has probability 2^-47.9 / 2^-88.2 / 2^-95.2.
Measured: deficit 1, leak 0 in every such forced instance (2.6; `cv-redteam.md` seeds 9804, 9809, 9814).
Consequences: (i) these are identities, not leaks; (ii) statement (O) in the form "generic rank
= n - k*" is false with these probabilities, so no argument through Theorem SZ / SZ' alone can give an
unconditional bound below them; the right form is (O') of section 6; (iii) Theorem CV-rank is stated
with rank_U(nc), whatever it is, and covers these sets; (iv) cross-family dependencies between level-0
and level-1 slices do exist at the bottom of the towers, so the open "cross-family independence" must
be stated on the mixed blocks only (as d_pos is), where low positions vanish.

### 3.3 Things I tried to break and could not

* Missing rows. The wire of `prove_or_verify` carries: 2 f_k DEEP values and 2 coefficients per fold,
  level-1 pin claims, opened level-0 rows (all 16 lanes), the final message, opened level-1 rows minus
  one lane, plus nonces, one root, siblings, salts. With the 2 header binding values: 1,410 = view_count
  at N = 2^16. Nothing else is a function of m. The omitted lane index is public (first nonzero fold
  weight). The target t is recomputed by the verifier from earlier messages; no other value of the
  earlier layers enters. CONFIRMED.
* Simulator distribution. On Good(q) both views are uniform on the same coset; the simulator's data
  t * e_last is admissible because the last weight is 1 (READ `weights.extend([eta, F::ONE])`). The
  failure event is charged in full. CONFIRMED.
* Model compared with itself? No: the two-witness experiment of `cv-geoms.md` re-runs the REAL prover
  with solved pads and gets identical field bytes; the dumps I used are finite differences of real
  proofs; `cv-rank.md`'s C model and my arithmetic agree with them. The data side V iota exists only in
  the harness's functional path, checked against the real prover on the two-witness pairs.
* Claim-preserving directions. If a direction did not preserve the claim the test would report a leak
  (the claim chain is in the kernel), so an error there cannot hide a leak. The slow path classifies
  all of ker q, not four samples.
* Hidden genericity in Schwartz-Zippel. Entries are polynomials (no inverse occurs in prover values),
  variables are uniform on sets of size >= 2^128 - 1 and independent of (pi, P) in the ideal game; pad
  indices use `u64 % remaining` (bias <= 2^-37.5 in total, already in the inherited factor).
* Counting at the real parameters: rank used 1,294 / 1,158 / 1,403 / 1,462 / 1,816 of 3,072 pad
  dimensions (ks13 / js2 / pay16 / k69 / ksv17), recomputed in 2.1, 2.2. The task context's
  "1,158 / 1,462 / 1,816 for N = 2^13 / 2^16 / 2^17" is a mislabel: 1,158 is js2 (2^16), 1,462 is k69
  (2^17), 1,816 is ksv17 (2^17).

---------------------------------------------------------------------------------------------------
## 4. Reported leaks and UNRESOLVED items: classification

| item | source | my finding | class |
|---|---|---|---|
| All seven fold challenges = 1 and level-0 row 0 opened: data words in the clear | redteam (e) | CONFIRMED: `bind_low` with x = 1 keeps the odd word, so the final word of block b is m[128 b + 127] = D + s P[pi]; row 0 of level 0 is m[0..16) since X_a(0) = 0 for a >= 1 (the module comment of `compact_mask.rs` says the same); rerun 2.5 | **Real break of the INTERACTIVE protocol against a malicious verifier; outside the model.** Honest Fiat-Shamir: all seven folds Boolean has probability 2^-890 (x_0 = 0 is rejected), with position 0 about 2^-903. Not an honest-verifier break |
| Four level-0 folds Boolean and all positions low | redteam (e) | not rerun; needs probability <= 2^-508 times a position event | outside the model |
| Pad reuse / structure of pi, class (a) | redteam | still no proof; partial: Theorem CV-rank (2^-15.57 at js2), Theorem SZ' per (pi, P) | UNRESOLVED as a proof; no leak found |
| Pre-BEEP layers, class (i) | redteam | Theorem L of `cv-layers.md` is a complete paper proof by code reading | closed on paper (stock path); not re-read by me |
| Final words, class (d): matching over the seed | redteam | subsumed by (CV) | not a separate item |
| Residual-entropy criterion (CV-res) | reduce | no slack: `cv-layers` Remark 4 | a (CV) failure is a real leak of k linear functionals of (witness words, inner masks); a witness-knowing distinguisher wins on that event |
| Synthetic q (G2) | geoms | closed per (pi, P) by Theorem SZ' and 2.2 | closed |
| Challenge sampling sets (G8) | geoms | READ: uniform on F | closed |
| Non-generic position sets (G5) | geoms | they occur with probability 2^-11 to 2^-23 (3.2); data-free in all runs | not a leak; limits the certificate route |
| d_pos >= 7 (G1) | rank | CONFIRMED by own code on 1,080 sets incl. the extremal family; no proof | UNRESOLVED |
| `PAD_WORDS` not bound in the frame or key digest | geoms G10 | not a ZK question | note to the user: raising the constant changes prover and verifier silently |
| Repeated or stuck RNG; device path; side channels | several | outside (A2) | outside the model |

---------------------------------------------------------------------------------------------------
## 5. The composed statement I can stand behind

Model. One proof, honest prover, stock path, `PAD_WORDS = 3072`. Ideal-transcript game G_int of
`cv-reduce.md` section 3 (every squeezed value and work-hash value fresh; first valid nonce); seven
fresh independent 256-bit seeds with idealised streams. Statistical, honest-verifier; the distinguisher
knows the witness. Passing to non-interactive zero knowledge in the programmable random-oracle model
adds INHERITED terms that nobody re-derived in this round: eps_coll of Proposition IND, the salted-leaf
hop for unopened leaves, programming at transcript inputs (needs the salted root to be unpredictable),
and the PRG / ideal-hash term for the seed streams.

**Theorem (composed; PAPER).** For every statement and witness,

    SD(clear view of the honest proof, S_int(statement))  <=  eps_pre + eps_CV,
    eps_pre <= n_P * 2^-260.99   (n_P = 29 / 129 / 139 for the three circuits run; Theorem L),
    eps_CV  := sup over q of Pr over (mixer seed, 138 field coins, both position sets)[(CV) fails].

Hypotheses: (A2) seeds; Theorem L's reading of the pre-opening code (not re-read by me); (COMPL) no
secret-dependent abort (read for the named checks only).

Bounds on eps_CV, per geometry:

| geometry | proved for every position set and every q | proved given a certificate for (pi, P) (Theorem SZ') | certificate verified on fresh honest samples (mine, q = 0) |
|---|---|---|---|
| ks13: N = 2^13, 3,692 words, 58 + 33 queries | **nothing** | 2^-110.27 | 56 of 56 |
| js2: N = 2^16, 30,916 | **2^-15.57** (Theorem CV-rank, modulo INHERITED lemmas); 2^-110.48 for position sets with d_pos >= 7 | 2^-107.19 | 40 of 40 |
| N = 2^16, 34,525 / 51,931 | nothing (section 8 of `cv-rank.md` is not complete) | 2^-107.19 | not run by me |
| pay16: N = 2^16, 62,280 | nothing | 2^-107.19 | 40 of 40 |
| k69: N = 2^17, 69,332 | **nothing** | 2^-106.18 | 40 of 40 |
| N = 2^17, 100,656 | nothing | 2^-106.18 | not run by anyone |
| ksv17: N = 2^17, 114,581 | **nothing** | 2^-106.18 | 33 of 33 |

In one formula: eps_CV <= eps_O' + (D + 1)/(2^128 - 1), with eps_O' defined in section 6 and unknown.
With the form of the certificate that was actually run (rank = n - k*), eps_O' cannot be below the
non-general-position probability 2^-11.1 / 2^-20.9 / 2^-22.9 (3.2).

What this means in plain terms. There is no theorem saying that the opening of the salted protocol is
zero knowledge with error below 2^-15 at any pinned geometry. There is also no leak: every exact
computation of five independent lines and of this review (several hundred honest transcripts, dozens
of adversarial position sets and pad selections) found the pad-free combinations of the view to be
identities or the public claim, with large counting margin (at most 1,816 of 3,072 pad dimensions
used).

A runtime route that needs no further theory (noted by the red team; CORRECT): the predicate "(CV)
holds for this (seed, coins, positions, q)" is public and decidable by one elimination of about
1,438 x 3,076 (1,954 at 2^17). A prover that evaluates it and restarts on failure makes the opening
perfectly simulatable; eps_CV becomes 0 and the restart probability is eps_CV. Not in the code; it is a
design change, not something this task may make.

2,048 pads (one line): the reduction and Theorem L are unchanged; no rank statement was examined.

---------------------------------------------------------------------------------------------------
## 6. The exact obstruction

**(O')** For the mixer of `Layout::visit` with a uniform seed and the position sets of the transcript:
outside probability eps_O' over (pi, P), the generic rank over F(s, ch) of V_0 G equals the generic
rank of the nc rows on the message space plus 13.

Given (O'): eps_CV <= eps_O' + (D + 1)/(2^128 - 1) for every q (Theorem SZ' in the general-position
case; item (iv) of 3.1 otherwise).

What is known about eps_O':
* N = 2^16, 30,916 words: eps_O' <= 2^-15.57 for every position set; <= 2^-110.5 on {d_pos >= 7}. The
  2^-15.57 is the probability that some mixed word has all 16 pads inside the rigid 973-pad reserve
  of the proof; in the forced instances of that event the rank was still correct (`cv-rank.md` 10.4), so
  it is a limit of the technique.
* The remaining hypothesis d_pos >= 7 is a statement about fixed field constants: no nonzero
  combination of at most 38 level-0 block slices X_8k(alpha_p) and 28 level-1 slices X_k(beta_q) is
  supported on at most 6 mixed blocks, for all 2^1,160 position pairs. The two families are evaluation
  vectors in two different subspace-polynomial towers (monomial basis, not a Cantor basis), so no
  Vandermonde argument spans both; I tried windows, moments and a direct count over random level-1
  positions (the last gives only 2^-8.7 per position, useless under the union over block sets) and
  have no proof. The value 7 is attained, 6 was not found (2.4).
* Other geometries: nothing proved. The proof design would have to be redone per size.
* A flexible reserve (only the 608 pads of words [0,38) rigid) would improve "every position set" to
  about 2^-26 and would need only d_pos >= 4 for about 2^-107; not done by anyone, and d_pos >= 4 is as
  unproved as d_pos >= 7.

Why I think (O') is true with overwhelming probability, and why that is not a proof: by Rado's
theorem a rank loss needs a set of j pad clusters carrying j + 1 independent row-space elements. The
view uses at most 59% of the pad dimensions, the smallest supports in the row space for generic
challenges are whole final blocks (128 words in at least 115 distinct clusters, one element), and
Boolean challenges, the only way to get single-word supports, have probability 2^-127 each. This is a
heuristic picture; it bounds nothing.

---------------------------------------------------------------------------------------------------
## 7. Gaps of this review

* I did not re-read the pre-opening layers; Theorem L stands on `cv-layers.md`'s reading.
* INHERITED and untouched: Proposition IND, the hash-model wrapper, and Lemma 5.1 / Proposition C /
  Theorem R+ / E_ch of `r3k-rederive.md` (I read only its section 5 for the q-dependence).
* My q = 0 runs and lab runs use the earlier rounds' harness (their code); only the linear algebra of
  2.1, the basis code of 2.4 and the numbers of 2.3 are independent implementations. I wrote no
  independent model of the view rows.
* Remark N1 (bad q for a fixed datum) is a paper argument; the last elimination step was not computed.
* The Monte-Carlo certificate for non-general position sets (3.1 (iv)) was not implemented.
* N = 2^16 with 34,525 / 51,931 and N = 2^17 with 100,656 data words: no run of mine.
* Samples are evidence only: 209 honest (pi, P) (33 to 56 per geometry) exclude nothing below about 5 to 9 percent per geometry at 95% confidence.

---------------------------------------------------------------------------------------------------
## 8. Files

`/tmp/claude-0/s/819529963963/scratchpad/cv/review/`: `gfr.h`, `rv.c`, `logs_rv.txt`; `dpos.c` (binaries
`dpos`, `dpos2`), `logs/dpos_*.log`; `nums.py`, `logs/nums.log`; `mixer_bool.py`, `advq.py`; `qz.sh`,
`qz2.sh`, `logs/qz_*.log`, `logs/qz2_*.log`; `logs/rt_bool_*.log`, `logs/rt_gen_*.log`, `logs/rt_low_*.log`.
