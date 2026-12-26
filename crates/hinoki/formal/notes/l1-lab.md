# l1-lab: numeric lab for the level-1 row condition (Recovery stand-in)

Scope: exact GF(2^128) computations for `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, level-1 tree
(8 lanes, 2^16 rows, 28 opened), with the level-0 tree (16 lanes, 2^17 rows, 37 opened) as context.
Notation and theorems are those of `row-condition.md` (T_0, U, nc / coef rows, Theorem 5.2, (K_x)),
`k0.md` (H-ind, Theorem K0) and `hall-exceptional.md` (Spec, T', shells, GC, GC2, GC-high, GR, E1, E2).
This is a lab note: it reports measurements and a few short proofs needed to say what was measured.
It does not prove a bound on Pr[some unopened level-1 row is class B].

Everything is under `/tmp/claude-0/s/819529963963/scratchpad/l1/lab/` (file list in section 9).
No Rust, Lean, doc or repository file was changed. Nothing was committed.

Status words: PROVED (complete argument in this note), EXHAUSTIVE (exact computation over the full
finite range stated), MEASURED (exact ranks on finitely many transcripts), NOT DONE.

---------------------------------------------------------------------------------------------------
## 0. Results in one page

Runs: 652 position sets (320 uniformly random, 288 adversarial in 14 families, plus
44 auxiliary runs), 1304 (position set, pad selection) pairs, every one of the 2^16 level-1 rows
in every run: 42711216 unopened rows examined on F^U and 85422432 (row, pad selection) pad-rank samples.

1. **No Hall gap.** In every sample the pad-rank excess at random scales equals the U-rank:
   d_x^pad = d_x^U. Rows with d_x^pad < d_x^U: 0. Rows with d_x^pad > d_x^U: 0.
   This includes 613 (row, pad selection) samples with 1 <= d_x^U <= 6 and 579 with d_x^U = 0.
2. **d_x^U equals the Spec prediction in every case**: d_x^U = 7 - n_Spec(x), where n_Spec is the exact
   linear-algebra count of section 3 (rank of the lanes of x modulo the special rows only). Mismatches: 0.
   So the challenge-dependent rows (DEEP, binding, pins, fold coefficients at gamma_0 = 0) never changed
   a level-1 row rank: hypothesis GR held in all runs.
3. **(K0) and (K_x) held everywhere**: K0 failures 0 of 652 runs; (K_x) failures 0 of
   42711216 rows (it was tested for every unopened row, reduced or not).
4. **Every d = 0 row is class S.** 579 (row, pad selection) samples had d_x^pad = 0; in all of them
   the lanes of x are in the span of the real view V on F^U (rank 0 modulo V on U). Class B: 0.
5. **A new identity family, missing from Theorem E2's list** (section 5): on K the shells -1, 0, 1 and 4
   merge, because the zero final words 16..19 are exactly the coordinates that separate them. Example
   (PROVED and MEASURED): if the 16 level-1 rows 16..31 are opened, rows 0, 1, 2, 3 are class S with no
   opened level-0 position at all. E2's item list ("the shells do not interact") is therefore incomplete
   as a statement for all position sets. The Spec prediction of section 3 stays exact in these cases.
   Inside the merged space the effect needs at least 12 opened / occupied shell-4 points (EXHAUSTIVE:
   all 225,792,840 maximal minors of the 32 shell-4 points modulo span(delta_0..delta_3) are nonzero);
   that has probability <= 2^-86.1 (section 5).
6. **GC**: shells 1..4 EXHAUSTIVE (all square minors of Theta_c and of its inverse: 601,080,389 each for
   c = 4, none vanish). Shell 5: all minors of size <= 5 of Theta_5 and of Theta_5^{-1}
   (41,870,263,616 each). Shell 6: size <= 3 (1,739,957,248 each). Shell 7: size <= 3 (116,603,654,144 minors each for Theta_7 and Theta_7^{-1}).
   No vanishing minor. The configurations not covered have probability <= 2^-27.69 (section 6.1).
7. **GC2 (two-octet version)**: EXHAUSTIVE for every pair of level-0 octets: the transition matrix depends on
   D = P xor P' only; all 12,869 minors of all 16,383 matrices are nonzero (210,832,827 minors).
8. **GC-high**: pairs and triples EXHAUSTIVE over all 81,920 points (65,536 rows, 16,384 octets) on K:
   the only pairs equal on K are c(0) = b(0), c(1) = b(1); the only dependent triples of pairwise
   distinct points are the four triples inside {c(2), c(3), b(2), b(3)}. Quadruples: EXHAUSTIVE on the
   window rows y < 4096, octets P < 2048 (6,144 points): no dependent quadruple except those containing one of
   the above. Larger circuits: NOT DONE (infeasible); the cheapest unverified configuration is a 4-circuit
   {c(x), c(y1), c(y2), b(P)} outside that window (section 6.3).

What the lab does not give: a proof of GR, of GC-high, of GC beyond the sizes listed, or any bound on
the class-B probability. Every statistical statement is "0 failures in N exact computations".

---------------------------------------------------------------------------------------------------
## 1. Model, and what "exact" means here

**Model.** `l1lab.c`. Field, novel basis, mixer, additive FFT and the row builder are copied from
`formal/experiments/models/exceptional/exc.c`, which was written from the Rust source. The rows follow
`src/pcs/beep/mod.rs`: header pins and first batching l.797-811; DEEP rows l.818-850 (fold 0 uses
`interleaved_evaluation_weights`, the others `basis.at`); the two fold-coefficient rows l.851-859;
claim and fold update l.873-879; batching of the DEEP weights l.881-896; final message l.900-906;
level-1 pins l.915-923; positions and opened rows l.938-947; level switch l.983-997. Mixer:
`compact_mask.rs` (`Layout::visit`; per final lane a partial Fisher-Yates over the pads not congruent
to the lane, nonzero scales). Row p of a tree is the evaluation of the lane polynomials at
`from_bits(p)` (`commitment.rs` `evaluate_rows`, `NovelBasis`). I re-read mod.rs l.790-1000 against
the builder for this note; I did not run the Rust prover, and no model has ever been compared with
the executing prover (same caveat as `k0.md` section 0 item 3). The view is the redundant 8-lane form
(1,164 rows = 1,150 nc + 14 coefficient rows).

Changes to `exc.c`: (i) four independent random streams (challenges, data vector q, mixer, sampling),
so one position set and one challenge set can be paired with several pad selections; (ii) the three
kernels of section 2 in one U pass; (iii) the pad matrix V G is formed by pulling every functional back
to m_0 and contracting with G, a different code path from the fold-and-evaluate path used by the
self-test; (iv) blocked elimination and vectorised arithmetic (AVX-512 VPCLMULQDQ); (v) the Spec
predictor of section 3.

**Validation.** (a) Baseline numbers of `row-condition.md` section 2 reproduced: rank_U(nc) = 1113,
rank(coef mod nc) = 13, dim_U T_0 = 1126, a = 1126, b = 1127, d = 7 (16 for level 0).
(b) The forced configurations C1, C9, C12, C13, C17, B2c of `hall-exceptional.md` section 9 were
re-run with this program during development and gave the values of that note (level-1 ranks, the
level-0 rows at 15, the view rank drop). The same position patterns are in families A, B, S2 (with
B2b, C11, C18) and in `logs/E4_level0/`; for B2b, C11, C18 I compared with the predictor only.
(c) Self-test in every pad pass: all 1,164 view functionals vanish on the kernel messages, computed by
the independent path; failures: 0. (d) Opened rows have rank 0 on every kernel in every run
(checks FFT against `basis.at`); violations: 0. (e) Three versions of the program (plain,
lane-gathered, blocked) give byte-identical logs on the jobs compared (`cmp_*.log`).

**Exactness of the U pass.** Ranks on F^U (32,256 free coordinates: pads and [2560, N), filler
included) are computed on S = span of 1,166 random vectors of F^U. A family of functionals of rank
rho <= 1,166 on F^U has rank rho on S unless a nonzero polynomial of degree <= rho in the sample
coordinates vanishes. The largest family used is nc + lanes(x) + coefficient rows, rank <= 1,135. So
all ranks reported are ranks on F^U except with probability about 2^-100 per run over the sampling
stream (a xoroshiro stream, so this is a heuristic statement about a PRNG, not a proof). The same
holds for "rank of 8 lanes on 9 random kernel vectors".

**Exactness of the pad pass.** Exact kernel of the 1,164 x 2,048 matrix V G at the sampled scales,
q and gamma_0; d_x^pad = rank of the lanes of x on 9 random kernel vectors = a' - a at that point.
a = rank_U(nc) + 13 in every run (1126, or lower by the view-identity count), which is the upper bound
of Lemma 4.2, so a is at its generic value in every run.

**Run time.** 9 to 20 core-seconds per position set. The machine was shared; all runs are
deterministic in their seeds (`jobs_*.txt`).

---------------------------------------------------------------------------------------------------
## 2. Quantities

For a run (positions Q0, Q1; challenges; then several mixers) and every level-1 row x:

| symbol | definition | how computed |
|---|---|---|
| rank_nc | rank_U(nc) | forward elimination of nc on S |
| rc0 | rank_U(coef rows of T_0 modulo nc); (K0) is rc0 = 13 | rank of the 14 rows on 48 random vectors of ker_S(nc) |
| dnc(x) | rank of the 8 lanes of x modulo nc, on F^U | 9 random vectors of ker(nc) |
| dU(x) = d_x^U | rank_U(T_0 + lanes x) - dim_U T_0 (Theorem 5.2) | 9 random vectors of ker(T_0) |
| (K_x) | rank_U(coef rows modulo nc + lanes x) = 13 | rc0 + dU(x) - dnc(x) = 13, see below |
| dUV_s(x) | rank of the lanes of x modulo the real view V (mixer s, random q, gamma_0) on F^U | 9 random vectors of ker(V) |
| dpad_s(x) = d_x^pad | a' - a on pads at the scales of mixer s | kernel of V G |
| pred(x) | 7 - n_Spec(x), section 3 | exact small linear algebra |

(K_x) formula: rank_U(nc + lanes + coef) = rank_nc + rc0 + dU and rank_U(nc + lanes) = rank_nc + dnc,
so rank(coef mod nc + lanes) = rc0 + dU - dnc. With rc0 = 13, (K_x) is the statement dU(x) = dnc(x).

Class S test: dUV_s(x) = 0 means every lane of x is a combination of rows of V as functionals on F^U,
hence on the message space (a subspace of F^U: the 108 filler words are functions of the pads); that is
class S. A sample with dpad = 0 and dUV > 0 would be reported as class B candidate; there is none.

All 65,536 rows are evaluated in every run (the task asked for rows below 4096 plus random high rows;
the additive FFT gives all of them at no extra cost).

---------------------------------------------------------------------------------------------------
## 3. The Spec predictor (what "7 - n" is in the tables)

K = [0,16) u [20,256) (blocks of U), C_K = F^K. For a level-1 row y, c(y) = (X_k(alpha_y))_{k in K};
for a level-0 position p with octet P = p >> 3, a(p) = (X_i(alpha_p))_{i<8} in B = F^8 and
b(P) = (X_{8k}(alpha_p))_{k in K}. e1 in B is the equality table of the fold challenges x_4, x_5, x_6.
Let Cbar = C_K / span{c(y) : y in Q1} and Bbar = B / <e1> (dimension 7), with bars for images.

**Definition.** n_Spec(x) = dim { vbar in Bbar : vbar (x) cbar(x) in span{ abar(p) (x) bbar(p >> 3) : p in Q0 } },
pred(x) = 7 - n_Spec(x).

**Proposition P1 (PROVED).** For every position set and every challenge value with e1 != 0, pred(x) is
the rank of the 8 lanes of an unopened level-1 row x modulo Spec(Q0, Q1) on F^U. Consequently
d_x^U <= dnc(x) <= pred(x) = 7 - n_Spec(x) for all positions and challenges.

Proof. By Theorem E1(a),(c) of `hall-exceptional.md` the lanes of x meet Spec in
e0 (x) {v : v (x) c(x) in T'} with T' = sum_P U_P (x) b(P) + sum_{y in Q1} B (x) c(y) + e1 (x) C_K.
The subspace B (x) span c(Q1) + e1 (x) C_K is contained in T' and is the kernel of
B (x) C_K -> Bbar (x) Cbar. So v (x) c(x) in T' iff vbar (x) cbar(x) lies in the image of T', which is
span{abar(p) (x) bbar(p >> 3)}. The set of such v is the preimage of the set of such vbar, of dimension
1 + n_Spec. The second sentence holds because Spec is contained in span(nc), which is contained in T_0. QED

So the tables compare the measured d_x^U with a proved upper bound. Equality is the content of GR
for level-1 rows; it is MEASURED, not proved.

**Proposition P2 (PROVED; support formula).** Let P_1..P_m be the distinct occupied octets and assume
bbar(P_1), .., bbar(P_m) are linearly independent in Cbar. Then
* if cbar(x) is not in their span: n_Spec(x) = 0;
* if cbar(x) = sum_i mu_i bbar(P_i): n_Spec(x) = dim of the intersection of Ubar_{P_i} over the i with
  mu_i != 0 (= 7 if cbar(x) = 0), where Ubar_P = image of span{a(p) : p in Q0, p >> 3 = P}.
In particular n_Spec(x) <= min over the support of #(Q0 n octet P).

Proof. An element of the span is sum_i u_i (x) bbar(P_i) with u_i in Ubar_{P_i} arbitrary. Extend the
bbar(P_i) (and cbar(x) in the first case) to a basis of Cbar and compare coefficients (Lemma R). QED

**Remark (a rigorous one-sided bound without independence).** For any functional phi on C_K with
phi(c(y)) = 0 for y in Q1 and phi(c(x)) = 1: applying (id (x) phi) gives
n_Spec(x) <= dim sum_{P : phi(b(P)) != 0} Ubar_P <= #{p in Q0 : phi(b(p >> 3)) != 0}. Such a phi killing
all occupied b(P) exists iff c(x)|K is outside span(c(Q1)|K, b(occupied)|K), which is the general-position
question again. PROVED sub-case used below: any set of at most 128 points c(y) with all y >= 128 is
independent on K (coordinates [128,256) are X_128(alpha) times a degree-graded basis of degree < 128,
and X_128(alpha_y) != 0 iff y >= 128); the same for at most 128 points b(P) with P >= 128. So a
dependency among high points always mixes the two kinds.

**How it is computed.** One reduced echelon form of the 28 vectors c(y)|K; the at most 37 vectors
bbar; for each of the 65,536 x a membership test of cbar(x) in span(bbar) (two random annihilator
vectors, then the exact reduction for the survivors; column `inspan`); for x in the span, the ranks of
the (37 + 7) x 1,764 generator matrix. Cost about 0.3 s per position set for all rows. The predictor
uses the run's actual e1.

---------------------------------------------------------------------------------------------------
## 4. Experiments

One log per run under `logs/<experiment>/<tag>.log`; `logs/<experiment>.log` is the concatenation;
`summary.tsv` has one line per run; `summary.txt` has the tables below and every flagged row.

| experiment | content | runs | mixers per run |
|---|---|---|---|
| E1_random | uniform random 37-subset of 2^17 and 28-subset of 2^16, fresh challenges | 320 | 3 (first 33), 2 or 1 |
| E2_adv | adversarial families, table 4 | 288 | 3 (A, B, S, L, O, X1..X10) or 2 |
| E3_challenges | 8 position sets x 4 further challenge sets, U pass only | 32 | 0 |
| E4_level0 | 6 configurations with the level-0 rows also ranked (U and pads) | 6 | 2 |
| E5_manymix | 6 reduced configurations x 16 pad selections | 6 | 16 |

Adversarial families (generator `gen_adv.py`, `jobs_E2.txt`; unspecified positions are filled with
random high positions, >= 4096 for level 0 and >= 512 for level 1, except in family L):

* A: alias shells -1, 0: n = 1..8 opened positions in octet 0 or 1, both, with row 0 / 1 opened or not.
* B: shell 1 (rows 2, 3; positions [16,32)): 28 patterns (n_2, n_3) with none, one or both rows opened.
* S2..S5: shells 2..5: random configurations biased towards saturation
  (#opened rows + #occupied octets >= 2^c, several positions per octet), plus the hand-built
  B2b, B2c, C11, C18 and full-octet patterns.
* S6, S7: 28 opened rows inside the shell with 36 / 37 occupied octets (shell 6 saturates with single
  positions: pred stays 7), shell 7 (cannot saturate).
* O: octets (7 of 8, 8 of 8, four full octets, five 7-octets, low and high).
* I: consecutive runs of 37 level-0 positions and of 28 level-1 rows at 24 offsets, alone and together.
* J: positions shared between the trees (octet index = row index; position = row; row = position >> 3,
  >> 1, low 16 bits; low and high variants).
* K: cosets and subspaces (random 5-dimensional F_2-cosets, aligned blocks, high-bit subspaces,
  multiples of 8, 256, 2048, in one tree and in both).
* L: dense low-index sets: all 37 positions below 64, 128, 256, 512, 2048 or 4096 and all 28 rows below
  32, 64, 128, 256 or 512, plus one-sided variants.
* X: the new cross-shell family of section 5 (14 runs, added after the first results; not in `jobs_E2.txt` but in `jobs_extra.txt`, `jobs_X2.txt`).

Run counts per family are in table 4.

### 4.1 Totals

    runs: 652  (E1 random: 320, all other: 332)
    (run, pad selection) pairs: 1304;  unopened level-1 rows examined on U: 42711216;  (row, pad selection) pad-rank samples: 85422432
    K0 failures: 0;  K_x failures (rows): 0;  self-test failures: 0
    rows with pred != dU: 0;  rows with dpad < dU (Hall gap): 0;  rows with dpad > dU: 0;  rows with dUV != dU: 0
    (row, mixer) samples with dpad = 0: 579; of these class S (dUV = 0): 579; class B: 0

### 4.2 Table 1: prediction 7 - n_Spec against measured d_x^U (unopened level-1 rows, all runs)

| pred\dU | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 0 | 244 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 23 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 17 | 0 | 0 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 | 26 | 0 | 0 | 0 | 0 |
| 4 | 0 | 0 | 0 | 0 | 36 | 0 | 0 | 0 |
| 5 | 0 | 0 | 0 | 0 | 0 | 26 | 0 | 0 |
| 6 | 0 | 0 | 0 | 0 | 0 | 0 | 46 | 0 |
| 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 42710798 |

Off-diagonal entries: 0.

### 4.3 Table 2: d_x^U against the pad-rank excess at random scales ((row, pad selection) samples)

| dU\dpad | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 0 | 579 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 95 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 64 | 0 | 0 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 | 78 | 0 | 0 | 0 | 0 |
| 4 | 0 | 0 | 0 | 0 | 159 | 0 | 0 | 0 |
| 5 | 0 | 0 | 0 | 0 | 0 | 90 | 0 | 0 |
| 6 | 0 | 0 | 0 | 0 | 0 | 0 | 127 | 0 |
| 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 85421240 |

Entries below the diagonal would be Hall gaps (d_x^pad < d_x^U): 0. Entries above: 0.

### 4.4 Table 3: closed formulas of Theorem E2 for rows 0..3 against measured d_x^U

Formulas (`hall-exceptional.md` 4.3): rows 0, 1: 7 - min(n_P, 7); rows 2, 3: 7 - max(0, m_2 + m_3 - 7)
with m = min(n, 7) if neither is opened, 7 - min(7, n_2 + n_3) for the unopened one if the other is opened.

| E2\dU | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 0 | 41 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 14 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1 | 0 | 0 | 17 | 0 | 0 | 0 | 0 |
| 4 | 2 | 0 | 0 | 0 | 23 | 0 | 0 | 0 |
| 5 | 0 | 0 | 0 | 0 | 0 | 16 | 0 | 0 |
| 6 | 2 | 0 | 0 | 0 | 0 | 0 | 38 | 0 |
| 7 | 61 | 0 | 0 | 4 | 8 | 4 | 0 | 2202 |

Off-diagonal entries: 82 rows, in 29 runs: `I_bothrun_16_2`, `I_bothrun_64_8`, `I_p1run_1`, `I_p1run_2`, `L_p0lt128_p1lt32_1`, `L_p0lt2048_p1lt32_0`, `L_p0lt256_p1lt32_1`, `L_p0lt4096_p1lt32_0`, `L_p0lt512_p1lt32_0`, `L_p0lt512_p1lt32_1`, `L_p0lt64_p1lt32_0`, `L_p0rand_p1lt32`, `S4_rand07`, `S4_rand10`, `S4_rand15`, `X10_rows18_31_oct16_17x8_row0open`, `X11_rows1_3_and_16_28`, `X13_rows0_1_and_16_29`, `X1_shell4_all16rows`, `X2_rows17_31_oct16x7`, `X3_rows17_31_oct16x3`, `X6_rows16_31_oct0x3_oct2x2`, `X7_rows20_31_oct16_19x7`, `E3_challenges/X2_c0`, `E3_challenges/X2_c1`, `E3_challenges/X2_c2`, `E3_challenges/X2_c3`, `E4_level0/X2`, `E5_manymix/X3`. All of them are the merged-space effect of section 5 (each of these runs has at least 13 shell-4 points: opened rows in 16..31 plus occupied octets in 16..31; family I reaches this through consecutive runs of rows). In all of them d_x^U equals the Spec prediction (table 1).

### 4.5 Table 4: per family

Columns: runs; (run, mixer) pairs; runs with a reduced level-1 row; runs where rank_U(nc) < 1113 (extra
view identity); rows not at the generic value; rows with d_x^U = 0; rows with cbar(x) in span(bbar);
failures of K0; of K_x; pred != dU; dpad < dU; dUV != dU; dpad > dU; class B.

| family | runs | mixers | reducedRuns | viewdrop | nonGeneric | zero | inspan | K0fail | KxFail | predMismatch | hallGap | UVdiff | padAbove | classB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| E1 random | 320 | 386 | 2 | 0 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 A alias shells -1,0 | 33 | 99 | 24 | 13 | 30 | 11 | 30 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 B shell 1 | 27 | 81 | 21 | 9 | 31 | 11 | 31 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 I consecutive runs | 24 | 48 | 9 | 15 | 34 | 33 | 34 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 J shared between trees | 8 | 16 | 1 | 2 | 24 | 0 | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 K cosets/subspaces | 18 | 36 | 6 | 5 | 37 | 0 | 37 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 L dense low-index | 56 | 168 | 44 | 25 | 338 | 36 | 338 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 O octets | 6 | 18 | 1 | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 S2 shell 2 | 42 | 126 | 18 | 15 | 67 | 27 | 67 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 S3 shell 3 | 24 | 72 | 7 | 9 | 78 | 11 | 78 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 S4 shell 4 | 16 | 48 | 3 | 1 | 136 | 5 | 136 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 S5 shell 5 | 14 | 42 | 2 | 3 | 108 | 8 | 108 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 S6 shell 6 | 4 | 12 | 0 | 0 | 109 | 0 | 109 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 S7 shell 7 | 2 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E2 X cross-shell via K (new) | 14 | 38 | 10 | 4 | 50 | 37 | 50 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E3_challenges | 32 | 0 | 24 | 4 | 64 | 52 | 64 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E4_level0 | 6 | 12 | 4 | 1 | 11 | 8 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| E5_manymix | 6 | 96 | 6 | 0 | 15 | 4 | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

### 4.6 Things that could have gone wrong and did not

* Reduced rows (1 <= d_x^U <= 6): 174 rows in 98 runs. For each, dnc = dU (so (K_x) holds), dUV = dU
  for every mixer (the real coefficient rows, with gamma_0 and q random, do not change the rank), and
  dpad = dU for every mixer. E5: 6 reduced configurations x 16 pad selections, all equal.
* E3: the same position sets under 4 further challenge sets give the same d_x^U row by row
  (8 position sets with several challenge sets (sizes [4, 4, 4, 4, 4, 4, 4, 4]); row-by-row identical (x, d_x^U, pred) lists in 8 of 8).
* View-identity runs (rank_U(nc) down to 1055): rc0 = 13 and a = rank_nc + 13 still hold.
* rows with cbar(x) in span(bbar) but pred = 7 (shell 6 saturated by single positions, family S6, and
  similar): 717 rows; d_x^U = 7 there, as P2 predicts (the intersection of several lines Ubar_P is 0).
* E4 (level-0 rows ranked on U and on pads, 17 kernel vectors): all unopened level-0 rows at 16 or 15,
  equal on U and on pads: `A_oct0_n3`: L0dU r16=131035, L0dpad0 r16=131035, L0dpad1 r16=131035, 0 L0ROW lines; `L_low`: L0dU r15=155 r16=130880, L0dpad0 r15=155 r16=130880, L0dpad1 r15=155 r16=130880, 155 L0ROW lines; `O7_high`: L0dU r15=1 r16=131034, L0dpad0 r15=1 r16=131034, L0dpad1 r15=1 r16=131034, 1 L0ROW lines; `S2_B2c`: L0dU r15=1 r16=131034, L0dpad0 r15=1 r16=131034, L0dpad1 r15=1 r16=131034, 1 L0ROW lines; `X2`: L0dU r15=153 r16=130882, L0dpad0 r15=153 r16=130882, L0dpad1 r15=153 r16=130882, 153 L0ROW lines; `rand`: L0dU r16=131035, L0dpad0 r16=131035, L0dpad1 r16=131035, 0 L0ROW lines

* E1: 2 of the 320 random position sets have a reduced row: each contains one position of octet 1 (positions 8 and 9)
  and row 1 has d = 6 on U and on pads, as the alias formula says (expected number of such runs: 320 * 37 * 16 / 2^17 = 1.4).
* No row x >= 256 was ever below 7 (0 rows), in any family.

Flagged rows: 82 (all are E2-formula mismatches explained in section 5; list in `summary.txt`).

---------------------------------------------------------------------------------------------------
## 5. New: shells -1, 0, 1 and 4 merge on K (Theorem E2's list is incomplete)

The proof of Theorem E2 (`hall-exceptional.md` l.297-300) says: the shells do not interact because C is
their direct sum and K removes no coordinate needed by shells c <= 3, and cross-shell dependencies after
restriction "need the points to meet the 4-dimensional kernel of restriction, excluded by GC-high".
That last step is wrong: GC-high is a statement about high points (y, P >= 256), while the kernel of
restriction, span(delta_16..delta_19), lies inside the low shells and is met by low points alone.
Proposition X below is an unconditional counterexample to the "only if" of E2 (rows 0..3 are reduced
although no item of E2 applies to them).

E_4 = {(v, v) : v in F^16}
(coordinates k < 32), and K omits k = 16..19. For i < 4 the vector (e_i, e_i) of E_4 restricts to
delta_i on K. So E_{-1} + E_0 + E_1 = span(delta_0..delta_3) is contained in E_4|K: on K the four
shells -1, 0, 1, 4 live in one 16-dimensional space, which carries 20 row points (rows 0..3, 16..31)
and 20 octet points (octets 0..3, 16..31). Shells 2, 3 and c >= 5 stay independent of it and of each
other (E_2|K + E_3|K + E_4|K is direct, 4 + 8 + 16 = 28 = #(K n [0,32)); for c >= 5 the coordinates
[2^c, 2^(c+1)) are all in K).

**Proposition X (PROVED).** If the 16 level-1 rows 16..31 are all opened, then every unopened row
x in {0, 1, 2, 3} has all 8 lanes in Spec on F^U, for every challenge value: it is class S, whatever Q0 is.

Proof. c(16), .., c(31) are a basis of E_4 (Lemma I(a) and 4.2 of `hall-exceptional.md`; the form (v, v, 0, ..) of
the shell-4 points is re-checked in `gc/merge.log`). So
delta_i|K = (e_i, e_i)|K is in span{c(y)|K : y in Q1} for i < 4. For x < 4, X_k(alpha_x) = 0 for k >= 4
(P2 of that note), so c(x) is in span(delta_0..delta_3). Hence B (x) c(x)|K is in T', and the lanes
e0 (x) e_lam (x) c(x) of row x are in Spec. QED

MEASURED (`logs/E2_adv/X*.log`; in each line the prediction equals the measured d on U and on pads,
for all mixers):

| run | opened | result |
|---|---|---|
| X1 | rows 16..31 | rows 0, 1, 2, 3: d = 0 |
| X4 | rows 16..30 | nothing |
| X14 | rows 16..28 | nothing |
| X12 | rows 1, 2, 3, 16..27 (15 points) | nothing |
| X11 | rows 1, 2, 3, 16..28 (16 points) | rows 0, 29, 30, 31: d = 0 |
| X13 | rows 0, 1, 16..29 (16 points) | rows 2, 3, 30, 31: d = 0 |
| X5 | rows 0..3, 17..31 | row 16: d = 0; c(Q1)|K has rank 25, rank_U(nc) = 1092 = 1113 - 21 |
| X2 | rows 17..31, positions 128..134 (7 in octet 16) | rows 0..3 and 16: d = 0 |
| X3 | rows 17..31, 3 positions in octet 16 | rows 0..3 and 16: d = 4 = 7 - 3 |
| X6 | rows 16..31, 3 positions in octet 0, 2 in octet 2 | rows 0..3: d = 0 (E2's alias formula says 4 for row 0) |
| X7 | rows 20..31, 7 positions in each of octets 16..19 | rows 0..3 and 16..19: d = 0 |
| X8 | rows 20..31, 2 positions in each of octets 16..19 | rows 0..3 and 16..19: cbar(x) in span(bbar), d = 7 (tensor count not reached) |
| X9 | 28 of the rows 0..31 (all but 4, 5, 18, 27) | rows 18, 27: d = 0; rows 4, 5 at 7 |
| X10 | row 0, rows 18..31, octets 16 and 17 fully opened | rows 1, 2, 3, 16, 17: d = 0 |

Rule suggested by these runs (MEASURED, generic count): among the 40 points of the merged space, once
16 are present (opened rows, or octets with enough positions), every further row point is determined;
with octets the count is the tensor count of P2. This changes three items of E2: the alias formula for
rows 0, 1, the shell-1 formula for rows 2, 3, and the saturation rule of shell 4 (rows 0..3 and octets
0..3 count towards it).

**Proposition X2 (EXHAUSTIVE + PROVED consequence).** Let L = span(delta_0..delta_3)|K. The 32 shell-4
points (c(y), y in [16,32); b(P), P in [16,32)) restricted to K lie in E_4|K, of dimension 16, which contains L;
modulo L they are 32 vectors of F^12 (the coordinates k = 4..15). All C(32,12) = 225,792,840 maximal minors
of this 32 x 12 matrix are nonzero (`gc/merge.c`, `gc/merge.log`; negative control `gc/merge_negative_control.log`
reports the expected C(29,9) = 10,015,005). So any 12 shell-4 points are independent on K modulo L.
Consequence (PROVED from this): let D be a linear dependency on K among points of the merged space
(rows 0..3, 16..31; octets 0..3, 16..31). If D involves a shell-4 point, it involves at least 13 of them.
(Reduce D modulo L: the low points vanish and a nontrivial dependency among shell-4 points remains.)
Hence, as far as the merged space alone is concerned: a shell-4 row x can only be reduced below the
shell-4 count of E2 by low points, and a low row x < 4 can only be affected by shell-4 points, if at
least 12 (respectively 13) shell-4 points are opened rows or occupied octets. This matches the table:
X12 (12 shell-4 rows + 3 low rows) shows nothing, X11 (13 + 3) does.

Probability. Pr[#(Q1 n [16,32)) + #(Q0 n [128,256)) >= 12] <= 2^-86.1 (`gc/coverage.log`; exact
hypergeometric tails, union over the split; positions are counted, which is at least the number of
occupied octets). So the family is far below 2^-51, but it must be listed: for a statement "for all
position sets" the object to use is n_Spec of section 3, which already contains it, not the
shell-by-shell list. Not covered by X2: the interaction of the merged space with high points
(y >= 256, P >= 256), which have nonzero components in E_4|K; that is GC-high.

For other data sizes the merged set changes with the zero final words (K depends on A).

---------------------------------------------------------------------------------------------------
## 6. General-position hypotheses: exhaustive checks and coverage

Programs `gc/gc.c`, `gc/gchigh.c`, `gc/gcquad.c`; logs in `gc/`. Field constants are computed with the
same `basis_init` as the model. A negative control (one row replaced by the sum of two others) reports
the expected 56 + 350 vanishing minors (`gc/gc_negative_control.log`).

### 6.1 GC (shell general position)

Theta_c[P, y] = prod_{b<c} (1 + W_b(y) + W_{b+3}(8P)), P, y in [2^c, 2^(c+1)). A minor Theta_c[R, S] is
nonzero iff {b(P) : P in R} u {c(y) : y in shell \ S} is a basis of E_c; a minor of Theta_c^{-1}[S, R] is
nonzero iff {c(y) : y in S} u {b(P) : P not in R} is a basis. All minors are computed by a Laplace
recursion over row subsets (every minor of size m from the minors of size m - 1).

| shell c | size 2^c | Theta_c | Theta_c^{-1} | status |
|---|---|---|---|---|
| 1 | 2 | all 5 | all 5 | EXHAUSTIVE |
| 2 | 4 | all 69 | all 69 | EXHAUSTIVE |
| 3 | 8 | all 12,869 | all 12,869 | EXHAUSTIVE |
| 4 | 16 | all 601,080,389 | all 601,080,389 | EXHAUSTIVE (new) |
| 5 | 32 | sizes <= 5: 41,870,263,616 | sizes <= 5: 41,870,263,616 | partial |
| 6 | 64 | sizes <= 3: 1,739,957,248 | sizes <= 3: 1,739,957,248 | partial |
| 7 | 128 | sizes <= 3: 116,603,654,144 | sizes <= 3: 116,603,654,144 | partial |

Vanishing minors: 0 in every line. Cross-shell entries of the full 8-factor Theta (P in the shell,
y < 256 outside it) are all 0, as 4.2 of `hall-exceptional.md` proves.

**Coverage.** With all minors of size <= k of Theta_c and Theta_c^{-1} nonzero, every set of r octet
points and j row points of shell c with r + j <= 2^c is independent as soon as r <= k or j <= k. For an
unopened row x of the shell, j = #(Q1 n shell) + 1. So E2's independence statement for shell c is
verified outside the event
U_c(k) = {at least k + 1 opened level-0 positions in [8*2^c, 16*2^c)} and {at least k opened rows in the shell}.
Exact hypergeometric values (`gc/coverage.py`, model: uniform independent subsets):

| shell | k | Pr[>= k+1 positions] | Pr[>= k rows] | Pr[U_c(k)] <= |
|---|---|---|---|---|
| 5 | 5 | 2^-33.01 | 2^-38.90 | 2^-71.91 |
| 6 | 3 | 2^-16.15 | 2^-18.42 | 2^-34.57 |
| 7 | 2 | 2^-8.37 | 2^-9.50 | 2^-17.86 |
| 7 | 3 | 2^-12.29 | 2^-15.41 | 2^-27.70 |

With the completed checks (shell 5 size 5, shell 6 size 3, shell 7 size 3) the union bound over the three shells is 2^-27.69 (`gc/coverage.log`); it is dominated by shell 7.
Size 4 for shell 7 is 1.1e14 minors per matrix and size 4 for shell 6 is 4.0e11; neither was run.
This is coverage of GC inside one shell only; it does not cover the merged space of section 5 (beyond
what shells 1 and 4 give separately) or high points.

### 6.2 GC2 (lane general position), two octets

a(8P' + i) = sum_{i'} M[i][i'] a(8P + i') with M[i][i'] = prod_{b<3} (1 + W_b(8D) + W_b(i) + W_b(i')),
D = P xor P' (W_b is F_2-linear). dim(U_P + U_P') = min(8, n_P + n_P') for all choices of positions in
the two octets iff all minors of M are nonzero. EXHAUSTIVE: D = 1..16,383, 12,869 minors each,
210,832,827 minors, none vanish (`gc/gc2_all.log`). This settles GC2 for every pair of octets of the
level-0 tree (the earlier note had octets (2,3) only). Not covered: intersections of three or more
Ubar_P, and the position of e1 (challenge-generic).

### 6.3 GC-high

Points: c(y), y < 2^16, and b(P), P < 2^14, restricted to K. Coordinate k = 0 is 1 for every point.

**Pairs (EXHAUSTIVE).** Two points are proportional on K iff equal on K. Sorting by coordinate k = 1
(xi_0: alpha_y for rows, W_3(8P) for octets; injective on each kind) leaves 4 candidate pairs:
(c(0), b(0)), (c(1), b(1)), (c(278), b(2)), (c(279), b(3)). The first two are equal on K (the aliases);
the last two are not.

**Triples (EXHAUSTIVE, with a PROVED reduction).** Let three points, pairwise distinct on K, be
dependent. (i) Their projections to the coordinates k = 0, 1, 2, i.e. (1, xi_0, xi_1), are pairwise
distinct: if two coincide and the third differs, the third has coefficient 0 and the first two are
equal on K; three cannot coincide because xi_0 is injective on each kind. So the projections are
collinear and distinct. (ii) Row points lie on the conic (t, t(t+1)/n_1), t = alpha_y; octet points on
(u, kappa u(u+1)), u = W_3(8P), kappa = n_3^2/n_4 (checked on all 81,920 points). The slope between two
points of one conic is an injective function of the sum of the parameters, so three points of one kind
are never collinear. (iii) For a mixed triple the third point is determined:
(t+u)(t'+u) = n_1 v + u + u^2 for an octet point (u, v) and rows t, t'; (u+t)(u'+t) = w/kappa + t + t^2
for a row point (t, w) and octets u, u'. The program runs over all 16,384 x 65,536 (anchor, point)
pairs of each type with batch inversion, tests membership of the third parameter in the F_2-space of
parameters, and verifies every candidate on all 252 coordinates.
Result (`gc/gchigh.log`): 201 + 5 plane-collinear candidates; dependent on K: c(0) c(1) b(1);
c(1) b(0) b(1) (both contain an alias pair), and the four triples of {c(2), c(3), b(2), b(3)}.
So: **no three points among rows y >= 4 and octets P >= 4 are dependent on K, and none with a point
outside shells -1, 0, 1 at all.**

**Quadruples (EXHAUSTIVE on a window).** `gcquad.c`: for every pair of window points, the other points
are mapped to a slope in the coordinates k < 4; equal slopes are coplanar candidates and are verified
on K; triples collinear in k < 4 are verified and, if independent on K, completed with every fourth
point. Windows: rows y < 2048 with octets P < 1024 (3,072 points, 4,717,054 anchor pairs, 4.8e9 evaluations, `gc/gcquad_2048_1024.log`) and rows y < 4096 with octets P < 2048 (6,144 points, 18,871,294 anchor pairs, 3.9e10 evaluations, `gc/gcquad_4096_2048.log`).
No dependent quadruple other than those containing an alias pair or three of {c(2), c(3), b(2), b(3)}.
(Inside y < 256, P < 256 this also follows from GC for shells 2..4 and the partial checks above.)

**Not done.** Dependencies among 4 or more points outside the window. The cheapest one for the row
condition: by section 3, a high row x is reduced only if c(x) is in a circuit with opened rows and
occupied octets in which every octet point P of the circuit has Ubar_P containing a common nonzero
vector. A circuit with two octets needs n_P + n_P' >= 8 opened positions in two octets (GC2), which has
probability below 2^-60; a circuit with no octet is impossible for rows >= 128 (section 3). So the
leading unverified event is: one occupied octet P and j >= 2 opened rows with
b(P) in span(c(x), c(y_1), .., c(y_j)) on K. For j = 2 an exhaustive check is 2^14 * C(2^16, 2) = 3.5e13
plane-curve intersections; it was not run. Heuristically (2^45 candidate 4-sets, each dependent with
"probability" 2^-128) no such circuit exists, but that is not a proof and no bound follows from it.
In the lab, the predictor checks exactly this for every x in every run: cbar(x) in span(bbar) occurred
for 0 rows x >= 256 in 652 runs. c(Q1)|K had rank 28 in every run except runs of the families L dense low-index, X cross-shell via K (new), E3_challenges, E4_level0,
where more than 16 opened rows lie in the merged space (rows 0..3, 16..31).

---------------------------------------------------------------------------------------------------
## 7. What the measurements say for the level-1 bound

* The three inputs Theorem 5.2 needs were never violated: (K_x) (tested for all 42711216 rows), "d_x^U = 0
  implies class S" (all 579 zero samples; the stronger statement dUV = dU holds for every row), and
  d_x^gen >= d_x^U - t with the observed t = 0 (no Hall gap in 85422432 samples).
* The row-level object that a proof must bound is n_Spec(x) of section 3. It is exact in all runs,
  it is computable from (Q0, Q1, e1) in 0.3 s for all rows, and by P1 it is a proved upper bound of
  d_x^U; the missing half, d_x^U >= 7 - n_Spec(x), is GR for level-1 rows (measured, not proved).
* Positional structure of n_Spec: (a) shells -1..4 as classified, with the merge of section 5;
  (b) GC verified for shells 1..4 in full and for shells 5..7 outside an event of probability 2^-27.69;
  (c) for high rows, no circuit with at most 3 points, none with 4 points in the window, nothing beyond.
* The lab found no configuration where a reduced row (1 <= d_x^U <= 6) loses pad rank. The 2^-51 cap of
  `row-condition.md` section 6 is, in these measurements, entirely an artefact of the choice of Sigma
  (the matching deficiency t), as that note says for level 0.

---------------------------------------------------------------------------------------------------
## 8. Limits

1. Finite evidence. 0 failures in 85422432 samples says nothing about events of probability 2^-40.
2. Adversarial families are the ones I could think of from the shell / alias / octet / coset theory
   plus the new merged-space family. They are not a search. The pad selections are random; no
   adversarial pad selection was tried (class B needs one; known constructions have probability 2^-4180).
3. Challenges are random in every run. (K0) and (K_x) fail on explicit challenge hypersurfaces
   (`k0.md` section 6); those were not revisited here.
4. One profile, one data size (K depends on the data size; section 5 would change).
5. The model was not compared with the executing Rust prover.
6. Exactness statements about random sampling are with respect to a PRNG stream.
7. GC for shells 5..7 beyond the listed sizes, GC-high beyond triples (and quadruples in the window),
   multi-octet versions of GC2: NOT DONE.
8. D_int and H-ind are not tested by anything here (positions, challenges and pad selections are drawn
   independently by construction in the model).

---------------------------------------------------------------------------------------------------
## 9. Files (all under `/tmp/claude-0/s/819529963963/scratchpad/l1/lab/`)

| file | content |
|---|---|
| `l1lab.c` | the model (build: `gcc -O3 -march=native -o l1lab l1lab.c`; needs AVX-512 + VPCLMULQDQ). `l1lab_v1.c`, `l1lab_v2.c`, `l1lab_v3.c`: earlier versions (identical output) |
| `gen_adv.py`, `jobs_E1.txt`, `jobs_E2.txt`, `jobs_extra.txt`, `jobs_X2.txt`, `jobs_E5.txt`, `jobs_all2.txt` | job lists (one run per line: experiment, tag, arguments) |
| `runjob.sh` | runs one job into `logs/<experiment>/<tag>.log` |
| `logs/E1_random.log`, `logs/E2_adv.log`, `logs/E3_challenges.log`, `logs/E4_level0.log`, `logs/E5_manymix.log` | one concatenated log per experiment; per-run logs in the directories of the same name |
| `summ.py`, `summary.tsv`, `summary.txt` | one line per run; tables 1-4 and every flagged row |
| `gc/gc.c`, `gc/theta_c*_k*_inv*.log`, `gc/gc2_all.log`, `gc/gc_negative_control.log` | GC and GC2 |
| `gc/gchigh.c`, `gc/gchigh.log` | GC-high pairs and triples |
| `gc/gcquad.c`, `gc/gcquad_*.log` | GC-high quadruples on windows |
| `gc/merge.c`, `gc/merge.log`, `gc/merge_negative_control.log` | section 5, Proposition X2 |
| `gc/wkernel.py`, `gc/wkernel.log` | F_2-rank check of the coincidences W_b(y) = W_(b+3)(8P) |
| `gc/coverage.py`, `gc/coverage.log` | hypergeometric coverage numbers |

Log line formats. `UPASS`: rank_nc, rc0, dim_U T_0, and per mixer rank(V coefficient rows mod nc) and b.
`PRED`: rank of c(Q1)|K and of the bbar. `PADPASS`: a, self-test. `HIST name`: histogram over unopened
rows, and the number of opened rows with nonzero rank. `ROW x dnc dU pred inspan Kx dUV=.. dpad=..`:
every unopened row that is not at the generic value everywhere. `SUMMARY`: counts.
