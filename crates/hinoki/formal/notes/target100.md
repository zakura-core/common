# target100: the two-tier criterion (bad event <= 2^-100, every non-S row keeps d >= 2), consolidated

Scope: unsalted Hinoki, Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` (N = 2^15 message
words, level-0 tree 16 lanes / 2^17 rows / 37 opened, level-1 tree 8 lanes / 2^16 rows / 28 opened), single
proof, honest prover, stock prover path. Pad (mask) region of 2,048 words (the code today) and, as variants
of the constant `PAD_WORDS`, 2,560, 3,072 and 4,096 words.

This note consolidates the five attack notes `t100-mask.md`, `t100-gp.md`, `t100-dead.md`, `t100-lvl0.md`,
`t100-indep.md` and the adversarial review `t100-review.md`, with the reviewer's repairs applied and the
unrepairable claims cut (section 9). Where this note and one of those differ, this note is the corrected
version. It builds on `level1.md`, `k0.md`, `row-condition.md` (notation theirs). No Rust, Lean or model
source was changed. Scripts and logs: `formal/experiments/models/t100/` (copied from the session scratch
directory `/tmp/claude-0/s/819529963963/scratchpad/t100/`; the consolidation's own files are in
`consolidate/`).

Status words: PROVED (complete argument, here or in the note named), PROVED+EXH (uses a finite exact
computation over the full stated range; the computation is named), PROVED-MOD (complete except for named
hypotheses or inherited results), TRANSFERRED (a proved statement carried to another pad size by Lemma M
or by re-reading its proof), INHERITED (taken from an earlier note, not re-derived in this round),
MEASURED (exact computation at finitely many sample points; evidence, in no proof), EXTRAPOLATED (not
derived), OPEN.

The acceptance criterion examined (the user's): **tier 1**, an honest-prover bad event over the prover's
randomness and the challenges, of probability at most 2^-100; **tier 2**, outside the bad event,
computational zero knowledge with hash terms comparable to 32-byte salts. Tier 2 needs every unopened
row that is not view-recomputable (class S) to keep d_x >= 2 free field elements, so the bad event is

    E_2 := { some unopened row of either tree is not class S and has pad-rank excess d_x <= 1 }.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**The criterion is not met, at any pad size, and tier 1 cannot be met for E_2 by any proof.**

1. **E_2 has true probability at least 2^-65.70** for the present protocol, whatever the pad count
   (Proposition FL, section 6): with exactly 6 of the 37 opened level-0 positions in octet 0 (or 1) and
   level-1 row 0 (or 1) unopened, that row is not class S and has exactly one free field element. The
   pad selection, the scales and the number of pads cannot raise it (d_x <= 7 - k_pos(x) for every public
   datum). So "Pr[E_2] <= 2^-100" is false, not merely unproved. Reaching it needs a change of protocol
   (no alias rows) or of the criterion (section 10).
2. **The best proved upper bounds on Pr[E_2]** (both trees, ideal-hash model, hypotheses of section 1):

   | pad words | layout it holds for | level 0 | level 1 and total, Theorem GP7 (reviewed) | level 1 and total, Theorem GP6' (reviewer's repair, re-derived here, no independent review) | lower bound on the true value |
   |---|---|---|---|---|---|
   | 2,048 | the stand-in as coded | <= 2^-114.13 | **<= 2^-51.04** | <= 2^-59.88 | >= 2^-65.70 |
   | 2,560 | stand-in with the constant changed (largest count that keeps its geometry) | <= 2^-114.27 | <= 2^-51.04 | <= 2^-59.88 | >= 2^-65.70 |
   | 3,072 | **not the stand-in**: N = 2^15 with data_words in (29,568, 29,696] | <= 2^-114.27 | **<= 2^-51.04** | <= 2^-59.88 | >= 2^-65.70 |
   | 4,096 | not the stand-in: N = 2^15 with data_words in (28,544, 28,672] | <= 2^-114.27 | <= 2^-51.04 | <= 2^-59.88 | >= 2^-65.70 |

   **Raising the pad region does not move the tier-1 figure by one bit.** The binding terms are
   positional: the event E_GP° (a proof artefact down to about 2^-64) and the alias floor (real). The pad
   count only moves the matching tails, which under d >= 2 multiply no binding term.
3. **3,072 pads do not fit the stand-in.** With 30,100 data words `Policy::new` computes
   packed_log = ceil_log2(30,100 + 3,072) = 16 and silently moves to N = 2^16 (both trees double, 512 final
   words, other query counts). Nothing in any note covers N = 2^16. The 3,072 and 4,096 columns hold only
   for the layouts named in the table. If the real Recovery `data_words` (not in the repository, "at most
   30,720") is above 30,208, even 2,560 pads force N = 2^16.
4. **Tier 2 is established only conditionally and only for a leaf hash that the crate does not
   implement.** Theorem 2T (section 3) gives, outside E_2, the hash term (Q_L + n_S + 65) 2^-256 for a
   *position-bound* leaf hash H_L(level, index, row), which is at the level of 32-byte salts. It is
   conditional on A4 (clear-view zero knowledge, OPEN, needed with salts too). With the implemented
   position-free hash H_L(row) the bad event must also contain "two hidden rows of one tree have pair
   rank <= 1", for which there is no bound of any kind.
5. For the weaker event "some unopened row is class B" (d >= 1 criterion) the proved bounds are 2^-66.18
   (GP7) and 2^-75.02 (GP6') at 2,048 pads, 2^-75.57 and 2^-84.39 at 3,072; with the adaptive reserve of
   `t100-dead.md` (2,048 only) 2^-79.94 and 2^-88.39. None reaches 2^-100 either; the cap of what the
   present proofs can give is the union of (K_x) over the level-1 rows, 2^-90.5.

6. **The level-0 tree alone does meet the tier-1 target on paper.** Pr[some unopened level-0 row has
   d_x <= 1] <= 2^-114.13 (Theorem L0+). So a hybrid that keeps salts on the level-1 tree only (28 of the 65
   salts kept, 37 * 32 = 1,184 of 2,080 bytes saved) would have a tier-1 bad event of probability at most
   2^-114.13 + eps_coll under the hypotheses of section 1. This is a reading of Theorem L0+, NOT a theorem
   about a protocol: the hybrid is not specified or implemented, its two-tier theorem (a salted hop for
   level 1 composed with the unsalted hop for level 0) is not written, and tier 2 still needs A4 and a
   position-bound level-0 leaf hash (section 10, item 1(e)).

What did improve in this round, all on paper:

* The independence hypotheses D_int, H-ind, H-pos are no longer assumed: they are derived for the honest
  prover in an ideal-hash model (Proposition IND), up to statistical distance eps_coll <= 2^-217.
* Level 0: 2^-98.6 for class B became 2^-114.13 for the stronger event d_x <= 1, at the actual scales and
  gamma_0, with no first-order union over rows (Theorem L0+).
* Level 1, positional event: 2^-42.97 became 2^-51.04 (GP7) and 2^-59.92 (GP6').
* The pre-query leaf term of the Fiat-Shamir hop is proved to be 2^-256 with no rank hypothesis (Lemma K).

---------------------------------------------------------------------------------------------------
## 1. Hypotheses, model, layouts (all of them)

### 1.1 Model and hypotheses

* **(M) ideal-hash model** (`t100-indep.md` section 2): BLAKE2s under the transcript personalisation is a
  random function H; unkeyed BLAKE2Xs is an independent random function X from 256-bit digests to streams;
  keyed BLAKE2Xs streams are independent random functions of their key; leaf and node hashes are further
  independent random functions. This is hypothesis A1 of `docs/zk-unsalted.md` made concrete. It is an
  idealisation, not a statement about BLAKE2s.
* **(A2)** mixer seed, pad seed and binary-mask seed uniform, mutually independent, independent of the
  witness and of the oracles, fresh for the proof.
* **(A3-read)** the code facts of `t100-indep.md` section 1 (transcript construction, order of the opening
  transcript, 135 field challenges, power-of-two position masks, rejection of a zero scale and of x_0 = 0
  only), READ; and one INHERITED code fact not re-read in this round: every pre-BEEP prover message and
  abort is a function of the data and of transcript answers only (document section 2.1).
* **(A4)** clear-view zero knowledge. OPEN; needed by tier 2 only, and also with salts.
* **Derived, no longer hypotheses** (Proposition IND, section 2): D_int (pad selection pi, scales s, and
  (positions, challenges, q) mutually independent; pi with the law of `Layout::visit` up to the modulo-bias
  factor 1 + 2^-38.21 at 2,048 pads, 1 + 2^-37.62 at 3,072; the bounds use 1 + 2^-37), H-ind (the 135 field
  challenges independent and uniform given the positions, x_0 uniform on F \ {0}), H-pos (Q0 a uniform
  37-subset of [2^17], Q1 a uniform 28-subset of [2^16], independent of each other, of the challenges and
  of pi).
* **Inherited results used and not re-derived in this round** (read by the reviewer, not re-proved):
  `row-condition.md` Theorem F, Lemma L, Lemma 4.1 (lane lemma), Lemma 4.2, second part of Theorem 5.2,
  the matching union bound of its section 6; `beta-research.md` Theorem R (re-read: correct as a
  Schwartz-Zippel statement in the scales for fixed omega); `k0.md` row and lane tables, identities
  (I0)-(I3), Proposition 4.3, Lemma 4.4, condition (A), Corollary 5.1 ((K_x), one proof, one review);
  `level1.md` Theorems A, B, C, C2, D, P, F', Proposition A', Theorem 5.2', the section-15 remark that
  c(x) in C_1 is impossible outside E_L1; dim D1 <= 108 (`hall-review-algebra.md`); the E_D bound 2^-99.97
  (re-derived in `t100-lvl0.md` 2.1, used at 2,048 pads only).
* Not covered by anything here: a prover that chooses its seeds; several proofs under one oracle; the
  lowmem and device prover paths; any other profile or data size; N = 2^16; agreement of the row models
  with the executing prover; a machine check of anything beyond the Lean statements named in section 3.

### 1.2 Code facts on the pad region (READ; `compact_mask.rs`, `mod.rs`)

`PAD_WORDS = 2048` is a constant (`compact_mask.rs` l.18), not a policy field, and it is not bound into
`frame()`, the key digest or the mixer domain: a changed constant is a silent protocol change.
`Layout::visit` (l.47-52): start = words - active, first_block = start - start % 128, and it refuses
first_block < PAD_WORDS. Pads are [0, P), the zero region is [P, first_block), the mixed region is
[first_block, N). `Policy::new` (`mod.rs` l.89-90): packed_log = max(packed_log, ceil_log2(data_words +
PAD_WORDS)). Per final lane the mixer makes a partial Fisher-Yates draw (`u64 % remaining`) among the pads
with `pad % 128 != lane`, and draws a nonzero scale by rejection. The mixer seed is absorbed in clear into
the binding and opening transcripts, so (pi, s) are public and E_2 is computable from a proof.

| pad words P | pad blocks | largest data_words at N = 2^15 | stand-in (30,100 data words) | layout assumed in this note |
|---|---|---|---|---|
| 2,048 | 16 | 30,720 | fits; zero blocks 16..19 | the stand-in |
| 2,560 | 20 | 30,208 | fits; no zero region | the stand-in with the constant changed |
| 3,072 | 24 | 29,696 | does NOT fit: N = 2^16 | N = 2^15, data_words in (29,568, 29,696] (first_block = 3,072, no zero region) |
| 4,096 | 32 | 28,672 | does NOT fit: N = 2^16 | N = 2^15, data_words in (28,544, 28,672] (first_block = 4,096, no zero region) |

Why "no zero region" for the larger sizes: the transfer of the positional statements uses Lemma M
(section 5.4), which needs the new set of nonzero coordinates to contain the old one. A layout with
P > 2,048 and a zero region elsewhere (data well below N - P) is not covered; `t100-mask.md` 7.4 has one
numerical sample of such a layout and no proof. (The review's "at most 29,696 data words" is narrowed
here to the top block of data sizes for this reason.)

---------------------------------------------------------------------------------------------------
## 2. The independence hypotheses, derived (Proposition IND)

**Proposition IND (PROVED in (M) under (A2), (A3-read); `t100-indep.md` sections 3-5; reviewed: correct).**
For the honest prover on a fixed (statement, witness) there is an experiment I at statistical distance at
most eps_coll from the real one in which the pads r (uniform on F^P), the mixer's index draws (i.i.d.
uniform 64-bit), the scales (i.i.d. uniform on F \ {0}), each of the 135 field challenges (uniform on F),
Q0, Q1 (uniform subsets), the 18 grinding nonces, and the block of all pre-BEEP answers with the data are
mutually independent. Conditioning on no abort changes only the law of x_0 (uniform on F \ {0}) and of
the pre-BEEP block.

    eps_coll <= (E[C(n_fin, 2)] + 3)/2^256:  <= 2^-240.7 for the BEEP layer alone, <= 2^-217 with 2^20
    pre-BEEP squeezes; 3/2^256 if the transcript hash is one monolithic oracle.

Ingredients: Lemma LS (lazy sampling for non-repeating adaptive queries), Lemma U (the first c distinct
values of an i.i.d. uniform sequence form a uniform c-subset), Lemma DI (the hash inputs of one honest
proof are pairwise distinct strings: nested prefixes within a transcript, distinct labels across
transcripts; the schedule was also run in a model that reproduces the crate's two pinned transcript
vectors). Corollary: every probability computed in the notes "under D_int, H-ind, H-pos" holds for the
real honest prover up to an additive eps_coll.

What it does not give: anything for adversarial seeds, several openings of one commitment, several
proofs, or a real PRG in place of the keyed stream (the document's eps_prg hop). The pad count enters only
through the modulo-bias factor.

---------------------------------------------------------------------------------------------------
## 3. The two-tier theorem

Definitions (document section 2.6). For a public datum omega and an unopened leaf x, d_x is the pad-rank
excess at the ACTUAL scales and gamma_0; x is class S (view-computable), B (d_x = 0, not S) or H (d_x >= 1).

    E_1(omega)    := some unopened leaf is class B                                    (the old criterion)
    E_2(omega)    := some unopened leaf is not class S and has d_x <= 1               (the user's criterion)
    E_2^pf(omega) := E_2 or two distinct class-H leaves of one tree have pair rank <= 1.

All three are functions of omega, computable from a proof in polynomial time.
eps_bad := sup over (statement, witness) of Pr_I[E_2], Pr_I the product experiment of Proposition IND.

**Theorem 2T (two-tier form of Theorem 1 of the document; PROVED-MOD A1 = (M), A2, A3, A4;
`t100-indep.md` section 7; reviewed: correct as a conditional theorem).** Fix (statement, witness) and a
distinguisher D that knows the witness and makes Q_L, Q_N, Q_T, Q_X oracle queries. S_u and Pi as in the
document.

(Tier 1) Pr_real[E_2] <= eps_bad + eps_coll.

(Tier 2, position-bound leaf hash H_L(level, row index, row))

    | Pr_real[D = 1 and not E_2] - Pr_sim[D = 1 and not E_2] |
        <=  eps_int + (Q_L + n_S + 65) |F|^-2 + eps_fs + eps_prg  =: Delta_2,

    eps_fs  <= Q_L 2^-k0 + (2 N Q_N + 4 (Q_T + n_fin))/2^256,   2^-k0 <= 2^-256 (1 + 2^-760)   (Lemma K),
    eps_prg <= (#seeds) Q_X/2^256,   n_S <= 2,237,   N < 2^18.6,   |F|^-2 = 2^-256.

(Tier 2, position-free leaf hash H_L(row), the implemented one) the same with E_2^pf in place of E_2 and
(Q_L + n_S + 65) gamma_2 + delta_2 in place of (Q_L + n_S + 65)|F|^-2, gamma_2 <= 196,543 * 2^-256 < 2^-238.4,
delta_2 <= 2^33.33 * 2^-256 < 2^-222.6. **No bound on Pr[E_2^pf \ E_2] exists** (the pair clause is OPEN even
at pair rank >= 1), so this form has no tier 1.

(Conditional form) | Pr_real[D = 1 | not E_2] - Pr_sim[D = 1 | not E_2] | <= 2 Delta_2/(1 - eps_bad - eps_coll - Delta_2).

Proof sketch (full proof: `t100-indep.md` 7.3). Tier 1 is Proposition IND. For tier 2 let D' replay the
verifier's transcript, compute omega, output 0 on E_2 and otherwise run D; run the hybrids G_0..G_4 of the
document for D'. On omega not in E_2 the hop G_2 -> G_3 is `Main.RowCondition G Vu Au 2` and Lean
`Main.unsalted_leaf_hiding_position_bound` with d = 2 gives q |F|^-2, q = Q_L + n_S + |I|; on omega in E_2 both
games output 0. The other hops are unchanged, with A4 applied to a distinguisher that also evaluates E_2.

**Lemma K (PROVED; `t100-indep.md` 7.2; reviewed).** For every level-0 row, every pad selection and all
data: Pr_s[rank(R_x G) <= 1] <= (2/(2^128 - 1))^8, so E[max_sigma Pr[row = sigma | mixer]] <= 2^-256 + 2^-1016.
Holds for every pad count >= 16. It replaces the COMPUTED "k_0 = 2,048 bits if rank 16" of the document.

What is machine-checked: the leaf-hiding hop on one fixed public datum (existing Lean theorems, which are
parametric in d and cover d = 2 as they stand; five d = 2 numerals compile against the library in a scratch
file that is not in the repository). On paper: Proposition IND, Lemma K, the D' reduction, the averaging,
the use of the single-row-space Lean statement for two trees with different lane counts, all other hops.
OPEN: A4.

Numbers (`indep/indep_numbers.log`):

| per hash query | d_x >= 1 only | d_x >= 2 (tier 2) | 32-byte salts |
|---|---|---|---|
| position-free | 196,543 * 2^-128 = 2^-110.42 | 196,543 * 2^-256 = 2^-238.42 | 196,608 * 2^-256 = 2^-238.42 |
| position-bound | 2^-128 | 2^-256 | |
| pair constant, position-free | 2^-94.68 (if pair rank >= 1, unproved) | 2^-222.68 (if pair rank >= 2, unproved) | 2^-220.83 |

**Corollary G (graded, averaged form; PROVED-MOD as Theorem 2T; new in this consolidation, elementary,
not reviewed).** With a position-bound leaf hash, for every D,

    | Pr_real[D = 1] - Pr_sim[D = 1] |
        <=  eps_int + Pr[E_1] + eps_coll + (Q_L + n_S + 65) ( Pr[E_2] |F|^-1 + |F|^-2 ) + eps_fs + eps_prg.

Proof. Step (c) of the document's hop G_2 -> G_3 averages a per-datum bound. For omega not in E_1 the row
condition holds with d(omega) := the least excess of a class-H leaf, >= 1, and >= 2 unless omega is in E_2;
the Lean position-bound statement gives q |F|^-d(omega). Average, charging Pr[E_1] in full. QED

With the bounds of section 7 at 2,048 pads the per-query coefficient is at most 2^-179.04 (GP7) or
2^-187.88 (GP6'), against 2^-256 for salts and 2^-128 if only class B is excluded. This is an unconditional
statement about the average proof, not a statement "outside a bad event": on the roughly 2^-65.5 of proofs
that contain an alias row with d = 1, that one leaf is guessable at 2^-128 per query. Its tier-1 term is
Pr[E_1], which is not below 2^-100 either (section 7.3).

---------------------------------------------------------------------------------------------------
## 4. Tier 1, level-0 tree: Theorem L0+

**Theorem L0+ (PROVED-MOD D_int, H-ind and the inherited results of 1.1; `t100-lvl0.md` sections 3-7;
reviewed: correct, arithmetic recomputed).** For every position set (no H-pos):

    Pr[some unopened level-0 row has d_x <= 1]
       <= c_P/(2^128 - 1) + (1 + 2^-37) ( p_14 + sum_{j=1..14} p_{14-j} Q_j + Pr[E_D] p_11 + sum_{j=1..11} p_{11-j} Q_j ),

c_P = 13,768 at 2,048 pads and 13,528 from 2,560 pads on; p_t the matching tail of the 992-pad reserve
(deficiency >= t for some K_mix); Q_j = 131,035 C(1192, j)/(2^128 - 1)^j. d_x is the excess at the actual
scales and the actual gamma_0. Outside the bad event every unopened level-0 row has
d_x >= 16 - dim Lam_x - t - delta_s - delta_d with dim Lam_x <= 1 outside E_D(x) and <= 4 always.

How it is proved (references to `t100-lvl0.md`): Lemma P (corank of W + diag(m), m independent with point
probabilities <= r: Pr[corank >= d] <= C(k, d) r^d; exhaustively checked over F_2..F_7, k <= 4); Theorem R+
(a scale-free row space loses d units of rank through the mixer with probability <= C(k, d) rho^d; this
replaces Theorem R and Lemma L, and no generic rank appears); Lemma T and Proposition C (the 14 fold
coefficient rows at the actual gamma_0 lose d units with probability <= C(13, d) 2^-128d over 13 named
batching scalars; this replaces (K0)); Lemma 5.1 ((O) from condition (B7), degree 6,540, resp. 6,300);
Lemma 5.2 (graded lane lemma: the lanes of x gain 15, or 12 on E_D(x)); Theorem F and the matching lemma
(INHERITED).

| pad words | c_P/2^128 | p_14 | E_D branch | **total** | status |
|---|---|---|---|---|---|
| 2,048 | 2^-114.251 | 2^-117.78 | 2^-99.97 * 2^-89.32 | **<= 2^-114.13** | PROVED-MOD; needs the inherited E_D bound (without it: p_11 = 2^-89.3) |
| 2,560 | 2^-114.276 | 2^-190.17 | none needed (p_11 = 2^-146) | **<= 2^-114.27** | PROVED-MOD (7.3 of the note: the listed changes are the only uses of the pad count) |
| 3,072, layout of 1.2 | 2^-114.276 | 2^-249.45 | none needed | <= 2^-114.27 | same formula; the reviewer found no further use of the pad count, but nothing was re-derived for the changed data size beyond the matching tail |
| 4,096, layout of 1.2 | 2^-114.276 | 2^-343.13 | none needed | <= 2^-114.27 | as 3,072 |

The level-0 tree is therefore not the obstacle, at any pad size, for either criterion. The binding terms
are two determinant conditions in the challenge points ((A), degree 7,140; (B7)), with no union over rows.
More pads buy slack that level 0 does not need; the one thing they remove is the dependence on E_D.

Superseded and no longer used for level 0: `row-condition.md` Theorem 5.1 with Theorem K0, E_D as a failure
event, and Theorem R (whose term P (1 + n_un)/(2^128 - 1) grows with the pad count: 2^-99.42 at 2,048,
2^-98.83 at 3,072).

---------------------------------------------------------------------------------------------------
## 5. Tier 1, level-1 tree: the positional event

Notation of `level1.md` sections 2-7: octets P, vectors b(P) (level 0), c(y) (level 1) on
K = [0,256) \ [16,20), O the occupied octets, C_1 = span c(Q1), k_pos(x), n(x), N_m, N'_m, E_2low, shells.

### 5.1 Theorem B° (alias-type octets do not count; PROVED; `t100-gp.md` section 3; reviewed)

Z0 := {P in O : b(P)|K in C_1}; outside E_4 := {o_4 + m_4 >= 13} this is the union of the O_s over the shells
s <= 3 whose rows are all opened. O° := O \ Z0, r° := |O°| - dim span{bbar(P) : P in O°}. Theorem B of
`level1.md` holds with r° in place of r. Accordingly

    A_rho := {N'_{rho+2} >= 8} u {N_{rho+2} >= 8 and E_2low}   (a function of Q0, increasing in rho),
    E_GP° := A_{r°},

and Theorem P of `level1.md` holds with E_GP° in place of E_GP': for (Q0, Q1) outside E_GP° u E_L1 and
challenges with (K_x), (A), (B_x), not E_e1, every unopened level-1 row has d_x^U = 0 with c(x) in C_1
(class S), or d_x^U >= 7 - n(x).

### 5.2 The low region is exact (Proposition 2.1 of `t100-gp.md`, as used by the reviewer; PROVED+EXH)

A *relation* is v = (mu, gamma) in F^O x F^Q1 with sum mu_P b(P) = sum gamma_y c(y) on K; R the space of
relations. Low_s := {y < 2^(s+1)} u {P < 2^(s+1)} (rows and octets), so Low5 = {< 64}, Low6 = {< 128},
Low7 = {< 256}.

Outside E_4, a relation supported in Low7 is a sum of relations each supported in one shell and valid on
all 256 coordinates, with nothing on shell 4. With o_s, m_s the numbers of occupied octets and opened rows
in shell s and x°_s the dimension of the shell-s relations not accounted for by Z0:

* shells -1, 0 (octets 0, 1): x°_s = 0;
* shells 1, 2, 3: x°_s = 0 if m_s = 2^s, else max(0, o_s + m_s - 2^s);
* shell 4: x°_4 = 0 (outside E_4);
* shells 5, 6, 7: x°_s <= min(xo, xr), xo := max(0, o_s - 2) if 2^s - m_s >= 2 (else o_s), xr := max(0, m_s - 2)
  if 2^s - o_s >= 2 (else m_s).

Exhaustive inputs, each recomputed by the reviewer with own code (`review/exh_low.log`, `rv.log`): EXH-Theta
for c = 1..7 (b(P) = sum over the shell of Theta_c[P][y] c(y) on all 256 coordinates; Theta_c invertible; no
zero entry and no zero 2x2 minor in Theta_c or its inverse); all minors of Theta_1..3 nonzero; EXH-N (N,
the 4-dimensional space of coefficient vectors of combinations of c(y), y < 256, vanishing on K, is
supported on {0..3} u [16,32) and its restriction to [16,32) is MDS); X2 (the [32,20] code {(mu, mu Theta_4 +
n)} is MDS: 225,792,839 minors, none zero).

The shell 5..7 rule: a d-dimensional relation space on o octets has a nonzero element of octet weight
<= o - d + 1; weight 1 needs a zero entry of Theta or the whole shell opened, weight 2 needs a vanishing
2x2 minor on two unopened rows; so d <= o - 2 when two rows of the shell are unopened (always: 2^s - 28 >= 4).
The row side is the same with Theta^-1 and needs two unoccupied octets in the shell, which can fail only
in shell 5 with o_5 >= 31; the rule above then falls back to d <= m_s. (The review states the rule as
max(0, min(o, m) - 2) without this case; the case has probability below 2^-250 and changes no digit.)

r°_low := sum over shells <= 7 of x°_s; x°_{<=5} := sum over shells <= 5. If R is contained in F^Low7 then
r° = r°_low; in general dim(R n F^Low5) - |Z0| = x°_{<=5}.

Joint law. Given the occupancy profile the occupied octets are a uniform subset (`level1.md` Lemma 7.3), the
rule is increasing in the occupied set, so for a uniform 37-subset of octets O37 and X the rule evaluated
on (O37, Q1):

    Pr[A_rho and x° >= l] <= Pr[N'_{rho+2} >= 8] Pr[X >= l] + Pr[N_{rho+2} >= 8] Pr[X >= l and E_2low(O37)].

The law of (X, E_2low) is computed exactly (integers; `consolidate/target100.log`):
Pr[r_low >= l] <= 2^-23.69, -34.14, -45.25, -57.01, -69.34, -82.19 (l = 1..6);
Pr[x_{<=5} >= l] <= 2^-27.81, -50.24, -65.25, -81.84 (l = 1..4).

### 5.3 Theorem GP7 (PROVED+EXH, H-pos; `t100-gp.md` section 4; reviewed: correct)

Descent (Lemma 1.1): split k = j + 128 kappa. For a relation v, the block kappa = 1 lies in K, so D v is a
relation among the level-7 vectors u_7(y), u'_7(P) on all 128 coordinates, D the diagonal operator with
entries W_7(y) at rows and W_10(8P) at octets; v itself is a level-7 relation modulo the coordinates 16..19.
By EXH-W (b = 7) the level sets of D are single-kind or lie in Low6 or in [128,256) (Lemma 4.1); a
D-invariant R is the sum of its parts on level sets, and single-kind relations do not exist outside E_4
except in Low7; so if R is not in F^Low7, R + D R is strictly larger than R (Lemma 4.2). Drawing Q1 one row
at a time, each step is dependent at level 7 with probability <= q := 41/(2^16 - 27) for every Q0 outside
L_0 (Lemma 4.3). Hence rho relations outside the low region cost rho + 1 dependent steps:

    Pr[E_GP°] <= Pr[L_0] + Pr[E_4] + Pr[A_0] + sum_{rho=1..5} Pr[A_rho] C(28,rho+1) q^(rho+1) + C(28,7) q^7
                 + sum_{rho>=1} Pr[A_rho and r°_low >= rho]
              <= 2^-51.04.

Terms (log2; exact, `consolidate/target100.log`, equal to the reviewer's `rvnumbers.log`): Pr[L_0] -99.21;
Pr[E_4] <= -94.87; Pr[A_0] -64.10; rho = 1..5: -59.23, -52.36, -52.69, -53.88, -55.96; tail -54.32; low
terms -64.54. The hand arithmetic of `t100-gp.md` section 7 is replaced by these.

### 5.4 Theorem GP6' (PROVED+EXH, H-pos; the reviewer's repair of Theorem GP6, re-derived here)

`t100-gp.md` section 5 rests on a finite statement, EXH-G3, that was written but not run. It is false.

**EXH-G3, corrected (EXH; three computations).** Level 6: a := W_6(y) resp. W_9(8P), b := W_7(y) resp.
W_10(8P), functions of the class y >> 6 resp. P >> 6. There are 1,277 pairwise distinct class vectors
(a, b, ab) of nonzero classes (1,023 row classes, 254 further octet classes; row class 1 and octet class 1
coincide, and by EXH-W no other row class vector equals an octet class vector); no two are proportional.
Three of them are linearly dependent if and only if all three are among the four class vectors of the
classes 2 and 3 (points in [128,256)): there b = 1, so the vector is (a, 1, a) and the four lie in a plane.
Computations: the reviewer's kernel enumeration over all s (`review/exh_w_g3.log`); the reviewer's direct
determinants on 79,079 triples; and, in this consolidation, direct determinants over all 346,258,550
triples with separately written field and basis code (`consolidate/g3full.c`, `g3full.log`: exactly 4
dependent triples, 0 proportional pairs).

**Lemma 5.1' (PROVED+EXH).** A relation v not supported in Low7 has three class vectors with independent
(a, b, ab) on its support; hence a v, b v, ab v are linearly independent level-6 relations (on all 64
coordinates), supported outside Low5.
Proof. Flatten at level 6 (k = j + 64 kappa): sum_i U_i (x) omega_i = pi (x) delta_0, the sum over the distinct
class vectors omega_i = (1, a, b, ab) on supp v, U_i the combination of the u_6, u'_6 of the points of class
vector omega_i, pi supported on the coordinates 16..19. If at most two nonzero-class vectors occurred, they
would be independent of delta_0 (non-proportional (a, b, ab)), forcing U_i = 0 for both; a group of points
of one kind has U != 0 (at most 64 distinct rows, resp. octets, have independent u_6, resp. u'_6), so every
such group would be the mixed class-1 group and supp v would lie in Low6. So at least three distinct
nonzero-class vectors occur, and since supp v is not in Low7 one of them has class >= 4; a triple that
contains it is not among the exceptional four, so it is independent. A form alpha a + beta b + gamma ab
vanishing on supp v \ Low5 vanishes at these three vectors, so it is 0. That a v, b v, ab v are level-6
relations is the blocks kappa = 1, 2, 3 of the relation, all inside K; they vanish on Low5 (a = b = 0). QED

**Lemma 5.2' (PROVED+EXH).** Let pi be the restriction to the points outside Low5 and N := pi(R). If R is not
contained in F^Low7 then dim(aN + bN + abN) >= dim N + 2.
Proof. E := F^{points of classes 1, 2, 3}. Claim: every subspace N' of N not contained in E has
dim(aN' + bN' + abN') >= dim N' + 2. Induction on dim N'. Dimension 1 is Lemma 5.1'. Let dim N' >= 2. For a
point z of the support of N' put N'_z := {w in N' : w_z = 0}, of codimension 1. If every N'_z were contained
in E, then N' n E, a proper subspace containing each N'_z, would equal each of them, so it would vanish at
every point of the support: N' n E = 0 and dim N' = 1. So some N'_z is not in E; by induction its image has
dimension >= dim N' + 1 and every element of it vanishes at z, while a w does not for w in N' with w_z != 0
(a != 0 outside Low5). QED

**Level-6 count (PROVED; replaces the use of Lemma 5.3 of `t100-gp.md`, which holds but does not give the
joint term).** Given Q0 and the set Q1 n [0,64), the other opened rows are a uniform sample without
replacement of [64, 2^16) (H-pos). The u'_6(P) of the occupied octets >= 64 are independent. Adding the
rows one at a time, while the span S has dimension < 64 at most dim S rows have u_6 in S, the rows already
drawn among them, so at most 37 undrawn rows make the step dependent: probability <= q_6 := 37/(2^16 - 64 -
27). The span can reach dimension 64 only before the last step and only with no dependent step so far,
which gives nullity <= 1. Hence, for m >= 2 and every event B that is a function of (Q0, Q1 n [0,64)),

    Pr[B and (level-6 nullity of the points outside Low5) >= m] <= Pr[B] C(28, m) q_6^m.

A_rho and x°_{<=5} are functions of (Q0, Q1 n [0,64)).

**Theorem GP6'.**

    Pr[E_GP°] <= Pr[L_0] + Pr[E_4] + Pr[A_0] + sum_{rho=1..5} Pr[A_rho] C(28,rho+2) q_6^(rho+2) + C(28,8) q_6^8
                 + sum_{rho>=1} Pr[A_rho and r°_low >= rho]
                 + sum_{m>=3} sum_{l>=1} Pr[A_{m+l-2} and x°_{<=5} >= l] C(28, m) q_6^m
              <= 2^-59.92.

Proof. Outside L_0 u E_4 there is no relation among rows only (Theorem C of `level1.md` and EXH-N), so
r° <= dim R - |Z0|. E_GP° = A_{r°} is contained in A_0 u union over rho >= 1 of (A_rho and r° >= rho). If R is in
F^Low7, r° = r°_low. Otherwise aR + bR + abR is a space of level-6 relations supported outside Low5 and
mapped injectively by pi onto aN + bN + abN, so the level-6 nullity of the points outside Low5 is at least
dim N + 2 = dim R - dim(R n F^Low5) + 2 >= r° - x°_{<=5} + 2 (5.2). Split by l = x°_{<=5}: l = 0 gives nullity
>= rho + 2; 1 <= l <= rho - 1 gives nullity m = rho - l + 2 >= 3 jointly with x°_{<=5} >= l; l >= rho implies r°_low >= rho,
which is in the first low sum. Apply the level-6 count. QED

Terms (log2; exact, `consolidate/target100.log`; the reviewer: 2^-59.920): rho = 1..5: -67.20, -60.95, -61.81,
-63.46, -65.98; tail -64.74; Pr[A_0] -64.10; first low sum -64.54; joint low sum -72.34 (including a term
Pr[x°_{<=5} >= 8] < 2^-152 for the truncation that the review's script omits). Total 2^-59.921.

Review status of 5.4: the repair was written by the reviewer; it was re-derived line by line for this
note, which added the corrected exhaustive statement over all triples, the shell-5 case of 5.2 and the
truncation terms, and recomputed the bound in exact integers. That is a second reader, not an
adversarial review. Treat 2^-51.04 (GP7) as the reviewed figure and 2^-59.92 as "proved, second reader
only".

### 5.5 What is not proved about the positional event

* "r° = 0 outside an explicit low-region event" (general position of 37 + 28 points on two rational normal
  curves of degree 255 related by a fixed change of basis) is OPEN; `t100-gp.md` section 8 explains why the
  tensor arguments stop at 9 points. With it Pr[E_GP°] would be Pr[A_0] + Pr[L_0] = 2^-64.10.
* Pr[A_0] = 2^-64.10 (two occupied octets below 32 holding 8 positions between them, or two octets besides
  the largest holding 8) is untouched by any statement about r: on A_0 Theorem B gives nothing. Whether
  d_x^U actually drops there is not examined.
* A growth of 2 dim N + 1 in Lemma 5.2' (generic: 3 dim N) would bring GP6' to about 2^-63.5. OPEN.

### 5.6 Other pad sizes: Lemma M (PROVED; `t100-mask.md` section 2; reviewed)

If the coordinate set U is contained in U', then rank_U'(R mod S) >= rank_U(R mod S) for all row sets R, S,
and every linear relation among rows on F^U' holds on F^U. For the layouts of 1.2 without zero region,
U' = [0, N) contains the stand-in's U, and the rows are the same functionals. Hence, with the OLD events
and probabilities: (K0), (K_x), the lane lemma, E_D, E'_D, and d_x^U(new) >= d_x^U(old), so the lower bound
d_x^U >= 7 - n(x) outside E_GP° u E_L1 (c(x) in C_1 on the old K is impossible outside E_L1) holds for the new
layouts. The upper bound d_x <= 7 - k_pos(x) is an identity argument and holds on any U. Theorems F, F' on
U' = [0, N) hold by re-reading their proofs, with |K_mix| <= 108 - min(P/128, 28) (TRANSFERRED; reviewed
"correct modulo the inherited F, F'").

---------------------------------------------------------------------------------------------------
## 6. The floor: E_2 is a real event of probability >= 2^-65.70

**Lemma UB (PROVED given Theorem A (i) of `level1.md`; `t100-indep.md` 6.1, `t100-dead.md` Proposition 6.1,
`t100-mask.md` 6.3; reviewed).** For every public datum (every pad selection and pad count, all scales, all
challenges, all positions) and every unopened level-1 row x: d_x <= 7 - k_pos(x). For x in {0, 1} with n <= 7
opened level-0 positions in the octet of x, outside E_e1 (probability < 2^-103.1): k_pos(x) >= n.
Reason: c(0) = b(0) and c(1) = b(1) on all coordinates (the aliases), so the e0-combination of the 16 lanes
of an opened position p of octet x is a combination a(p) of the 8 lanes of row x; the final word (or the
level-1 structure) supplies e1; these are identities between view rows and lanes of x as functionals of
the message.

**Proposition FL (PROVED-MOD Proposition IND and the inherited Theorem P, Lemma 7.2, Theorem 5.2', matching
tail, challenge events and Theorem R; `t100-indep.md` 6.1; reviewed, recomputed).** Pr[E_2] >= 2^-65.70.
Proof idea. A_P (P in {0,1}): exactly 6 opened positions in octet P, the other 31 in distinct octets >= 32,
row P unopened, no level-1 relation step. Then k_pos(P) >= 6 so d_P <= 1; the position set is outside
E_GP' and (up to 2^-114) E_L1, so Theorem P gives d_P^U = 1; with no dead word and outside the challenge and
scale events d_P = 1: class H with exactly one free element. Pr[exactly 6 in a fixed octet] = 2^-66.553
(exact), times 0.91978 and 0.98205, twice, minus 2^-90: >= 2^-65.70.
Other pad sizes: Lemma UB is unchanged; d^U(new) >= d^U(old) = 1 by Lemma M; so the same lower bound holds
given the transferred Theorem 5.2' (PROVED-MOD the transfers of 5.6).
MEASURED in the full model: positions 0..5 with row 0 unopened and 8..13 with row 1 unopened give d = 1,
class H, at 2,048 and at 3,072 pads and in the split-reserve variant (`mask/bat_forced.log`,
`lvl0/bat1.log` seeds 63, 64).

For comparison the upper-bound side charges this mechanism at Pr[n_max >= 6] = 2^-65.387 (alias rows and the
shells {2,3}, {4..7}, {8..15} with all other rows of the shell opened). Related thresholds (exact, H-pos):
Pr[n_max >= 5] = 2^-52.51 and Pr[n_max >= 4] = 2^-40.26 (rows with d <= 2, resp. d <= 3, by the same mechanism).

So the bad event of the criterion is not rare enough, for a reason that is a property of the evaluation
points (two level-1 rows coincide with two level-0 octets), not of the mask.

---------------------------------------------------------------------------------------------------
## 7. Tier 1 composed

### 7.1 Level 1, d >= 2 (PROVED-MOD the hypotheses and inherited results of 1.1)

Let G be the challenge event of `level1.md` section 9 ((N), nonzero batching scalars, not E'_D, (A), not
E_e1, (K_x) and (B_x) for every unopened level-1 row), t'_max(pi) the largest deficiency of the 662-pad
matching over all K_mix, p'_r its tail, n_max := max over unopened x of n(x). On G: d_x^U = 0 implies class S
for all scales and gamma_0; d_x^gen >= d_x^U - t'_max (Theorem 5.2'). So a row that is generically bad has
1 <= d_x^U <= 1 + t'_max. Outside E_GP° u E_L1, d_x^U >= 7 - n(x). Theorem R passes from generic to actual
ranks. With pi independent of the positions:

    Pr[some unopened level-1 row is not S and has d_x <= 1]
       <=  p'_6 + sum_{j=1..5} Pr[n_max >= j] p'_{6-j}      (j positions in a low shell and 6 - j dead words)
         + Pr[n_max >= 6]                                    (the floor mechanism, charged in full)
         + Pr[E_GP°] + Pr[E_L1]                              (positional, charged in full)
         + Pr[not G] + P (1 + 196,543)/(2^128 - 1)           (challenge events; Theorem R with P pad columns).

| term (log2) | 2,048 | 2,560 | 3,072 | 4,096 | moves with P | nature |
|---|---|---|---|---|---|---|
| matching line (dominant: 5 positions in an alias octet and one dead word) | -67.55 | -72.79 | -77.03 | -83.72 | yes | proof (a dead word has never cost rank in a model) |
| Pr[n_max >= 6] (exact value -65.387) | -65.38 | -65.38 | -65.38 | -65.38 | no | **real** (>= -65.70) |
| Pr[E_GP°] + Pr[E_L1], GP7 | -51.04 | -51.04 | -51.04 | -51.04 | no | proof artefact |
| the same, GP6' | -59.92 | -59.92 | -59.92 | -59.92 | no | proof artefact |
| challenge events and Theorem R | -90.50 | -90.50 | -90.50 | -90.50 | marginally | proof artefact (union of (K_x) over rows) |
| **level 1 total, GP7** | **-51.04** | **-51.04** | **-51.04** | **-51.04** | | |
| **level 1 total, GP6'** | **-59.88** | **-59.88** | **-59.88** | **-59.88** | | |
| if E_GP° were its rho = 0 part (NOT proved) | -63.51 | -63.60 | -63.60 | -63.60 | | |

(`consolidate/target100.log`; position laws exact; p'_r from the float logs of three matching scripts, see
7.4. All entries are rounded so that 2^entry is an upper bound. Sums: -59.881 at 2,048 and -59.888 at the
other sizes.)

### 7.2 Both trees, d >= 2: the tier-1 figure

Pr[E_2] <= (level 0, section 4) + (level 1, 7.1) + eps_coll: the level-0 term 2^-114.1 and eps_coll <= 2^-217
do not show. **Pr[E_2] <= 2^-51.04 (GP7), <= 2^-59.88 (GP6'), and Pr[E_2] >= 2^-65.70, at every pad size.**

### 7.3 For comparison: the class-B event E_1 (d >= 1), both trees

Formula of `level1.md` section 9 with E_GP° for E_GP' and L0+ for level 0:
p'_7 + sum_{j=1..6} Pr[n_max >= j] p'_{7-j} + p'_1 (Pr[E_GP°] + Pr[E_L1]) + challenge events + level 0.

| Pr[E_1] <= (log2) | 2,048 | 2,560 | 3,072 | 4,096 |
|---|---|---|---|---|
| GP7 | -66.18 | -71.33 | -75.57 | -82.25 |
| GP6' | -75.02 | -80.18 | -84.39 | -89.77 |
| GP7 with the adaptive reserve of `t100-dead.md` | -79.94 | not derived | not derived | not derived |
| GP6' with the adaptive reserve | -88.39 | not derived | not derived | not derived |
| if E_GP° were its rho = 0 part (NOT proved) | -78.70 | -83.88 | -87.87 | -90.43 |

The adaptive reserve (Theorem X, Lemma Y, Theorem 5.2'', tail p''_1 = 2^-28.90 in place of p'_1 = 2^-15.15;
reviewed: correct; EXH-M re-verified, `lemY.py` not re-run) is proved for 2,048 pads only; its constants are
layout constants. Under d >= 2 it changes nothing visible. No entry reaches 2^-100; what the present proofs
can reach is capped by the challenge events, 2^-90.5.

### 7.4 What each number rests on

| ingredient | kind |
|---|---|
| Pr[A_rho], Pr[N_m >= 8] etc. (6,630 occupancy profiles, sum exactly 1), Pr[L_0], Pr[E_L1], Pr[E_4], Pr[n_max >= j], the low-shell law | exact rationals; three or more independent scripts (here: integers throughout) |
| matching tails p'_r, p_t for the four pad sizes | union bound summed in log-domain floating point; three implementations agree to the printed digits; leading terms checked in exact rationals; NOT an exact-rational certificate. Entered here rounded up in the third decimal |
| exhaustive field statements (EXH-W, EXH-K, EXH-Theta, EXH-N, X2, EXH-M, corrected EXH-G3) | exact, full stated range, at least two separately written implementations each |
| Pr[not G] <= 2^-90.50 (2^-90.51 in `level1.md`, rounded): (K_x) 2^-90.64 over 2^16 rows, (B_x) 2^-94.03, E_e1 2^-103.1, E'_D 2^-113.7, (A), zero scalar, (N) | INHERITED degree counts; arithmetic recomputed |
| level-0 challenge count 13,768 / 13,528 | `t100-lvl0.md`; recomputed by the reviewer |
| model runs (56 transcripts at 3,072 pads, 4 each at 2,560 and 4,096, forced position sets, 22 runs of the level-0 objects, Monte Carlo of the mixer) | MEASURED; in no proof; the models were not compared with the Rust prover; mask's Monte Carlo and model runs were not re-run by the reviewer |

---------------------------------------------------------------------------------------------------
## 8. Proved, transferred, extrapolated, measured: one table

| statement | 2,048 pads | 3,072 pads (layout of 1.2) |
|---|---|---|
| Proposition IND (D_int, H-ind, H-pos derived in (M)) | PROVED in (M), A2, A3-read | same; only the bias factor changes |
| Theorem 2T, Lemma K, Corollary G | PROVED-MOD A1-A4; hop on one datum LEAN; Corollary G unreviewed | same |
| Theorem L0+ | PROVED-MOD (reviewed) | same formula; the reviewer agrees; nothing re-derived for the changed data size beyond the matching tail |
| Theorem B°, Proposition 2.1, GP7 | PROVED+EXH (reviewed) | positional statements about the stand-in's K; used through Lemma M (TRANSFERRED) |
| GP6' | PROVED+EXH (reviewer's repair, second reader, no adversarial review) | as GP7 |
| Theorem P lower bound, (K_x), E'_D, lane lemma | INHERITED | TRANSFERRED by Lemma M (reviewed) |
| Theorems F, F' | INHERITED | TRANSFERRED by re-reading (reviewed modulo F, F') |
| matching tails | INHERITED + recomputed | RECOMPUTED with new parameters, three implementations |
| Theorem R for the level-1 rows | INHERITED, 2^-99.42 | as stated with degree bound P: 2^-98.83 (not binding) |
| Proposition FL (floor) | PROVED-MOD inherited | PROVED-MOD the transfers; MEASURED d = 1, class H |
| adaptive reserve (d >= 1 only) | PROVED (reviewed), `lemY.py` not re-run | not derived |
| stand-in data (30,100 words) | yes | NO: N = 2^16, nothing proved, counts only (EXTRAPOLATED) |

---------------------------------------------------------------------------------------------------
## 9. Repairs applied and claims cut

Repairs (from `t100-review.md` unless marked):

1. EXH-G3 of `t100-gp.md` is false (4 dependent triples). Lemmas 5.1, 5.2 and Theorem GP6 as written are
   withdrawn; they are replaced by Lemma 5.1', Lemma 5.2' and Theorem GP6' of section 5.4 (Low7 in place of
   Low6, r°_low over shells <= 7, level-6 steps counted on rows >= 64 conditionally).
2. Lemma 5.3 of `t100-gp.md` is correct but does not give the joint low term; the conditional count of 5.4
   is used instead.
3. The hand arithmetic of `t100-gp.md` section 7 is replaced by computed values (2^-51.044, 2^-59.921); its
   estimate of the low terms by the exact low-shell law.
4. N of EXH-N is supported on {0,1,2,3} u [16,32), not on [16,32) alone; only the injective restriction to
   [16,32) is used.
5. (This consolidation.) The row-side half of the shell-5..7 rule needs two unoccupied octets in the shell;
   the rule of 5.2 has the fall-back. The review's script omits the terms with x°_{<=5} >= 8 and rho >= 8; they
   are added (below 2^-109). The "3,072 column" is narrowed from "at most 29,696 data words" to
   data_words in (29,568, 29,696]. Theorem R's term for the level-1 rows is taken with the pad count of the
   layout.
6. `t100-gp.md` was written without any computation ("NOT RUN"); every number of it used here was computed
   by the reviewer and again for this note.

Cut (not used in any bound here, not to be quoted):

* `t100-gp.md` Theorem GP6, Lemmas 5.1, 5.2 as stated; its section 7 figures as hand arithmetic.
* `t100-mask.md`: the bracketed figures "re-derived on the new K" (2^-43.49 and its descendants; not
  reviewed, superseded by GP7); section 9, the unmixed ("split") reserve with tails below 2^-300 (a change
  of the mixer rule, recomputed by its author only, D_int not examined for it; a design lead, not a
  result); the level-0 figures of its 6.1 (2^-99.9 / 2^-98.6..2^-98.0: correct, superseded by Theorem L0+);
  the remark that Theorem R's degree could be 1,180 (unreviewed; `t100-indep.md` has 1,166 by a different
  count; neither is used).
* `t100-lvl0.md` section 8 (level-1 chain without (K_x), "about 2^-103.0", Remark 8.3 "2^-116.6"): a
  reduction and a sketch with no total; not composable; the level-1 challenge events stay at 2^-90.50.
  Section 6.4 (pencil variant, 2^-107.9): correct, dominated, not used.
* `t100-dead.md`: its d >= 2 and level-0 figures (2^-42.97, 2^-98.63) are superseded; option (iii) there is
  blocked by the open general-position problem.
* `t100-indep.md`: the suggestion that 2,560 pads require re-deriving the level-1 analysis is superseded
  by Lemma M (the statements transfer; they are not re-derived on the new K).
* Anything for N = 2^16.

Not re-run or re-proved by the reviewer (and not by this consolidation either): `dead/lemY.py`, the `rkx`,
`rkm`, `rkb` rank models, the Lean build, the transcript model against the pinned vectors, the Monte Carlo
files; the inherited results listed in 1.1.

---------------------------------------------------------------------------------------------------
## 10. What exactly is missing for the criterion, and the gaps in order of leverage

**Verdict per pad size.** Criterion: tier 1 (Pr[bad] <= 2^-100) with bad = E_2, tier 2 at d >= 2.

* **2,048 pads (the code): NOT MET.** Proved: Pr[E_2] <= 2^-51.04 (reviewed), <= 2^-59.88 (second reader).
  True value >= 2^-65.70. Tier 2 outside E_2: conditional on A4 and on a position-bound leaf hash.
* **3,072 pads: NOT MET, and not applicable to the stand-in.** For an N = 2^15 layout with data_words in
  (29,568, 29,696] the same figures hold: <= 2^-51.04 / 2^-59.88, >= 2^-65.70. For 30,100 data words the
  code moves to N = 2^16, for which nothing is proved.
* **2,560 and 4,096 pads: NOT MET**, same figures (4,096 with the layout of 1.2 only).

Missing, in order of leverage:

1. **The alias rows (decisive; a design decision, not a proof).** As long as level-1 rows 0 and 1 alias
   level-0 octets 0 and 1 and the 16 lowest level-0 positions can be opened, Pr[E_2] >= 2^-65.7. The whole
   mechanism Pr[n_max >= 6] = 2^-65.387 needs an opened level-0 position below 128. Options, none analysed
   as a protocol change: (a) never open the level-0 positions below 128 (then n(x) = 0 for every row;
   soundness must account for 128 of 2^17 untested positions; every positional statement must be re-read
   for the conditioned position law); (b) evaluate on a coset on which no basis polynomial vanishes, so
   that the aliases do not exist (changes every positional statement of `level1.md`); (c) always open
   level-1 rows 0..15 (changes the query distribution and the view); (d) keep the protocol and change the
   criterion: accept Corollary G (per-query coefficient 2^-179 or better on average), or a three-tier
   statement in which, outside an event of probability 2^-100, at most a bounded number of named rows have
   d = 1. Option (d) in its three-tier form needs "outside a 2^-100 event the only rows with d <= 1 are
   low-shell rows with n(x) >= 6", which is Theorem P outside E_GP° and is not known on E_GP°.
   (e) Keep salts on the level-1 tree and remove them from the level-0 tree only. Then E_2 concerns the
   level-0 rows only, and Theorem L0+ bounds it by 2^-114.13 (2,048 pads; 2^-114.27 from 2,560 on): the
   tier-1 target would be met, with 13 units of slack per row and no dependence on H-pos. Saving: 37 of 65
   salts, 1,184 bytes. Open for this variant: the hybrid's two-tier theorem is not written (it is expected
   to be Theorem 2T with the level-1 leaves handled by the salted hop; "expected" is not a proof); whether
   the level-1 salts interact with anything else was never analysed; A4; a position-bound level-0 leaf
   hash (otherwise pair rank >= 2 for the level-0 pairs, no bound); the inherited results and the single
   review behind Theorem L0+; items 7-9 below. Options (a)-(c) and (e) are the only ones under which the
   criterion as stated can hold; items 2, 5, 6 below are needed for (a)-(d) and not for (e).
2. **The positional event E_GP°** (2^-51.04 / 2^-59.92; needed below 2^-100 in every variant of item 1).
   Its rho = 0 part Pr[A_0] = 2^-64.10 is beyond any statement about r: it needs a sharper Theorem B. Under
   d >= 2 only k_pos(x) >= 6 matters, so a graded Theorem B ("k_pos(x) >= 6 forces 6 opened positions in the
   octets of the shell of x, outside an event of probability 2^-100") would do; nothing of the kind is
   proved. The rho >= 1 part needs general position (5.5). With options 1(a)-(c) the event A_0 changes
   and may shrink; not examined.
3. **A4** (clear-view zero knowledge): OPEN; tier 2 is conditional on it; so is the salted protocol.
4. **A position-bound leaf hash.** Not implemented. Without it tier 2 at the salt level needs pair rank
   >= 2 for all 2^33.3 same-tree pairs, for which there is no bound; with pair rank >= 1 only, the collision
   constant would be 2^-94.7 per proof.
5. **The union of (K_x) over the level-1 rows** (2^-90.5): binding as soon as items 1 and 2 are solved.
   `t100-lvl0.md` section 8 indicates how Proposition C could remove it (needs Theorem F' for nc + lanes(x)
   + O); not done, no total.
6. **The matching line** (2^-67.6 at 2,048; 2^-77.0 at 3,072; 2^-83.7 at 4,096): binding only after items
   1, 2, 5. This is the only place where more pads help under d >= 2; 2^-100 on this line with uniform
   mixing needs more than 8,000 pads. The adaptive reserve is proved for d >= 1 at 2,048 only; an unmixed
   reserve is a lead.
7. **N = 2^16 and the real Recovery data size.** If the pad region is raised to about 3,000 words for
   the real profile, the profile changes and every count has to be re-derived.
8. **Second reviews.** GP6' (second reader only); Corollary G and the changes of item 5 of section 9 (this
   note only); Theorem L0+ at 3,072 and 4,096 (formula agreed, not re-derived); the inherited results of
   1.1; the pre-BEEP code fact behind Proposition IND.
9. **Model and machine checks.** (M) idealises BLAKE2s; no row model was compared with the executing
   prover; nothing of sections 4-7 is machine-checked; the matching sums are floating point.

---------------------------------------------------------------------------------------------------
## 11. Files (`formal/experiments/models/t100/`)

| directory | note | content |
|---|---|---|
| `mask/` | `t100-mask.md` | parametrised matching bound, exact dead-word law, Monte Carlo of the mixer, position laws and compositions, the full model with the pad size as a parameter and its runs |
| `gp/` | `t100-gp.md` | `exh_g3.py`, the checker that was written and not run (its statement is false; kept for the record) |
| `dead/` | `t100-dead.md` | exchange lemma checks, adaptive matching tail, composition |
| `lvl0/` | `t100-lvl0.md` | Lemma P exhaustive check, level-0 model runs, matching bound for four pad sizes, arithmetic |
| `indep/` | `t100-indep.md` | transcript model, exact numbers, lower bound for E_2, Lean scratch file and its log |
| `review/` | `t100-review.md` | the reviewer's own field code, exhaustive checks, matching bound, position laws, compositions |
| `consolidate/` | this note | `g3full.c`, `g3full.log`: corrected EXH-G3 by direct determinants over all 346,258,550 triples, own field code; `target100.py`, `target100.log`: every positional probability in exact integers, GP7, GP6', the compositions of section 7 for the four pad sizes, Corollary G |

Consolidation checks made for this note: the code facts of 1.2 re-read; Lemma 5.1', 5.2', the level-6 count
and Theorem GP6' re-derived; the corrected EXH-G3 recomputed exhaustively with separate code; all position
laws, GP7 (2^-51.044), GP6' (2^-59.921) and the composed totals recomputed in exact integers and found
equal to the reviewer's floating-point values to the printed digits. Not done here: any re-run of the
rank models, the matching scripts or the Lean build; any re-derivation of the inherited results.
