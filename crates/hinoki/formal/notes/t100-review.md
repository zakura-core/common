# Adversarial review of the five t100 notes (mask, gp, dead, lvl0, indep)

Reviewer's files: `/tmp/claude-0/s/819529963963/scratchpad/t100/review/` (all written for this review; own
GF(2^128) code in Python `rgf.py` and in C with PCLMUL `rv.c`; no code shared with the reviewed notes).
Nothing in the repository was modified. Status words: CORRECT / CORRECT WITH REPAIR / WRONG as asked;
"modulo X" names what the verdict rests on and I did not re-derive.

Standing hypotheses of everything below (none of them is discharged by any of the five notes):
D_int (scales, pad choice, challenges, positions as in Proposition IND's ideal experiment), H-ind (challenge
points uniform and independent), H-pos (Q0, Q1 uniform subsets, independent of pi), generic ranks linked to
actual scales by Theorem R / R+, and the inherited statements of `level1.md`, `k0.md`, `row-condition.md`
that I re-read but did not re-prove line by line (Theorem F/F', Theorem P, Theorem 5.2', Lemma L, Lemma 4.1,
4.2, Theorem K0, the (K_x) union 2^-90.51, E_D 2^-99.97).

---------------------------------------------------------------------------------------------------
## 0. Verdict in one screen

1. **One claimed finite statement is false: EXH-G3 (t100-gp, section 5).** My exhaustive run finds exactly
   four dependent triples: the four class vectors of level-6 classes 2 and 3 (points in [128,256), two row
   classes and two octet classes) all lie in the plane {(u, 1, u)} because b = W_7 = W_10(8.) = 1 there.
   Lemma 5.1, Lemma 5.2 and Theorem GP6 are therefore not proved as written. **Repair (mine, complete on
   paper, section 2.3): replace Low6 by Low7 in Lemma 5.1/5.2 and in the proof of Theorem GP6.** The bound
   formula is unchanged, provided r°_low counts shells up to 7 (as in Theorem GP7) and the level-6 count is
   taken on the points outside Low5. Recomputed: Pr[E_GP°] <= 2^-59.92 (the note: 2^-59.9).
2. Every other theorem I could re-derive is correct; every number I recomputed agrees with the notes to the
   printed digits (matching tails with my own implementation, position laws in exact rationals, the 6,630
   occupancy profiles, all compositions). The hand arithmetic of t100-gp section 7 is confirmed:
   Theorem GP7 gives Pr[E_GP°] <= 2^-51.04.
3. All exhaustive inputs were re-run with my own code and hold: EXH-W (b = 1..7), EXH-K, EXH-Theta (c = 1..7:
   shell expansion on all 256 coordinates, no zero entry of Theta_c or its inverse, no zero 2x2 minor; no
   zero 3x3 minor for c <= 6; all minors for c <= 3), EXH-N, X2 (225,792,839 minors, MDS), EXH-M (s = 1..6).
4. **Composed bounds, criterion "every unopened row is S or has d >= 2"** (section 7):

   | | level 0 | level 1 upper bound | level 1 lower bound (floor) |
   |---|---|---|---|
   | (a) 2,048 pads | <= 2^-114.13 (Theorem L0+) | <= 2^-51.04 (GP7); <= 2^-59.88 (GP6 with the repair of this review) | >= 2^-65.70 (Proposition FL) |
   | (b) 3,072 pads, N = 2^15 (data <= 29,696 words) | <= 2^-114.28 (L0+ argument of lvl0 7.3; I checked that it does not use the pad count beyond what is listed there) | same: 2^-51.04; 2^-59.89 | >= 2^-65.70 |
   | 2,560 / 4,096 pads, N = 2^15 | 2^-114.28 | same | same |

   **Tier 1 at 2^-100 is not reachable under the criterion as stated, at any pad count**: the level-1 floor
   2^-65.7 (alias rows 0 and 1 with 6 opened positions in the alias octet: d = 1, not S) is a lower bound on
   the true probability, and the best proved upper bound is 2^-51.0 / 2^-59.9, bound by a positional event
   that no pad count touches. The pad increase changes only the matching tails, which are not binding
   under d >= 2.
5. With 30,100 data words, 3,072 pads force packed_log = 16 (`Policy::new`: 30,100 + 3,072 > 2^15). Nothing
   in any note covers N = 2^16. 2,560 is the largest pad count that keeps the stand-in geometry
   (first_block = 2,560 >= PAD_WORDS). CONFIRMED against `compact_mask.rs` / `mod.rs`.

---------------------------------------------------------------------------------------------------
## 1. Code facts re-checked (READ)

`src/pcs/beep/compact_mask.rs`: `PAD_WORDS = 2048`; `Layout::visit` returns None if first_block < PAD_WORDS;
per final lane a partial Fisher-Yates over the pads with `i % final_lanes != lane`, index `u64 % remaining`,
scale by rejection of 0. `Policy::new`: packed_log = max(., ceil_log2(data_words + PAD_WORDS)), and the two
capacity checks. Field reduction 0x87, NovelBasis as the notes describe. The mixer seed is absorbed into the
binding and opening transcripts (`pcs/mod.rs` l.245-281), so (pi, s) are public: E_2 is computable from a
proof, as Theorem 2T needs. Lean: `Main.unsalted_leaf_hiding_weighted`,
`Main.unsalted_leaf_hiding_position_bound`, `Main.RowCondition` (parameter d), `GenericRank.card_excess_lt_le`
exist with the shapes the indep note quotes.

---------------------------------------------------------------------------------------------------
## 2. t100-gp

### 2.1 Exhaustive inputs (all re-run; `exh_w_g3.log`, `exh_low.log`, `rv.log`)

| statement | my result |
|---|---|
| EXH-W, b = 1..7 | rank 29 - 2b, kernel exactly {y >> b = P >> b in {0,1}}: holds |
| EXH-K | rank 19: holds |
| EXH-Theta, c = 1..7 | b(P) = sum over the shell of Theta_c[P][y] c(y) on all 256 coordinates; Theta_c invertible; 0 zero entries in Theta_c and in its inverse; 0 zero 2x2 minors in both (c <= 7); 0 zero 3x3 minors in both (c <= 6); all minors nonzero for c <= 3 (5 / 69 / 12,869) |
| EXH-N | 0 of 1,820 4x4 minors of N on [16,32) vanish (same for the b-side N_b). Note: N is supported on {0,1,2,3} u [16,32), not on [16,32) alone; only the restriction to [16,32) is used and it is injective |
| X2 | the [32,20] code {(mu, mu Theta_4 + n)} is MDS: 225,792,839 square minors of the systematic part, 0 zero |
| **EXH-G3** | **FALSE**: 4 dependent triples (below) |

### 2.2 EXH-G3: counterexample

Row classes 2, 3 (y in [128,192), [192,256)) and octet classes 2, 3 (P likewise). There W_7(y) = 1 and
W_10(8P) = 1 (F4: y >> 7 = 1), so the class vector is (a, b, ab) = (a, 1, a) with
a in {alpha, alpha + 1}, alpha = W_6(128), resp. {alpha', alpha' + 1}, alpha' = W_9(1024). All four lie in
the 2-dimensional space {(u, v, u)}; every triple among them is dependent. In the note's reduction this is
s = 1, q_1(x_1) = x_1(x_1+1) = n_Y, q_1(x_3) = n_P, theta = n_Y/n_P: the kernel condition holds identically.
My kernel enumeration over all 1,023 + 255 values of s finds these and no other nontrivial element (8
kernel elements = 4 triples, each counted for both orders of the pair); a direct determinant check over all
79,079 triples of row classes 1..40 and octet classes 2..40 finds the same 4.

So: EXH-G3 as stated is WRONG; **true statement (verified exhaustively): three pairwise distinct
nonzero-class vectors are independent unless all three are among the four class vectors of [128,256).**

### 2.3 Repair of Lemma 5.1, Lemma 5.2, Theorem GP6 (complete proof, mine)

Low7 := {y < 256} u {P < 256}.

Lemma 5.1'. A relation v not supported in Low7 has three distinct nonzero-class vectors on its support with
independent (a, b, ab). Proof: the flattening argument of Lemma 5.1 (unchanged, it does not use EXH-G3)
gives at least three distinct nonzero-class vectors unless supp v is in Low6. One of them can be taken of
class >= 4 since supp v is not in Low7; a triple containing a class >= 4 is not among the exceptional four.

Lemma 5.2'. If R is not contained in F^Low7 then dim(aN + bN + abN) >= dim R - dim R_0 + 2, N = pi(R).
Proof: the note's induction with E := F^{points of classes 1, 2, 3}. Base case: Lemma 5.1'. Step: verbatim
(if every N'_z were in E then N' n E = N'_z for all z in the support, so N' n E = 0 and dim N' = 1; otherwise
some N'_z is not in E, its image has dimension >= dim N' + 1 by induction and vanishes at z, while a w does
not for w in N' with w_z != 0, as a != 0 outside Low5).

Theorem GP6'. Outside L_0 u E_4: if R is in F^Low7 then r° = r°_low (shells 1..7, Proposition 2.1);
otherwise the level-6 nullity of the points outside Low5 is >= r° - x°_{<=5} + 2. Hence the formula of
Theorem GP6 with (i) r°_low over shells <= 7 in the first low sum, (ii) the level-6 count on the rows
>= 64 only. With (ii) the joint term is rigorous: given Q0 and the set of opened rows < 64, the remaining
opened rows are a uniform sample of [64, 2^16), each step is dependent with probability
<= 37/(2^16 - 64 - 27) =: q_6', so Pr[A_rho, x°_{<=5} >= l, nullity >= m] <= Pr[A_rho, x°_{<=5} >= l] C(28,m) q_6'^m.
(The note's Lemma 5.3 on all rows does not give this product; its "rough" l >= 1 estimate is replaced.)

Rigorous evaluation of the low terms (the note has hand estimates). I use only facts verified above:
shells 1..3: x°_s <= max(0, o_s + m_s - 2^s) (all minors); shell 4: no contribution outside E_4 (X2);
shells 5..7: x°_s <= max(0, min(o_s, m_s) - 2) (entries and 2x2 minors of Theta_s and of its inverse
nonzero: a d-dimensional relation space on o octets has a nonzero element of octet-weight <= o - d + 1,
which needs weight >= 3; same for rows). Joint law of (sum of these, >= 2 octets below 32) by an exact
dynamic programme over the shells with 37 distinct uniform octets (valid upper bound for fewer occupied
octets by monotonicity) and 28 rows; Pr[A_rho and x >= l] <= Pr[N' >= 8] Pr[x >= l] + Pr[N >= 8] Pr[x >= l, E2low].

Results (`rvnumbers.log`): Pr[r_low >= 1..4] <= 2^-23.69, -34.14, -45.25, -57.01; low terms of GP7 2^-64.54;
GP6' main sum 2^-60.07, low terms 2^-64.54 and 2^-72.34.

### 2.4 Verdicts

| claim | verdict |
|---|---|
| Lemma 1.1 (flattening), Lemma 4.1, 4.2, 4.3, Theorem B°, Proposition 2.1 as used | CORRECT (re-derived; Proposition 2.1 modulo the exhaustive inputs, all re-verified here) |
| **Theorem GP7**: Pr[E_GP°] <= Pr[L_0] + Pr[E_4] + Pr[A_0] + sum Pr[A_rho] C(28,rho+1) q^(rho+1) + tail + low | CORRECT. Recomputed 2^-51.044 (terms rho = 1..5: -59.23, -52.36, -52.69, -53.88, -55.96; tail -54.32; low -64.54; Pr[A_0] = 2^-64.10; Pr[L_0] = 2^-99.21; Pr[E_4] <= 2^-94.87). The note's "about 2^-51.0" stands; its hand estimate of the low terms is replaced by the rigorous one above |
| EXH-G3 | WRONG (2.2) |
| Lemma 5.1, Lemma 5.2 | WRONG as stated (a relation supported on Low5 u [128,256) with three shell-7 classes and no class-1 point has rank 2, growth 1); CORRECT WITH REPAIR (2.3) |
| Lemma 5.3 | CORRECT, but insufficient for the joint low term; use the conditional version of 2.3 |
| **Theorem GP6** | CORRECT WITH REPAIR (2.3): Pr[E_GP°] <= 2^-59.92 |
| level-1 d >= 1 totals 2^-66.2 (GP7), 2^-75.0 (GP6) at 2,048 | recomputed 2^-66.19 and 2^-75.03 (GP6 with the repair) |

Caveat that stays: the repaired GP6 proof has had one author and no independent check. I recommend that
the workflow treats 2^-51.04 as the reviewed figure and 2^-59.9 as "reviewer's repair, to be re-read".

---------------------------------------------------------------------------------------------------
## 3. t100-mask

| claim | verdict |
|---|---|
| Lemma M (monotone transfer of d^U, (K0), (K_x), lane lemma to a larger pad region) | CORRECT (re-derived). Used with: Theorem P's lower bound needs the `level1.md` section 15 remark that c(x) in C_1 is impossible outside E_L1 |
| Theorems F / F' on U' = [0,N), \|K_mix\| <= 108 - min(B, 28) | CORRECT modulo inherited F/F' |
| matching tails p'_t, p_t for P = 2,048 / 2,560 / 3,072 / 4,096 | CORRECT: reproduced by my own implementation (`mymatch.py`, `mymatch.log`) to all printed digits, e.g. p'_1 = -15.145 / -20.296 / -24.529 / -31.220, p'_6 = -100.37 / -131.28 / -156.68 / -196.83, level-0 t >= 14: -117.78 / -190.17 / -249.45 / -343.13 |
| section 6.1 level 0, d >= 2: <= 2^-99.9 generic, 2^-98.6 .. 2^-98.0 with Theorem R as stated | CORRECT but superseded by Theorem L0+ (t100-lvl0). The observation that Theorem R's term grows with the pad count (degree bound = number of pad columns) is correct; the "1,180" remark is unreviewed, as the note says |
| section 6.2 level-1 composition formula for d >= 2 and its table | CORRECT; every entry reproduced (`rvnumbers.log`): alias line -67.56 / -72.80 / -77.04 / -83.73; floor -65.39; E_GP' -42.973; d >= 1 totals -58.12 / -63.27 / -67.50 / -74.19; "r = 0" row -63.52 / -63.60 / -63.61 / -63.61 |
| "2^-100 unreachable under d >= 2 for this layout" | CORRECT (it is a lower bound on the true event, section 6 below) |
| bracketed figures "re-derived on the new K" (2^-43.49 etc.) | NOT REVIEWED; not needed (the transferred 2^-42.97 is now replaced by GP7) |
| section 9 lead (unmixed reserve, tail < 2^-300) | a mixer-rule change, RECOMPUTED by the note only; not a theorem; not reviewed and not usable in a composition |

No hidden extrapolation found: every statement for the larger masks is either a monotone transfer (Lemma M)
or a recomputed matching bound with the new parameters. What is NOT covered and must not be read into the
table: any layout with N = 2^16.

---------------------------------------------------------------------------------------------------
## 4. t100-dead

| claim | verdict |
|---|---|
| Theorem X (exchange of one reserve pad against a column) | CORRECT (re-derived) |
| EXH-M | holds: M_s^-1 has no zero entry for s = 1..6 (`exh_low.log`, own code) |
| Lemma Y | CORRECT modulo EXH-M (logic read, the 17-set check `lemY.py` not re-run) |
| Pr[E_Sh] = 2^-95.50 | CORRECT (exact) |
| Theorem 5.2'' | CORRECT modulo inherited Theorem 5.2', Lemma L, Lemma 4.2 |
| Lemma 4.1 (tail of t'') | CORRECT. Case analysis re-derived; conditioning handled correctly (bound A is monotone, bound B with denominators lowered by 8). q_t reproduced by my implementation with the dead-word term removed and denominators lowered: -30.40, -45.79, -61.93, -78.56, -95.55, -112.82. rho_0, rho_1, rho_2 and p''_1 = 2^-28.90 re-added by hand |
| d >= 1 total 2^-71.87 (with E_GP'), alias line 2^-93.94 | CORRECT (reproduced). With GP7 it becomes 2^-79.94; with repaired GP6 2^-88.4 (challenge events 2^-90.5 then visible) |
| d >= 2: <= 2^-42.97, floor >= 2^-65.55, Proposition 6.1 (d <= 7 - n on alias rows) | CORRECT; the upper bound is now 2^-51.04 by GP7 |
| level 0 d >= 2 "2^-98.63" | CORRECT, superseded by L0+ |

Scope: the adaptive reserve is proved for 2,048 pads only (Cand, NC, 343, 372, 722 are layout constants).
It is irrelevant under d >= 2 (the matching is not binding there).

---------------------------------------------------------------------------------------------------
## 5. t100-lvl0

| claim | verdict |
|---|---|
| Lemma P, Theorem R+ (C(k,d) rho^d, partial transversal) | CORRECT (re-derived). Uses only: scales independent uniform nonzero given (pi, positions, challenges) (D_int) |
| Lemma T | CORRECT |
| Proposition C | CORRECT given the `k0.md` identities; needs the 13 batching scalars uniform and independent given everything else, which Proposition IND supplies in the ideal experiment |
| Lemma 5.1 ((O) from (B7)), (B7) degree 6,540, Lemma 5.2 | CORRECT on paper |
| **Theorem L0+** (a), (b), (c) | CORRECT. Arithmetic recomputed: 13,768/(2^128 - 1) = 2^-114.251; Q_1 = 2^-100.78; total 2^-114.131 (2,048), 2^-114.276 (2,560). No union over rows in any first-order term; holds for every position set |
| 7.3 extension to 2,560 pads | CORRECT (the listed changes are the only uses of the pad count: K' = [0,106), (B7) degree 6,300, K_mix bound, matching parameters) |
| starred rows 3,072 / 4,096 | the same formula applies for an N = 2^15 layout with no zero region (pad blocks [0,24) resp. [0,32), K' = [0,106) unchanged): 2^-114.28. The note states it under "assumption on the layout"; I agree with the formula and found no further use of the pad count, but nothing was re-derived for a changed data size |
| section 8 (level-1 chain) | a reduction without a total; NOT part of any composition |

Remaining dependence worth naming: at 2,048 pads the term Pr[E_D] p_11 needs the inherited E_D bound
(2^-99.97; without it the total would be p_11 = 2^-89.3). From 2,560 pads on E_D is not needed at all
(p_11 = 2^-146). This is the one place where the pad increase removes a hypothesis.

---------------------------------------------------------------------------------------------------
## 6. t100-indep

| claim | verdict |
|---|---|
| Lemma LS, Lemma U, Lemma DI | CORRECT (standard; DI read against the transcript description, the schedule itself not re-traced line by line in `prove_or_verify`) |
| Proposition IND | CORRECT in the random-oracle model (M) with A2, A3-read; it is a model statement, not a statement about BLAKE2s. The parsing of the mixer stream (index draw, then rejection-sampled scale) matches `compact_mask.rs` |
| Proposition T1 | CORRECT |
| Lemma K | CORRECT |
| Lemma UB, Proposition FL: Pr[E_2] >= 2^-65.70, pad-independent | CORRECT modulo inherited Theorem A (i). Recomputed: exactly 6 of Q0 in a fixed octet 2^-66.553; two alias octets, row unopened 2^-65.553; the note's -65.70 after its deductions is consistent. Extends to every pad count (Lemma M does not raise d above 7 - n on alias rows: Proposition 6.1 of t100-dead is an upper bound for every pad selection) |
| **Theorem 2T** | CORRECT as a conditional theorem: PROVED-MOD A1-A4 with **A4 OPEN** and the composition of the Lean leaf-hiding theorems with the hops on paper. The D' reduction is sound because omega is computable from the proof (mixer seed is absorbed in clear). Conditional-form algebra checked (a <= p gives 2 Delta/s) |
| 7.4 numbers | CORRECT (196,543 2^-256 = 2^-238.42 etc.) |
| "position-bound leaf hash is not optional" | CORRECT and important: with the position-free hash the pair clause (pair rank >= 2 for all 2^33.3 same-tree pairs) is part of the bad event and has NO bound of any kind. The implemented leaf hash is position-free. So tier 2 "comparable to 32-byte salts" is established only for a hash that the crate does not yet implement |

---------------------------------------------------------------------------------------------------
## 7. What composes, and the composed bounds under d >= 2

Compatible pieces (same hypotheses D_int, H-ind, H-pos; events on independent variables multiply as used):

* Level 0: Theorem L0+ (lvl0) replaces `row-condition.md` Theorem 5.1 + Theorem K0 + Theorem R. Stand-alone.
* Level 1: `level1.md` section 9 composition in the d >= 2 form of t100-mask 6.2, with E_GP' replaced by
  E_GP° (Theorem B° / GP7 give d^U >= 7 - n(x) outside E_GP° u E_L1), transferred to larger pads by Lemma M:

      Pr[level-1 bad] <= p'_6 + sum_{j=1..5} Pr[n_max >= j] p'_{6-j} + Pr[n_max >= 6] + Pr[E_GP°] + Pr[E_L1] + Pr[not G].

* The adaptive reserve (dead) composes with GP7/GP6 for d >= 1 at 2,048 pads only; under d >= 2 it changes
  nothing visible.
* Tier 2: Theorem 2T on the complement of E_2, position-bound leaf hash.
* NOT composable: lvl0 section 8 (no total); mask section 9 (different mixer); the bracketed "re-derived on
  the new K" figures of mask (not reviewed); anything at N = 2^16.

Numbers (log2; `rvnumbers.log`, matching tails from `mymatch.log`):

| term | (a) 2,048 | 2,560 | (b) 3,072 | 4,096 |
|---|---|---|---|---|
| level 0, Theorem L0+ | -114.13 | -114.28 | -114.28 | -114.28 |
| level 1: p'_6 + alias line | -67.56 | -72.80 | -77.04 | -83.73 |
| level 1: Pr[n_max >= 6] (true floor, also a lower bound: >= -65.70) | -65.39 | -65.39 | -65.39 | -65.39 |
| level 1: Pr[E_GP°] + Pr[E_L1], GP7 | -51.04 | -51.04 | -51.04 | -51.04 |
| same with GP6 repaired (section 2.3) | -59.92 | -59.92 | -59.92 | -59.92 |
| level 1: challenge events Pr[not G] (inherited, (K_x) union over rows) | -90.51 | -90.51 | -90.51 | -90.51 |
| **tier-1 bad event, both trees, GP7** | **-51.04** | **-51.04** | **-51.04** | **-51.04** |
| **same, GP6 repaired** | **-59.88** | **-59.89** | **-59.89** | **-59.89** |
| if E_GP° were reduced to its rho = 0 part (NOT proved) | -63.52 | -63.60 | -63.61 | -63.61 |
| lower bound on the true probability | -65.70 | -65.70 | -65.70 | -65.70 |

For comparison, the old criterion d >= 1 (class B only): 2,048: 2^-66.19 (GP7), 2^-75.03 (GP6 repaired),
2^-79.94 with the adaptive reserve and GP7; 3,072: 2^-75.57 (GP7), 2^-84.40 (GP6 repaired); 4,096: 2^-82.26,
2^-89.78. Even d >= 1 does not reach 2^-100 with what is proved (floor: challenge events 2^-90.51, a union
over rows that is an artefact, and Pr[A_0] p'_1).

Consequences for the user's plan.
* Raising the pads to about 3,000 does not move the tier-1 figure under the d >= 2 criterion by a single
  bit: the binding terms are positional (E_GP°: proof artefact down to about 2^-64; alias floor 2^-65.7: real).
* It does help level 0 slightly and removes the dependence on E_D; and under d >= 1 it buys 9.4 bits at level 1.
* A 2^-100 tier 1 needs a change of the criterion or of the protocol at the alias rows: e.g. count rows 0, 1
  with d = 1 in tier 2 (their per-query term is 2^-128 instead of 2^-256, for at most 2 leaves, with
  probability 2^-65), or exclude the alias octets/rows by construction. None of the notes does this; the
  dead note lists options. And it needs E_GP° pushed below 2^-100, for which no route exists in the notes
  (its rho = 0 part alone, two low octets with 8 positions between them, is 2^-64.1; whether d^U actually
  drops there is not examined: the note's own measurement says the true event is rarer).

---------------------------------------------------------------------------------------------------
## 8. Gaps that remain after this review (in order of weight)

1. The d >= 2 criterion fails with probability >= 2^-65.7 (true), so tier 1 at 2^-100 is unattainable as stated.
2. Theorem 2T needs A4 (OPEN) and, for a salt-level tier 2, a position-bound leaf hash (not implemented);
   with the implemented position-free hash the pair clause is unbounded.
3. All bounds are for generic ranks under D_int / H-ind / H-pos in the ideal experiment of Proposition IND
   (random-oracle model); the inherited results of `level1.md` / `k0.md` / `row-condition.md` were read, not
   re-proved, in this review: Theorem F/F', Theorem P, Theorem 5.2', Lemma L, Lemma 4.1/4.2, Theorem K0
   identities, the (K_x) union 2^-90.51, E_D.
4. GP6 holds only with the repair of 2.3, which is unreviewed.
5. 3,072 pads with 30,100 data words means N = 2^16: unanalysed. The figures in column (b) are for an
   N = 2^15 layout with at most 29,696 data words.
6. Not re-run by me: `lemY.py`, the `rkx` rank models, the Lean build, the transcript model against the
   pinned vectors, the mask note's Monte-Carlo files. Not re-derived: mask's bracketed "new K" figures.
7. My matching-bound sums are floating point in the log domain (every simplification upward); agreement
   with three independent implementations to 3 decimals, not an exact-rational certificate.

---------------------------------------------------------------------------------------------------
## 9. Reviewer's files (`/tmp/claude-0/s/819529963963/scratchpad/t100/review/`)

| file | content |
|---|---|
| `rgf.py` | own GF(2^128), W_b, novel basis, F_2 rank, matrix inverse; self-tests |
| `exh_w_g3.py`, `.log` | EXH-W, EXH-K, EXH-G3 (kernel enumeration for all s, direct determinants) |
| `exh_low.py`, `.log` | Theta_1..5 expansion and inverses, all minors c <= 3, EXH-N (c- and b-side), EXH-M s = 1..6 |
| `rv.c`, `rv`, `rv.log` | C/PCLMUL: Theta_1..7 expansion on 256 coordinates, zero entries, 2x2 minors (c <= 7), 3x3 minors (c <= 6), X2 (225,792,839 minors) |
| `mymatch.py`, `mymatch.log`, `qt.log` | own matching union bound for the four pad sizes, both reserves; q_t of t100-dead |
| `rvnumbers.py`, `rvnumbers.log` | exact position laws, 6,630 occupancy profiles, Pr[A_rho], low-shell dynamic programme, GP7, GP6 repaired, all compositions, level-0 totals |
