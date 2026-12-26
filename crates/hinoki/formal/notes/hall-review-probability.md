# hall-review-probability: adversarial review of the probabilistic steps

Reviewed: hall-specialize.md, hall-matroid.md, hall-lab.md, hall-exceptional.md, hall-lean-rt.md (all read in
full), against beta-research.md and docs/zk-unsalted.md (read in full), and the code
(`pcs/beep/compact_mask.rs` all; `pcs/beep/mod.rs` Policy, Transcript, prove_or_verify, tests;
`transcript/mod.rs` sampling and grinding; `pcs/commitment.rs` NovelBasis::at). synthesis.md was only searched
(D_int, grinding), not read in full. Scripts and reruns:
`/tmp/claude-0/s/819529963963/scratchpad/hall/review-probability/` (`probs.py`, a rebuilt `matchmc`).

Status words: CONFIRMED (I re-derived or recomputed it), ERROR (wrong as written), GAP (not justified),
NOT ESTABLISHED (default for anything not fully justified).

## 0. Verdict

**No bound on Pr[not Hall], and therefore no bound on beta, is established by any of the five pieces of work.**
All five say so themselves; I found no hidden overclaim of a bound. What exists is:

- sound reductions (Theorem R / Theorem A / Theorem F + Corollary F1 / the Lean abstract core), each of which
  moves the open content somewhere else without closing it;
- exact probabilities for the class-S (harmless) exceptional events, which I reproduce;
- numerics on a few dozen to a few hundred instances of ONE profile.

The only explicit probability attached to a proof route is the specialize recipe's failure rate, about 0.75%
per transcript, which is useless as an exceptional event. Everything else is "open" or "conjecture".

Plain statement of the concern, for the reader who wants it in one paragraph: without salts, a Merkle leaf is
the hash of a row, and the hash hides the row only if the row is still unpredictable given everything else in
the proof AND the witness. Rows that are completely fixed by the proof alone (class S) are fine, the simulator
recomputes them. The dangerous case (class B) is a row fixed by proof + witness but not by the proof alone:
then one hash query tests a witness guess (Proposition N). beta is the probability that a proof contains such a
row. The pads are shared between words by a random public mixer, so whether a class-B row exists depends on how
the random pad assignment interacts with the opened positions. Experiments never see one (769 + a few hundred
transcripts), explicit constructions exist only at probabilities like 2^-4000, but a ZK claim needs a proved
bound like 2^-80 or better, and sampling cannot tell 2^-10 from 2^-100. The proved reduction says: beta is at
most Pr[a purely combinatorial matching-type condition "Hall" fails] + 2^-99.4. Pr[Hall fails] is what nobody
has bounded.

## 1. Transcript order and independence (read from the code)

Order in which values are fixed for the honest prover:

1. `prepare_message` (mod.rs:219): mixer seed = fresh OS seed; pads r from a different fresh seed
   (`random_fields`). pi and the scales are the XOF of the seed alone (compact_mask.rs:53-78), in one stream:
   per final lane, per block: 8 bytes -> pad index (`u64 % remaining`, partial Fisher-Yates over the 2032 pads
   with `pad % 128 != lane`), then 16 bytes -> scale, redrawn while zero.
2. Root R_0; binding points from a separate transcript domain over (root, frame, data_words, seed)
   (mod.rs:259); binding values. The Binding (seed + values) is absorbed by the outer protocol before its
   challenges, so the packed weights q are fixed AFTER the seed is public.
3. Opening transcript (mod.rs:792-1003): absorb root, frame, data_words, seed, binding values, context,
   extended weights, target; grind; gamma (gamma_0 and 2 pin scalars); per level-0 fold: DEEP points, DEEP
   values, 2 coefficients, grind, fold challenge x (x_0 = 0 aborts), grind, gamma; then root R_1, 2 pin points,
   pin claims; grind (18 bits); **Q0**; opened rows, siblings, salts; grind; gamma; the 3 level-1 folds; final
   message; grind; **Q1**.

So: (pi, scales) first; then q; then gamma_0 and the level-0 challenges; then Q0; then the level-1 challenges;
then Q1.

Checked facts:
- CONFIRMED `positions()` (mod.rs:715-721) inserts `field().bits() & (positions-1)` into a set until it has
  exactly `queries` elements: Q0 is an exactly uniform 37-subset of [2^17], Q1 an exactly uniform 28-subset of
  [2^16] when the squeezes are uniform. hall-exceptional's caveat ("drawn with replacement and deduplicated")
  is unnecessary: its hypergeometric model is the exact law in D_int.
- CONFIRMED `field()` is 16 fresh XOF bytes per call (transcript/mod.rs); grinding hashes under a separate work
  domain keyed by the state digest and takes the first valid nonce, the nonce is absorbed, and the next squeeze
  is a new XOF call. Grinding does not bias the following challenge in the random-oracle model.
- CONFIRMED Q0 and Q1 come from different squeezes with different absorbed prefixes: independent in D_int.
- In D_int (fresh private random function for every challenge-derivation answer) all of: seed, gamma's, DEEP
  and pin points, fold challenges, Q0, Q1 are independent, uniform on their ranges (x_0 on F*). Scales are
  uniform on F* and independent of pi for an ideal XOF (the zero-retry only shifts the stream).
- INHERITED, not re-verified by me: that q is a function of the statement and of outer Fiat-Shamir answers
  only (so q is independent of the scales in D_int). I did not read `pcs/mod.rs` / `proof/`. Theorem R needs
  this; Hall(omega) itself does not involve q.
- These are statements about D_int, i.e. after the PRG and Fiat-Shamir hops of zk-unsalted section 4. They say
  nothing about a prover that grinds the mixer seed; the ZK theorem is for the honest prover, so that is fine.

**New remark (not in any note): pi is not exactly uniform.** `u64 % remaining` with remaining <= 2032 has
pointwise bias: every outcome has probability <= (1/n)(1 + n/2^64). Over the 236 x 128 = 30,208 draws the
additive (total-variation) bound is 2^-38.1, which would swamp any 2^-80 target if used naively. The correct
accounting is multiplicative: for every event E in pi, Pr_real[E] <= (1 + 2^-53)^30208 Pr_ideal[E]
<= (1 + 2^-38) Pr_ideal[E]. Any future bound over pi must use this form. hall-matroid mentions the bias and
leaves it "not otherwise accounted"; hall-lab says it did not verify the mixer distribution.

## 2. Recomputed numbers (`probs.py`)

| quantity | claimed | recomputed | status |
|---|---|---|---|
| n_un | 196,543 | 196,543 | CONFIRMED |
| Theorem R term 2048(1+n_un)/(2^128-1) | 2^-99.4 | 2^-99.416 | CONFIRMED |
| same with 2062 | 2^-99.4 | 2^-99.406 | CONFIRMED |
| Theorem A / L8 term | 2^-90.6 | 2^-90.62 | CONFIRMED (degree 2^19.8 inherited, not recounted) |
| same-tree pairs, S-Z pair term | 2^33.1, 2^-83.9 | 2^33.32, 2^-83.68 | **ERROR** in beta-research section 2 and zk-unsalted section 5.3 (0.2 bits in the unsafe direction; the delta < 2^-94 line of section 7 is still right) |
| some level-0 position < 16 | 4.507e-3 | 4.5073e-3 | CONFIRMED |
| level-1 row 0 or 1 opened | 8.543e-4 | 8.5432e-4 | CONFIRMED |
| class S row 0 (>= 7 of {0..7}) | 2^-80.41 | 2^-80.41 | CONFIRMED |
| class S row 2 or 3 | 2^-80.12 | 2^-80.12 | CONFIRMED |
| sum of the four cheapest S events | 2.0102e-24 = 2^-78.72 | 2.0102e-24 | CONFIRMED |
| >= 4 of {0..7} | 2^-41.3 | 2^-41.28 | CONFIRMED |
| rows 2,3 both opened; with a position in [16,32) | 2^-22.44; 2^-30.2 | 2^-22.44; 2^-30.23 | CONFIRMED |
| alias identity, each / both | 2^-19.98 / 2^-18.98 | same | CONFIRMED |
| some octet with >= 7 / all 8 opened | 2^-66.41 / 2^-81.50 | same (union bounds) | CONFIRMED |
| shell-2 class-S event, each | 2^-95.30 | 2^-95.47 | 0.17-bit discrepancy, unexplained, immaterial |
| adjacent opened pair | 0.5% | 0.508% | CONFIRMED |
| Proposition G exponent | e^-131 | e^-131.6 | CONFIRMED (heuristic model) |
| C(128,36) in Conjecture X arithmetic | 2^105 | 2^106.0 | off by one bit; hypothetical anyway |
| 17/17 gives eps < 0.16 | 0.16 | 0.162 | CONFIRMED |
| class B cheapest (31 of [0,32) + 15 blocks into pads < 512) | 2^-4151 | 2^-4150.8 per-word-independent; **2^-4179.8** with within-lane distinctness | see below |
| class B, 127 blocks into pad block 0 | 2^-64789 | 2^-64793 independent; **about 2^-86,900** exact | **ERROR**: correction is not "small" |

Class-B probabilities in hall-lab: the per-word-independent model ignores that the pads of one final lane are
distinct. For 15 blocks into 508 allowed pads the correction is 2^-29; for 127 blocks into 127 allowed pads it
is about 2^-22,000. The lab's figures therefore OVERSTATE these probabilities. They are illustrations that
beta > 0, so as lower bounds on beta the exact (smaller) values must be used. No conclusion changes.

Matching step of hall-specialize (G1):
- Exact dead-word probability. A level-1 word has 16 coordinates in 16 different final lanes, whose pads are
  independent; a pad is below 992 with probability 984/2032 (final lanes < 96) or 985/2032. So
  P[word dead] = 9.144e-6 (l' < 6) or 9.294e-6 (l' >= 6), 7.345e-5 per mixed block. The note's
  "864 x (992/2048)^16 = 0.79%" is an approximation of this.
- matchmc.c draws K1 uniformly among blocks >= 7 (about 104 mixed blocks for nk = 108): predicted failure
  rate 0.764%; reported 748 / 100,000; my rerun with a fresh seed (777000): 305 / 40,000 = 0.7625%, all 305
  with a zero-candidate word. CONFIRMED. For an information set with 92 mixed blocks the rate is 0.676%.
- So the recipe's exceptional event has probability about 2^-7, as the note says. NOT a usable bound.
- Floor for the obvious repair (choose K1 to avoid blocks with a dead word, A0 unchanged): the number of dead
  blocks is about Poisson(0.0173); P[>= k dead blocks] = 2^-5.9, 2^-12.7, 2^-20.2, ..., 2^-80.3 at k = 10.
  A 2^-80 bound by this repair would need (i) every nonzero element of D1 to have support on more than 10
  mixed blocks for every position set outside an explicit exceptional set, and (ii) a proof that the matching
  never fails for another reason. Neither exists. (This is my estimate of what the repair could give, not a
  result.)

## 3. Review of each piece

### 3.1 hall-specialize

- Theorem F: I re-derived the proof (two lane-pair cancellations). CONFIRMED as a deterministic statement
  under (N), given that every functional in play is of type 0/1/2 (taken from the note, not re-derived row by
  row; the note's G4).
- Corollary F1: rank(T|Sigma) <= generic pad-rank <= rank_U(T) is right. CONFIRMED.
- ERROR (typo): the header says "zero region [2048,2668), mixed region [2668,N)". The code mixes from
  first_block = 2560 (filler [2560,2668) is mixed, without data). The body uses 160 = 2560/16 correctly.
- ERROR in justification: "D is injective on the pad prefix a < 62 by the novel-basis prefix property (slices
  are evaluation vectors at <= 62 distinct points)". The 38 domain points, the 2 binding points
  (`interleaved_factors`: X_a(z^16)) and the fold-0 DEEP points (X_a(z^8)) are evaluations in the same basis,
  but the DEEP rows of folds 1..3 use `basis.at(log, z)` on the folded message, whose lane slice is
  a -> X_{2^e a}(z), an evaluation in a TWISTED basis (degree a in S_e(z), different polynomial family).
  The degree/Vandermonde argument does not cover a mixture of families. Prefix injectivity can hold only for
  generic challenge points; a sequential argument (each new random point leaves a fixed proper subspace except
  on a proper algebraic set) would give it at a Schwartz-Zippel cost of order 24 x 61 x 16 / 2^128, but that
  argument is mine, a sketch, and is not in the note. Status: measured in every trial, NOT PROVED. It is part
  of G4 but the note's stated reason is wrong.
- (N) costs 14 / 2^128 over the fold challenges; fine, but it must be added to any final exceptional event.
- G3 (K1 fixed while pi is random): justified in D_int, since K1 depends on positions and challenges only,
  and pi is fixed first and independent of them. CONFIRMED for D_int.
- (H1) for all unopened rows is only measured on one row per tree. GAP as stated by the note. With b_up
  defined as rank_U(T_0) + 1 it would be automatic for non-identity rows, but see 3.3 on that definition.
- Coverage: the theorem itself handles rows of both trees. Only the Recovery stand-in was run.

### 3.2 hall-matroid

- Theorem A: CONFIRMED as stated, given the inherited degree bound and D_int. The S-Z step is over
  independent uniform coordinates (scales on F*, x_0 on F*, the rest on F), which matches section 1.
  It gives 2^-90.6 per certified combinatorial datum, not a bound on beta.
- Proposition C: CONFIRMED for ideal uniform pi (final lanes are drawn from consecutive disjoint XOF output;
  level-0 lane mu0 = final lanes congruent to mu0 mod 16). For the real mixer multiply by (1 + 2^-38).
  It yields no number because no eps < 1 is proved; the note says so.
- INCONSISTENCY between notes: hall-matroid's "realistic outcome ... of the order of 2^-70..2^-80" for a
  Boolean-point certificate conflicts with hall-lab's computation that the Boolean specialisation loses
  level-1 row 0 when >= 4 level-0 positions fall in {0..7} (2^-41.3) at the points 1111/111 and random
  Boolean (0000/000 survived in one instance). Unless the Boolean point is chosen as a function of Q and that
  choice is proved to work, the exceptional event of any Boolean-fold route is at least 2^-41.3, which is
  cryptographically useless. hall-matroid labels its figure a guess; it should be withdrawn.
- Proposition G is a heuristic estimate (e^-131.6 recomputed). Its conclusion "cannot give any bound" is not
  a theorem.
- Conjecture X arithmetic assumes independent holes of density rho; holes are in fact pi-dependent with
  within-lane distinctness. Hypothetical either way.

### 3.3 hall-lab

- Numbers reproduce except as listed in section 2.
- The certificate logic ("a' >= b_up at any specialisation implies generically hidden") is right given
  a_gen <= b_up - 1 from beta-research section 4.
- GAP in the proposed redefinition "b_up := 1 + dim of the view on message space at generic challenges".
  It is ambiguous and, in one reading, off by one: for q != 0 and generic gamma_0 the real view has dimension
  1127 on U (hall-exceptional baseline), so "1 + dim" is 1128, not 1127; for the gamma_0 = 0 view T_0 the
  dimension is 1126 and "1 + dim" is 1127. In the second reading the reduction needs
  a_gen(real view) <= rank_U(T_0), and that does NOT follow from semicontinuity (specialising gamma_0 = 0 can
  only lower the rank; an identity that holds only at gamma_0 = 0 would break it). The safe definition is
  b_up := rank over F(s, gamma_0) of the real view on U, with a proof or computation per omega. Until that is
  written, keep beta-research's identity-list definition (valid, possibly too large on events of probability
  about 2^-19 to 2^-30, where Hall as literally defined may then fail for rows with few free dimensions even
  though they are hidden).
- "No class B in 43 adversarial configurations" and "cheapest found" are search results, not bounds; the note
  says so.

### 3.4 hall-exceptional

- E1 and the identity families concern class S. They do not bound beta. Correctly stated.
- Probabilities CONFIRMED (section 2). The position model is the exact D_int law (section 1).
- 2^-78.72 is a proved LOWER bound on Pr[some unopened row is class S]; as an upper bound it is conditional on
  GC, GC2, GC-high, GR, none proved in full. The note says this; any downstream use as "class S occurs with
  probability 2^-78.72" must keep "at least".
- Consequence for the main theorem that should not be lost: n_S > 0 with probability >= 2^-78.72, so the
  simulator's recomputation of class-S leaves is necessary, and Good(omega) must never be replaced by "all
  rows hidden".
- Small-data section: capacity formula is an upper bound plus numerics; relevant to "all layouts" below.

### 3.5 hall-lean-rt

- `lake build` rerun by me: "Build completed successfully (6697 jobs)". No sorry/admit/axiom/native_decide in
  GenericRank.lean (grep). CONFIRMED.
- The counting statements are the right form for Theorem R: zeros of a nonzero polynomial on S^sigma are at
  most deg x |S|^(n-1); on (F*)^sigma the fraction is k/(|F|-1). The union over rows and the instantiation to
  Hinoki's matrices are not in Lean, as stated. Nothing probabilistic about pi, positions or challenges is in
  Lean.

## 4. Does anything cover all unopened rows of both trees, and all layouts?

- There is no final bound, so strictly nothing is covered.
- If Hall were proved, the chain "Hall => generically hidden => (Theorem R) hidden except 2^-99.4" covers all
  196,543 unopened rows of both trees (the union bound is over n_un, recomputed). It covers ONLY the class-B
  clause. The pair clause of Good (pair rank >= 1 for all 2^33.32 same-tree pairs) is untouched by all five
  notes; it needs generic pair ranks >= 1 and costs a further 2^-83.68, or a position-bound leaf hash.
- Layouts: every computation is for the stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` (one run at
  30,720 data words in hall-specialize). The counting margin of the specialize recipe (dim D1 <= 114 against
  a measured 108) is profile-specific and thin. Note that the crate's own test
  `compact_recovery_geometry_matches_the_size_model` uses a different geometry,
  `Policy::new(16,[6,7],18,4,33427,None)`: 16 lanes in BOTH trees, 39 and 34 queries, view_count 1496,
  256 final lanes. Nothing in the hall notes applies to it, and with equal lane counts cross-tree pairs enter
  the pair clause. Small-data policies are known to behave differently (whole level-1 tree class S; a d = 1
  policy is accepted by `Policy::new`).

## 5. List of errors and gaps found

Errors (wrong as written):
1. Pair count 2^33.1 and pair S-Z term 2^-83.9 (beta-research section 2, zk-unsalted section 5.3): correct
   values 2^33.32 and 2^-83.68.
2. hall-specialize header: zero/mixed regions given as [2048,2668)/[2668,N); the code gives
   [2048,2560)/[2560,N).
3. hall-specialize: the stated reason for prefix injectivity of D (single-basis evaluation vectors) is false
   for the DEEP rows of folds 1..3 (twisted bases); the property is generic in the challenges, measured, not
   proved.
4. hall-lab: "small correction of the mixer rules" is false for the many-block class-B examples
   (2^-64789 is really about 2^-86,900; 2^-4151 is really 2^-4180). The lab's values overstate.
5. hall-lab: the proposed redefinition of b_up is ambiguous / off by one and its validity is unproved.
6. hall-matroid: the "2^-70..2^-80 realistic outcome" guess for the Boolean-fold route is contradicted by
   hall-lab's 2^-41.3 failure set of Boolean points.
7. Minor: C(128,36) is 2^106, not 2^105; shell-2 event 2^-95.47 vs 2^-95.30; hall-specialize's 0.79% formula
   is an approximation of the exact 0.68%-0.76%.

Gaps (not established):
- G-a. Pr[not Hall]: open. The only quantified route fails with probability about 2^-7.
- G-b. Pair clause of beta: nothing.
- G-c. (H1), exact generic view rank for every position set, including the uncounted identities.
- G-d. Modulo bias of the mixer must enter any pi-counting bound multiplicatively (factor 1 + 2^-38).
- G-e. Independence of q and the scales in D_int: inherited from zk-unsalted section 2.1, not re-read by me.
- G-f. Profile coverage: one stand-in profile.
- G-g. All "cheapest found" figures (2^-78.72 as an upper bound, 2^-4151/2^-4180) are search results.
