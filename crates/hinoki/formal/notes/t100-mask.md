# Larger mask (pad) region: what it changes for the 2^-100 / d_x >= 2 criterion

Scope. Recovery stand-in geometry (`Policy::new(15,[6,8],18,3,*,Some([14,10]))`, N = 2^15 words, 128 final
lanes, 37 + 28 queries), pad regions of 2,048 (today), 2,560, 3,072 and 4,096 words. Both trees. Criterion of
the task: bad event = "some unopened row of either tree is neither class S nor has generic pad-rank excess
d_x^gen >= 2". The old criterion (class B, d >= 1) is carried along for comparison. Notation and inherited
results: `formal/notes/level1.md`, `k0.md`, `row-condition.md`. No Rust, Lean or doc file was changed; the
Rust was read, not run. Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/t100/mask/` (section 11).

Status words: PROVED (complete argument here, given the inherited results it names), TRANSFERRED (a proved
statement of `level1.md` / `k0.md` / `row-condition.md` carried to the new layout by Lemma M or by re-reading
the proof; no new idea), RECOMPUTED (number from an adapted script; leading terms in exact rationals),
MEASURED (exact GF(2^128) ranks or Monte Carlo at finitely many samples; evidence, in no proof), INHERITED,
EXTRAPOLATED (not derived), LEAD (unproved design idea), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**The pad size is not the binding constraint under the new criterion, and one binding term is a real event
that no pad size can remove.**

1. **A larger pad region does not move any term that binds.** Under "d_x >= 2 or class S" the level-1 bound is
   2^-42.97 at every pad size (2,048 to 4,096), and the level-0 bound is 2^-99.9 at every pad size. The pad
   size enters only through the matching tail (dead words), and with d >= 2 the matching tail multiplies
   neither of the two terms that bind at level 1.
2. **There is a floor near 2^-65.5 for the level-1 tree that is real, not a proof artefact** (section 6.3).
   If level-1 row 0 is unopened and 6 of the 37 opened level-0 positions lie in {0..7} (or row 1 and {8..15}),
   that row has d_x <= 1 for every pad selection, every scale, every gamma_0 and every pad size: seven
   independent combinations of its eight lanes are view rows (PROVED, outside a 2^-103 challenge event). The
   event has probability 2^-65.55 under H-pos. In the 3,072-pad model the row then has d = 1 and is not class
   S (MEASURED, section 7.3). So "every non-S row has d >= 2" fails with probability about 2^-65.5 whatever
   the mask is. A tier-1 bad event of 2^-100 with the d >= 2 criterion as stated is unreachable for this
   protocol; it needs either a graded criterion (rows with d = 1 allowed on an explicit positional event) or
   a protocol change that removes the aliases c(0) = b(0), c(1) = b(1) (not studied here).
3. **Above that floor the level-1 bound is still a proof artefact, 2^-42.97**: the positional event E_GP' of
   `level1.md` section 7 (general position for three or more octets is unproved). With d >= 1 it was multiplied by
   one dead word (2^-15.15); with d >= 2 it is charged in full, because on E_GP' nothing is proved about the
   row and a row with d^U = 1 is bad without any dead word. The pad size does not enter.
4. **What a larger pad region does buy** (all RECOMPUTED, section 4): the dead-word probability for the
   662-pad reserve falls from 2^-15.15 to 2^-20.30 / 2^-24.53 / 2^-31.22 (2,560 / 3,072 / 4,096 pads). That
   improves (a) the old class-B bound of level 1 from 2^-58.1 to 2^-63.3 / 2^-67.5 / 2^-74.2, and (b) under
   d >= 2 only the non-binding line "5 opened positions in an alias octet and one dead word", from 2^-67.6 to
   2^-72.8 / 2^-77.0 / 2^-83.7. It would matter only after items 2 and 3 are dealt with, and even then
   2^-100 on that line needs a dead-word probability below 2^-47.5, i.e. more than 8,000 pads.
5. **Level 0** is 2^-99.9 for every pad size and for both criteria (E_D, inherited) in generic ranks. With
   the actual scales, Theorem R (which already covers d >= 2) adds 2^-99.4 at 2,048 pads and, as stated,
   slightly more for larger pad regions (2^-98.8 at 3,072): total 2^-98.6 today, 2^-98.3 at 3,072. The matching term is 2^-117.8 at 2,048 pads for
   d >= 2 (t >= 14) and below 2^-190 from 2,560 pads on; it never binds.
6. **Capacity.** `PAD_WORDS` is a constant. At N = 2^15 the pad region must end at or below the block
   boundary below the first data word, so the data capacity is 32,768 - P: 30,208 (2,560), 29,696 (3,072),
   28,672 (4,096). The stand-in (30,100 data words) fits 2,560 exactly, with the zero region gone, and does
   NOT fit 3,072: `Policy::new` would silently move to N = 2^16 (about +4.4 kB of field elements per
   opening, more Merkle siblings, twice the prover work, and a profile for which nothing in the notes is
   proved). "About 3,000 pads" is therefore not a constant change for the stand-in. The repository says the
   real Recovery data size is "at most 30,720"; above 30,208 even 2,560 pads force N = 2^16.
7. **Structure carries over** (section 7, MEASURED on 56 transcripts of the 3,072 layout with random positions,
   7 with forced positions, and 4 each of 2,560 and 4,096): pad rank of the view = dim_U T_0 = rank_U(nc) + 13, d = 16 / 7 for every probe row,
   d^pad = d^U, (K_x) = 13, Theorem F and F' column sets reach the full rank, no dead word, b - a = 1.
   Because the three new layouts have no zero region, every pad-selection-free statement of the notes
   carries over by one monotonicity lemma (Lemma M, section 2).
8. LEAD (section 9): the extra pads are worth far more as an *unmixed reserve* than as mixing pads. If the
   mixer drew only from the pads [1,024, P), no mixed coordinate could land on a reserved pad and the
   matching tail drops below 2^-300 (RECOMPUTED with the same union bound). This is a mixer-rule change,
   not examined for its effect on the rest of the ZK argument.

Summary table (H-pos, H-ind, D_int and the inherited results as in `level1.md` / `k0.md`; generic ranks; the
level-0 column gives in brackets the total with Theorem R's scale term as stated, section 6.1):

| pad words | layout (N = 2^15) | data capacity | level 0, d>=2 | level 1, d>=2 | binding term (level 1, d>=2) | next terms (level 1, d>=2) | level 1, d>=1 (old criterion) | proof size | prover |
|---|---|---|---|---|---|---|---|---|---|
| 2,048 | stand-in, zero blocks 16..19 | 30,720 | 2^-99.9 (2^-98.6) | 2^-42.97 | E_GP' (positional, artefact) | alias floor 2^-65.39 (real); (K_x) union 2^-90.5; 5 positions + dead word 2^-67.6 | 2^-58.12 | base | base |
| 2,560 | data 30,100, no zero region | 30,208 | 2^-99.9 (2^-98.4) | 2^-42.97 (2^-43.49 re-derived) | same | 2^-65.39; 2^-90.5; 2^-72.8 | 2^-63.27 (2^-63.78) | +0 | +512 random words, negligible |
| 3,072 | data in (29,568, 29,696], no zero region | 29,696 | 2^-99.9 (2^-98.3) | 2^-42.97 (2^-43.49) | same | 2^-65.39; 2^-90.5; 2^-77.0 | 2^-67.50 (2^-68.02) | +0 if the data fits; else N = 2^16: about +4.4 kB fixed + siblings | +1,024 random words; x2 if N = 2^16 |
| 4,096 | data in (28,544, 28,672], no zero region | 28,672 | 2^-99.9 (2^-98.0) | 2^-42.97 (2^-43.49) | same | 2^-65.39; 2^-90.5; 2^-83.7 | 2^-74.19 (2^-74.71) | as 3,072 | +2,048 random words; x2 if N = 2^16 |

None of the four columns reaches 2^-100. The pad size moves only the old-criterion column and the third of
the "next terms".

---------------------------------------------------------------------------------------------------
## 1. How the pad size enters the code, and the layouts assumed

READ (`src/pcs/beep/compact_mask.rs`, `src/pcs/beep/mod.rs`):

* `compact_mask.rs` l.18: `pub(super) const PAD_WORDS: usize = 2048;` A constant, not a `Policy` field. Used at
  l.50 (guard), l.58-61 (the pads a final lane may draw: `(0..PAD_WORDS).filter(|i| i % final_lanes != lane)`),
  l.88-89 (`random_fields(PAD_WORDS)` then zero-fill to `words`), and in `mod.rs` l.90, 130, 132.
* Layout (`Layout::visit`, l.47-52): `start = words - active`, `first_block = start - start % final_lanes`,
  and `if first_block < PAD_WORDS { return None }`. So pads are [0, P), the zero region is [P, first_block),
  the mixed region is [first_block, N) (words below `start` in the first block are filler: a scaled pad, no
  data), and **P <= first_block is forced**: the pad region cannot extend into the block of the first data word.
* Mixer rule (l.59-78), unchanged in form: for each of the 128 final lanes, a partial Fisher-Yates draw of
  NMB := (N - first_block)/128 distinct pads among the P - P/128 pads with `pad % 128 != lane`; one nonzero
  scale per coordinate. Modulo bias of `u64 % remaining`: at most remaining/2^64 per draw, at most 2^-37 in
  total for P <= 4,096 (it was quoted as 2^-38 at 2,048; the factor 1 + 2^-37 is used below).
* `Policy::new` (`mod.rs` l.89-90): `packed_log = max(packed_log, ceil_log2(data_words + PAD_WORDS))`. For the
  stand-in, 30,100 + 2,048 = 32,148 and 30,100 + 2,560 = 32,660 keep packed_log = 15; 30,100 + 3,072 = 33,172
  gives **packed_log = 16**. Checks at l.128-135: `data_words.div_ceil(128) <= P - P/128` and
  `view_count() <= P`; both hold with room for every size here. Neither is a rank condition.
* `PAD_WORDS` is not in `frame()`, `update_key_digest` or `bind_policy` (l.224-257), and the mixer domain
  string is fixed. A changed constant is a silent protocol change; a real change should bind the pad size.
  The unit tests of `compact_mask.rs` (8,192 words with 5,761 / 5,500 active) have `first_block` 2,304 /
  2,560, so they fail to build a layout for P > 2,304 / 2,560; the tests of `mod.rs` l.1161-1199 pin
  (37, 28) queries and `packed_words`, which change if N moves to 2^16. Nothing was edited.
* Not read: the lowmem and device prover paths.
* Port of `Policy::security` / `view_count` with the pad size as a parameter: `policy_m.py` (extends the
  reviewer's `k0/review/policy.py`; reproduces `view_count` 1,136, queries (37, 28), 18,320 fixed bytes).

What moves with P at N = 2^15, and what does not:

| | 2,048 (today) | 2,560 | 3,072 | 4,096 |
|---|---|---|---|---|
| pad blocks B = P/128 (pad words P/16) | 16 (128) | 20 (160) | 24 (192) | 32 (256) |
| largest data size | 30,720 | 30,208 | 29,696 | 28,672 |
| stand-in data 30,100 | fits; zero blocks 16..19, filler [2560, 2668) | fits; **no zero region**, same filler | does not fit: N = 2^16 | does not fit: N = 2^16 |
| layout assumed here | stand-in | data 30,100 | data in (29,568, 29,696]: first_block = 3,072 | data in (28,544, 28,672]: first_block = 4,096 |
| nonzero coordinates U | 32,256 | all 32,768 | all 32,768 | all 32,768 |
| mixed blocks NMB (draws per lane) | 236 (blocks 20..255) | 236 (20..255) | 232 (24..255) | 224 (32..255) |
| pads a lane may draw, P - B | 2,032 | 2,540 | 3,048 | 4,064 |
| final words, lanes, rows, queries, DEEP points, view_count | 256; 16 / 8; 2^17 / 2^16; 37 / 28; 6,6,5,5 / 5,5,5; 1,136 | same | same | same |

**Why these layouts.** They are what the code does when only the constant is changed and the data just fills
the message (the case the constant would be raised for). For 2,560 the stand-in itself is that case. For
3,072 and 4,096 there is no data size of the stand-in's magnitude at N = 2^15 other than "at most N - P"; I
take the top block of data sizes so that `first_block = P` and there is no zero region. This is not only the
natural choice, it is the one for which the proofs carry over (section 2): with a zero region [P, first_block)
that is not the old [2048, 2560) the coordinate set U is not a superset of the old U, Lemma M does not
apply, and the exhaustive computations EXH-N, EXH-N5 and Lemma 7.1 of `level1.md` (which are about the hole
at blocks 16..19) would have to be redone for the new hole. Section 7.4 shows one such layout numerically
(3,072 pads, 29,000 data words, zero blocks 24..28).

**The N = 2^16 alternative** (what the code does for 30,100 data words and P >= 3,072), from `policy_m.py`:
2^18 and 2^17 rows, 38 and 28 queries, DEEP points 6,6,6,5 / 5,5,5, 512 final words, `view_count` 1,410
(+274 field elements = +4,384 bytes; fixed part 22,704 bytes against 18,320 without salts), one more tree
level under every query (roughly +78 hashes in the worst case), 240-252 zero blocks out of 512. Every count
used in the notes (62, 108, 61, 106, 37, 28, 252, the shells, the 6,630 profiles) changes. EXTRAPOLATED:
nothing is proved or measured for it here.

---------------------------------------------------------------------------------------------------
## 2. What depends on the pad size: Lemma M

The row condition has a pad-selection-free part (ranks on F^U: (K0), (K_x), the lane lemma, Theorems A-D and
P of `level1.md`, hypotheses (a), (a'), E_D, E'_D) and a part that involves the pad selection pi (Theorems F,
F' hypotheses (b), (c), the matching graph, its tail, Lemma L). The pad size P enters the first part only
through the coordinate set U (which coordinates are nonzero), and the second part through B, NMB and the
number of pads.

For a set R of functionals on F^N (rows) and a set S of rows write rank_U(R mod S) := rank_U(R u S) - rank_U(S),
ranks of the restrictions to the coordinates U.

**Lemma M (monotonicity; PROVED).** If U is contained in U', then rank_U'(R mod S) >= rank_U(R mod S), and every
linear relation among rows that holds on F^U' holds on F^U.

Proof. Restriction of functionals from U' to U is a linear map that sends span_U'(R u S) onto span_U(R u S)
and span_U'(S) onto span_U(S). It therefore induces a surjection of the quotients
span_U'(R u S)/span_U'(S) -> span_U(R u S)/span_U(S). QED

For the three new layouts U' = [0, N) contains the old U = [0,2048) u [2560, N), and the rows (as functionals
on F^N) are the same functions of the positions and challenges, because N, the lanes, the fold schedule and
the query counts are unchanged. Hence, with the old events:

* (K0), (K_x): rank_U'(coef mod nc [+ lanes x]) >= 13 wherever the old statement holds, and <= 13 always (the
  claim relation (3.2) of `k0.md` is an identity of functionals on F^N). TRANSFERRED, same events, same
  probabilities (2^-111.1; 2^-106.6 per row, 2^-90.6 over the level-1 rows).
* Lane lemma (`row-condition.md` 4.1): its proof uses U only through "the words a < 62 are in U". TRANSFERRED.
  E_D is a statement about slice vectors on the prefix a < 62 and does not involve U beyond that.
* Level 1: d_x^U(new) = rank_U'(lanes x mod T_0) >= d_x^U(old). So the lower bound of Theorem P,
  d_x^U >= 7 - n(x) outside E_GP' u E_L1 and the challenge events, holds for the new layouts with the OLD
  events and the OLD n(x). TRANSFERRED; this is the version used for the headline numbers. The upper bound
  d_x^nc <= 7 - k_pos(x) (Theorem A (i)) is an identity argument and holds on any U with k_pos defined on the
  new K = [0, 256).
* Theorem F and F' as statements: their proofs use U through "all 16 lanes of the reserved words are in
  U", the class map d on the words of U, and "nonzero blocks" in (c). Re-read with U' = [0, N): unchanged.
  (a): D -> F^A0 injective is a statement about the 62 slice vectors on the prefix. (a') on U': Proposition A'
  shows rank eps = 603 outside E'_D using only coordinates of Sigma_0, and rank delta <= 603 from 43 formal
  combinations that are type-1 functionals on F^N, hence in the kernel of the class map on any U; and eps
  factors through delta on U'. TRANSFERRED, same event E'_D.
* Lemma L (transversal bound), Lemma 4.2, Theorem 5.2 second part, Theorem R: do not mention the layout.
  INHERITED as they are.

So for the new layouts only section 3 (hypothesis (b)) and section 4 (the matching) need new work.

Re-derivation on the new K (optional, slightly better numbers; PROVED by re-reading, no independent review).
With K = [0, 256) the proofs of `level1.md` sections 3-7 simplify:
* Theorems C, C2 are of the form "a relation on K implies ..."; a relation on the larger K restricts to one on
  the old K, so they hold a fortiori.
* The relation space N of section 6 is 0 (the c(y), y in any <= 256 points, are independent on all 256
  coordinates, (F1)). Theorem D becomes: Al(x) is contained in {P in O : P in shell(x)} and is empty unless
  x < 32 and shell(x) \ {x} is contained in Q1; no event E_L1 is needed. [Proof: P in Al(x) gives P < 32 by
  Theorem C; b(P) = sum over shell(P) of Theta[P][y] c(y) with all coefficients nonzero (EXH-Theta, c <= 4);
  the <= 16 + 29 points involved have independent c(y), so the representation is unique.] n(x) gets a sixth
  shell [16, 32) (15 of its rows opened), of negligible probability.
* c(x) is never in C_1, so "d = 0" occurs only through k_pos = 7.
* Lemma 7.1: r_0 = 0 always ((F3) on all coordinates); the event L_0 disappears. Lemma 7.2: S^+ = S has
  dimension <= |O| + j <= 37 + j, so at most 37 (not 41) of the remaining rows make a step dependent.
* The identities that exist only because the final words 16..19 are zero (Proposition X of `l1-lab.md`: rows
  0..3 class S when rows 16..31 are opened) do not exist in the new layouts. MEASURED in section 7.3.
Result (`bounds.py`): Pr[E_GP'] <= 2^-43.49 instead of 2^-42.97, no E_L1. The gain is 0.5 bit; nothing depends
on it.

---------------------------------------------------------------------------------------------------
## 3. Slice spaces, reserves, hypothesis (b)

* dim D <= 62 (38 positional with the probe row + 24 challenge slice vectors), dim D1 <= 108 (67 + 41; 107 for
  a level-1 probe row). These are counts of slice vectors of the view; they do not depend on P. MEASURED at
  3,072 / 2,560 / 4,096: D has rank 62 on the prefix a < 62 and D1 rank 108 on the 256 blocks in every run.
* Reserve of Theorem F (level-0 rows): the 62 words a < 62, 992 pads. Reserve of Theorem F' (level-1 rows):
  Sigma_0 = words a < 37 (all lanes) and words 37..50 (lanes 0,1,2,4,8), 662 pads. Both are determined by
  dim D and by Proposition A', not by P; both lie in pad words for every P >= 2,048. **The reserves do not
  change.** Residue counts (exact, `mbexact.py`): every final lane excludes 7 or 8 of the 992 pads and 4 to 7
  of the 662, so a lane may draw at most RES = 985, resp. 658, reserved pads, as before.
* Hypothesis (b): K1 = the B pad blocks + K_mix, with K_mix completing the pad blocks to an information set
  of D1. D1 contains the 28 vectors c(q) = (X_k(beta_q))_k of the opened level-1 rows; restricted to the block
  prefix k < B their matrix has rank min(B, 28), because X_0, .., X_{B-1} is a basis of the polynomials of
  degree < B (deg X_k = k) and the 28 points are distinct. (The remark "a power-of-two prefix" of
  `row-condition.md` section 3 is not needed for untwisted points.) Hence
  **|K_mix| <= 108 - min(B, 28): 92, 88, 84, 80** for P = 2,048, 2,560, 3,072, 4,096. PROVED (same argument as
  before). MEASURED: the untwisted slices have rank 24 on the 24 pad blocks, and D1 has rank 108 on the
  first 108 blocks (24 pad + 84 mixed), in every 3,072-pad run.
* (c): every block is nonzero in the new layouts; the non-K1 blocks are mixed blocks as before.

---------------------------------------------------------------------------------------------------
## 4. The matching graph and its tail

Graph M(pi, K1) for a reserve R with first free pad word w0 (62 for F, 51 for F'): left vertices are the pad
words w0..P/16-1 (neighbours: their own 16 pads, none reserved), the 8 words of each block of K_mix (16
coordinates in 16 different final lanes; neighbour pi(c) if not reserved), one vertex for every other mixed
block (128 coordinates). Right vertices: the P - |R| pads outside R. t(pi, K1) := deficiency; Sigma* and the
partial-transversal argument are word for word those of `row-condition.md` section 5 and `level1.md` 8.3.

Union bound: that of `row-condition.md` section 6 (minimal Hall violator S with i pad words, j mixed words, h
blocks and target set T; bounds A and B; union over (i, j, h), S, T and all K_mix of at most NKMAX blocks),
with the constants made functions of the layout. I re-read the argument for general parameters: bound A uses
only "a draw of a lane lands in a set of s allowed pads with probability <= s/ALLOWED, also conditionally
on earlier draws of the lane"; bound B uses D = ALLOWED - min(j + h, NMB) + 1, valid because a lane holds at
most one coordinate of each block, hence at most min(j + h, NMB) of the edges of S. Nothing else depends on
P. Script `mbm.py` = `l1/match/mb2.py` with (ALLOWED, NMB, RES, SP, NP, NKMAX) as parameters; it reproduces
the tables of `level1.md` 8.3 and `row-condition.md` section 6 at P = 2,048 to all printed digits (`mbm.log`).

| | 2,048 | 2,560 | 3,072 | 4,096 |
|---|---|---|---|---|
| ALLOWED = P - B | 2,032 | 2,540 | 3,048 | 4,064 |
| NMB, mixed words | 236, 1,888 | 236, 1,888 | 232, 1,856 | 224, 1,792 |
| NKMAX | 92 | 88 | 84 | 80 |
| F: spendable pads, pad-word vertices | 1,056, 66 | 1,568, 98 | 2,080, 130 | 3,104, 194 |
| F': spendable pads, pad-word vertices | 1,386, 77 | 1,898, 109 | 2,410, 141 | 3,434, 205 |

Tail for the 662-pad reserve (level 1), log2 of Pr[t' >= r for some K_mix of at most NKMAX blocks]
(RECOMPUTED; before the bias factor):

| r | 2,048 | 2,560 | 3,072 | 4,096 |
|---|---|---|---|---|
| 1 | -15.15 | -20.30 | -24.53 | -31.22 |
| 2 | -31.29 | -41.59 | -50.06 | -63.44 |
| 3 | -48.02 | -63.48 | -76.18 | -96.25 |
| 4 | -65.17 | -85.77 | -102.71 | -129.47 |
| 5 | -82.64 | -108.39 | -129.56 | -163.02 |
| 6 | -100.37 | -131.28 | -156.68 | -196.83 |
| 7 | -118.33 | -154.39 | -184.02 | -230.86 |

Tail for the 992-pad reserve (level 0):

| t | 2,048 | 2,560 | 3,072 | 4,096 |
|---|---|---|---|---|
| 1 | -5.83 | -10.98 | -15.22 | -21.91 |
| 2 | -12.65 | -22.97 | -31.43 | -44.82 |
| 3 | -20.07 | -35.54 | -48.24 | -68.31 |
| 7 | -53.10 | -89.20 | -118.83 | -165.67 |
| 12 | -98.71 | -160.68 | -211.49 | -291.78 |
| 13 | -108.20 | -175.37 | -230.41 | -317.40 |
| 14 | -117.78 | -190.17 | -249.45 | -343.13 |
| 15 | -127.44 | -205.07 | -268.58 | -368.95 |

The leading term is in every case r dead words: C(8 NMB, r) (RES / ALLOWED)^(16 r) up to the without-replacement
correction; every other term is smaller by more than 2^-40 except at P = 2,048 with the 992 reserve. So the
tail scales as (RES/(P - P/128))^16 per dead word: each doubling of the pads buys 16 bits per dead word.

Checks.
* Exact rationals (`mbexact.py`, `mbexact.log`): the partial sums over i <= 1, j <= t + 2, h <= 1 for t = 1, 2, 3
  and the single leading terms for t = 6, 7 (F') and 13, 14, 15 (F) agree with the float64 sums to the
  printed digits for all eight (layout, reserve) pairs (at 2,048 / F / t = 14 the leading term is 2^-118.07
  against the sum 2^-117.78; the rest is the known contribution of other terms there).
* Exact law of a word (`mbexact.py`): the 16 coordinates of a mixed word lie in 16 distinct final lanes, each
  draw is marginally uniform on the allowed pads of its lane, and lanes are independent. So the number of
  spendable pads of a word is an exact Poisson-binomial, and E[number of dead words] is an exact rational:

  | | 2,048 | 2,560 | 3,072 | 4,096 |
  |---|---|---|---|---|
  | E[dead words], reserve 662 | 2^-15.186 | 2^-20.337 | 2^-24.570 | 2^-31.262 |
  | union bound p'_1 | 2^-15.15 | 2^-20.30 | 2^-24.53 | 2^-31.22 |
  | E[dead words], reserve 992 | 2^-5.850 | 2^-11.001 | 2^-15.234 | 2^-21.925 |
  | union bound p_1 | 2^-5.83 | 2^-10.98 | 2^-15.22 | 2^-21.91 |

  Since a dead word in a block of K_mix is an unmatched vertex, Pr[t >= 1 for some K_mix] >= Pr[some dead word]
  >= E[dead] - E[pairs]; the union bound is therefore tight to 0.04 bit at r = 1. The dead-word probability is
  the true size of the event the proof excludes, not slack in the bound.
* Monte Carlo of the mixer (`mcm.c`, `mccheck.py`; MEASURED): see section 7.5.

---------------------------------------------------------------------------------------------------
## 5. Positional events: which change, which do not

| event / statement | depends on P? | new layouts |
|---|---|---|
| (N), nonzero batching scalars, (A), E_e1, (B_x) | no (challenges, words a < 61, lanes) | same bounds; (B_x) has more room (106 < 256) |
| E_D (prefix injectivity of D, union over level-0 rows, 2^-99.9, INHERITED) | no | same |
| E'_D (Proposition A', 2^-113.7) | no (coordinates of Sigma_0 only) | same |
| (K0) 2^-111.1; (K_x) 2^-106.6 per row, 2^-90.6 over level-1 rows | only through U | TRANSFERRED by Lemma M, same events |
| Theorem R (scales; 2^-99.4, INHERITED) | yes: its degree bound is the number of pad columns | 2^-99.1 / 2^-98.8 / 2^-98.4 as stated; about 2^-100.2 with the minor-size remark of 6.1; covers d >= 2 as it stands |
| E_GP' (2^-42.97), E_L1 (2^-114.3), n(x), Pr[n_max >= j] | only through the hole 16..19 of K | TRANSFERRED as they are; re-derived on K = [0,256): 2^-43.49, no E_L1, no L_0, 37 roots per step |
| aliases c(0) = b(0), c(1) = b(1), shells 2-3, 4-7, 8-15 (Theta) | no (identities on all 256 coordinates) | **same; these give the floor of section 6.3** |
| identities through the zero final words 16..19 (shells merge; Proposition X) | yes | absent (MEASURED 7.3) |
| dead words, matching deficiency | yes | section 4 |

Nothing positional gets worse. The only positional improvement is the disappearance of the zero-word
identities, which were already inside E_L1 (2^-114).

---------------------------------------------------------------------------------------------------
## 6. Bad-event bounds with the d >= 2 criterion

### 6.1 Level 0

Theorem 5.1 of `row-condition.md` with kappa_0 = 0 (Theorem K0): d_x^gen >= 15 - t(pi, K1) for every unopened
level-0 row, every admissible K1, outside (not N), a zero batching scalar, E_D and {kappa_0 != 0}. So a level-0
row is "neither S nor d >= 2" only if t >= 14 (it was t >= 15 for class B). For every pad size:

    Pr[some unopened level-0 row has d^gen <= 1]
       <= Pr[kappa_0 != 0] + Pr[t >= 14] (1 + 2^-37) + Pr[E_D] + small
       <= 2^-111.1 + {2^-117.8, 2^-190.2, 2^-249.4, 2^-343.1} + 2^-99.9 + 20/2^128  <=  2^-99.9.

PROVED-MOD D_int, H-ind and the inherited E_D, Lemma L, Lemma 4.1, 4.2, Theorem F (TRANSFERRED for the new
layouts), matching tail RECOMPUTED. Holds for every position set (no H-pos). The pad size changes only a
term that is already 2^-18 below the binding one. E_D is "2074 * 2^17 / 2^128 = 2^-99.98 plus point collisions
about 2^-107" in `row-condition.md`, quoted as 2^-99.9 and never re-derived; so level 0 sits a fraction of a
bit above 2^-100 on an inherited figure, independently of the mask.

Actual scales instead of generic ranks. Theorem R of `beta-research.md` already gives what d >= 2 needs: its
second sentence is "outside the same event, d_x(s) >= d_x^gen for every unopened x" (the events E_x keep
a'(s) = a'_gen and specialisation cannot raise a(s)). No new statement is required. Its probability is
(degree bound) (1 + n_un)/(2^128 - 1) with the degree bound 2048 = the number of pad columns (Fact 1: every
entry has degree <= 1 in the scales, constants in the data columns). **This term grows with the pad size**
if the bound is kept as "number of pad columns":

| pad words | Theorem R term | level 0 total with it |
|---|---|---|
| 2,048 | 2^-99.42 | 2^-98.64 |
| 2,560 | 2^-99.09 | 2^-98.44 |
| 3,072 | 2^-98.83 | 2^-98.27 |
| 4,096 | 2^-98.42 | 2^-97.97 |

Remark (not used, unreviewed): a minor uses at most as many pad columns as its size, so its degree is at
most min(P, rank certified). The view has 1,164 rows after the lane combinations in the model (rank 1,131
measured), so the minors have size at most 1,164 + 16 = 1,180 < 2,048, and the degree bound could be taken
as 1,180 for every pad size: about 2^-100.2. The count 1,164 is the model's, not re-derived from the Rust.
Either way the level-0 total stays at 2^-98..2^-99.9, bound by challenge and scale
Schwartz-Zippel events over 2 * 10^5 rows, not by the mask.

### 6.2 Level 1

Let G be the challenge event of `level1.md` section 9 without Theorem R (Pr[not G] <= 2^-90.51, dominated by the
union of (K_x) over the 2^16 rows), and t'_max(pi) the maximum of t'(pi, K1) over all K_mix of at most NKMAX
blocks. On G, for an unopened level-1 row x: d^U = 0 implies class S; and d_x^gen >= d_x^U - t'_max (Theorem
5.2'). So x is bad only if 1 <= d_x^U <= 1 + t'_max. Outside E_GP' u E_L1, d_x^U >= 7 - n(x) (Theorem P,
TRANSFERRED), so a bad row needs t'_max >= 6 - n_max. On E_GP' u E_L1 nothing is known about d_x^U, and a row
with d^U = 1 is bad with t' = 0. With pi independent of the positions (D_int):

    Pr[G and some unopened level-1 row is neither S nor has d^gen >= 2]
       <=  p'_6 + sum_{j=1..5} Pr[n_max >= j] p'_{6-j}  +  Pr[n_max >= 6]  +  Pr[E_GP'] + Pr[E_L1].

PROVED-MOD D_int, H-ind, H-pos and the inherited results of `level1.md` section 1. Numbers (`bounds.py`,
`bounds.log`; position laws in exact rationals; the script reproduces 2^-58.12 for the old criterion at
2,048):

| term (log2) | 2,048 | 2,560 | 3,072 | 4,096 | moves with P? |
|---|---|---|---|---|---|
| p'_6 | -100.37 | -131.28 | -156.68 | -196.83 | yes |
| sum_j Pr[n_max >= j] p'_{6-j}, j = 1..5 (dominated by j = 5: 5 positions in an alias octet and one dead word) | -67.56 | -72.80 | -77.04 | -83.73 | yes |
| Pr[n_max >= 6] (alias row with d = 1; see 6.3) | -65.39 | -65.39 | -65.39 | -65.39 | **no** |
| Pr[E_GP'] + Pr[E_L1] (transferred; re-derived on the new K in brackets) | -42.97 | -42.97 (-43.49) | -42.97 (-43.49) | -42.97 (-43.49) | **no** |
| Pr[not G] (challenge events) | -90.51 | -90.51 | -90.51 | -90.51 | **no** |
| **total, d >= 2** | **-42.97** | **-42.97 (-43.49)** | **-42.97 (-43.49)** | **-42.97 (-43.49)** | |
| if "r = 0" (general position for >= 3 octets) were proved: NOT proved | -63.52 | -63.60 | -63.61 | -63.61 | |
| for comparison, d >= 1: p'_1 Pr[E_GP' u E_L1] + alias line + Pr[not G] | -58.12 | -63.27 (-63.78) | -67.50 (-68.02) | -74.19 (-74.71) | yes |

Reading. With d >= 2 three terms lie above 2^-100 and none of them contains the matching tail:
(i) E_GP' at 2^-42.97, a proof artefact (Lemma 7.2 of `level1.md`); even with general position proved its
rho = 0 part remains, 2^-64.1 (two low octets with 8 positions between them);
(ii) Pr[n_max >= 6] = 2^-65.39, a real event (6.3);
(iii) the union of (K_x) over the level-1 rows, 2^-90.6, a proof artefact of taking one Schwartz-Zippel event
per row.
The one term the pad size moves, "5 positions and a dead word", goes from 2^-67.6 to 2^-77.0 at 3,072 pads.
For it to pass 2^-100 the dead-word probability would have to be below 2^-47.5: with the 662 reserve and
uniform mixing that needs 658/(P - P/128) <= 2^-3.65, P above 8,300.

### 6.3 The floor: an alias row with one free element (PROVED upper bound on d; MEASURED that it is attained)

Let x in {0, 1} be an unopened level-1 row and let n of the opened level-0 positions lie in its octet
({0..7} for x = 0, {8..15} for x = 1). By (F4) of `level1.md` c(x) = b(x) on all 256 block coordinates, so for
each such position p the e0-combination of the 16 opened lanes of p equals sum_lam a(p)_lam (lane lam of row
x), and the final word (x = 0) or the level-1 structure gives e1 as well (Theorem A (i); for x = 0 the final
word 0 is literally sum_lam e1[lam] (lane lam of row 0)). These are identities between view rows and lanes
of x as functionals on F^N. The a(p) are independent ((F2)) and, outside E_e1 (probability < 2^-103.1),
independent of e1. Hence at least min(8, n + 1) independent combinations of the 8 lanes of x lie in the span
of the view, **for every pad selection, all scales, every gamma_0 and every pad size**, and

    d_x^gen <= 7 - n.

With n = 6 the row has at most one free field element. Under H-pos
Pr[x = 0 or 1 unopened with exactly 6 positions in its octet] = 2^-65.55 (exact, `bounds.py`; the union over
the five shells with n >= 6 is the 2^-65.39 of the table). That such a row is not class S (so that it is a
failure of the criterion and not a harmless recomputable row) is MEASURED: positions 0..5 with row 0
unopened and positions 8..13 with row 1 unopened give d^pad = 1, class H, in the 3,072-pad model, in the
2,048 model, and in the split-reserve variant (section 7.3); it also follows from Theorem P outside E_GP'
(d^U >= 7 - n(x) = 1) when there is no dead word. A rigorous lower bound on the probability of the bad event
would need Pr[E_GP' | n = 6], which I did not compute; the upper bound on d is unconditional.

Consequence for the acceptance criterion. With probability about 2^-65.5 over the positions one level-1 leaf
has exactly one free field element (guessing term 2^-128 per query for that leaf) while all others have
>= 2. No mask size, salt-free, changes this. Options, none evaluated here: (a) state tier 1 as
"2^-100" for the event "some non-S row has d = 0" and carry the d = 1 rows as a separate term
Pr[d = 1 somewhere] * 2^-128 per query (about 2^-193 per query); (b) change the evaluation points or the
opening rule so that level-1 rows 0 and 1 do not alias level-0 octets 0 and 1; (c) treat the 16 or 32 lowest
level-1 leaves specially.

---------------------------------------------------------------------------------------------------
## 7. Exact model on the new layouts (MEASURED)

Model: `rkm.c` / `rkb.c`, the consolidated model `consolidate/rk2.c` (same GF(2^128) arithmetic, mixer rule,
view rows, challenge handling) with the pad size as a compile-time parameter, several probe rows per
tree, and the U-coordinate ranks of `l1/review/krv.c`. It is a model of the protocol's linear view, not the
Rust prover; it was not compared against the Rust for P != 2,048. Validation: at P = 2,048, seed 11, both
programs reproduce the figures of the notes (rank_U(nc) = 1,113 with 37 identities, coef mod nc = 13, pad rank
1,126, d = 16 / 7, (K_x) = 13, D rank 62, D1 rank 108 with 16 on the pad blocks). The blocked elimination of
`rkb.c` gives output identical line by line to the right-looking elimination of `rkm.c` on the six runs of
seeds 101-103 (`bat3072_rightlooking_101_103.log` against `bat3072.log`), and its field kernels pass
self-tests against the scalar multiplication (7.4 million products, 200,000 dot products, 0 mismatches).

A "transcript" is one seed: random challenges, random positions (unless forced), random pad selection and
scales; run once with gamma_0 = 0 on the U coordinates (T_0, d^nc, d^U, (K_x), the Theorem F / F' column
sets) and once with random gamma_0 on the pad columns and on the message columns (class of each probe row).

### 7.1 The 3,072 layout, random positions: 56 transcripts (seeds 101-156; `bat3072.log`, `bat3072_b.log`)

| quantity | value in all 56 transcripts |
|---|---|
| rank_U(nc) | 1,117 (1,150 rows, 33 identities; the stand-in has 1,113 and 37: the four identities through the zero final words 16..19 are gone) |
| rank_U(coef mod nc) | 13 |
| dim_U T_0 = pad rank of the view, gamma_0 = 0 | 1,130 |
| pad rank of the view, random gamma_0 | 1,130 |
| message rank of the view; b - a (seeds 101-108 only) | 1,131; 1 |
| D on the prefix a < 62 | 62 of 62 |
| D1: rank on 256 blocks / untwisted on the 24 pad blocks / on K1 = first 108 blocks | 108 / 24 / 108 in 54 transcripts; 107 / 24 / 107 in 2 (seeds 110, 150: 108 slice points of rank 107); (b) holds in all |
| Theorem F column set (1,942 columns), Theorem F' column set (1,623 columns): rank of the view | 1,130 = dim_U T_0 in all 56, both |
| probe rows with d_Sigma != d^U | 0 of 540 (F), 0 of 368 (F') |
| level-0 probe rows (176): d^pad(T_0), d^nc, d^U, d^pad(random gamma_0), (K_x) | 16, 16, 16, 16, 13 |
| level-1 probe rows (368, of which rows 0 and 1 in every transcript): the same | 7, 7, 7, 7, 13 |
| class (seeds 101-108: 32 + 80 probe rows) | H, message excess = d^pad |
| dead words, reserve 992 / reserve 662 | 0 / 0 in all 56 |
| least number of spendable pads of a mixed word, reserve 992 / 662 | 1 to 5 / 5 to 7 |

So in every transcript: no row with d < 2, d^pad = d^U (pad ranks through pi and the scales reach the
pi-free bound), and the column sets of Theorems F and F' already carry the full rank, which is the
conclusion of those theorems when t = 0.

### 7.2 The 2,560 and 4,096 layouts (4 transcripts each; `bat2560.log`, `bat4096.log`)

Same values: rank_U(nc) = 1,117, coef mod nc = 13, pad rank 1,130, message rank 1,131, b - a = 1, d = 16 / 7 on
12 + 24 probe rows each, d^pad = d^U, F and F' column sets at full rank, no dead word. The 34 untwisted slice
points of D1 have rank 20, resp. 32, on the pad blocks (section 3 proves >= min(B, 28) from the 28 level-1
points alone, so NKMAX = 80 at 4,096 is conservative by 4), D1 has rank 108 on K1 = the first 108, resp. 112
blocks (= B + NKMAX).

### 7.3 Forced position sets (`bat_forced.log`, `bat_forced2.log`)

| layout | forced positions | probe row | d^pad = d^nc = d^U | class | comment |
|---|---|---|---|---|---|
| 3,072 | level-0 positions 0..5 | level-1 row 0 | 1 | H | **the floor event of 6.3**: one free element |
| 3,072 | level-0 positions 8..13 | level-1 row 1 | 1 | H | same for the second alias row |
| 3,072 | level-0 positions 0..4 | row 0 | 2 | H | d = 7 - n |
| 3,072 | level-0 positions 0..6 | row 0 | 0 | S | recomputable row |
| 3,072 | level-0 16..19 and 24..27 | rows 2, 3 | 6, 6 | H | shell {2, 3} |
| 3,072 | level-0 16..18, 24..25, level-1 row 3 opened | row 2 | 2 | H | shell {2, 3} with n = 5 |
| 3,072 | level-1 rows 16..31 opened | rows 0, 1, 2, 3 | 7 | H | no zero-word identities |
| 2,048 | level-1 rows 16..31 opened | rows 0, 1, 2, 3 | 0 | S | Proposition X of the stand-in, for contrast |
| 2,048 | level-0 positions 0..5 | row 0 | 1 | H | the floor exists today as well |
| 3,072 split variant (section 9) | level-0 positions 0..5 | row 0 | 1 | H | the floor does not depend on the mixer |

In all these runs the other probe rows have d = 16 / 7, (K_x) = 13, and the F / F' column sets are at full rank.

### 7.4 Other data sizes at 3,072 pads (`bat3072_other.log`, one transcript each)

* 29,600 data words (96 filler coordinates in block 24, no zero region): identical to 7.1.
* 29,000 data words (zero blocks 24..28; NOT covered by section 2): rank_U(nc) = 1,112 with 38 identities,
  pad rank 1,125, message rank 1,126, b - a = 1, d = 16 / 7 on all probe rows including level-1 rows 0..3,
  F / F' column sets at full rank. One sample; the exhaustive positional statements for this hole were
  not redone.

### 7.5 Monte Carlo of the mixer against the exact law (`mcm.c`, `mccheck.py`)

Each trial draws a full pad selection with the mixer's rule (per final lane, partial Fisher-Yates over the
allowed pads; xoshiro generator, not the Rust XOF) and counts, per mixed word, the pads outside the reserve.

| P | trials | reserve | trials with a dead word | dead words observed / exact expectation | words with 1, 2 spendable pads: observed / expected |
|---|---|---|---|---|---|
| 2,048 | 400,000 | 992 | 6,835 | 6,895 / 6,933.9 | 118,271 / 118,099.9; 943,473 / 942,889.4 |
| 2,048 | 400,000 | 662 | 13 | 13 / 10.7 | 370 / 359.4; 5,685 / 5,643.0 |
| 2,560 | 1,000,000 | 992 | 493 | 493 / 487.9 | 12,388 / 12,339.9; 146,180 / 146,286.9 |
| 2,560 | 1,000,000 | 662 | 1 | 1 / 0.75 | 30 / 34.6; 774 / 744.7 |
| 3,072 | 3,000,000 | 992 | 61 | 61 / 77.8 (z = -1.9) | 2,604 / 2,611.1; 41,306 / 41,061.8 |
| 3,072 | 3,000,000 | 662 | 0 | 0 / 0.12 | 10 / 7.0; 211 / 191.5 |
| 4,096 | 1,000,000 | 992 | 0 | 0 / 0.25 | 12 / 12.6; 297 / 295.0 |
| 4,096 | 1,000,000 | 662 | 0 | 0 / 0.003 | 0 / 0.03; 0 / 1.3 |

All 40 compared cells (k = 0..4, eight rows) are within |z| <= 1.9. With `-match` the program also computes
the true deficiency of M(pi, K1) (Kuhn's algorithm) for K_mix = the NKMAX blocks holding most dead words:
40,000 trials at 2,560 (22 trials with deficiency 1 for the 992 reserve, each with a dead word; 0 for 662),
40,000 at 3,072 and 20,000 at 4,096 (deficiency 0 throughout); no trial had a deficiency without a dead
word. The Monte Carlo confirms the exact
per-word law (hence the leading term of the tail); it says nothing about the terms of the union bound
beyond dead words, which are below 2^-40 relative and unobservable.

### 7.6 The split-reserve variant (LEAD of section 9; `bat3072split.log`)

`rkb.c` with `-DMIXLO=1024` (the mixer draws from pads [1024, 3072) only), 3 transcripts with random
positions and 1 with positions 0..5: rank_U(nc) = 1,117, pad rank 1,130, message rank 1,131, b - a = 1,
d = 16 / 7 (and 1 for the forced alias row), F / F' column sets at full rank, every mixed word has all 16 pads
spendable for both reserves.

---------------------------------------------------------------------------------------------------
## 8. Cost

| pad words | proof size | prover | verifier | capacity at N = 2^15 |
|---|---|---|---|---|
| 2,560 | unchanged (pads are never sent; `view_count`, queries, final words unchanged) | +512 random field elements (8 kB of OS randomness), +65k iterations building the per-lane candidate lists; negligible against encoding 2^15 words into 2^21 + 2^19 codeword symbols (estimate, not measured: the Rust was not run) | same order: `extend_weights` runs the same mixer | 30,208 (stand-in fits) |
| 3,072 | unchanged if the data fits | +1,024 random elements, same remark | same | 29,696 (stand-in does not fit) |
| 4,096 | unchanged if the data fits | +2,048 random elements | same | 28,672 |
| 3,072 or 4,096 with 30,100 data words | N = 2^16: +274 field elements (+4,384 bytes), about +78 hashes worst case, 512 final words | about x2 (both trees double) | about x2 in the final-message part | n/a |

---------------------------------------------------------------------------------------------------
## 9. LEAD (not the current code): spend the extra pads as an unmixed reserve

The matching tail is a statement about one thing: a mixed word all of whose 16 pads fall in the reserved
set R of the proof (words a < 62, resp. Sigma_0). R is fixed and the mixer draws from all pads, so this has
probability (|R| / P)^16 per word. Enlarging P fights this at 16 bits per doubling. If instead the mixer drew
only from the pads [MIXLO, P) with MIXLO >= 1,024 (so that no mixed coordinate ever lands on a pad of a word
a < 64), a mixed word would have 16 spendable pads with certainty, and the first Hall violator would be two
words whose 32 coordinates all land on one pad.

RECOMPUTED with the same union bound, RES = 0, ALLOWED = (P - MIXLO) 127/128 (`mbsplit.py`, `mbsplit.log`):

| P, mixing pads | Pr[t >= 1], reserve 992 | Pr[t' >= 1], reserve 662 |
|---|---|---|
| 2,560, [1024, 2560) | 2^-307 | 2^-307 |
| 3,072, [1024, 3072) | 2^-320 | 2^-320 |
| 4,096, [1024, 4096) | 2^-338 | 2^-338 |
| 4,096, [2048, 4096) | 2^-319 | 2^-319 |

What this would give if adopted: every matching term vanishes; the old class-B bound for level 1 becomes
the challenge events (2^-90.5); under d >= 2 the line "5 positions and a dead word" disappears. It does not
touch E_GP', the alias floor or the (K_x) union, so the d >= 2 total stays 2^-42.97.

What is and is not established. Theorems F, F' and Lemma L never use the law of pi, so they apply as they
are (the reserved pads become singleton clusters); the union bound is the same argument with no reserved
pad reachable. MEASURED on 4 transcripts of the 3,072 / [1024, 3072) variant (section 7.6): all ranks
as in the plain 3,072 layout. NOT examined: D_int for the new mixer law; whether any other part of the ZK
argument (Theorem R's degree count, the row classes for small data, the `Policy::new` budget checks, the
intuition that 2,048 mixing pads suffice for 1,136 view functionals) relies on every pad being a mixing
target; the first-pad-of-every-lane remark in the header comment of `compact_mask.rs`. This is a design
lead, not a result.

---------------------------------------------------------------------------------------------------
## 10. What is proved for the new layouts, and what is not

PROVED here (given the inherited results; each is short):
* Lemma M and its consequences of section 2: (K0), (K_x), lane lemma, E_D, E'_D, Theorem P's lower bound,
  with the old events and probabilities, for the three layouts without a zero region.
* Hypothesis (b) with |K_mix| <= 108 - min(B, 28) (section 3).
* The compositions of 6.1 and 6.2 for d >= 2, and the upper bound d <= 7 - n of 6.3 for every pad size.

RECOMPUTED (adapted scripts; leading terms exact; no second implementation of the full sum for the new
parameters, though `mbm.py` is the audited `mb2.py` with constants turned into arguments and reproduces the
old tables): the matching tails of section 4; the position probabilities; the d >= 2 totals.

TRANSFERRED by re-reading only, not independently reviewed: Theorems F, F' on U = [0, N); the re-derived
positional theorem on K = [0, 256) (2^-43.49; not used in the headline).

MEASURED only: everything in section 7.

EXTRAPOLATED / not done:
* N = 2^16 (what the code does for 30,100 data words and P >= 3,072): counts only (section 1).
* Layouts with P > 2,048 and a zero region (data well below N - P): Lemma M does not apply; one numerical
  example in 7.4.
* Theorem R for larger P: used as stated with the degree bound P (Fact 1 of `beta-research.md` re-read, not
  re-derived from `mod.rs`); the level-1 totals of 6.2 are in generic ranks and take the same extra term
  (far below the binding ones).
* The lower bound of 6.3 as a probability statement (conditioning on E_GP' not computed).
* The Rust prover was not run with a changed constant; prover-cost figures are estimates.
* Everything `level1.md` section 13 and `k0.md` section 10 list as open stays open: H-ind, H-pos, D_int, general
  position for three or more octets, the (K_x) union, inherited results, no machine check, one profile.

Gaps that decide the 2^-100 target, in order: (1) the alias floor 2^-65.4 (real; needs a criterion or
protocol decision); (2) E_GP' 2^-43 (proof; needs general position or a graded Theorem B: "k_pos >= 6 needs
...", since under d >= 2 only k_pos >= 6 matters); (3) the (K_x) union 2^-90.6 (proof); (4) E_D 2^-99.9 and
Theorem R 2^-99.4 at level 0 (proof, inherited); (5) only then the matching tail, where a larger or split
pad region helps.

---------------------------------------------------------------------------------------------------
## 11. Files (`/tmp/claude-0/s/819529963963/scratchpad/t100/mask/`)

| file | content |
|---|---|
| `policy_m.py` | port of `Policy::new` / `view_count` / layout with the pad size as a parameter |
| `mbm.py`, `mbm.log` | matching union bound, parametrised (from `l1/match/mb2.py`); all tails of section 4 |
| `mbexact.py`, `mbexact.log`, `mbexact.json` | exact rationals: residue counts, law of spendable pads of a word, E[dead words], leading terms |
| `mcm.c`, `mc.sh`, `mc*.log`, `mccheck.py` | Monte Carlo of the mixer for the four pad sizes, compared with the exact law |
| `bounds.py`, `bounds.log` | position laws (exact rationals) and the d >= 1 / d >= 2 totals for the four pad sizes |
| `mbsplit.py`, `mbsplit.log` | LEAD: tail when the mixer draws from [MIXLO, P) only |
| `rkm.c` | exact model, `consolidate/rk2.c` with the pad size as `-DPADS`, several probe rows per tree, U ranks with d_nc / d_U / (K_x), Theorem F and F' column sets, dead words; right-looking elimination |
| `rkb.c` | same model, blocked elimination (VPCLMULQDQ), `-DMIXLO` for the lead of section 9; self-tests `AXPY_TEST=1` |
| `bat3072.sh`, `driver.sh`, `bat3072.log`, `bat3072_b.log`, `bat3072_rightlooking_101_103.log`, `bat_forced.log`, `bat2560.log`, `bat4096.log`, `bat3072_other.log`, `bat3072split.log` | model runs |
| `bat_forced2.log`, `driver2.sh` | second part of the forced-position and small-batch runs |
| `summ.py`, `summ.log` | summary of the model logs and of the Monte Carlo comparison |
