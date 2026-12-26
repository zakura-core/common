# Hall lab (round 3 of the rank harness): numeric evidence on the row condition

Status words: **PROVED** (argument given here), **COMPUTED** (exact computation over GF(2^128) with the crate's
basis, layout and code parameters; instances listed), **OBSERVED** (pattern seen in the instances run, no proof),
**OPEN**.

Bottom line. Pr[not Hall] is still **OPEN**; the lab did not prove a bound. What it adds:

1. Full view rank and every row certificate survive when all 7 fold challenges are set to boolean points
   (24 of 24 random instances, COMPUTED), and scale-free transversal bases with one-step extensions exist in
   every instance tried (7 of 7). A proof of Hall by specialising the folds is therefore not ruled out, but it
   needs an exceptional set: with 4 or more opened level-0 positions in {0..7} the boolean specialisation loses
   rows that are hidden at generic folds.
2. No class-B row for any position set with the crate's pad selection (43 adversarial configurations plus
   baselines). Class S occurs exactly at the known low-position events; the cheapest four sum to 2^-78.72.
3. Class B exists for pad selections that satisfy both mixer rules, with a leak-free clear view. Cheapest
   configuration found: 2^-4151. All such instances have the Theorem C shape (low pads pinned through
   data-carrying functionals).
4. The identity count: besides the known aliasing identities there are two more families (coset of level-1
   rows, aligned octet of level-0 rows) and overdetermination cases. All have leak-dim 0.

Scope: only the Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`. Nothing in
`crates/hinoki/src` or `docs` was changed. I did not read `docs/zk-unsalted.md`, `formal/notes/synthesis.md` or
`formal/README.md` in this round (only `beta-research.md` and the harness README in full, the other notes by
search), so cross-references to them are unchecked.

## 1. Setting (as read from the code and the harness)

- Message `m = G r + iota(D)`, 32,768 words: pads at words 0..2047 (pad blocks 0..15), zero words 2048..2559
  (blocks 16..19), mixed words from 2560; `m[pos] = D + s(pos) r[pi(pos)]`; data starts at 2668; 236 occupied
  blocks 20..255; 128 final lanes. Mixer rules: distinct pads within a final lane; `pad % 128 != lane`.
- Level 0: 16 lanes, 131,072 rows, 37 queries, lane polynomials of 2,048 coefficients. Level 1: 8 lanes,
  65,536 rows, 28 queries, 256 coefficients; level-1 message index `j = word >> 4`, block `k = word >> 7`,
  lane `j % 8`. Final message: 256 words.
- View: 1,164 functionals (1,136 + 28 reconstructed lanes); 38 generic identities (28 + 1 claim + 4 zero final
  words + 5 last-fold DEEP); pad-rank 1126; `b_up = 1127`; `d = 16` (level 0), `7` (level 1).
- Classes of an unopened row x: H (`a' > a`, hidden), S (in the span of the view on message space, an identity),
  B (`a' = a` but the row depends on the data given the view: the bad case). Hall(omega) as in beta-research
  section 4.

## 2. The lab

`/home/user/common/crates/hinoki/formal/experiments/rank/src/experiment3.rs` (new), dispatched from
`experiment2.rs` for `mode=r3-*`; a challenge recorder was added to `trace` in `experiment.rs`.

- `synth`: builds the view functionals from (challenges, positions, pad selection, scales). Transcription of
  the weight updates in `trace`, using the crate's `interleaved_evaluation_weights`, `batch_interleaved`,
  `bind_low`, `batch_weights`, `NovelBasis::at`.
- Fidelity (COMPUTED, `logs/r3_validate_seed3001.log`): 3 real proofs (2 with random q, 1 with q = 0) proved and
  verified by the crate; the 135 recorded challenges replayed through `synth`; plan identical to the traced plan
  (binding rows, DEEP rows, weight vectors, fold points, pins, positions).
- `r3-inst`: pad-rank, leak-dim (4 data directions), 17 kernel samples, pads pinned given the data / in the
  clear, class of every unopened row of both trees. Certificate used: an unopened row with
  `a' = pad-rank + d >= b_up` at any specialisation of challenges and scales is generically hidden (rank can only
  go up generically; generic view rank is at most `b_up - 1` by beta-research section 4).
- `r3-trans`: rank of the view on a partial transversal Sigma of the pad clusters with no scales; constructs
  transversal bases by exchange; one-step extension test per lane of sampled rows.
- `r3-eval`, `r3-sfamily`: exact small computations (sections 4 and 5).
- Verdict caveats: class S and `d = 0` from kernel samples are one-sided probabilistic (error about 2^-128 per
  sample set); class B is reported with an exhibited same-view pair; "generic" means random scales and
  challenges; compressed-column tests in `r3-trans` have error 2^-128 per test.

## 3. Question (i): specialisations (COMPUTED; `logs/r3_spec_*.log`, `logs/r3_summary.txt`)

Baseline: 40 synthetic instances (q = 0) and 10 (q random): pad-rank 1126, deficit 0, leak-dim 0, nothing
pinned, `d = 16 / 7` on every unopened row, no S, no B.

| specialisation | instances | pad-rank | min a' (L0 / L1) | every unopened row certified? |
|---|---:|---:|---|---|
| level-0 folds boolean | 30 | 1126 | 1142 / 1133 | yes |
| level-1 folds boolean | 7 (scan stopped by hand at 7 of 30) | 1126 | 1142 / 1133 | yes |
| all 7 folds boolean | 24 | 1126 | 1137 / 1131 | yes |
| all boolean (1111/111, 0000/000) + leading batching scalar 1 | 2 | 1126 | 1138 / 1132 | yes |
| all boolean + DEEP points in the domain | 2 | 1126 | 1139 / 1132 | yes |
| all boolean + q random | 2 | 1126 | 1140 / 1132 | yes |
| all boolean + batching vectors (1,0,..,0) | 2 | 1113 | 1127 / 1118 | no (level 1) |
| all boolean + all DEEP points 0 (or all 1) | 4 | 1064..1070 | 1074 / 1066 | no |
| scales 0 outside one random mixed word per pad, generic folds | 1 | 1126 | 1142 / 1133 | yes |
| scales 0 outside level-0 lane 15, generic folds | 1 | 1126 | 1142 / 1133 | yes |
| the same two with all folds boolean | 2 | 861, 1053 | | no |
| all scales 0; one final lane; lowest / highest mixed word per pad | 8 | 731..983 | | no |

With all folds boolean the final message is 256 single words; 252 pads become pinned given the data (16 or 17
in the clear); only rows 0/1 lose a few dimensions (level 0 `d` 11..15, level 1 `d` 5..6).

Exceptional set of the boolean specialisation (COMPUTED, `logs/r3_spec_boolean_low_positions_seed3700.log`,
one instance each):

| positions | folds | pad-rank | min a' L1 | status of level-1 row 0 |
|---|---|---:|---:|---|
| level-0 position 0; level-1 position 0; level-1 position 1; 2 of {0..7} | 1111/111 | 1124..1126 | 1128..1133 | certified |
| 4 of {0..7} | 1111/111 | 1120 | 1123 | not certified (generic folds: d = 3, hidden) |
| 4 of {0..7} | 0000/000 | 1126 | 1128 | certified |
| 4 of {0..7} | random boolean | 1121 | 1125 | not certified |
| 5 of {0..7} | 1111/111, 0000/000, random boolean | 1117..1124 | 1119..1126 | not certified (generic: d = 2) |
| 6 of {0..7} | 1111/111 | 1122 | 1123 | not certified (generic: d = 1) |

P[at least 4 of {0..7}] = 2^-41.3. In these instances the specialised view also shows leak-dim 2..4, i.e. the
boolean point itself is degenerate there. Adversarial pad selection: `pi=collide` gives 966 at boolean folds,
1126 at generic folds.

Transversals (COMPUTED, `logs/r3_trans_seed3800.log`):

| Sigma | generic folds | boolean folds |
|---|---|---|
| all pads | 731 of 1126 | 731 |
| one final lane | 252 | |
| one random mixed word per pad | 1110 | |
| greedy, pad first | 1126 (2 of 2) | 1023, 1033 |
| exchange, pad first | 1126 on 1126 coordinates (about 664 pads + 462 mixed), 2 of 2 | 1126 (636..639 pads + 487..490 mixed), 2 of 2 |
| exchange, mixed first | 1126 (16 pads + 1110 mixed) | 1126 (28 + 1098) |

On the pad-first exchange basis every sampled unopened row (64 lowest + 200 random per tree) is certified by a
one-step extension, in all 4 instances; also with 6 of {0..7} opened (322 rows), with `pi=collide` (328 rows),
and with 7 of {0..7} opened (320 certified, level-1 row 0 reported as an identity on all 8 lanes). About 3,100
row certificates in total. The mixed-first basis leaves the lowest rows uncertified ("stuck": it uses up the
clusters those rows need); that is a property of that Sigma, not of the rows. At boolean folds the basis is
block-shaped: 37..43 pads and 0..12 mixed words in each dropped level-0 lane, 65 pads + 458 mixed in the
selected lane.

Which specialisations keep rank `b_up - 1`: fold points (any boolean values, away from the low-position
exceptional set); DEEP points anywhere generic or in the domain; leading batching scalars 1. Which do not:
batching vectors that are unit vectors, DEEP points equal to each other, scales restricted to any fixed "one
word per pad" rule tried at boolean folds, and any restriction to pads or one final lane.

## 4. Question (ii): evaluation matrices of the novel basis (`logs/r3_eval_seed1.log`)

`M[p, j] = X_j(p)`, `X_j = prod_{i in bits(j)} S_i`, `S_i` F_2-linear with kernel `V_i = {p < 2^i}`,
normalised so `S_i = 1` on `[2^i, 2^(i+1))`.

- **PROVED** (from the definition; COMPUTED exhaustively for p, j < 512): `X_j(p) = 0` iff `p < 2^msb(j)`;
  `X_j(p)` depends only on `p >> tz(j)`.
- **PROVED**: prefix `[0, n)` with n distinct points is nonsingular (the X_j, j < n, are a basis of polynomials
  of degree < n). COMPUTED 2,000 of 2,000 over five point families.
- **PROVED**: aligned window `k0 + [0, n)`, `2^b >= n`, `2^b | k0`: `X_(k0+i) = X_k0 X_i`, so the matrix is
  diag(X_k0(p)) times a prefix matrix; rank = number of points with `p >= 2^msb(k0)` (if at most n). COMPUTED
  2,000 of 2,000.
- **PROVED**: stride set `o + 2^c [0, n)`, `o < 2^c`: `X_(o + 2^c i)(p) = X_o(p) X_(2^c i)(p)` and the second
  factor depends on `p >> c` only and is a prefix system in that variable; rank = min(n, number of distinct
  `p >> c` among points with `X_o(p) != 0`). COMPUTED 2,000 of 2,000.
- COMPUTED: all 2 x 2 minors with indices < 16, points < 32: singular exactly in the cases "zero line or equal
  classes" (15,147 of 59,520).
- Arbitrary index sets J: **no exact rule** (OPEN). OBSERVED: for random points rank = term rank of the zero
  staircase (400 of 400); full rank for points >= 2^11 or with distinct `p >> 11` (800 of 800); usually
  deficient for points in one coset of size 64 or pairs `p, p^1`.
- Layout-specific: `J = [0,16) + [20,32)` (a level-1 lane below block 32 with the zero blocks removed), 28 of the
  32 points below 32: singular iff a point of [4, 16) is missing (400 of 400). Consequence seen in section 5:
  28 level-1 positions in [0, 32) determine all 28 unknown blocks.
- **PROVED**: `X_(8k)(8 p1 + i) = X_k(p1)` for all k and all i < 8 when `p1` is 0 or 1 (both sides are
  `[k = 0]` for p1 = 0 and `[k <= 1]` for p1 = 1, by the vanishing rule and the normalisation). COMPUTED: for
  no other p1 < 64. This is the aliasing lemma (attempt-linear-algebra 3.5) in basis form.

## 5. Question (iii): adversarial search

### Positions, crate pad selection (COMPUTED; 43 configurations, `logs/r3_adv_positions_*.log`)

- k opened positions in {0..7}: level-1 row 0 has `d = 7 - k`; k = 7: class S; k = 8: S plus one extra identity.
  The same for {8..15} and level-1 row 1.
- One of level-1 rows 2, 3 opened and 7 positions of [16, 32): the other row is class S (6 positions: `d = 1`;
  without the opened row: no effect). Rows 4, 5, 6 opened and 7 positions of [32, 64): row 7 is S.
- 7 positions of an aligned octet `{8c..8c+7}` anywhere: the eighth level-0 row has `d = 15` (hidden).
  Level-1 position 1 alone: 8 level-0 rows with `d = 15`.
- 37 positions `[0, 37)`: 512 pads in the clear, level-1 rows 0..3 S. 28 level-1 positions `[0, 28)`: rows
  28..31 S (2^-335). 28 level-1 positions spread in [0, 32): 2..4 rows S, 14 extra identities.
- Level-0 rows never reached `d = 0` (minimum 15). **No class B in any of these.**

Mechanism for the S events (derivation from the layout, consistent with every instance; the vanishing rule is
proved, the reading of the fold is as transcribed in `synth`): a level-0 row `p < 8 * 2^t` folds to a combination
of the level-1 coefficients below `2^t` per lane, i.e. of level-1 rows `[0, 2^t)` jointly; 7 such relations plus
the final-message relation fix the 8 lanes of the one unopened row. Known from review-attack 2.1 (rows 2/3
instance) and attempt-linear-algebra 3.5 (rows 0/1).

`r3-sfamily` (COMPUTED, `logs/r3_sfamily_rlog5_all.log`): all (unopened level-1 row x < 32, opened set O of at
most 3 level-1 rows < 32, level-0 positions < 256) such that the folds give relations on x. 10,920 events, 8
minimal:

| event | log2 P |
|---|---:|
| row 0, 7 of {0..7} | -80.41 |
| row 1, 7 of {8..15} | -80.41 |
| row 3 with row 2 opened, 7 of [16, 32) | -81.12 |
| row 2 with row 3 opened, 7 of [16, 32) | -81.12 |
| one row of {4..7} with the other three opened, 7 of [32, 64) (4 events) | -95.30 each |

Sum of the first four: **2^-78.72**. This is the cheapest class S found, not a proved minimum: the enumeration
covers one mechanism in a low window.

### Pad selections (COMPUTED; `logs/r3_adv_pads_seed3600.log`, `logs/r3_adv_pads_cheapest_b_seed3670.log`)

All selections are checked against both mixer rules (`check_mixer`).

- No effect (pad-rank 1126, `d = 16 / 7`, nothing pinned): uniform; all words from 1,024 or 512 pads; one or two
  pad blocks per occupied block; maximal collisions (455 pads in use, clusters of 127); final-lane-aligned and
  level-1-lane-aligned choices.
- All words from 384 or 256 pads: collapse with leak-dim 4 (the clear view already leaks).
- 127 blocks into a pad block other than 0: 128 pads pinned given the data, no row affected.
- **Class B**, pad-rank 1126, leak-dim 0, low pads pinned given the data but not all in the clear:

| configuration | class-B rows | one block fewer | log2 P |
|---|---|---|---:|
| 127 occupied blocks draw from pad block 0 | level-1 row 0, level-0 rows 0..7 | 126: d = 1, hidden | -64789 |
| 6 of {0..7} opened + 31 blocks into pad block 0 | level-1 row 0, 2 level-0 rows | 30: hidden | -15810 |
| 5 of {0..7} + 47 blocks | level-1 row 0, 3 level-0 rows | 46: hidden | -23952 |
| 7 of {0..7} + 15 blocks into pad block 0 | the unopened level-0 row below 8 | 14: hidden | -7683 |
| level-1 row 0 opened + 15 blocks into pads < 16 | level-0 row 0 | 14: hidden | -13352 |
| 31 of level-0 [0, 32) + 15 blocks into pads < 512 | the unopened level-0 row below 32 | 14: hidden | **-4151** |

The first two are the designs predicted in beta-research section 5; the thresholds (127, 31) are confirmed
exactly. The others are new variants: they target a level-0 row, whose 16 lanes need 15 or 16 pinned
combinations, after positions have brought its `d` down to what the pad selection can remove. Probabilities:
`logs/r3_probabilities.txt` (hypergeometric for positions; per block the chance that all 128 words draw from
the target set, ignoring the small correction of the mixer rules).

OBSERVED, not proved: every class-B instance needs whole blocks (128 words each) steered into a target pad set,
which costs at least about 2^-256 per block for sets of 512 pads; I found no design with fewer than 15 blocks.
A proof that Hall fails only on such events is exactly the open problem.

## 6. Question (iv): generic rank against the identity count

In every instance with leak-dim 0, pad-rank = 1164 - 38 - (extra identities), and each extra identity was
attributed (COMPUTED, also with q random, seeds 3750..3753):

| event | extra identities | status | probability |
|---|---|---|---|
| level-1 row 0 (resp. 1) opened and a level-0 position in {0..7} (resp. {8..15}) | 1 per position | known: item (e) of attempt-linear-algebra 3.2, counted in `b_up(omega)` | 2^-19.98 each |
| level-1 rows 2 and 3 both opened and a level-0 position in [16, 32); in general a whole coset `[2^t, 2^(t+1))` | 1 per position | family of review-attack 2.1; not in the list that defines `b_up(omega)` | about 2^-30.2 for t = 1 |
| all 8 positions of an aligned level-0 octet | 1 | not in the earlier lists | at most 2^-81.5 |
| 8 of {0..7} (row 0 already S), 37 positions [0, 37), many level-1 positions below 32 | 1, 4, 14 (37 combined with low level-0 positions) | overdetermination | below 2^-81 |

No unexplained deficit remained. Consequence for Hall: `b_up(omega)` as defined (fixed list of identities) is
too large on the events of rows 2 to 4. That direction is safe (Hall becomes harder, the reduction
`beta <= Pr[not Hall] + 2^-99.4` stays valid), and it changes a row verdict only when the uncounted identities
reach `d` of some unopened row, which needs about as many low positions as a class-S event. Cleaner definition:
`b_up(omega) := 1 + dim` of the view on message space at generic challenges (computed, not listed).

Also OBSERVED: nonempty tight sets are not rare. Level-0 position 0 opened (2^-11.8) pins pads 0..15 in the
clear; Corollary C1 (I* empty) does not apply there, yet no class B results because the pinning functionals carry
no data.

## 7. What this means for the proof

- A specialisation proof of Hall ("set the folds to boolean points, exhibit a transversal") matches the
  computation on typical transcripts: the rank is full and the basis has a describable block shape (one
  selected lane plus about 40 pads per dropped lane). The obstacle the lab shows: (a) the basis is not given by
  any simple rule tried (greedy fails at boolean folds; fixed "one word per pad" rules fail), so the proof must
  argue existence (e.g. by the exchange/multilinearity argument, which needs the rank at random scales as
  input, which is the statement itself); (b) low positions must be excluded or handled at generic folds.
- The events where Hall can fail look like "many whole blocks draw their pads from one small low set". A
  counting bound on that event for the crate's mixer would be the natural target; the lab gives no such bound.

## 8. Gaps

1. Pr[not Hall] is OPEN. Nothing here is a bound.
2. 2^-78.72 (S) and 2^-4151 (B) are cheapest found, not minima. The position search is by families plus one
   exhaustive enumeration of a single mechanism (rows < 32, positions < 256, at most 3 opened rows).
3. The class-B search over pad selections is by hand-designed families; no optimiser over pi was run.
4. No general nonsingularity rule for evaluation submatrices on arbitrary index sets.
5. Transversal certificates: about 3,100 sampled rows in 7 instances, not all rows; one profile only.
6. Small counts: most adversarial configurations are single instances; the level-1 boolean scan has 7.
7. Probabilities of the pad-selection events ignore the mixer-rule corrections and assume the crate's mixer is
   uniform per word; I did not verify the mixer's distribution in this round.

## 9. Files

- `/home/user/common/crates/hinoki/formal/experiments/rank/src/experiment3.rs` (new)
- `/home/user/common/crates/hinoki/formal/experiments/rank/src/experiment2.rs`, `src/experiment.rs` (dispatch;
  challenge recorder)
- `/home/user/common/crates/hinoki/formal/experiments/rank/README.md` (section "Round 3")
- `/home/user/common/crates/hinoki/formal/experiments/rank/summarize3.py`, `r3_probabilities.py`,
  `r3_battery_part1.sh`, `r3_battery_part2.sh`, `r3_battery_part3.sh`
- `/home/user/common/crates/hinoki/formal/experiments/rank/logs/r3_*.log`, `logs/r3_summary.txt`,
  `logs/r3_probabilities.txt`
- scratch: `/tmp/claude-0/s/819529963963/scratchpad/hall/lab/`
