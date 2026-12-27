# Rank experiment: are unopened Merkle leaves unpredictable without salts?

Status: experiment only. It tests a necessary linear-algebra condition for
dropping the Merkle leaf salts. It is evidence, not a proof, and it does not
touch the open question of zero knowledge for the salted protocol
(`docs/protocol.md` section 10).

Round 2 (section "Round 2" below) adds positive controls for the class-B
classifier, `q = 0` certificates, 769 more Recovery-geometry openings, pair
ranks and small-data sweeps. The sections before it describe round 1 and
are kept as written, except this paragraph.

Round 3 (section "Round 3" at the end) adds a synthetic-transcript lab:
specialised challenges, adversarial positions and pad selections, partial
transversals of the pad clusters, and evaluation matrices of the novel
basis. Its results qualify some sentences of the earlier sections (the
identity count, the list of exceptional rows); those sections are unchanged.

## What it computes

Given the witness data `D`, the committed message is `m = G r + iota(D)` with
`r` the 2,048 compact pads (`pcs/beep/compact_mask.rs`). For fixed
Fiat-Shamir challenges every message-dependent field element of a BEEP
opening is an F-linear functional of `m` (F = GF(2^128)). For one honestly
generated opening the program

1. runs the real `prove` and the real `verify`;
2. replays the proof as the verifier (`trace`) and records all challenges,
   query positions and the disclosed field elements: 2 header binding
   values, DEEP evaluations and 2 fold coefficients per fold, the level-1
   pin evaluations, all opened rows at both levels (the omitted lane of each
   level-1 row is reconstructed, as the verifier does) and the final message;
3. recomputes each element as an explicit linear functional (`disclose`) and
   asserts equality with the proof, element for element;
4. builds the matrix `V G` (functionals x 2,048 pads) plus one extra column
   for a random data direction `d'` with `<q, d'> = 0` (a difference of two
   data vectors with the same public claim), and row-reduces it;
5. draws 17 random elements of `ker(V G)`, encodes the message differences
   `G k` at level 0 and their 4-fold at level 1 with the crate's FFT, and for
   every leaf computes `d` = rank of its lanes across the samples. With
   probability about 1 - 2^-128 per leaf this is
   `d_j = rank[V G; R_j G] - rank(V G)`, so given (clear view, D) the leaf is
   uniform on an affine space of dimension `d_j` (128 d_j bits of
   min-entropy, for uniform pads);
6. for leaves with `d = 0`: tests with one kernel element that moves the
   data whether the leaf is a function of the view alone ("view-computable")
   or depends on the data ("BAD");
7. optionally adds hypothetical extra row openings (`extras=`) to measure the
   margin.

The view is conditioned on all of `D`. That covers every pre-BEEP message,
because those are functions of `D` and of challenges only.

## Fidelity

Nothing is re-implemented or scaled down. `build.rs` copies
`binary_field.rs`, `suite.rs`, `multicore.rs`, `transcript/`,
`pcs/commitment.rs`, `pcs/beep/mod.rs` and `pcs/beep/compact_mask.rs`
verbatim into `OUT_DIR` and appends one child-module declaration to three of
the copies so the experiment can call private items (`Policy::new`,
`Layout::visit`, `prove`, `verify`, `Transcript`, the additive FFT). No file
under `crates/hinoki/src` or `docs` is modified. Field, novel basis, domain
points, mixer stream, Johnson/query schedule, grinding and Fiat-Shamir are
the crate's own.

What is not the real thing:

- `D` and the claim weights `q` are random field vectors (`q=eq` and `q=unit`
  try structured weights). The real `D` is the packed Recovery witness and
  `q` comes from the ring switch. The pad-space matrix does not depend on
  `D`, and depends on `q` only through the 14 fold-coefficient rows.
- The exact Recovery `data_words` is not in this repository. 30,100 (the
  unit-test stand-in), 30,720 (the maximum for 2^15 words), 30,000 and
  20,000 were run.
- `packed_log=15` for the `4-7~12-11` ladder is a guess; the device
  key-switch relation is not in this repository.
- The level-1 salt seed comes from the system generator inside `prove`, so
  challenges differ between runs with the same `seed=`. Counts were
  identical in every run.

## Commands

```
cd crates/hinoki/formal/experiments/rank
cargo build --release          # fetches blake2s_simd, maybe-rayon, rand
./target/release/hinoki-rank-experiment trials=6 seed=100
./target/release/hinoki-rank-experiment trials=1 seed=1 m1_rank=1 list=1
./target/release/hinoki-rank-experiment trials=1 seed=2 \
    extras=0:0,40:0,56:0,57:0,58:0,0:100,0:131,0:132,0:140
./target/release/hinoki-rank-experiment trials=1 seed=7 q=eq
./target/release/hinoki-rank-experiment trials=1 seed=8 q=unit
./target/release/hinoki-rank-experiment trials=1 seed=9 data_words=30720 m1_rank=1
./target/release/hinoki-rank-experiment trials=1 seed=10 data_words=20000 m1_rank=1
./target/release/hinoki-rank-experiment trials=1 seed=11 rates=4,7 slacks=12,11
./target/release/hinoki-rank-experiment trials=1 seed=12 slacks=none data_words=30000
./target/release/hinoki-rank-experiment trials=1 seed=13 packed_log=16 rates=6,7 \
    slacks=none second_fold_log=4 data_words=33427 m1_rank=1
```

Arguments are `key=value`: `packed_log rates slacks second_fold_log
data_words query_work` are the arguments of `Policy::new` (defaults are the
Recovery profile `beep-mask-pallas-compact:6-8~14-10`, `packed_log=15`,
`second_fold_log=3`, `query_work=18`, `data_words=30100`); `extras=a:b,...`
adds `a` level-0 and `b` level-1 random extra row openings. About 25 s per
trial on 4 cores (60 s with `m1_rank=1`, 90 s for the wide profile). Full
outputs are in `logs/` (the first `seed=1` run was not logged; its rerun is).

## Observed output (Recovery profile, `trials=6 seed=100`, first trial)

```
policy: packed_log=15 words=32768 data_words=30100 pads=2048 final_lanes=128 final_words=256 frame=[cf, 12, 04, 76, 03, 38]
layout: start=2668 first_block=2560 zero_words=512 filler_words=108 occupied_blocks=236
level0: lanes=16 rows=131072 queries=37 | level1: lanes=8 rows=65536 queries=28 | view_count=1136
check: build(pads, data) equals Layout::mask
proof: 42128 bytes, verified; 1164 disclosed field elements (1164 = view_count + 28 reconstructed lanes) all reproduced by the linear functionals; siblings [389, 290]
-- extras level0=0 level1=0 rows: functionals=1164 pad-rank=1126 kernel-dim=922 data-column-pivot(clear-view leak)=false
   view_count=1136 => dependent functionals among the view: 10 (pad-rank 1126 = view_count - 10)
   level 0: unopened leaves=131035 min d=16 histogram d->count [(16, 131035)]
            d=0 leaves: view-computable=0 BAD(witness-dependent)=0 []; opened rows all determined=true; unopened rows equal to another row on a kernel sample=0
   level 1: unopened leaves=65508 min d=7 histogram d->count [(7, 65508)]
            d=0 leaves: view-computable=0 BAD(witness-dependent)=0 []; opened rows all determined=true; unopened rows equal to another row on a kernel sample=0
...
SUMMARY (real view, no extras) over 6 trial(s): min d level0=16 level1=7; d=0 unopened leaves=0; BAD leaves=0
```

## Results

| Run | view_count | pad-rank | kernel dim | level 0 `d` (all unopened) | level 1 `d` (all unopened) | `d=0` / BAD |
|---|---:|---:|---:|---:|---:|---:|
| Recovery, A=30,100, 6 trials (seed 100) | 1136 | 1126 | 922 | 16 | 7 | 0 / 0 |
| same, seeds 1 and 2 | 1136 | 1126 | 922 | 16 | 7 | 0 / 0 |
| same, `q=eq`; `q=unit` | 1136 | 1126 | 922 | 16 | 7 | 0 / 0 |
| A=30,720 (no zero block) | 1136 | 1130 | 918 | 16 | 7 | 0 / 0 |
| A=20,000 | 1136 | 1047 | 1001 | 16 | 7 | 0 / 0 |
| `6-8`, default slack, A=30,000 (39/30 queries) | 1182 | 1171 | 877 | 16 | 7 | 0 / 0 |
| `4-7~12-11`, `packed_log=15` (56/32 queries) | 1464 | 1454 | 594 | 16 | 7 | 0 / 0 |
| wide `Policy::new(16,[6,7],18,4,33427,None)` | 1496 | 1373 | 675 | 16 | 15 | 0 / 0 |

In every run (16 openings, about 3.1 million unopened leaves classified):

- every unopened level-0 leaf has `d = 16` = all lanes, and every unopened
  level-1 leaf has `d = lanes - 1` (7, or 15 in the wide profile), which is
  the maximum, since the public final message fixes one combination of each
  level-1 row;
- no leaf with `d = 0`, hence no view-computable and no BAD leaf;
- no two unopened rows of a tree agree on a kernel sample, so every
  difference of two unopened rows also keeps at least one free dimension;
- the opened rows have `d = 0`, as they must;
- the data column is never a pivot: every dependency among the view
  functionals on the pad space also vanishes on the data direction.

The pad-rank deficit is explained exactly by public identities:
`view_count - pad-rank = 1 + Z + s`, where 1 is the final check
`<weights, final message> = claim`, `Z = (first_block - 2048) / final_lanes`
counts final-message words that are identically zero (the zero block), and
`s = 5` is the number of DEEP samples of the last fold, whose two
evaluations interpolate at the fold challenge to an evaluation of the public
final message. Check: 1+4+5 = 10, 1+0+5 = 6, 1+83+5 = 89, 1+5+5 = 11,
1+117+5 = 123. So after removing identities any verifier can check, the
BEEP view functionals are linearly independent on the pads in every sample.

Diagnostics (`m1_rank=1`): the map pads -> level-1 message has rank 2016 of
2048 words for A=30,100 (the 32 missing words are the folded zero block) and
2048 of 2048 for A=30,720; pads -> final message has rank 252 and 256 of 256.

## Margin (`seed=2`, Recovery profile)

| extra level-0 rows | extra level-1 rows | pad-rank | kernel dim | level 0 `d` | level 1 `d` | clear-view leak |
|---:|---:|---:|---:|---:|---:|---|
| 0 | 0 | 1126 | 922 | 16 | 7 | no |
| 40 | 0 | 1766 | 282 | 16 | 7 | no |
| 56 | 0 | 2022 | 26 | 16 | 7 | no |
| 57 | 0 | 2038 | 10 | 10 | 7 | no |
| 58 | 0 | 2048 | 0 | 0 | 0 | yes |
| 0 | 100 | 1826 | 222 | 16 | 7 | no |
| 0 | 131 | 2043 | 5 | 5 | 5 | no |
| 0 | 132 | 2048 | 0 | 0 | 0 | yes |

Each extra level-0 row costs 16 dimensions and each extra level-1 row 7,
with no early degeneration: `d = min(lanes or lanes-1, kernel dim)` for every
leaf. The margin is the kernel dimension, 922 field elements for Recovery
(57 more level-0 rows, or 131 more level-1 rows). The collapse is a cliff:
at kernel dimension 0 every leaf of both trees is determined by (view, D),
and at the same point the clear view itself has a pad-free combination that
depends on the data, so the salted protocol loses hiding there as well. With
no kernel left the public test cannot be run, and the program reports those
leaves as BAD by default.

## Round 2 (`mode=`, `src/experiment2.rs`)

Everything above is the first round (16 openings) and is unchanged. The
second round adds `src/experiment2.rs` (a child module of `experiment.rs`,
selected by any `mode=` argument), `summarize.py`, and one function in
`src/commitment_access.rs` that lists the multiproof sibling nodes with the
crate's own tree walk. No file under `crates/hinoki/src` or
`crates/hinoki/docs` was changed. The first-round code path (no `mode=`
argument) is untouched.

### What changed in the method

- The matrix `[V G | V iota(d')]` is assembled row by row: every disclosed
  element is written as an explicit vector over the 2^15 message words
  (pulled back through the folds with coefficients read off the crate's
  `bind_low`) and then restricted to the pads through the mixer list. This
  replaces the 2,049 calls of `disclose`.
- Elimination is forward only; kernel vectors come from back substitution.
  A Recovery transcript with 17 kernel samples takes about 15 s on one
  thread (round 1: about 25 s on four).
- Four data directions `d'_1..d'_4` (each with `<q, d'> = 0`) instead of
  one. `leak-dim` is the number of them that become pivots, i.e. the
  dimension of the clear-view leak seen on these directions. The test
  "is a `d = 0` row a function of the view alone" needs a same-view pair
  with different data, which exists as long as `leak-dim < 4`.
- Per sibling node of the Merkle multiproof (at most 746 for Recovery): `hid`
  if some leaf under it is hidden, `pub` if all its leaves are
  view-computable, `bad` otherwise. The sibling nodes' subtrees are exactly
  the unopened leaves, so classifying all unopened leaves (which the program
  still does, for both trees) covers every sibling node; restricting to them
  would not have removed any leaf.

Checks made on every transcript (the run aborts if one fails):

1. the real `prove` output is accepted by the real `verify`;
2. the first round's `disclose` reproduces all disclosed elements of the proof;
3. each explicit functional of the new path, applied to the real message,
   equals the corresponding element of the proof (1,164 values for Recovery);
4. every kernel sample, and the same-view data sample, leaves all disclosed
   elements unchanged under the first round's `disclose` (an independent
   code path; in the runs marked (a) below only kernel sample 0 and the data
   sample were checked this way);
5. opened rows do not move on any kernel sample.

What is exact and what is probabilistic:

- A row that is nonzero on a kernel sample has `d >= 1`: this is a
  certificate, not a probabilistic statement. More generally the printed
  rank is a certified lower bound on `d`. Rank 16 at level 0 is the number
  of lanes, so `d = 16` exactly. Rank `lanes - 1` at level 1 is the maximum
  allowed by the final-message relation.
- "rank 0 over 17 samples, so `d = 0`" and "view-computable (S)" are
  one-sided probabilistic verdicts (error about 2^-128 per row and sample).
- BAD (class B) is reported only with an exhibited pair: two (pads, data)
  inputs with the same disclosed elements and different values of the row.

### Commands (round 2)

Each log in `logs/r2_*.log` starts with the exact command that produced it.
`RAYON_NUM_THREADS=1` runs one thread per process so several processes can
run side by side.

```
cd crates/hinoki/formal/experiments/rank
cargo build --release
B=./target/release/hinoki-rank-experiment
# (1) positive controls for class B
RAYON_NUM_THREADS=1 $B mode=control seed=7 trials=3
$B mode=mixerstats seed=77 trials=20
# (2) q = 0 certificates
RAYON_NUM_THREADS=1 $B mode=scan q=zero seed=500 trials=24
RAYON_NUM_THREADS=1 $B mode=scan q=zero seed=501 trials=200          # stopped after 143 trials
# (3) many Recovery transcripts, three processes
RAYON_NUM_THREADS=1 $B mode=scan seed=2000 first=0   trials=200
RAYON_NUM_THREADS=1 $B mode=scan seed=2000 first=200 trials=200
RAYON_NUM_THREADS=1 $B mode=scan seed=2000 first=400 trials=200
python3 summarize.py logs/r2_scan_recovery_seed2000_part*.log
python3 summarize.py logs/r2_qzero_recovery_seed50*.log
RAYON_NUM_THREADS=1 $B trials=1 seed=1                               # round-1 path still runs
# (4) pair ranks, in-tree and cross-tree
RAYON_NUM_THREADS=1 $B mode=pairs seed=31 trials=2
RAYON_NUM_THREADS=1 $B mode=pairs seed=41 trials=2 packed_log=16 rates=6,7 slacks=none \
    second_fold_log=4 data_words=33427
# (5) small-data boundary
RAYON_NUM_THREADS=1 $B mode=scan seed=900 trials=2 \
    data_words=2560,2688,2800,2816,2817,2900,2944,2945,3000,3072,3073,3100,3200,3328,3500,4096
RAYON_NUM_THREADS=1 $B mode=scan seed=930 trials=1 samples=48 verbose=1 \
    data_words=2816,2944,3072,3200,3328
RAYON_NUM_THREADS=1 $B mode=scan seed=910 trials=1 slacks=none data_words=2816,2944,3072,3200
RAYON_NUM_THREADS=1 $B mode=scan seed=920 trials=1 rates=4,7 slacks=12,11 \
    data_words=2816,2944,3072,3584,4096,4608,5120
```

Arguments: `mode=scan|pairs|control|mixerstats`, the `Policy::new` arguments as before
(`data_words` may be a comma-separated list), `q=random|zero|eq`,
`trials`, `first` (first trial index, to split a seed over processes),
`seed`, `samples` (kernel samples, default lanes + 1 = 17), `pairs`
(sampled pairs per category, default 20,000), `verbose=1`.

The three `seed=2000` processes ran to completion (600 transcripts, 07:21
to 08:33 UTC, 72 minutes). The `q=zero seed=501` run shared the fourth core
with the smaller runs and was stopped by hand after 143 complete trials, so
its log has no `TOTAL` lines; `summarize.py` counts a trial only if its
three output lines are complete, and its outputs are saved as
`logs/r2_summary_*.txt`. The machine has 4 cores; for about the first 20 minutes it
was shared with an unrelated Mathlib build, during which a trial took 30
to 45 s per process, afterwards 15 to 28 s with four processes side by
side.

Not reproducible bit for bit: as in round 1 the level-1 salt seed comes from
the system generator inside `prove`, so the level-1 challenges and positions
differ between runs with the same `seed=`.

### Results (round 2)

All rows are the Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`
unless stated. "L0 `d`" and "L1 `d`" are the kernel rank of every unopened
leaf; a single number means every unopened leaf of that tree had it.

| Run (log) | transcripts | pad-rank | leak-dim | L0 `d` | L1 `d` | S leaves | B leaves | sibling nodes pub / bad |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| scan, random `q` (`r2_scan_recovery_seed2000_part{0,1,2}.log`) | 600 | 1126 | 0 | 16 | 7 (4 leaves with 6) | 0 | 0 | 0 / 0 |
| scan, `q = 0` (`r2_qzero_recovery_seed500.log` (a), `..seed501.log`) | 167 | 1126 | 0 | 16 (8 leaves with 15) | 7 (3 leaves with 6) | 0 | 0 | 0 / 0 |
| pairs (`r2_pairs_recovery_seed31.log`) | 2 | 1126 | 0 | 16 | 7 | 0 | 0 | 0 / 0 |
| pairs, wide `Policy::new(16,[6,7],18,4,33427,None)` (`r2_pairs_wide_seed41.log`) | 2 | 1373 | 0 | 16 | 15 (1 leaf with 14) | 0 | 0 | 0 / 0 |
| control A, artificial mixer (`r2_control_seed7.log`) | 3 | 1126 | 0 | 16, constructed row 0 | 7 | 0 | 1 per trial (constructed) | 0 / 0 |
| control B, artificial mixer, what-if | 3 | 1126 | 0 | 16, constructed row 0 | 7 | 0 | 1 per trial (constructed) | 0 / 1 |
| control C, artificial mixer, what-if | 3 | 1125 | 1 | 16 | 7, constructed row 0 | 0 | 1 per trial (constructed) | 0 / 0 |
| small data, 16 values of `data_words`, see (5) | 32 | 891..922 | 0 | 15 or 16 | 0, 3, 6, 7 | all of level 1 when `d = 0` | 0 | all of level 1 when `d = 0` / 0 |

(a) produced by a build that checked only kernel sample 0 and the data
sample with `disclose` (check 4); `r2_scan_recovery_seed2000_part*.log` too.
The printed numbers do not depend on that check.

Scan totals (`python3 summarize.py logs/r2_scan_recovery_seed2000_part*.log`),
600 honestly generated Recovery-geometry openings with fresh random mixer
seed, pads, data, weights and Fiat-Shamir challenges:

- pad-rank 1126 and `leak-dim` 0 in all 600;
- 78,621,000 unopened level-0 leaves, all with rank 16;
- 39,304,800 unopened level-1 leaves, all with rank 7 except 4 leaves with rank 6.
  These lie in the 4 transcripts that opened a level-0 position below 16,
  as predicted (an opened level-0 row below 16 gives one more public
  relation on level-1 row 0 or 1; the probability is
  1 - (1 - 16/131072)^37 = 0.45% per proof);
- no `d = 0` leaf, hence no class-S and no class-B leaf;
- 242,383 + 173,448 sibling nodes (22,198 + 16,792 of them single leaves), all `hid`;
  at most 428 (level 0) and 306 (level 1) sibling digests in a proof.

Zero bad transcripts in 600 gives a one-sided 95% upper confidence bound of
1 - 0.05^(1/600) = 0.0050 on the probability that a transcript of this
profile has a class-B (or any `d = 0`) leaf. Pooled with the 167 `q = 0`
transcripts and the 2 pair-rank transcripts (769): 0.0039.

One `q = 0` transcript (`r2_qzero_recovery_seed501.log`, trial 118) has 8
level-0 leaves with rank 15 instead of 16. It is the only transcript of the
769 that opened level-1 position 1. A plausible reading, not checked row by
row because the run was not verbose and cannot be replayed bit for bit: the
opened level-1 row 1 fixes the fold of the level-0 rows of one coset of 8
positions below 16, the same family of message-space identities as the
level-0-below-16 effect, read in the other direction (the one transcript
that opened level-1 position 2 shows no drop, which fits this reading).
The leaves stay hidden with 15 free dimensions.

### (1) Positive control for the class-B branch

Until this round the BAD branch had never fired. `mode=control` builds
artificial mixers (in the harness only) under which a chosen unopened row
is class B by construction, proves that with the crate's direct row
evaluation, and then checks what the classifier says.

Construction. Let `c` be the coefficient vector of the 16 lane functionals
of row `x` (their supports are the 16 residue classes of the word index
mod 16). Every occupied word takes a random pad of its own residue class
and a random nonzero scale; for each pad `j`, the scale of the last word
on it is then solved so that `c[j] + sum scale(pos) c[pos] = 0`. All 2,048
equations are met, so every lane of row `x` vanishes on the pad image:
row `x` of `G r + iota(D)` equals row `x` of `iota(D)`. This mixer is not a
possible output of `Layout::visit`: pads repeat within a final lane (236
words per final lane, 112 admissible pads) and the scales are chosen as a
function of `x`.

- **Control A (real proof).** `x` is a random level-0 row at or above the
  systematic prefix (2,048). The mixer depends only on `x`, so the message
  `G_A r + iota(D)` is committed and opened by the real `prove`, accepted by
  the real `verify` (with `q = 0`, so the statement does not depend on the
  mixer), and `x` is checked to be unopened.
  Ground truth: `Code::evaluate_rows` gives zero for row `x` on all 2,048
  pad columns `G_A e_j`, and a nonzero row on `iota(d')`.
- **Control B (what-if).** `y` is an opened level-0 row of the proof of
  control A and `x = y ^ 1` its unopened Merkle neighbour, so the digest of
  `x` is itself a sibling digest of the multiproof. The mixer is rebuilt
  with `c = c_x + c_y`: rows `x` and `y` agree on the pad image, so
  `row_x = row_y (a view value) + psi(D)`. This is the realistic shape of
  class B (`Lambda != 0`). The view functionals are those of proof A; only
  `G` is replaced, which is all the classifier takes as input.
  Ground truth: rows `x` and `y` agree on all 2,048 pad columns and differ
  on `iota(d')`.
- **Control C (what-if).** The same as A for a level-1 row. Its lane
  functionals depend on the four level-0 fold challenges, so the mixer can
  only be built after the proof exists.

Result, 3 trials (`logs/r2_control_seed7.log`):

| control | level | pad-rank | leak-dim | ground truth | classifier | sibling nodes |
|---|---:|---:|---:|---|---|---|
| A (real proof) | 0 | 1126 | 0 | row pad-free, moves with data | exactly row `x`: rank 0, BAD; all other 131,034 leaves rank 16; level 1 all rank 7 | all `hid`; the node over `x` is `hid` with a BAD leaf |
| B (what-if) | 0 | 1126 | 0 | `row_x - row_y` pad-free, moves with data | exactly row `x`: rank 0, BAD | the single-leaf node `x` is the only `bad` node |
| C (what-if) | 1 | 1125 | 1 | row pad-free, moves with data | exactly row `x`: rank 0, BAD; all other 65,507 leaves rank 7 | the node over `x` is `hid` with a BAD leaf |

All nine controls pass (`CONTROL A/B/C PASS` in the log), with the same
numbers in all three trials. In control B the row `x = y ^ 1` shares with
`y` every basis weight of even coefficient index, so `c_x + c_y` vanishes on
half of the words; the construction puts the remaining words on pads that
carry a coefficient.

What the control does and does not establish. It shows the classifier
reports class B when class B is present, at both levels, for `Lambda = 0`
and `Lambda != 0`, and that the node classification reports a `bad` node
when the bad leaf is a single-leaf sibling. It also shows that the other
131,034 (65,507) unopened leaves are still reported hidden with full rank
in the same run, so the verdict is specific to the constructed row. It does
not show that class B can occur for a mixer produced by `Layout::visit`.
Controls A and B are instances where the clear view has no leak on the four
sampled data directions (`leak-dim=0`, so leaf salts would hide row `x`)
while an unopened row is a function of (view, data) that changes with the
data: the row condition is a separate hypothesis from clear-view
leak-freeness. In control C the view itself leaks one dimension
(`leak-dim=1`), as it must: a pad-free level-1 row makes the public
final-message evaluation at that row pad-free.

### Pad-free rows cannot come from the crate's mixer (`mode=mixerstats`)

Controls A and C make a row pad-free. For the mixer that `Layout::visit`
really produces this is excluded by a count
(`logs/r2_mixerstats_seed77.log`, 20 mixer seeds, Recovery layout). The
coefficient of pad `j` in lane `l` of a row is
`[j in residue l] w[j] + sum scale(pos) w[pos]` over the words `pos` of
residue `l` that use pad `j`. If `j` is outside the residue and exactly one
word of the residue uses it, the coefficient is one nonzero scale times one
weight. Measured: for each of the 16 level-0 residues between 702 and 807
of the 1,920 outside pads have exactly one user, and for each of the 8
level-1 residues between 467 and 562 of 1,792. So, for these 20 mixers, no
lane of any row whose weights are all nonzero is pad-free. The weights of a
level-0 row at or above 2,048 (level-1 row at or above 256) are all nonzero
(checked on 500 random rows per mixer; in general because the row index is
outside the subspaces on which the basis polynomials vanish; at level 1 it
also needs the fold challenges to differ from 0 and 1).

This rules out only the `Lambda = 0` form of class B. The form of control
B, a row that agrees on the pad image with a combination of view
functionals, is not touched by this count and is the open case.

### (2) `q = 0` certificates (synthesis L8)

In `trace`, the packed weights enter the functionals only through
`batch_interleaved`, as `gamma_0 * extend(q)`; all later weight updates are
linear. So for fixed combinatorial data Pi (layout, pad selection, opened
positions) and any fixed `q`, setting `gamma_0 = 0` in the matrix for `q`
gives the matrix for `q = 0`. A transcript proved with `q = 0` therefore
gives, for its own Pi, a certificate that is valid for every `q`:

- 167 transcripts with `q = 0` (`logs/r2_qzero_recovery_seed500.log`, 24, and
  `logs/r2_qzero_recovery_seed501.log`, 143);
- in each: pad-rank 1126 = 1164 - 38, the same as for random `q`;
- in each: every unopened leaf of both trees is nonzero on a kernel vector
  (rank 16 for all level-0 leaves and 7 for all level-1 leaves, except the
  8 + 3 leaves with rank 15 or 6 described above). For the 143 transcripts
  of `seed501` every kernel vector was verified with `disclose`; for the 24
  of `seed500` only the first one was.

Reading: for the Pi of each of these transcripts and for every `q`, the
polynomial (in the challenges and mixer scales) whose vanishing means
"leaf x is not hidden" is not the zero polynomial, for every unopened leaf
of both trees, provided the view rank cannot exceed 1,126 for that Pi. That
proviso is the list of 38 identities (28 reconstructed lanes, the claim
relation, 4 zero final words, 5 last-fold DEEP samples); it is argued on
paper and is consistent with every rank computed here, but it is not
verified by this program as an identity. The Schwartz-Zippel step and its
degree bound (synthesis L8, about 2^19.8) are also paper only. The
certificate says nothing about a Pi that was not sampled.

### (4) Pair ranks

`pr_{x,y} = rank((R_x - R_y) G | ker V G)` over 17 kernel samples.

| profile | pairs | result |
|---|---|---|
| Recovery, level 0 (2 transcripts) | 20,000 random; 5,321 of the form `(x, x ^ 2^b)`; all 4,560 below row 96 | pair rank 16 in every pair |
| Recovery, level 1 | 20,000 random; 5,008 `(x, x ^ 2^b)`; all 4,560 below row 96 | pair rank 7 in every pair |
| wide (16/16 lanes), level 0 (2 transcripts) | 20,000 random; 5,634 `(x, x ^ 2^b)`; all pairs below row 96 | 16 in every pair |
| wide, level 1 | 20,000 random; 4,695 `(x, x ^ 2^b)`; all 4,560 below row 96 | 15 in every pair |
| wide, cross-tree (level-0 row, level-1 row) | 20,000 random; 5,001 each of `(x, x mod n1)`, `(x, x >> 1)`, `(x, x >> 3)` | 16 in every pair |
| default slack, `data_words=3200` (level-1 `d = 1`, see (5)), level 1 | 20,000 random; 5,008 `(x, x ^ 2^b)`; 4,560 below row 96 | 1 in every pair |

Counts are per transcript. The observed pair rank equals the rank of a
single row (16, `lanes - 1`, or 1): no sampled pair of rows is more
correlated on the kernel than its two members are individually constrained.
In every one of these transcripts no two hidden rows agree on kernel sample
0, also lane by lane, and for the wide profile also across the two trees.

Sample size: 8.6e9 level-0 pairs exist per transcript; about 3e4 were
measured in each of 2 transcripts, with three families of structured pairs.
This is an estimate of the typical pair rank, not a minimum over pairs.

For all pairs at once the program can only certify `pr >= 1`: no two hidden
rows agree on kernel sample 0 (and no two agree in any single lane), in the
union of both trees for the equal-lane profile. The exact pair rank is
measured on the sampled pairs only.

### (5) Small data

`B` = occupied 128-word blocks = `ceil(data_words / 128)`. Two trials per
value (`logs/r2_sweep_small_data_seed900.log`), all trials agree:

| `B` | `data_words` run | pad-rank | level-1 message free dim. | L0 `d` | L1 `d` | level-1 leaves |
|---:|---|---:|---:|---:|---:|---|
| 20 | 2560 | 891 | | 15 | 0 | all view-computable (S), all sibling nodes `pub` |
| 21 | 2688 | 899 | | 15 | 0 | all S |
| 22 | 2800, 2816 | 907 | 0 | 15 | 0 | all S |
| 23 | 2817, 2900, 2944 | 912 | 3 | 16 | 3 | all hidden |
| 24 | 2945, 3000, 3072 | 914 | 9 | 16 | 6 | all hidden |
| 25 | 3073, 3100, 3200 | 915 | 16 | 16 | 7 | all hidden |
| 26 | 3328 | 916 | 23 | 16 | 7 | all hidden |
| 28, 32 | 3500, 4096 | 918, 922 | | 16 | 7 | all hidden |

"Level-1 message free dim." is the rank of the level-1 message over 48
kernel samples (`logs/r2_sweep_m1_dimension_seed930.log`): the dimension of
the set of level-1 messages compatible with (view, data).

Only the number of occupied blocks matters (2816 vs 2817, 2944 vs 2945,
3072 vs 3073). For `B <= 22` the whole level-1 message is determined by the
proof: all 65,508 unopened level-1 leaves are class S and every level-1
sibling node is `pub`. This also exercises the class-S branch on 0.5 million
leaves; no leaf was BAD. The transition takes two blocks, `d = 3` at
`B = 23` and `d = 6` at `B = 24`. `d = 6` occurs although the level-1
message has 9 free dimensions, so `d` is not `min(lanes - 1, free
dimension)`; the reason was not worked out.

Other profiles at `packed_log=15`, one or two trials per value
(`logs/r2_sweep_small_data_default_slack_seed910.log`,
`r2_sweep_boundary_default_slack_seed911.log`,
`r2_sweep_small_data_4-7_12-11_seed920.log`,
`r2_sweep_boundary_4-7_12-11_seed921.log`):

| profile | `B` with all level-1 leaves S | transition (`B`: free dim., L1 `d`) | generic from |
|---|---|---|---|
| Recovery slack `6-8~14-10` (37/28 queries) | `<= 22` | 23: 3, 3; 24: 9, 6 | 25 |
| default slack `6-8` (39/30 queries) | `<= 24` | 25: 1, **1**; 26: 7, 6 | 27 |
| `4-7~12-11` (56/32 queries) | `<= 29` | 30: 4, 4 | 31 |

`Policy::new(15,[6,8],18,3,3200,None)` is accepted and leaves exactly one
free field element in the whole level-1 message: every unopened level-1
leaf has `d = 1` (3 transcripts), and every sampled pair of level-1 leaves
has pair rank 1 (`logs/r2_pairs_default_slack_data3200_seed912.log`). Given
the view and the data, all 65,506 unopened level-1 leaves are then functions
of one unknown element of GF(2^128). This is the worst case that still
counts as "hidden" (128 bits per leaf, and 128 bits for the whole tree
jointly). It is 400 words above the last all-S value, and nothing in
`Policy::new` distinguishes these cases.

None of these small values is the Recovery `data_words` (stand-in 30,100,
236 blocks), which is far from the boundary.

## What this does and does not show (both rounds)

Shows, for each sampled (mixer seed, pads, data, challenges, positions):
given the complete non-hash view and the whole data vector, every unopened
leaf of both trees is uniform on an affine space of F-dimension 16 (level
0) or 7 (level 1), assuming uniform pads. The exceptions are message-space
identities tied to small opened positions: one level-1 leaf with 6 in each
of the 7 round-2 transcripts that opened a level-0 position below 16, and 8
level-0 leaves with 15 in the one transcript that opened level-1 position 1. The dangerous
case, a leaf determined by (view, witness) but not by the view (class B),
did not occur in any honest transcript: 769 Recovery-geometry
openings in round 2, 16 openings in round 1, plus the small-data and wide
runs. The classifier does report class B on instances constructed to
contain it (9 of 9 controls), so "zero found" is not an artefact of a dead
branch.

Does not show:

- **A usable bound on beta.** Zero bad transcripts in N bounds the
  bad-transcript probability by about 3/N at 95% confidence
  (0.39% for N = 769). A zero-knowledge statement needs a
  bound like 2^-80. Sampling cannot separate 2^-10 from 2^-100, and events
  that are known to exist at about 2^-80 (class-S leaves from position
  clusters) were not and could not be sampled. A proof still needs a rank
  argument over pad selection and positions.
- **That class B cannot occur for the real mixer.** The controls show it
  can occur, with a leak-free clear view, for a mixer chosen for that
  purpose. The count in `mode=mixerstats` excludes only the pad-free form.
- **The minimum pair rank.** Pair ranks are exact on about 3e4 sampled pairs
  per transcript in a few transcripts; for all pairs only "no two hidden
  rows agree on a kernel sample" is checked.
- **Anything about the real Recovery `data_words`** (not in this
  repository; 30,100 was scanned, 20,000 / 30,000 / 30,720 were run in
  round 1) beyond the observation that, for the three profiles swept, the
  outcome depends on the number of occupied blocks only below about 31
  blocks. Policies exist, and are accepted by `Policy::new`, in which every
  unopened level-1 leaf is public (small data) or has exactly one free
  field element.
- **The `q = 0` certificates as theorems.** They rest on two paper steps
  (the rank upper bound by identities, and Schwartz-Zippel with the degree
  bound) that this program does not check.
- Anything about the hash layer (random-oracle reduction, query-bounded
  only), about pads being a BLAKE2Xs expansion of a 256-bit seed, about the
  lowmem/device prover paths, or about zero knowledge of the salted
  protocol (`docs/protocol.md` section 10), which the unsalted question
  inherits.

## Round 3 (`mode=r3-*`, `src/experiment3.rs`)

Purpose: evidence for or against the combinatorial condition Hall(omega) of
`formal/notes/beta-research.md` ("row condition": no unopened Merkle row is
class B), which rounds 1 and 2 could only sample at honest transcripts.
Nothing under `crates/hinoki/src` or `docs` was changed. Changes to the
harness: `src/experiment3.rs` (new, a child module of `experiment2.rs`),
two lines of dispatch in `experiment2.rs`, a challenge recorder in `trace`
(`experiment.rs`, six `log_challenges` calls; inactive unless switched on),
`summarize3.py`, `r3_probabilities.py`, and the three battery scripts
`r3_battery_part{1,2,3}.sh` (their completion markers point into a scratch
directory). Rounds 1 and 2 code paths are otherwise untouched.

### Method

- **Synthetic plan.** `synth` builds the list of view functionals from
  inputs: all verifier challenges, both position sets, the pad selection
  and the scales. It is a transcription of the weight updates of `trace`
  (same calls: `interleaved_evaluation_weights`, `batch_interleaved`,
  `bind_low`, `batch_weights`, `NovelBasis::at`). Field, basis, layout,
  code parameters and query counts are the crate's.
  `mode=r3-validate` runs the real `prove`/`verify`/`trace`, records every
  challenge `trace` draws, replays them through `synth` and asserts that
  the plan (binding rows, DEEP rows, weight vectors, fold points, pins,
  positions) is identical to the traced one (3 proofs, `q` random and
  `q = 0`: `logs/r3_validate_seed3001.log`).
- **Per-instance analysis** (`mode=r3-inst`): as in round 2 (matrix
  `[V G | V iota(d')]`, 17 kernel samples, class of every row of both
  trees), plus: pads on which all kernel vectors vanish ("pinned given the
  data", the largest tight set I* of beta-research Theorem C) and those
  that stay fixed on same-view pairs with different data ("pinned in the
  clear"); `extra deficit` = (rows - 38 generic identities) - pad-rank;
  `min a'` = pad-rank + smallest `d` over unopened rows. An unopened row
  with `a' >= b_up = rows - 37` at *any* specialisation of challenges and
  scales is generically hidden, given the paper bound "generic view
  pad-rank <= b_up - 1".
- `q = 0` by default: then all functionals are scale-free, which is the
  model `T_0` of beta-research; `q=random` was run as a control.
- **Inputs.** `pi=` pad selection (`real` = the crate's mixer; all others
  are sampled in the harness and checked against both mixer rules):
  `uniform`, `fewpads:C` (all words draw from the first C pad blocks),
  `blocks:C`, `collide` (one pad per occupied block wherever the rules
  allow), `lane:M`, `l1lane`, `notlane:M`, `into:B:N` (the first N occupied
  blocks draw from pad block B), `below:P:N` (from the pads below P).
  `pos0=`, `pos1=` positions (`a-b*k` = k random positions in [a, b),
  `x.y.z` explicit, `+` joins), `fill0=`, `fill1=` range for the rest.
  `fold0=`, `fold1=` one character per fold (`0`, `1`, `b` random boolean,
  `r` random); `deep=rand|dom|zero|one`; `gamma=rand|g0one|unit`;
  `scales=rand` or a transversal rule (scales zero outside it).
- **Transversals** (`mode=r3-trans`, `q = 0`): rank of the view restricted
  to a partial transversal Sigma of the pad clusters (no scales at all).
  `exchangepad` / `exchange` construct a transversal basis: start from a
  nonsingular minor of `V G` at random scales and replace each column by a
  single coordinate of its cluster, keeping the minor nonzero (possible by
  multilinearity; inverse kept by rank-one updates); the result is then
  checked by an independent elimination. For sampled unopened rows each
  lane functional is reduced modulo the view on Sigma: `D` independent on
  Sigma, `E` nonzero on a cluster not met by Sigma (so Sigma plus one
  coordinate is a transversal of rank dim + 1: a scale-free certificate of
  "generically hidden"), `I` in the span of the view (identity, class S for
  all scales), `X` neither. Coordinates outside Sigma are compressed to
  four random combinations (error 2^-128 per test).
- **Evaluation matrices** (`mode=r3-eval`), **low-row S events**
  (`mode=r3-sfamily`): exact small computations, see below.

### Commands

```
cd crates/hinoki/formal/experiments/rank
cargo build --release
B=./target/release/hinoki-rank-experiment
$B mode=r3-validate seed=3001 trials=2; $B mode=r3-validate seed=3002 trials=1 q=zero
$B mode=r3-eval seed=1 trials=400
$B mode=r3-sfamily rlog=5 maxo=3 show=30
./r3_battery_part1.sh    # baseline and one-level boolean scans (see note)
./r3_battery_part2.sh    # specialisations, adversarial positions and pads
./r3_battery_part3.sh    # boolean folds with low positions, transversals
$B mode=r3-inst seed=3560 pos1=2 'pos0=16-32*7'      # one instance; see logs for the rest
python3 summarize3.py logs/r3_baseline_q*.log logs/r3_spec_*.log logs/r3_adv_*.log > logs/r3_summary.txt
python3 r3_probabilities.py > logs/r3_probabilities.txt
```

Every log starts each run with its exact arguments (`# args:`). Part 1 was
stopped by hand during its `fold1=bbb` scan (7 of 30 instances done; the
machine was shared with another job) and part 2 is the rest with smaller
counts. About 4 s per instance on 4 free cores, 10 to 20 s when shared;
20 to 150 s per transversal rule. Synthetic instances are reproducible from
`seed=` (no system randomness on this path).

### Results

All numbers are for the Recovery stand-in
`Policy::new(15,[6,8],18,3,30100,Some([14,10]))`: 1,164 functionals, 38
generic identities, `b_up = 1127`. One line per configuration is in
`logs/r3_summary.txt`.

**(iv) Baseline and identity count.** 40 synthetic instances with random
pad selection, positions and challenges (`q = 0`) and 10 with random `q`:
pad-rank 1126, no pinned pad, `d = 16` / `7` for all 5.2 + 2.6 million and
1.3 + 0.66 million unopened rows (`r3_baseline_*.log`). The pad-rank
equals rows - 38 whenever no opened position is "low". It is smaller by
further *identities* (never by a clear-view leak; `leak-dim = 0`) in these
cases, each reproduced and explained:

| event | extra identities | probability |
|---|---|---|
| level-1 row j in {0, 1} opened and a level-0 position in [8j, 8j+8) | 1 per such position | 2^-20.0 each |
| both level-1 rows 2, 3 opened and a level-0 position in [16, 32) (in general: a whole coset [2^t, 2^(t+1)) of level-1 rows and a level-0 position in [8 2^t, 16 2^t)) | 1 per position | about 2^-30 for t = 1 |
| all 8 level-0 positions of an aligned octet {8c, .., 8c+7} | 1 | at most 2^-81.5 |
| many level-1 positions below 32 (the zero blocks 16..19 leave 28 coefficients per lane there) | 14 seen (37 together with 37 level-0 positions below 64) | below 2^-300 |

Reason for the first two: the fold of level-0 row p reads the level-1
message with block weights `X_(8k)(p)`, a level-1 row p1 with `X_k(p1)`,
and `X_(8k)(8 p1 + i) = X_k(p1)` for all k exactly when p1 is 0 or 1
(`r3_eval`, E8); for a coset the span of the opened rows contains the
"doubled" vectors. Reason for the octet: the 8 folds of an octet read 8
lane-combinations of the level-1 message, one combination of which is the
public final message. So the statement of rounds 1 and 2 "pad-rank =
view_count - (1 + Z + s)" holds outside these events, and a count `b_up`
that uses only the 38 generic identities is wrong with probability about
2^-19 (rows stay hidden there; only the bookkeeping changes). The first
row of the table is item (e) of `attempt-linear-algebra.md` 3.2 and is
counted by `b_up(omega)` in beta-research; the second is the family of
`review-attack.md` 2.1; the octet and low-level-1 rows are not in the
earlier lists. A `b_up` that misses identities is too large, which makes
Hall harder to satisfy, never easier; the cases where that changes a
verdict (uncounted identities >= `d` of some unopened row) need about as
many low positions as the class-S events below.
Related exceptional rows that stay hidden: 7 opened positions of an
aligned level-0 octet leave the eighth row with `d = 15` (probability at
most 2^-66.4); k opened positions in {0..7} leave level-1 row 0 with
`d = 7 - k`.

**(i) Specialised challenges** (`r3_spec_*.log`).

| specialisation (random scales unless stated) | instances | pad-rank | smallest `a'` over all unopened rows | verdict |
|---|---:|---:|---:|---|
| level-0 fold point boolean (`fold0=bbbb`) | 30 | 1126 | 1133 | full rank, every row certified |
| level-1 fold point boolean (`fold1=bbb`) | 7 | 1126 | 1133 | same |
| all 7 fold points boolean (`fold0=bbbb fold1=bbb`) | 24 | 1126 | 1131 | full rank, every row certified |
| same, fixed points 1111/111 and 0000/000, leading batching scalars 1 (`gamma=g0one`) | 2 | 1126 | 1132 | certified |
| same, DEEP points in the evaluation domain (`deep=dom`) | 2 | 1126 | 1132 | certified |
| same, `q` random | 2 | 1126 | 1132 | certified |
| same, all batching scalars (1, 0, .., 0) (`gamma=unit`) | 2 | 1113 | 1118 | fails (the 14 fold-coefficient rows degenerate) |
| same, all DEEP points 0 or all 1 | 4 | 1064..1070 | 1066 | fails |
| scales 0 except one random mixed word per pad (`scales=mixrand`), generic folds | 1 | 1126 | 1133 | certified |
| scales 0 except a word of level-0 lane 15 per pad where one exists (`l0lane:15`), generic folds | 1 | 1126 | 1133 | certified |
| all scales 0 (`scales=pads`) | 2 | 731 | 731 | fails |
| scales 0 except one final lane; except the lowest / highest mixed word per pad | 6 | 731..983 | | fails |
| `scales=mixrand` or `l0lane:15` with all folds boolean | 2 | 861, 1053 | 861 | fails |

With all fold points boolean the final message is 256 single words, so
252 pads are pinned given the data (16 or 17 of them in the clear); the
rank is unchanged. Boolean folds are not robust to low positions
(`r3_spec_boolean_low_positions_seed3700.log`): with 4 or 5 opened
positions in {0..7} (probability 2^-41 and 2^-54) the specialised rank
drops to 1117..1124 and level-1 row 0 is no longer certified at the
points 1111/111 or 0000/000 (smallest `a'` 1119..1126), although it is
hidden at generic folds (`d = 3`, `2`); with at most 2 such positions, or
level-0 position 0, or level-1 position 0 or 1 alone, every row is
certified. Boolean folds are not robust to an adversarial pad selection
either (`pi=collide`: 966 at boolean folds, 1126 at generic folds).

**Transversals** (`logs/r3_trans_seed3800.log`, 4 instances and 3
adversarial ones).

- rank of the view on the pads alone: 731; on one final lane: 252 (as
  proved in beta-research, Proposition F); on a random mixed word per pad:
  1110; greedy in pad order, pad first: 1126 at generic folds (2 of 2), but
  only 1023 and 1033 at boolean folds.
- `exchangepad` finds a transversal basis (rank 1126 on 1126 coordinates,
  about 664 pads and 462 mixed words) in all 7 instances, including both
  boolean-fold instances, 6 and 7 opened positions in {0..7}, and
  `pi=collide`. On it, every sampled unopened row is certified by the
  one-step extension (264 + 264 rows per instance: the 64 lowest and 200
  random per tree), and the one class-S row (level-1 row 0 with 7 opened
  positions in {0..7}) is reported as an identity on all 8 lanes.
- At boolean folds the transversal basis has the block shape one expects:
  about 37 to 43 pads and 0 to 12 mixed words in each of the 15 level-0
  lanes that the fold drops, and 65 pads + 458 mixed words in the selected
  lane.

**(ii) Evaluation submatrices of the novel basis**
(`logs/r3_eval_seed1.log`; M[p, j] = X_j(p), points are `F::from_bits(p)`).

- `X_j(p) = 0` iff `p < 2^msb(j)` (exhaustive below 512); `X_j(p)` depends
  on `p >> tz(j)` only.
- Prefix `[0, n)`: nonsingular for any n distinct points (2,000 trials over
  five point families, including low and clustered points).
- Shifted aligned window `k0 + [0, n)`, `k0` a multiple of `2^b >= n`:
  rank = number of points `p >= 2^msb(k0)` (2,000 of 2,000).
- Stride set `o + 2^c [0, n)`, `o < 2^c`: rank = min(n, number of distinct
  classes `p >> c` among the points with `X_o(p) != 0`) (2,000 of 2,000).
- All 2 x 2 minors with indices below 16 and points below 32: singular iff
  a zero line or equal classes `p >> c` (c = trailing zeros of the indices
  after removing common bits): 15,147 of 59,520, rule exact.
- Arbitrary index sets: no closed rule. For random points the rank equals
  the term rank of the zero staircase in 400 of 400 trials (395 full),
  for points above 2^11 or with distinct `p >> 11` it is full in 800 of
  800; for points in one coset of 64 or in pairs `p, p^1` it is usually
  deficient.
- The layout's own non-prefix set `[0,16) + [20,32)` (a level-1 lane below
  block 32, zero blocks removed) with 28 of the 32 points below 32:
  singular iff a point of [4, 16) is missing (400 of 400).

**(iii) Adversarial search** (`r3_adv_*.log`, `r3_sfamily_rlog5.log`).

Positions, real pad selection (43 configurations): no class-B row. Class S
occurs exactly in these cases (each reproduced; `S` = the row is in the
span of the view functionals, checked on a transversal basis for one):

| cheapest class-S events | probability |
|---|---|
| level-1 row 0 unopened, 7 of the level-0 positions {0..7} opened | 2^-80.41 |
| level-1 row 1 unopened, 7 of {8..15} opened | 2^-80.41 |
| one of level-1 rows 2, 3 opened, the other not, 7 of the level-0 positions [16, 32) opened (two events) | 2^-81.12 each |
| total of the four | 2^-78.72 |

The first two are the aliasing events of `attempt-linear-algebra.md` 3.5,
the third is the family found in `review-attack.md` 2.1; what is added
here is the enumeration and the probabilities. `mode=r3-sfamily` enumerates, for every
unopened level-1 row below 32 and every set of at most 3 opened level-1
rows below 32, the level-0 positions below 256 whose fold gives a relation
on that row: the four events above are the only minimal ones with
probability above 2^-95 (the next: three opened rows of the coset {4..7}
and 7 level-0 positions of [32, 64), 2^-95.3 each;
`logs/r3_sfamily_rlog5_all.log`). Its
scope is that mechanism only. Level-0 rows never reached `d = 0` under any
position set (minimum 15, except in the class-B constructions below).

Pad selections (all satisfy both mixer rules):

| pad selection | result |
|---|---|
| `fewpads:8`, `fewpads:4` (all 30,208 words mixed with 1,024 or 512 pads), `blocks:1`, `blocks:2`, `collide` (455 pads in use, clusters of 127), `lane:16`, `l1lane`, `lane:2`, `notlane:16` | pad-rank 1126, `d = 16` / `7` everywhere |
| `fewpads:3`, `fewpads:2` | collapse *with* a clear-view leak (`leak-dim` 4, pad-rank 1091 / 971, every level-1 row determined) |
| `into:5:127` (127 blocks draw from pad block 5) | 128 pads pinned given the data, no row affected |
| `into:0:127` | level-1 row 0 and level-0 rows 0..7 are **class B**, no clear-view leak (`into:0:126`: `d = 1`, hidden) |
| 6 of {0..7} opened + `into:0:31` | class B (level-1 row 0 and the two unopened level-0 rows below 8); with 30 blocks hidden |
| 5 of {0..7} + `into:0:47` | class B; with 46 hidden |
| 7 of {0..7} + `into:0:15` | the unopened level-0 row below 8 is class B (level-1 row 0 is S); with 14 hidden |
| level-1 row 0 opened + `below:16:15` | level-0 row 0 is class B; with 14 hidden |
| 31 of the level-0 positions [0, 32) + `below:512:15` | the unopened level-0 row below 32 is class B; with 14 hidden |

The first two class-B designs are the ones predicted in beta-research
section 5 (there with estimates 2^-64000 and below 2^-15000); here they are
confirmed by computation with exact thresholds, and the last four are
cheaper variants (a level-0 row instead of a level-1 row).
So class B exists for admissible pad selections, at both tree levels, with
a leak-free clear view (the salts would hide it). The cheapest
configuration found is the last one: probability about 2^-4151
(`logs/r3_probabilities.txt`; 2^-369 for the positions, 2^-256 per block,
15 blocks out of 236). The others: 2^-7683, 2^-13352, 2^-15810, 2^-64789.
Every class-B instance has the shape of beta-research Theorem C: a set of
low pads pinned given the data but not in the clear, and an unopened row
supported on them.

### What round 3 does and does not show

Shows (computed, for the instances listed):

- Hall(omega) held in every instance except the constructed class-B ones:
  every unopened row was hidden or an identity, including under position
  sets and pad selections chosen to break it.
- Specialising all seven fold points to boolean values keeps the full view
  rank and certifies every unopened row in 24 of 24 random instances, also
  without any scale (transversal basis with one-step extension, 2 of 2).
  This supports a proof by specialisation of the fold challenges; such a
  proof needs an exceptional set for low positions (a different point, or
  generic folds, for those).
- The view rank is insensitive to the pad selection down to 512 pads in
  use, and where it does collapse the clear view leaks as well.

Does not show:

- **A bound on Pr[not Hall].** The search is by hand-chosen families plus
  one exhaustive enumeration of a single mechanism. The numbers 2^-78.7
  (class S) and 2^-4151 (class B) are the cheapest events *found*, not
  proved minima.
- Anything for other profiles or data sizes: only the Recovery stand-in
  was run in round 3 (small data behaves differently, see round 2).
- Kernel-sample verdicts are one-sided probabilistic as in round 2
  (`d = 0`, class S); class B is reported with an exhibited same-view pair.
  "Generic" ranks are ranks at random scales and challenges.
- The transversal certificates were computed for about 3,100 sampled rows, not
  for all rows.

## Round 4 (`mode=x4-*`, `src/experiment4.rs`, `model/`)

Purpose: compare an independent exact model of the opening with the
executing prover, and run the level-0 analysis on other sizes. Notes and
results: the `hyb-scope` notes of the level-0 hybrid (remove the level-0
salts only). Nothing here changes the crate; the two optional source
patches below are applied by `build.rs` to the copies in `OUT_DIR`.

* `mode=x4-policy packed_log=.. rates=a,b slacks=a,b query_work=..
  second_fold_log=.. data_words=n1,n2,..` prints what `Policy::new` gives
  (N, trees, query counts, fold samples, view count, layout).
* `mode=x4-dump out=<dir> <same arguments> trials=.. seed=..` runs the real
  commit, bind, prove and verify, computes d_x for all rows of both trees as
  in rounds 1 and 2, and writes one binary file per transcript: geometry,
  mixer, masked data, the challenge log, the positions, the matrix
  pads -> verifier view and the matrices pads -> lanes of probe rows.
* `replay=1 [replay_cols=k] [replay_random=k]` (needs the build variable
  `HINOKI_X4_REPLAY=1`): re-runs the real prover with pad vectors 0 and the
  unit vectors under the recorded Fiat-Shamir sampled strings
  (`src/transcript_replay.rs` is appended to the copy of
  `transcript/mod.rs`; one line of `fill_sampling_bytes` is replaced) and
  compares the differences of the real proof values and of the committed
  rows (`Oracle::rows`) with the matrices of the functional path.
* `HINOKI_X4_PAD_WORDS=n` at build time replaces `PAD_WORDS` in the copy of
  `compact_mask.rs` (3,072 was used).
* `model/mx.c` (C, no dependency on the crate): rebuilds every functional
  from the challenge log and the positions alone, compares the matrices
  entry by entry, recomputes the ranks; `-L` prints the objects of Theorem
  L0+ (`formal/notes/t100-lvl0.md`), `-g0z` sets the batching scalar
  gamma_0 to 0. `model/l0plus.py`: the constants and the bound of Theorem
  L0+ for other profiles.

Build variants used:

```
HINOKI_X4_REPLAY=1 CARGO_TARGET_DIR=<dir> cargo build --release
HINOKI_X4_PAD_WORDS=3072 CARGO_TARGET_DIR=<dir2> cargo build --release
gcc -O3 -march=native -fopenmp -o mx model/mx.c
```
