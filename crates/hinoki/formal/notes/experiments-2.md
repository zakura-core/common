# experiments-2: second round of the rank experiment

Scope: extends `/home/user/common/crates/hinoki/formal/experiments/rank` as asked (positive control, q = 0
mode, many transcripts, pair ranks, small-data sweeps). Everything here is **COMPUTED** (exact arithmetic on
sampled instances with the crate's own field, code, mixer, prover and verifier) unless marked PAPER or
SKETCH. Nothing here proves zero knowledge, with or without salts, and nothing bounds beta at a
cryptographic level.

No file under `crates/hinoki/src` or `crates/hinoki/docs` was modified. Nothing was committed.

## 1. Artifacts

- `/home/user/common/crates/hinoki/formal/experiments/rank/src/experiment2.rs` (new; all `mode=` runs)
- `/home/user/common/crates/hinoki/formal/experiments/rank/src/experiment.rs` (dispatch to `v2::main()` when a
  `mode=` argument is present; the first-round path is otherwise unchanged and was re-run, see section 8)
- `/home/user/common/crates/hinoki/formal/experiments/rank/src/commitment_access.rs` (added `sibling_nodes`,
  a wrapper over the crate's private `walk`)
- `/home/user/common/crates/hinoki/formal/experiments/rank/summarize.py` (aggregates scan logs)
- `/home/user/common/crates/hinoki/formal/experiments/rank/README.md` (new "Round 2" section, results table,
  rewritten "What this does and does not show")
- `/home/user/common/crates/hinoki/formal/experiments/rank/logs/r2_*.log` (each starts with its exact command)
- `/home/user/common/crates/hinoki/formal/experiments/rank/.gitignore` already excludes `target/`
  (`git check-ignore` confirms).

## 2. Method changes (and why the numbers can be trusted as far as they go)

- `V G` assembled from explicit functionals (transposed path), forward elimination, kernel by back
  substitution: 15 s per transcript on one thread (was about 25 s on four).
- Per transcript, hard assertions: real `prove` accepted by real `verify`; first-round `disclose` reproduces
  the proof's elements; every new explicit functional applied to the real message equals the proof's element
  (1,164 values); every kernel sample and the same-view data sample is checked with the independent
  first-round `disclose` to leave all disclosed elements unchanged; opened rows do not move on the kernel.
  (The big scan `seed=2000`, and `r2_qzero_recovery_seed500.log`, were produced by a build that applied the
  `disclose` check to kernel sample 0 and the data sample only.)
- Four data directions instead of one, so `leak-dim` in {0..4} is reported and the S/B test still works when
  the clear view leaks fewer than four dimensions.
- Exactness: "row nonzero on a verified kernel vector" certifies d >= 1; rank r over the samples certifies
  d >= r; 16 (level 0) and lanes - 1 (level 1) are the structural maxima. "d = 0" and "class S" are
  one-sided probabilistic verdicts (about 2^-128). "class B" is only ever reported with an exhibited
  same-view pair that moves the row.
- The multiproof sibling nodes partition the unopened leaves, so "restrict to leaves under sibling nodes"
  removes nothing. The program classifies all unopened leaves and additionally reports each sibling node as
  hid / pub / bad (synthesis 5.3).

## 3. Results

Recovery stand-in = `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`.

| Run | log(s) | transcripts | outcome |
|---|---|---:|---|
| Recovery scan, random q | `r2_scan_recovery_seed2000_part{0,1,2}.log`, `r2_summary_scan_recovery_seed2000.txt` | 600 | pad-rank 1126 and leak-dim 0 in all; 78,621,000 unopened level-0 leaves all rank 16; 39,304,800 unopened level-1 leaves rank 7 except 4 with rank 6 (the 4 transcripts with a level-0 position below 16); 0 class S, 0 class B; 415,831 sibling nodes all hid |
| Recovery scan, q = 0 | `r2_qzero_recovery_seed500.log` (24), `r2_qzero_recovery_seed501.log` (143, stopped by hand) | 167 | pad-rank 1126, leak-dim 0 in all; level 0 rank 16 except 8 leaves with 15 in one transcript (the only one that opened level-1 position 1); level 1 rank 7 except 3 leaves with 6 (3 transcripts with a level-0 position below 16); 0 S, 0 B |
| Pair ranks, Recovery | `r2_pairs_recovery_seed31.log` | 2 | all sampled pairs: 16 (level 0), 7 (level 1); no two hidden rows equal on a kernel sample, also per lane |
| Pair ranks, wide 16/16 lanes | `r2_pairs_wide_seed41.log` | 2 | pad-rank 1373; in-tree 16 / 15; 20,000 random + 15,003 structured cross-tree pairs per transcript: all 16; no repeated row in the union of both trees on a kernel sample; one level-1 leaf with rank 14 (a level-0 position 31 was opened) |
| Controls A, B, C | `r2_control_seed7.log` | 3 each | 9 of 9 pass: exactly the constructed row is reported BAD |
| Mixer count | `r2_mixerstats_seed77.log` | 20 mixers | see section 4 item 3 |
| Small data, Recovery slack | `r2_sweep_small_data_seed900.log`, `r2_sweep_m1_dimension_seed930.log` | 32 + 5 | see section 4 item 6 |
| Small data, other profiles | `r2_sweep_small_data_default_slack_seed910.log`, `r2_sweep_boundary_default_slack_seed911.log`, `r2_sweep_small_data_4-7_12-11_seed920.log`, `r2_sweep_boundary_4-7_12-11_seed921.log`, `r2_pairs_default_slack_data3200_seed912.log` | 4 + 8 + 7 + 6 + 1 | see section 4 item 6 |
| Round-1 path regression | `r2_regression_round1_path_seed1.log` | 1 | unchanged output shape, d = 16 / 7, 0 BAD |

Total Recovery-geometry (data_words 30,100) honest transcripts in round 2: 769 (600 + 167 + 2), zero with a
d = 0 leaf, zero with a class-B leaf, zero with a pub or bad sibling node, all with pad-rank 1126.
Wall time: 07:18 to 08:33 UTC, about 75 minutes on 4 cores.

## 4. What is new relative to the synthesis

1. **The class-B branch now has positive controls (synthesis 6.4, unresolved item 5).** Three constructions,
   ground truth established with `Code::evaluate_rows` independently of the classifier, 3 trials each, all
   pass; in each the classifier reports exactly the constructed row and keeps full rank for all other leaves.
   - A: level-0 row pad-free (Lambda = 0), real proof with the artificial mask (q = 0).
   - B: level-0 row equal on the pad image to an opened row (Lambda != 0), x = y ^ 1 so its digest is a
     single-leaf sibling; the node classifier reports exactly one bad node. What-if (same V, G replaced).
   - C: level-1 row pad-free. What-if (its functional depends on the level-0 fold challenges).
2. **Proposition N's separating regime exists as linear algebra, for an artificial mixer.** In controls A and
   B the clear view has `leak-dim = 0` on four random data directions and pad-rank 1126 exactly as in honest
   transcripts, yet one unopened row is a function of (view, data) that moves with the data. So "the clear
   view does not leak at these challenges" does not imply the row condition. The synthesis said this regime
   "was not exhibited"; it is now exhibited, but only for a mixer that `Layout::visit` cannot output (pads
   repeat within a final lane; scales solved from 2,048 equations depending on x). It is not an attack on
   the protocol and not evidence that beta is large.
   - In control C the clear view leaks one dimension (`leak-dim = 1`, pad-rank 1125): a pad-free level-1 row
     makes the public final-message evaluation at that row pad-free. So at level 1 the Lambda = 0 type of
     class B is never a pure "unsalted-only" failure. (COMPUTED in 3 trials; the reason given is PAPER, one
     line: `<row1(x), eq(folds)>` is an evaluation of the public final message.)
3. **The Lambda = 0 type cannot come from the crate's mixer (COMPUTED count + one-line PAPER argument, new,
   unreviewed).** For lane l of a row with all weights nonzero, the coefficient of a pad j outside residue l
   is `sum over {pos in residue l, pad(pos) = j} scale(pos) w[pos]`. If exactly one word of the residue uses
   pad j, that is a nonzero scale times a nonzero weight, so the lane is not pad-free. `mode=mixerstats`, 20
   mixer seeds, Recovery layout (`logs/r2_mixerstats_seed77.log`): each of the 16 level-0 residues has
   between 702 and 807 such pads (of 1,920), each of the 8 level-1 residues between 467 and 562 (of 1,792).
   Weights are all nonzero for level-0 rows >= 2,048 and level-1 rows >= 256 (asserted on 500 random rows per
   mixer; in general PAPER: the row index lies outside the subspaces where the basis polynomials vanish; at
   level 1 the fold challenges must also avoid 0 and 1). So for these 20 mixers no lane of such a row is
   pad-free, and the event "some residue has no such pad" has probability about 0.6^1900 over the pad
   selection (heuristic estimate). This says nothing about the Lambda != 0 type (control B), which is the
   open case, and nothing about rows inside the systematic prefix (handled separately in the synthesis,
   L4').
4. **q = 0 mode (unresolved item 5, L8).** Same pad-rank 1126 and same d = 16 / 7 for every unopened leaf as
   with random q, in every q = 0 transcript. I confirmed by reading `trace` that q enters the functionals
   only through `batch_interleaved` as gamma_0 * extend(q). Under the PAPER parts of L8 (the 38 identities
   bound the view rank by 1126 identically; Schwartz-Zippel with degree about 2^19.8) each such transcript
   certifies, for its own combinatorial data Pi and for every q, that Pr_theta[some unopened leaf has d = 0]
   <= 2^-90.6. The remaining unknown is Pr over Pi (pad selection, opened positions) that Pi is not
   certifiable; the sample bounds it only at the level 3/N.
5. **Pair ranks (unresolved item 4).** Measured, not just >= 1: every sampled pair has pair rank equal to the
   single-row rank: 16 (level 0), 7 (level 1), wide profile 16 / 15, and cross-tree pairs of the wide
   16/16-lane profile 16. No two hidden rows agree on a kernel sample, lane by lane, and in the union of both
   trees for the wide profile (this last statement covers all pairs but only certifies pair rank >= 1).
   With these values delta is at most (pairs) * 2^-896, far below the synthesis's 2^-94, **for the sampled
   pairs and transcripts only**; the minimum over all 8.6e9 pairs was not computed.
6. **Small data (synthesis 6.1), refined.** Depends only on B = occupied blocks.
   - Recovery slack: B <= 22 all level-1 leaves class S (and level-0 d = 15); B = 23: d = 3; **B = 24:
     d = 6** (synthesis had "from 3,100 up d = 7", which is B = 25, and no value for B = 24); B >= 25: 7.
   - The level-1 message's free dimension given (view, data) is 0, 3, 9, 16, 23 for B = 22..26. d = 6 at
     free dimension 9 (and at 7 in the default-slack profile), so d is not min(7, free dimension). Not
     explained.
   - The boundary moves with the profile: default slack (39/30 queries) B <= 24 all S, B = 25: **d = 1**,
     B = 26: 6, B >= 27: 7. `4-7~12-11` at packed_log 15: B <= 29 all S, B = 30: d = 4, B >= 31: 7.
   - So `Policy::new(15,[6,8],18,3,3200,None)` is an accepted policy in which the whole level-1 message has
     exactly one free field element given (view, data): every unopened level-1 leaf has d = 1 and every
     sampled pair has pair rank 1. This realises the synthesis's "hypothetical worst case if only d_x >= 1
     were known" (gamma about 65,506 * 2^-128 = 2^-112 per query for that tree, and all leaves of the tree
     fall together to one 128-bit guess). The red team conjectured such a profile; this is an instance.
   - The class-S branch was exercised on about 0.8 million level-1 leaves across these runs; none was BAD.
7. **Position effects observed at about the predicted rate, and one in the other direction.**
   - In all 769 transcripts, those with an opened level-0 position below 16 (7 transcripts; expected
     769 * 0.45% = 3.5) are exactly those with a level-1 leaf of rank 6, one leaf each (synthesis 6.2/6.3).
   - New: the one transcript that opened level-1 position 1 has 8 level-0 leaves with rank 15. SKETCH (not
     verified row by row; the run was not verbose and is not replayable): the opened level-1 row 1 gives
     `m1[l] + m1[8 + l]` per lane, and the fold of a level-0 row p in 8..15 is a combination of exactly
     these, so that fold becomes a view value. It is the identity family of synthesis 6.3 read from level 1
     to level 0. The transcript that opened level-1 position 2 shows no drop, consistent with the sketch.
     Consequence for statements: "every unopened level-0 leaf keeps 16 dimensions" fails with probability
     about 28 * 2 / 65536 = 0.09% per proof (positions 0 and 1; estimate), harmlessly (15 remain).
8. **Adjacent rows.** Rows x and x ^ 1 share every basis weight of even coefficient index (the lowest
   subspace polynomial is the only one that distinguishes them). Their sampled pair rank is still full.
   This matters for anyone constructing class-B instances (it broke the first version of control B) and for
   a future pair-rank argument.

## 5. What the sample size does and does not bound

- With N independent transcripts and zero bad ones, the one-sided 95% bound on the per-transcript
  probability of a class-B leaf is 1 - 0.05^(1/N), about 3/N. Here: 0.50% for the 600 random-q
  transcripts, 1.8% for the 167 q = 0 transcripts, 0.39% for all 769.
- This is a statement about fresh random mixer seed, pads, data, random (or zero) q and honest Fiat-Shamir
  positions for one stand-in profile. It cannot distinguish beta = 2^-10 from beta = 2^-100. A ZK theorem
  needs the latter kind of number; no amount of sampling provides it.
- Events of probability about 2^-80 that are known to exist (class-S leaves from position clusters,
  synthesis 6.2) were of course not sampled. If class B has a mechanism tied to rare position or
  pad-selection patterns, this experiment would not see it.
- The q = 0 certificates convert "theta was lucky" into a 2^-90 statement per sampled Pi (given the PAPER
  parts), so the unexplained risk is concentrated in Pi. That is a sharper description of what is open, not
  a bound.
- The real Recovery `data_words` is not in the repository; only the 30,100 stand-in was scanned. The sweeps
  show the outcome depends on B only through a boundary far below 236 blocks, for the three profiles tried.

## 6. Caveats

- The stock prover path only; lowmem/device paths not exercised.
- `D` and `q` are random vectors, not a real Recovery witness and ring-switch weights (`q=zero` covers every
  q for the pad-space matrix given the PAPER argument).
- Runs are not bit-reproducible: the level-1 salt seed is drawn from the system generator inside `prove`,
  and the level-0 positions are drawn after the level-1 root. Counts and ranks were identical across reruns.
- Controls B and C are what-if analyses: the view functionals are those of the control-A proof and only the
  mixer is replaced. The classifier's input is exactly (functionals, mixer), so this tests the classifier,
  not the protocol.
- Compute: 4 cores, shared with an unrelated Mathlib build for about the first 20 minutes; the three scan
  processes ran from 07:21 to 08:33 UTC.
- Nothing here is machine-checked; the harness is about 1,100 new lines of Rust that I tested only through
  the assertions listed in section 2 and the controls.

## 7. Suggested edits to the synthesis (not applied)

- Section 0 item 2 / C1: replace "about 66 sampled transcripts (36 on the real code)" by the new counts.
- Section 3, Proposition N, last sentence: the separating regime is exhibited for an artificial mixer.
- Section 6.1: add B = 24 (d = 6), the profile dependence of the boundary, and the d = 1 policy.
- Section 6.4: the classifier now has positive controls; add the SKETCH of item 3 above as a candidate lemma.
- Section 8 items 4 and 5: done at the level of sampled estimates.

## 8. Commands

See the README section "Commands (round 2)"; every log starts with its command.
The first-round path (no `mode=`) was re-run once after the changes
(`logs/r2_regression_round1_path_seed1.log`).
