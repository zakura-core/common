# attempt-rank-experiment: computational rank test for unsalted leaf hiding

Artifacts (new, untracked; no repo source or doc modified, nothing committed):

- `/home/user/common/crates/hinoki/formal/experiments/rank/` : `Cargo.toml`, `build.rs`,
  `.cargo/config.toml` (`-C target-cpu=native`), `src/main.rs`, `src/experiment.rs`,
  `src/commitment_access.rs`, `src/mask_access.rs`, `README.md` (commands + observed output),
  `logs/*.log` (full outputs).
- Build: `cd crates/hinoki/formal/experiments/rank && cargo build --release`
  (needs crates.io for blake2s_simd, maybe-rayon, rand; worked through the proxy).

## 1. Method

Full scale, real field, real code: nothing was scaled down or re-implemented.
`build.rs` copies `src/binary_field.rs`, `suite.rs`, `multicore.rs`, `transcript/*`,
`pcs/commitment.rs`, `pcs/beep/mod.rs`, `pcs/beep/compact_mask.rs` verbatim to `OUT_DIR`
and appends a child-module declaration to three copies, so the experiment is a child of
`pcs::beep` and calls the private `Policy::new`, `Layout::{visit,mask}`, `prove`, `verify`,
`Transcript`, `NovelBasis`, `Code::evaluate_rows`, `evaluate_coset`.

Per trial (`src/experiment.rs`, `main`):

1. Random data `D` (A words), random claim weights `q` (also `q=eq`, `q=unit`), random pads
   `r`, random mixer seed. `m = G r + iota(D)` built from `Layout::visit`
   (compact_mask.rs:47-81) and asserted equal to `Layout::mask` (compact_mask.rs:83-97).
2. `Code::commit_salted`, `Policy::bind`, real `prove` (beep/mod.rs:1007), real `verify`
   (beep/mod.rs:1044) asserted true.
3. `trace`: a verify-mode replay of `prove_or_verify` (beep/mod.rs:769-1005) on the real
   `Transcript`; records binding points, DEEP points, fold challenges, batching gammas, pin
   points, query positions, and all message-dependent field elements (1136 = `view_count`,
   plus the 28 lanes the verifier reconstructs in `final_rows`, beep/mod.rs:634-675).
4. `disclose(plan, m)`: every such element as an explicit F-linear functional of the level-0
   message. Asserted equal to the proof's values, all 1164 of them, for the real message.
   This is the fidelity check: the functional matrix V is the real one for those challenges.
5. Matrix `[V G | V iota(d')]`, 1164 x 2049, `d'` random with `<q,d'> = 0`. Gauss-Jordan
   over GF(2^128). The pad columns come first, so the data column is a pivot iff some
   combination of view elements is pad-free and nonzero on `d'` (a clear-view leak that
   would break the salted protocol too).
6. 17 random kernel vectors `k` of `V G` (asserted to leave the whole view unchanged);
   encode `G k` at level 0 (16 lanes, 2^17 rows) and its 4-fold at level 1 (8 lanes, 2^16
   rows) with the crate's FFT (`encode` checked against `Code::evaluate_rows`). Per leaf,
   `d` = rank of its lanes over the samples = `rank[VG; R_j G] - rank(VG)` whp
   (error about 2^-128 per leaf). Given (clear view, D), the leaf is uniform on an affine
   space of F-dimension `d`.
7. For `d = 0` leaves: one kernel vector of the extended matrix with data coordinate 1; if
   the leaf row is zero on it the leaf is view-computable, else BAD (depends on D beyond
   the view). If the data column is a pivot this test is impossible and leaves are counted
   BAD by default.
8. `extras=a:b`: a/b extra random unopened level-0/level-1 rows added to the view.

Conditioning on all of D covers every pre-BEEP message (functions of D and challenges).

## 2. Results

Recovery profile = `Policy::new(15, [6,8], 18, 3, A, Some([14,10]))`; printed by the
program: words 32768, final_lanes 128, final words 256, frame `[cf,12,04,76,03,38]`,
level 0: 16 lanes, 131072 rows, 37 queries; level 1: 8 lanes, 65536 rows, 28 queries;
`view_count` 1136. For A=30,100: start 2668, first_block 2560, 512 zero words, 108 filler
words, 236 occupied blocks. (Confirms the reading-phase hand arithmetic by execution.)

| Run (log file) | view_count | pad-rank | kernel dim | L0 d (every unopened leaf) | L1 d | d=0 / BAD |
|---|---:|---:|---:|---:|---:|---:|
| Recovery A=30,100, 6 trials (`recovery_6trials_seed100.log`) | 1136 | 1126 | 922 | 16 | 7 | 0/0 |
| same, seed 1 (`recovery_seed1_m1rank.log`), seed 2 (`margin_recovery_seed2.log`) | 1136 | 1126 | 922 | 16 | 7 | 0/0 |
| `q=eq`, `q=unit` (`recovery_q_*.log`) | 1136 | 1126 | 922 | 16 | 7 | 0/0 |
| A=30,720, zero block empty (`recovery_data30720.log`) | 1136 | 1130 | 918 | 16 | 7 | 0/0 |
| A=20,000 (`recovery_data20000.log`) | 1136 | 1047 | 1001 | 16 | 7 | 0/0 |
| `6-8` default slack, A=30,000, 39/30 queries (`profile_6-8_default.log`) | 1182 | 1171 | 877 | 16 | 7 | 0/0 |
| `4-7~12-11`, packed_log 15 guessed, 56/32 queries, 2^15 rows each (`profile_4-7_12-11.log`) | 1464 | 1454 | 594 | 16 | 7 | 0/0 |
| wide `Policy::new(16,[6,7],18,4,33427,None)`, 39/34 queries, L1 16 lanes (`profile_wide_6-7.log`) | 1496 | 1373 | 675 | 16 | 15 | 0/0 |

16 openings, about 3.1 million unopened leaves classified. In all of them:

- every unopened level-0 leaf: d = 16 (all lanes free);
- every unopened level-1 leaf: d = lanes - 1 (7; 15 wide) = the maximum possible, because
  `<row1(p'), eq(x_4..x_6)>` is an evaluation of the public final message;
- zero leaves with d = 0, so no view-computable and no BAD leaf;
- all opened rows d = 0 (sanity);
- no two unopened rows of a tree coincide on a kernel sample, so `(R_i - R_j)` restricted
  to the kernel is nonzero for every pair (relevant because the leaf hash has no position);
- data column never a pivot: no pad-free view combination that depends on the data.

Pad-rank deficit, exact in every run: `view_count - pad-rank = 1 + Z + s`, with
1 = final check `dot(weights, final) == claim` (beep/mod.rs:902), Z = (first_block-2048)/
final_lanes = number of identically-zero words of the final message, s = 5 = DEEP samples
of the last fold (their pair of evaluations interpolates at the fold challenge to an
evaluation of the public final message). 10 = 1+4+5; 6 = 1+0+5; 89 = 1+83+5; 11 = 1+5+5;
123 = 1+117+5. These are identities any verifier can evaluate; modulo them the view
functionals are linearly independent on the pads in every sample. Consequence (for the
sampled challenges): given D, the clear BEEP view is uniform on the affine set cut out by
those public identities, which is what a simulator for the clear view would sample. This is
per-sample evidence for the salted clear-view condition too, not a proof of it.

Diagnostics: rank(pads -> m1) = 2016/2048 for A=30,100 (32 = folded zero block),
2048/2048 for A=30,720, 1384/2048 for A=20,000, 2048/4096 wide; rank(pads -> final) =
252, 256, 173, 139 of 256.

Margin (seed 2, Recovery, `margin_recovery_seed2.log`):

| extra L0 rows | extra L1 rows | pad-rank | kernel | L0 d | L1 d | data-column pivot |
|---:|---:|---:|---:|---:|---:|---|
| 0 | 0 | 1126 | 922 | 16 | 7 | no |
| 40 | 0 | 1766 | 282 | 16 | 7 | no |
| 56 | 0 | 2022 | 26 | 16 | 7 | no |
| 57 | 0 | 2038 | 10 | 10 | 7 | no |
| 58 | 0 | 2048 | 0 | 0 | 0 | yes |
| 0 | 100 | 1826 | 222 | 16 | 7 | no |
| 0 | 131 | 2043 | 5 | 5 | 5 | no |
| 0 | 132 / 140 | 2048 | 0 | 0 | 0 | yes |

Each extra level-0 row removes exactly 16 dimensions, each level-1 row exactly 7; every
leaf has d = min(lanes or lanes-1, kernel dim). Margin = kernel dimension = 922 field
elements for Recovery (594 for the densest profile tried). The failure is a cliff, and at
the cliff the clear view itself leaks (data column becomes a pivot), i.e. the salted
protocol fails at the same point. `Policy::new`'s count check `view_count <= 2048`
(beep/mod.rs:131-134) agrees with the generic rank in these samples.

## 3. Interpretation for the salt question

- The hypothesis "unopened leaves keep high entropy given the view and the witness" held in
  every sample, with the best possible value: 16 x 128 = 2048 bits per level-0 leaf, 7 x 128
  = 896 bits per level-1 leaf, conditioned on the complete non-hash view and all of D,
  assuming uniform pads. With d_min = 7 the Zook-B.2-style term is T * (2^17 + 2^16) *
  2^-896 even with a position-free leaf hash: no 17-bit loss issue. The dangerous middle
  case did not occur. The level-1 tree, flagged as the tight one, is at its maximum.
- "Condition X" for the conditional theorem can be stated as: for the drawn (mixer seed,
  challenges, positions), rank(V G) = view_count - (1 + Z + s) (view independent modulo the
  public identities) and every unopened leaf has d_j >= 1. Observed: both, in 16/16 draws,
  with d_j maximal.
- Limits: (a) sampling cannot bound the probability of a bad draw below about 1/16; the
  statement "bad draws have probability <= eps" still needs a proof (e.g. the rank
  condition is the non-vanishing of minors that are polynomials in the challenges, and each
  successful sample certifies the polynomial is not identically zero for that mixer seed
  and position set, but positions and mixer are themselves random, and the degree in a row
  position is up to 2047 against a domain of 2^17, so plain Schwartz-Zippel over positions
  is too weak; this is the obstacle the removed W375 Lean files recorded). (b) The d values
  are relative to the non-hash view; the revealed digests are handled by the ROM lemma,
  query-bounded only. (c) Pads are a BLAKE2Xs expansion of a 256-bit seed: all entropy
  statements are computational. (d) Real Recovery `data_words` and the device profile's
  `packed_log` are not in this repo; `D`, `q` were random. (e) Adversarial/special
  challenge values (fold challenge in a small subfield, DEEP point in the domain, position
  0 opened) were not forced; honest Fiat-Shamir hits them with negligible probability.
  (f) The level-1 salt seed is drawn from the OS inside `prove`, so runs are not
  bit-reproducible; counts were identical across all runs.
- Not tested: device/lowmem prover path, smaller-field analog (would expose the frequency
  and structure of bad draws at rate ~1/|F|; the crate's field is fixed at 128 bits).
