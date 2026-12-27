# hyb-scope: the level-0 hybrid, model versus the executing prover, and other sizes

Scope key `scope`. Question: remove the Merkle leaf salts of the level-0 tree only (the level-1 salts stay).
Criterion (user): tier 1 bad event <= 2^-100; tier 2 needs every unopened non-class-S level-0 row to keep
d_x >= 2. All statements below concern LEVEL 0 unless a line says "level 1".

Scripts, logs: `/tmp/claude-0/s/819529963963/scratchpad/hyb/scope/` (called `$S`), harness additions in
`/home/user/common/crates/hinoki/formal/experiments/rank/` (called `$R`). No crate source, doc or Lean file was
changed; nothing was committed.

Status words: PROVED (complete argument here), PROVED-MOD (rests on named inherited results/hypotheses),
VERIFIED (exact computation over the stated finite range), MEASURED (exact computation on sampled transcripts
only), NOT PROVED.

---------------------------------------------------------------------------------------------------
## 0. Results in one page

1. **The real Recovery profile is not the stand-in.** The pinned IronwoodJoinSplit<2> key commits
   data_words = 30,916, and `Policy::new` gives N = 2^16 packed words (30,916 + 2,048 > 32,768), not 2^15.
   Found by running the orchard tests on a scratch copy with one debug print (section 2). The stand-in
   (N = 2^15, 30,100 data words) of all earlier notes is the unit-test geometry; no production circuit found in
   the repository has it. Every real Recovery-ladder circuit has N = 2^16 or 2^17, 38 level-0 queries (not 37)
   and 28 level-1 queries. The hybrid therefore saves 38 * 32 = 1,216 bytes per proof on these profiles (the
   user's 1,184 = 37 * 32 is the stand-in figure).

2. **Model versus executing prover (section 1): they agree, with no exception found.**
   An independent C model (`$R/model/mx.c`) that rebuilds every functional from the challenge log and the
   positions alone reproduces the harness matrix pads -> verifier view entry by entry (0 mismatches on 94
   real transcripts over 14 profile/pad-count combinations, up to 1,438 x 3,072 entries each), the pad-rank,
   and d_x of every probe row. Separately the REAL prover was re-run under replayed Fiat-Shamir strings with
   the pads replaced by 0 and by each of the 2,048 unit vectors: the differences of the real proof bytes and of
   the really committed rows (`Oracle::rows`) equal the matrices column for column (0 mismatches in
   1,164 x 2,048 view entries and 128 x 16 x 2,048 row symbols; all 131,072 committed level-0 rows equal the
   harness encoder). So "pad randomness -> (view, level-0 rows)" of the executing prover is the linear map
   that the models analyse. Gap: this is one full replay (stand-in profile) plus an 8-column replay; the other
   transcripts are compared model-to-harness, not model-to-prover-bytes (the harness runs the real
   commit/prove/verify in every trial and takes challenges, positions and disclosed values from it).

3. **Level 0 measured on the real profiles: d_x = 16 for every unopened level-0 row, no class S, no class B**
   (real prover, all rows, exact; rank computations of the harness, rounds 1-2 method): real profile 2,048 pads 24 transcripts x 262,106 rows; 3,072 pads 20 x
   262,106; all other Recovery-ladder circuits likewise (table in section 5). On small-data profiles d_x is 16
   or 15 for every row (key-switch authorization, the only real small profile: 15 at 2,048 pads, 16 at 3,072).
   The minimum of d_x over everything computed in this task is 15. MEASURED, not a bound.

4. **Theorem L0+ does not transfer to the real profile at 2,048 pads.** All challenge-side statements
   transfer (constants recomputed, section 4), but the matching tail does not: the reserve grows from 992 to
   1,024 pads (63 slice vectors instead of 61), the spendable pads drop from 1,056 to 1,024, and the union
   bound of `mbp.py` over all K_mix exceeds 1 for every t (p_14 "<=" 2^+240). This is a failure of the proof
   technique, not an observed failure. Precise missing piece: section 4.4.
   For the larger circuits (51,931 words and up) the L0+ route is impossible at 2,048 pads for a counting
   reason: Theorem F needs one matched pad per nonzero block, and there are more blocks than spendable pads.

5. **With 3,072 pads Theorem L0+ transfers to every real Recovery-ladder profile** (PROVED-MOD: the inherited
   results of `t100-lvl0.md`, D_int, H-ind, and my re-reading of which statements depend on N):
   Pr[some unopened level-0 row has d_x <= 1] <= 2^-112.65 (worst case, IronwoodJoinSplit<5>), 2^-113.19 for
   the real IronwoodJoinSplit<2>. Table in section 5.

6. **Small-data profiles** (few mixed blocks; includes the real key-switch authorization circuit, N = 2^13,
   3,692 words): Lemma 5.1 of L0+ fails for a structural reason (K_U has fewer blocks than dim D1, so K' does not exist; measured at
   2,048 pads: only 6 or 12 of the 13 chosen sources are independent), with either pad count. No level-0 bound. Level 0
   holds in every measurement (d = 15 or 16; with 3,072 pads the conclusion of Lemma 5.1 is observed again,
   but its proof is still unavailable). Side observation relevant to the DECISION, not to level 0: on
   these profiles at 2,048 pads every unopened level-1 row is class S (d = 0), so there the 28 level-1 salts
   are doing real work.

---------------------------------------------------------------------------------------------------
## 1. Model versus the executing prover

### 1.1 What was built

Harness additions (all inside `$R`, none in the crate):

* `src/experiment4.rs`, `mode=x4-policy` and `mode=x4-dump`: per trial the real `commit_salted`, `bind`,
  `prove`, `verify`; trace with the challenge log; d_x for ALL rows of both trees (as rounds 1, 2); the matrix
  VG (pads -> view) through the functional path; a binary dump (geometry, mixer triples, masked data, challenge
  log, positions, VG, matrices pads -> 16 (8) lanes for about 80 probe rows per level: rows 0..15, neighbours
  of opened rows, fixed indices, rows below the generic rank, random rows).
* `src/transcript_replay.rs` + `build.rs` (opt-in, `HINOKI_X4_REPLAY=1`): the copy of `transcript/mod.rs`
  in `OUT_DIR` gets a record/replay queue for the sampled byte strings (one line of `fill_sampling_bytes`
  replaced). `HINOKI_X4_PAD_WORDS=n` replaces `PAD_WORDS` in the copy of `compact_mask.rs`. Without the
  variables the copies are as before.
* `model/mx.c`: independent of the crate. Field GF(2^128) with x^128 = x^7+x^2+x+1, novel basis, the fold
  recursion and row tables written from `t100/lvl0/rkx.c` generalised to any N, lane split 16/8, query
  counts and fold samples read from the dump. Inputs used: geometry, mixer, challenge log, positions. It
  does NOT read the harness matrix except to compare.

### 1.2 Replay of the real prover (the direct check asked for)

Fix one real proof. Record every sampled string of its transcript. Re-run the real commit/bind/prove with
the same data and pad vector r' in {0, e_0, ..., e_2047} (unit vectors) while the transcript returns the
recorded strings, so challenges and positions are frozen. Proof values and committed rows are then affine in
r'; value(e_j) - value(0) is column j of the linear map of the executing prover.

Result (`$S/logs/replay_full_p15_seed7.log`, stand-in profile, seed 7, all 2,048 columns, 511 s):

    view entries compared 1,164 x 2,048, mismatches 0
    committed probe rows compared 128 x 16 x 2,048 (Oracle::rows), mismatches 0
    8 random pad vectors, linearity mismatches 0
    all 131,072 committed level-0 rows against the harness encoder, mismatching symbols 0

Seed 1 with 8 columns: the same four zeros. VERIFIED for these two transcripts.

What this does and does not establish. It establishes that for frozen challenges the executing prover's
disclosed values and committed level-0 rows are the affine images of the pads given by the harness matrices,
on the stand-in profile. It does not replay the larger profiles (cost only: about 0.25 s per column at
N = 2^15), and frozen challenges is the right notion only under the standing hypothesis that d_x is defined
conditionally on the transcript (as in all earlier notes).

### 1.3 Model versus harness, all profiles

`mx` on every dump: entry-by-entry comparison of VG, of the probe matrices, of the pad-rank a = rank(VG) and
of d_x for each probe row (model: rank[VG; R_x G] - rank(VG) from its own matrices).
`$S/logs/SUMMARY.txt` (generated by `$S/summ.sh` from the logs):

    profile (N, data words, pads)            dumps  RESULT AGREE  rank(nc G) / coef mod nc / a
    stand-in 2^15, 30,100, 2,048               20      20          1113 / 13 / 1126
    real JS<2> 2^16, 30,916, 2,048             24      24          1137 / 13 / 1150
    real JS<2> 2^16, 30,916, 3,072             20      20          1145 / 13 / 1158
    OrchardRecovery 2^16, 34,525, 2,048         1       1          1165 / 13 / 1178
    SaplingRecovery 2^16, 51,931, 2,048         1       1          1301 / 13 / 1314
    payment 2^16, 62,280, 2,048 / 3,072       1 / 1   1 / 1        1382 / 13 / 1395 ; 1390 / 13 / 1403
    2^15, 22,834, 2,048                         1       1          1056 / 13 / 1069
    2^15, 3,072 words, 2,048 / 3,072          1 / 1   1 / 1        901 / 13 / 914 ; 909 / 13 / 922
    2^15, 2,560 words, 2,048                    1       1          884 / 7 / 891
    2^13 (6-8 ladder), 1,819, 2,048             1       1          840 / 7 / 847
    key-switch authorization 2^13, 3,692, 2,048  20      20          1267 / 7 / 1274
    key-switch authorization 2^13, 3,692, 3,072   1       1          1281 / 13 / 1294
    total                                        94      94

"RESULT AGREE" = view-matrix mismatches 0, probe-matrix mismatches 0, a equal, d mismatches 0. No
"RESULT DIFFER" line exists in any log. The N = 2^17 profiles were run in the harness only (real prover, all
rows); `mx` needs more memory than the 15 GB machine has there (it was killed by the kernel), so there is
no independent-model comparison at 2^17.

d_x of sampled unopened level-0 rows: 16 on every profile with 13 independent coefficient directions, 15 on
the three profiles where coef mod nc = 7. The expectation "15-16" in the task is met; on the real Recovery
profiles it is exactly 16 for all rows.

Class S: none at level 0 on any profile (harness, all rows). Class B: none.

### 1.4 L0+ objects on real transcripts (`mx -L`)

For each dump, exact ranks of the objects that Theorem L0+ uses (pads; and a column set of U that contains
all 16 lanes of the words of A0, all pads and a sample of mixed columns, so ranks on it are lower bounds for
ranks on U):

    profile                         (A): rank of slices   O mod nc      a - rank(nc G)   lanes x mod (nc+O)   not E_D(x)
    stand-in, 2,048 (20 dumps)       61 of 61              13 of 13      13               16 (120 rows)        all probes
    real JS<2>, 2,048 (24 dumps)     63 of 63              13 of 13      13               16 (144 rows)        all probes
    real JS<2>, 3,072 (20 dumps)     63 of 63              13 of 13      13               16 (120 rows)        all probes
    34,525 / 51,931 / 62,280         63 of 63              13 of 13      13               16                   all probes
    2^15, 3,072 words, 2,048 pads    61 of 61              12 of 13      13               16                   all probes
    2^15, 2,560 words; 2^13 profiles 61 / 59 / 80          6 of 13       7                15                   all probes

and with gamma_0 := 0 (`-g0z`, the T_0 view of `k0.md`): coef mod nc on U = 13 of 14, i.e. (K0) holds, on
4 + 4 real-profile transcripts (2,048 and 3,072 pads) and 3 stand-in transcripts; it is 7 of 14 on the
key-switch authorization profile ((K0) fails there). MEASURED.

So on the real profile every generic conclusion of L0+ is observed: (A), rank(nc + O) = rank(nc) + 13,
a = rank(nc G) + 13, dim Lam_x = 0, and a'_x = rank((nc + O + lanes x)G) (no loss: t = delta_s = delta_d = 0).
This checks the transferred statements on samples; it does not prove the degree bounds.

---------------------------------------------------------------------------------------------------
## 2. The real Recovery data_words

Method. `git archive HEAD` copy of the repository in `$S/ws`; one `eprintln!` added to the scratch copy of
`crates/hinoki/src/proof/keygen.rs` at the call of `Policy::new`; the `zakura-orchard` tests of the recovery
circuits run with features `recovery-circuit,zip32-addresses`. Logs: `$S/logs/orchard_attrib.log` (one test at
a time, so each line is attributed), `$S/logs/orchard_tests_partial.log` (the whole `recovery` filter, stopped
by me after 53 tests).

PROFILE (orchard `recovery/ironwood_join_split/proof/mod.rs`): ladder `beep-mask-pallas-compact:6-8~14-10`,
recursive_k 3, query_grinding 18, row_log 16, final_log 0. Key switch authorization: `4-7~12-11`, grinding 13,
row_log 14.

    circuit (test that printed it)                               data_words   N       mixed blocks (2,048 pads)
    IronwoodJoinSplit<2>, pinned key                                 30,916   2^16    242
       (recovery_circuit_and_verifying_key_are_pinned; stored_join_split_proof_verifies)
    OrchardRecovery (the_balance_is_the_total_of_the_inputs)         34,525   2^16    270
    SaplingRecovery (recovers_sapling_notes_under_a_spending_key)    51,931   2^16    406
    payment, first key (keys_match_the_pinned_digests)               62,280   2^16    487
    IronwoodJoinSplit<5> (five_note_joinsplit_checks_every_input)    69,332   2^17    542
    payment, second key (keys_match_the_pinned_digests)             100,656   2^17    787
    key-switch validity (key_matches_the_pinned_digest)             114,581   2^17    896
    key-switch authorization (key_matches_the_pinned_digest)          3,692   2^13    29
    seen in the unattributed run only (test circuits)        22,834 ; 1,819 ; 1,938   2^15 ; 2^13 ; 2^13

The first line agrees with `tests/fixtures.rs` (RECOVERY_PACKED_WORDS = (1 << 23)/128 = 65,536). The policy
itself (`x4-policy`, the real `Policy::new`): N = 2^16: rows 262,144 / 131,072, queries 38 / 28, fold samples
[6,6,6,5,5,5,5], 2 header pins, 2 level-1 pins, 512 final words, view count 1,410 (+28 = 1,438 functionals in
the harness); N = 2^17: rows 524,288 / 262,144, queries 38 / 28, fold samples [6,6,6,6,6,5,5], 1,024 final
words, view count 1,926; key-switch authorization: rows 8,192 / 8,192, queries 58 / 33, fold samples
[5,5,5,5,5,5,5], view count 1,311.

Caveats. (i) "Real" means: what the repository's own tests build for the pinned keys at HEAD of this checkout.
(ii) `docs/protocol.md` section 8 and the earlier notes speak of 32,768 packed words; that is stale relative to
the fixture constant and to what `Policy::new` returns. I did not edit the doc. (iii) The names "payment
first/second key" are my reading of one test that builds two keys; I did not open that test to name them.

Real profile and the hypotheses of Theorem L0+ (IronwoodJoinSplit<2>, 2,048 pads):

    start 34,620, first_block 34,560, zero region 32,512 words (the stand-in has 512), 242 mixed blocks
    (N), (A), (C), (D2), (D3), G_5, g': hold on all 24 transcripts in the sense that their conclusions hold
        (section 1.4); bounds on their failure probability: section 4
    (K0): holds (13 of 14) on the 4 transcripts tested with gamma_0 = 0     MEASURED
    dim D: 63 slice vectors + ev_x have rank 64 on A0 = [0,64) (the analogue of "dim D = 62")   MEASURED
    zero region: PRESENT and large. L0+ never needed its absence (slices are restricted to the nonzero
        region); what it changes is the largest block index of K' and hence the degree of (B7), section 4.2
    matching hypothesis (the tails p_t): NOT available, section 4.4

---------------------------------------------------------------------------------------------------
## 3. What `Policy::new` gives for other sizes (x4-policy, VERIFIED by running the real code)

* PAD_WORDS = 2,048 is a constant; packed_log = max(packed_log, ceil_log2(data_words + PAD_WORDS)). With
  30,100 data words the stand-in stays at 2^15 up to data_words = 30,720; 30,721 and more give 2^16.
* With 3,072 pads the stand-in data size (30,100) no longer fits 2^15 and moves to 2^16; the real circuits
  keep their N (30,916 + 3,072 <= 65,536, and so on for each line of section 2).
* N = 2^16: level-0 tree 262,144 rows of 16 lanes, 38 queries; level-1 tree 131,072 rows of 8 lanes, 28
  queries; fold samples [6,6,6,5,5,5,5]; proof about 49.0 to 49.9 kB in the trials.

---------------------------------------------------------------------------------------------------
## 4. Theorem L0+ for a general profile: what transfers

Reference: `formal/notes/t100-lvl0.md` sections 4 to 7 (Theorem L0+), `k0.md` 4.3 to 4.5, `hall-specialize.md`
section 2 (Theorem F), `row-condition.md` section 6 (matching). I did not re-prove these; I re-read them for
their dependence on the profile and recomputed every constant (`$R/model/l0plus.py`, log
`$S/logs/l0plus.log`, `$S/logs/l0plus_safe_p3072.log`). The script reproduces the published stand-in line
exactly: c_P = 13,768, Pr[E_D] <= 2^-99.97, p_11, p_13, p_14 = 2^-89.32, -108.20, -117.78, total 2^-114.131.

Profile parameters. Lanes 16 / 8 (ll0 = 4, ll1 = 3, so 7 folds for every N), h = 2 header pins, 2 level-1
pins, fold samples f_0..f_6, q0 / q1 queries, P pads, K_U = nonzero blocks (P/128 pad blocks, then the mixed
blocks from first_block/128 on), NMB mixed blocks.

    nu  := h + f_0 + f_1 + f_2 + f_3 + q0          slice vectors (challenge + positional)
    A0  := [0, nu + 1) words, reserve R = 16 (nu + 1) pads
    del := (h + f_0+..+f_3) + 2 + (f_4 + f_5 + f_6) + q0 + q1      bound for dim D1
    K'  := the first del blocks of K_U

### 4.1 Statements that do not depend on N (PROVED-MOD re-reading)

* Lemma P, Theorem R+, Lemma T, Proposition C: linear algebra over the scales and the 13 scalars d_s; only
  the generator count k = nc + 13 + 16 enters (nc = view count + q1 - 14).
* The 13 chosen sources (2 header pins, the first 2 DEEP points of folds 0..3, the first 3 of fold 4) need
  f_0..f_3 >= 2 and f_4 >= 3: true for every profile here (minimum 5).
* Conditions (N) 14, (C) 39, (D2) 15, (D3) 18, G_5, g': polynomial conditions in the fold challenges and the
  chosen points of fixed degree; the row tables of `k0.md` 4.3 involve the lane structure only.
* Theorem F: no N, no pad count; hypotheses (a), (b), (c) on a coordinate set.
* Lemma 5.2 (lane lemma): needs (N), (A), all 16 lanes of the words of A0 in Sigma*, |A0| = nu + 1, and that
  the q0 + 1 evaluation points of the opened rows and of x are distinct (they are distinct field constants for
  every position set: distinct rows of one tree). dim Lambda_i^T + F e0 <= 4 is a count per challenge point
  (header 1 + 1, folds 0..2: 2 + 1, fold 3: 2 + 0) and is the same.

### 4.2 Constants that change (recomputed; PROVED-MOD the same lemmas)

* (A): the nu slice vectors are independent on the words a < nu. Degree (nu - 1) * (16 h + 8 f_0 + 4 f_1 +
  2 f_2 + f_3). Stand-in 60 * 119 = 7,140; N = 2^16: 62 * 121 = 7,502; N = 2^17: 63 * 122 = 7,686.
* (B7): the 7 block slices X_{16k}(z) (2 fold-2 points), X_{8k}(z) (2 fold-3 points), X_{4k}(z) (3 fold-4
  points) independent on K' modulo the other del - 7 slices. Needs |K_U| >= del (so that K' exists and Lemma
  4.4 of `k0.md` applies: the span so far has dimension <= del - 1 < |K'|). Degree
  (largest block index of K') * 60. This is where the zero region costs: K' = [0, P/128) followed by
  mixed blocks that start at first_block/128.
      stand-in: largest index 109, degree 6,540
      real JS<2>, 2,048 pads: K' = [0,16) u [270,362), degree 361 * 60 = 21,660
      real JS<2>, 3,072 pads: K' = [0,24) u [270,354), degree 353 * 60 = 21,180
      IronwoodJoinSplit<5> (2^17, 3,072): largest index 567, degree 34,020
* E_D(x): degree (4 f_1 + 2 f_2) * nu per row, plus the collision terms; Pr[E_D] <= 2^-98.84 (2^16),
  2^-97.82 (2^17), 2^-99.97 (stand-in). It enters only multiplied by p_11.
* Q_j = n_un * C(k + 13, j) rho^j: Q_1 = 2^-99.48 (2^16: 262,106 rows, C(1466, 1)), 2^-98.05 (2^17). It
  enters only multiplied by a matching tail.
* Mixer modulo bias: at most (1 + 2^-52)^(number of mixed positions) <= 1 + 2^-35 for every profile here
  (the stand-in's 1 + 2^-38 used 30,208 draws). Only multiplies terms below 2^-180.

### 4.3 The general statement

**Theorem L0+(profile) (PROVED-MOD: D_int, H-ind, the inherited results listed in 4.1, and the re-reading
of 4.1/4.2).** Let the profile satisfy (P1) lanes 16/8, f_0..f_3 >= 2, f_4 >= 3; (P2) 16 (nu + 1) <= P;
(P3) |K_U| >= del. Let t(pi) be the largest deficiency of the matching M(pi, K1) over all K_mix with at most
del mixed blocks, for the reserve [0, 16(nu+1)), and p_t a bound for Pr[t(pi) >= t]. Then

    Pr[some unopened level-0 row has d_x <= 1]
       <= c_P/(2^128 - 1) + (1 + 2^-35)( p_14 + sum_{j=1..14} p_{14-j} Q_j + Pr[E_D] p_11 + sum_{j=1..11} p_{11-j} Q_j ),
    c_P = deg(A) + deg(B7) + 39 + 15 + 18 + 14 + 2.

The proof is the proof of `t100-lvl0.md` 6.2 with the constants of 4.2. I use "at most del mixed blocks" for
K_mix (no claim about the rank of D1 on the pad blocks); `t100-lvl0.md` uses 92 for the stand-in and I keep
its figure there.

### 4.4 The matching tail: where the real profile at 2,048 pads fails

The union bound of `mbp.py` is parameter-free in its derivation; its parameters are RES (reserved pads
allowed in one final lane), SP = P - R spendable pads, NP = P/16 - (nu + 1) pad words outside the reserve,
the K_mix bound and NMB.

    profile                     R      SP     NMB    p_11          p_14          log
    stand-in, 2,048             992    1,056  236    2^-89.32      2^-117.78     l0plus.log
    2^15, 22,834 words, 2,048   992    1,056  179    2^-93.76      2^-123.45     l0plus.log
    real JS<2>, 2,048           1,024  1,024  242    > 1 (2^+311)  > 1 (2^+240)  mbp_real16_p2048_variants.log
    real JS<2>, 2,048, A0 of 63 words (only Lemma 5.2(ii): d_x >= 12 - t - delta)
                                1,008  1,040  242    > 1 (2^+32)   > 1 (2^+4.8)  same log
    control: stand-in parameters with 242 mixed blocks
                                992    1,056  242    2^-88.92      2^-117.26     same log
    real JS<2>, 3,072           1,024  2,048  242    2^-184.14     2^-238.58     l0plus_safe_p3072.log

Why. The dominant term is "all 8 * 92 words of a K_mix land in reserved pads or in T": the factor is
((RES + |T|)/(P - P/128))^E with E = 11,776 edges or more, and each 16 additional reserved pads multiply it
by about e^+109. The stand-in at 2,048 pads is 16 reserved pads (one more slice vector) away from the same divergence: the
63-word line above has reserve 1,008. The control
line shows that the cause is the reserve (two more slice vectors), not the number of mixed blocks.

Second, independent obstruction for larger circuits: hypothesis (c) of Theorem F needs a covered word in
every nonzero block, each on its own pad cluster, so M(pi, K1) has at least NP + NMB left vertices. With
2,048 pads: 51,931 words: 1,114 > 1,024; 62,280: 1,195 > 1,024; 2^17 profiles: 1,263, 1,508, 1,617 > 1,008.
The deficiency is then >= 90 for EVERY pi and the bound of L0+ is vacuous. PROVED (counting).

**Precise missing piece for the real profile at 2,048 pads** (either one closes it):

 (M1) a tail bound Pr[t(pi) >= 14] <= about 2^-101 for the matching M(pi, K1) with reserve [0,1024), 1,024
      spendable pads, 242 mixed blocks, uniformly over the admissible K1; the union over all K_mix is what
      diverges. For ONE fixed K_mix of 92 blocks the same union bound gives p_14 <= 2^-127.02 and a total of
      2^-113.16 (`l0plus.log`, lines "one fixed K_mix: CONDITIONAL"). So it suffices to prove
 (M2) an admissible K1 that does not depend on the positions: a fixed block set K' with D1 injective on K'
      for every position set outside a challenge event of probability about 2^-101 or less. (B7) does not give
      this (it controls 7 slices modulo the others, not D1). `k0.md`'s condition (B) for all challenge block
      slices plus a statement that the positional block slices are independent on a non-prefix block set
      would. The positional part is a statement about fixed field constants for all position sets; I have no
      proof and no exhaustive range for it. NOT PROVED.

I did not find a way around both at 2,048 pads. A0 cannot be shortened below nu words (hypothesis (a) of
Theorem F needs D injective on A0), and the 63-word variant already diverges.

### 4.5 Small-data profiles: why L0+ fails and what is observed

If |K_U| < del the set K' does not exist, so (B7) cannot be stated and the proof of Lemma 5.1
(rank_U(nc + O) = rank_U(nc) + 13) is unavailable. At 2,048 pads its CONCLUSION is false on the transcripts
computed (`mx -L`, exact): O mod nc = 12 of 13 for 3,072 data words (40 blocks), 6 of 13 for 2,560 words and
for both N = 2^13 profiles (1,819 words; key-switch authorization, 20 transcripts). There a - rank(nc G) is
13, 7, 7, 7 and d_x is 16, 15, 15, 15. With 3,072 pads the conclusion holds again on the two transcripts
checked (3,072 data words at 2^15; key-switch authorization: O mod nc = 13 of 13, d_x = 16), but no proof.
With gamma_0 = 0, coef mod nc on U is 7 of 14 on the key-switch authorization profile at 2,048 pads: (K0)
fails there, as the task says. A proof for these profiles needs a different accounting of a = rank(VG).
NOT PROVED.

---------------------------------------------------------------------------------------------------
## 5. Table: profile x level-0 bound x status

"bound" = proved upper bound for Pr[some unopened level-0 row has d_x <= 1] (tier-2 failure at level 0;
PROVED-MOD as in 4.3). "measured" = real prover, exact d_x of ALL unopened level-0 rows, number of
transcripts in brackets; the histogram was a single value in every transcript.

    profile                           N     data     pads   bound          status                         measured level 0 (S = B = 0 always)
    stand-in (unit test)              2^15  30,100   2,048  2^-114.13      PROVED-MOD (inherited)         d = 16  [20 + 2]
    stand-in data at 3,072 pads       2^16  30,100   3,072  2^-113.17      PROVED-MOD (4.3)               not run
    IronwoodJoinSplit<2> (REAL)       2^16  30,916   2,048  none           NOT PROVED: matching (4.4)     d = 16  [24]
                                                            (2^-113.16 conditional on (M2))
    IronwoodJoinSplit<2> (REAL)       2^16  30,916   3,072  2^-113.19      PROVED-MOD (4.3)               d = 16  [20]
    OrchardRecovery                   2^16  34,525   2,048  none           NOT PROVED: matching (4.4)     d = 16  [4]
                                                     3,072  2^-113.27      PROVED-MOD                     not run
    SaplingRecovery                   2^16  51,931   2,048  none           L0+ impossible (1,114 > 1,024) d = 16  [4]
                                                     3,072  2^-113.79      PROVED-MOD                     not run
    payment, first key                2^16  62,280   2,048  none           L0+ impossible (1,195 > 1,024) d = 16  [6]
                                                     3,072  2^-114.22      PROVED-MOD                     d = 16  [6]
    IronwoodJoinSplit<5>              2^17  69,332   2,048  none           L0+ impossible (1,263 > 1,008) d = 16  [3]
                                                     3,072  2^-112.65      PROVED-MOD                     not run
    payment, second key               2^17 100,656   2,048  none           L0+ impossible                 not run
                                                     3,072  2^-113.27      PROVED-MOD                     not run
    key-switch validity               2^17 114,581   2,048  none           L0+ impossible (1,617 > 1,008) d = 16  [3]
                                                     3,072  2^-113.67      PROVED-MOD                     d = 16  [3]
    key-switch authorization (REAL,   2^13   3,692   2,048  none           L0+ fails: |K_U| = 45 < 130    d = 15  [20]
      ladder 4-7~12-11)                              3,072  none           no K': |K_U| = 53 < 130        d = 16  [20]
    test circuit                      2^15  22,834   2,048  2^-113.93      PROVED-MOD                     d = 16  [6]
                                                     3,072  2^-113.97      PROVED-MOD                     not run
    small data, stand-in geometry     2^15   3,072   2,048  none           L0+ fails: |K_U| = 40 < 106    d = 16  [20]
                                                     3,072  none           L0+ fails: |K_U| = 48 < 106    d = 16  [20]
    small data                        2^15   2,560   2,048  none           L0+ fails                      d = 15  [6]
    test circuit, 6-8 ladder          2^13   1,819   2,048  none           L0+ fails                      d = 15  [10]

Every bound in the table is dominated by the challenge term c_P/2^128 ((A) and (B7)); the matching and
row-union terms are below 2^-200 at 3,072 pads. The bounds are for tier 2 at level 0 only; they say nothing
about tier 1 as a whole or about level 1.

Level 1 on the same runs (information for the DECISION; level 1 keeps its salts in the hybrid): d = 7 for all
unopened level-1 rows on all Recovery-ladder profiles; on 3,072 data words / 2,048 pads d = 6 (one row with 5
in one of 20 transcripts); on 2,560 words, on 1,819 words and on the real key-switch authorization profile at
2,048 pads ALL unopened level-1 rows are class S (d = 0); with 3,072 pads the key-switch authorization
profile has d = 7 (three transcripts with one row at 6).

---------------------------------------------------------------------------------------------------
## 6. Hypotheses, named

* D_int: the mixer permutation pi is independent of positions and challenges. H-ind: the challenges are
  uniform given the positions. Both as in `t100-lvl0.md`; used for every bound in section 5.
* Inherited results (not re-proved here): Lemma P, Theorem R+, Lemma T, Proposition C, section 4 of
  `t100-lvl0.md`, Proposition 4.3 and Lemma 4.4 of `k0.md`, Theorem F, the matching union bound.
* Re-reading hypothesis (mine): the statements listed in 4.1 depend on the profile only through the
  parameters of section 4. I checked the row tables and degree counts by reading and checked the conclusions
  by exact computation on real transcripts (1.4); I did not re-derive the degrees 39, 15, 18.
* 3,072 pads is a hypothetical parameter: the crate constant is 2,048. The harness patches a copy.

## 7. Gaps

1. Real profile at 2,048 pads: no proved level-0 bound; missing piece (M1) or (M2) of 4.4.
2. Larger real circuits at 2,048 pads: the L0+ route is impossible (counting); another route would be needed.
3. Small-data profiles including the real key-switch authorization circuit: no bound at either pad count;
   Lemma 5.1 is false there.
4. The transfer at 3,072 pads is by re-reading plus recomputed constants, not an independent proof; a
   referee should re-check the degree of (B7) with the large zero region (the largest block index of K' is
   353 instead of 109) and the K_mix count.
5. Full-column replay of the real prover was done on one stand-in transcript only; other profiles are
   compared model-to-harness.
6. No independent-model run at N = 2^17 (memory).
7. Measurements are 3 to 24 transcripts per profile: they cannot show anything about events of probability
   2^-100, and adversarial positions were not tried here.
8. The attribution of data_words to circuits rests on which test printed the line; the three smallest sizes
   are unattributed.

## 8. Files

* `$R/src/experiment4.rs`, `$R/src/transcript_replay.rs`, `$R/model/mx.c`, `$R/model/l0plus.py` (new);
  `$R/build.rs`, `$R/src/experiment2.rs`, `$R/README.md` (changed: opt-in patches, dispatch of `mode=x4-*`,
  a "Round 4" section).
* `$S/logs/SUMMARY.txt` (all batches), `$S/logs/*.rust.log` (harness), `$S/logs/*.mx.log` (model),
  `$S/logs/replay_full_p15_seed7.log`, `$S/logs/orchard_attrib.log`, `$S/logs/l0plus.log`,
  `$S/logs/l0plus_safe_p3072.log`, `$S/logs/mbp_real16_p2048_variants.log`; scripts `$S/batch.sh`,
  `$S/batch2.sh`, `$S/summ.sh`.
