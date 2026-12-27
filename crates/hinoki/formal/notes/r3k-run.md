# r3k-run: the executing prover and the exact model at 3,072 pads

Scope. Hinoki BEEP opening, compact mask, hybrid study (level-0 Merkle leaves unsalted,
level 1 salted). This note reports what happens when `PAD_WORDS` is raised from 2,048 to
3,072: what has to change in the crate, and what the executing prover and the standalone
model show at the pinned geometries.

Everything below is MEASUREMENT on finitely many transcripts plus exact linear algebra on
those transcripts. None of it is a proof that the bad event E_0 ("some unopened level-0
row has pad-rank excess d_x <= 1") has probability <= 2^-100. A sample of 30 transcripts
cannot see an event of probability 2^-20, let alone 2^-100. The forced position sets are
hand-picked, not an exhaustive search over the adversary's choices.

Nothing under `/home/user/common` was modified. No commit, no push.

All paths: `R = /tmp/claude-0/s/819529963963/scratchpad/r3k/run`.

## 1. The change and what else must change

### 1.1 The diff (`R/pad3072.diff`)

```
--- crates/hinoki/src/pcs/beep/compact_mask.rs
-pub(super) const PAD_WORDS: usize = 2048;
+pub(super) const PAD_WORDS: usize = 3072;
```

One line. The copy is `R/ws` (a `git archive HEAD` of the workspace). The crate builds
with this line alone. `R/ws` additionally carries one diagnostic `eprintln!` in
`proof/keygen.rs` (`R/instrumentation.diff`) used to print the policies the callers build.

### 1.2 `cargo test -p zakura-hinoki --release` with only that line changed

Log `R/logs/hinoki_tests_p3072.log`: 198 passed, 11 failed, 1 ignored.

| # | failing test | why | kind of fix |
|---|---|---|---|
| 1 | `compact_mask::tests::buffered_mixer_matches_the_unbuffered_stream` | synthetic `Layout` has first_block 2304/2560 < 3072 (layout assumes pads fit below the first block) | test constant: `active: 5761 -> 4865` |
| 2 | `compact_mask::tests::mixes_every_word_of_the_first_occupied_block` | same | `active: 5500 -> 4900` |
| 3 | `compact_mask::tests::reweights_the_opening_and_assigns_distinct_unrevealed_pads` | same | `active: 5761 -> 4865` |
| 4 | `beep::tests::smaller_compact_profile_counts_distinct_queries_and_mask_views` | stand-in sizes 30,000 / 30,100 data words now give N = 2^16 (30,000 + 3,072 > 2^15), frame byte 0xd0 instead of 0xcf | sizes `29_000` / `29_100` (three places) |
| 5 | `proof::tests::...::separated_fp64_sizes_only_the_actual_bridge` | the 2^14 / 2^15 boundary moves by 1,024 words = 131,072 bits; and the 4-5 ladder at 2^15 is no longer rejected, because the guard `view_count() > PAD_WORDS` (`beep/mod.rs` l.132) is looser | bits `[1_579_265, 1_594_752]`; `compile(1_594_753)` now succeeds with packed_words 2^15 |
| 6-11 | `aligned_key_digests_and_proof_are_fixed`, `layered_products_verify_the_pinned_proof`, `prepared_verifier_accepts_original_proofs_and_rejects_changed_inputs`, `separated_words_verify_the_pinned_proof`, `known_answers::binary_circuit_answers_are_pinned`, `known_answers::indexed_lookup_answers_are_pinned` | stored proofs were made with 2,048 pads; the key / circuit digest assertions in these tests PASS, only verification of the stored proof fails | regenerate 5 fixtures |

Item 5 is a behaviour change, not only a test constant: a ladder that was refused at a
given size because its view did not fit in 2,048 pads can now be accepted. Whether that
is wanted is a design decision.

Regenerated fixtures (`crates/hinoki/src/proof/tests/`), full-proof bytes 2,048 -> 3,072:
`aligned.proof` 57,170 -> 57,426; `words.proof` 57,882 -> 58,202; `layered.proof`
57,922 -> 57,858; `binary_circuit_proof.bin` 51,386 -> 51,834;
`indexed_lookup_proof.bin` 50,382 -> 50,158. The differences are of the size of the
randomness of the Merkle multiproofs (distinct positions, shared siblings).

With those edits (`R/fix/tests_p3072.diff`, copy `R/ws-fix`): 212 passed, 0 failed,
1 ignored (`R/logs/hinoki_fix_pass2.log`; the count includes 3 temporary regeneration
tests of mine that return at once unless `R3K_REGEN` is set).

### 1.3 Other crates

`cargo test -p orchard --release --features recovery-circuit,zip32-addresses --lib recovery`
on `R/ws` (`R/logs/orchard_recovery_p3072.log`): 112 ok, 2 failed, 7 not finished (I
stopped the run to free the shared machine; the 7 are long proving tests, listed in the log
as "running for over 60 seconds" without a result).

Failed, both stored-proof fixtures:
- `recovery::ironwood_join_split::tests::fixtures::stored_join_split_proof_verifies`
  (`circuit_proof_test_case_ironwood_recovery.bin`)
- `recovery::key_switch::authorization::tests::verifies_a_device_proof`
  (`circuit_proof_test_case_ironwood_key_switch_authorization_device.bin`; the device
  frames / proof digest files next to it presumably need regeneration as well - not run)

Passed at 3,072 pads without change: every pinned key-digest test
(`keys_match_the_pinned_digests`, `recovery_circuit_and_verifying_key_are_pinned`,
`key_switch::authorization::...::key_matches_the_pinned_digest`,
`key_switch::validity::...::key_matches_the_pinned_digest`).

### 1.4 A finding: the pad count is not bound anywhere

`Policy::frame()`, `update_key_digest` and `bind_policy` (`beep/mod.rs` l.252-257: root,
frame, data_words, seed) do not contain `PAD_WORDS`. Consequences observed:
- key digests are bit-identical at 2,048 and 3,072 pads (all digest tests pass unchanged);
- a 2,048-pad proof is rejected under a 3,072-pad verifier only because the opening
  equations fail, not because of domain separation.
If 3,072 pads ships, the pad count (or a version byte) should enter the frame / key
digest, so that the two variants cannot be confused by construction. That changes every
pinned key digest and every stored proof once. This is a recommendation, not something I
implemented.

### 1.5 List of things to change for a real switch

1. `compact_mask.rs`: `PAD_WORDS = 3072`.
2. The four unit-test constants and the fp64 boundary test of 1.2 (items 1-5).
3. Five hinoki proof fixtures; at least two orchard proof fixtures (and the device
   frames / proof digest of the key-switch authorization); any other crate's stored
   proofs that I did not run (only hinoki and the orchard `recovery` subset were run).
4. Decide on 1.4 (bind the pad count); if yes, all pinned key digests change.
5. Decide on item 5 of 1.2 (ladders newly accepted because the view fits).
6. Documentation that states 2,048: `crates/hinoki/docs/protocol.md` l.349,
   `crates/hinoki/docs/piop.md` l.54 and l.522.
7. Size thresholds: N = 2^max(packed_log, ceil_log2(data_words + PAD_WORDS)). A circuit
   whose data_words lies in (2^k - 3072, 2^k - 2048] doubles its domain. None of the
   pinned circuits does (1.6), but the largest 2^16 circuit, 62,280 words, is 184 words
   below the new threshold 62,464 (it was 1,208 below the old one).
8. The formal notes / Lean statements that carry the number 2,048 (not touched here).

### 1.6 Policies, taken from the callers' code and confirmed by the instrumented run

- Recovery `PROFILE` (`crates/orchard/src/recovery/ironwood_join_split/proof/mod.rs`
  l.44-50): ladder `beep-mask-pallas-compact:6-8~14-10`, recursive_k 3, query grinding 18,
  row_log 16. In harness terms: rates 6,8; slacks 14,10; query_work 18; second_fold_log 3.
- Key-switch authorization (`crates/orchard/src/recovery/key_switch/authorization.rs`
  l.54-60): ladder `4-7~12-11`, recursive_k 3, grinding 13, row_log 14. (A test variant
  uses grinding 14; not measured.)

Data words printed by keygen at 3,072 pads, and the resulting N (unchanged from 2,048 for
every one of them):

| circuit data_words | N |
|---|---|
| 3,692 (key-switch authorization) | 2^13 |
| 30,916 (JoinSplit<2>, Recovery), 34,525, 51,931, 62,280 | 2^16 |
| 69,332, 100,656, 114,581 | 2^17 |
| test circuits 1,819, 1,938 / 22,834 | 2^13 / 2^15 |

Geometries measured below (tags):
- `ks13`: packed_log 13, rates 4,7, slacks 12,11, query_work 13, sfl 3, data 3,692.
  Level 0: 16 lanes, 8,192 rows, 58 queries. View 1,344 rows.
- `js2`: packed_log 15, rates 6,8, slacks 14,10, query_work 18, sfl 3, data 30,916.
  N = 2^16. Level 0: 16 lanes, 262,144 rows, 38 queries; level 1: 8 lanes, 131,072 rows,
  28 queries. View 1,438 rows.
- `pay16`: same ladder, packed_log 16, data 62,280 (largest 2^16 circuit; only 128 zero
  words between pads and data at 3,072: start 3,256, first_block 3,200).
- `ksv17`: same ladder, packed_log 17, data 114,581 (largest pinned). 524,288 level-0
  rows. View 1,954 rows.

## 2. Harness

`R/rank` is a copy of `formal/experiments/rank` with `build.rs` accepting
`HINOKI_SRC=<dir>` and a new `src/experiment5.rs` (mode `x5*`; changes to existing files
in `R/harness_changes.diff`). Two binaries: `R/tgt-h3072/...` built against the
3,072-pad source, `R/tgt-h2048/...` against the unmodified source.

What it runs is the crate's own `commit_salted` / `bind` / `prove` / `verify` on a
synthetic `PackedClaim` (random data words of the stated length), not a full circuit
proof. `verify` is asserted on every transcript, honest and forced. Hypothesis to name:
the pad-side linear algebra does not depend on the data (it is the linear part in the
pads); the replay of section 4 tests exactly that on the executing prover.

d_x is computed as: 17 random kernel vectors of V G, encoded with the crate's FFT, rank
of the 16 lanes of row x on them. This is a certified LOWER bound on d_x = rank[VG; R_x G]
- rank(VG) and equals it except with probability about 2^-128 per row. The standalone
model `R/rank/model/mx.c` recomputes ranks exactly from the public header.

Forced position sets go through the executing prover: the recorded 16-byte samples that
`Transcript::positions` turns into positions are overwritten and the transcript is
replayed; the real verifier accepts under the same sampled strings. (They are therefore
real prover outputs for a programmed oracle, not outputs a real adversary can get from
Blake2s; they show what happens IF such positions occur.)

## 3. Results

### 3.1 Honest transcripts, level 0

"rows" = unopened level-0 rows summed over transcripts. S = class S (d_x = 0,
view-recomputable). a = rank(VG).

| tag | pads | transcripts | a | rows | d_x histogram | min | S | rows < 14 |
|---|---|---|---|---|---|---|---|---|
| ks13 | 3,072 | 30 | 1,294 x30 | 244,020 | 16: all | 16 | 0 | 0 |
| ks13 | 2,048 | 30 | 1,274 x30 | 244,020 | 15: all | 15 | 0 | 0 |
| js2 | 3,072 | 30 | 1,158 x30 | 7,863,180 | 16: all | 16 | 0 | 0 |
| js2 | 2,048 | 30 | 1,150 x30 | 7,863,180 | 16: all | 16 | 0 | 0 |
| pay16 | 3,072 | 30 | 1,403 x30 | 7,863,180 | 16: all | 16 | 0 | 0 |
| pay16 | 2,048 | 30 | 1,395 x30 | 7,863,180 | 16: all | 16 | 0 | 0 |
| ksv17 | 3,072 | 30 | 1,816 x30 | 15,727,500 | 16: all | 16 | 0 | 0 |
| ksv17 | 2,048 | 12 | 1,808 x12 | 6,291,000 | 16: all | 16 | 0 | 0 |

No row with d_x < 14 anywhere. The only visible effect of 3,072 pads on honest d_x is at
ks13, where every row goes from 15 to 16 (at 2,048 the view of that geometry, 1,311
counted functionals, is short of pad space: coef-mod-nc is 7 instead of 13, see 3.3).

Level 1 (salted in the hybrid; for information): d = 7 on all rows (occasionally one row
at 6) for every tag at 3,072 and for js2 / pay16 / ksv17 at 2,048. At ks13 with 2,048
pads all 244,770 unopened level-1 rows are class S (d = 0); with 3,072 pads none is.

### 3.2 Forced position sets (trial 0 of each tag), level 0

Variants: `low` (lowest positions at both levels), `low0` (lowest at level 0 only),
`alias0` / `alias1` (positions in the same fold fibre, level 0 / also level 1), `octet`
(whole octets), `block` (one mixer block), `coset` (one position per large coset: 0,
4096, 8192, ...), `fibre` (7 of the 8 rows of several octets); `lo<k>of<n>`,
`rnd<k>of<n>` (k of every n consecutive rows, low or random base), `+l1` = low level-1
positions as well.

| tag pads | variant | a | level-0 d_x histogram | S |
|---|---|---|---|---|
| ks13 3,072 | low | 1,180 | 15: 198, 16: 7,936 | 0 |
| | low0 | 1,287 | 16: all | 0 |
| | alias0 | 1,294 | 15: 8 | 0 |
| | alias1 | 1,180 | 15: 198 | 0 |
| | octet | 1,287 | 16: all | 0 |
| | block | 1,287 | 15: 16 | 0 |
| | coset | 1,293 | 15: 7 | 0 |
| | fibre | 1,294 | 15: 8 | 0 |
| | lo15of16, rnd15of16 | 1,290 | 15: 3 | 0 |
| | lo31of32, rnd31of32 | 1,288 | 15: 1 | 0 |
| | lo3of4, rnd3of4, lo63of64, rnd63of64, rnd1of2 | 1,287-1,294 | 16: all | 0 |
| | rnd7of8+l1 | 1,238 | 15: 264 | 0 |
| | lo15of16+l1, lo63of64+l1 | 1,180 | 15: 198 | 0 |
| ks13 2,048 | low, alias1 | 1,116 | 15: 198, 16: 7,936 | 0 |
| | coset | 1,274 | 15: all | 0 |
| | lo15of16, rnd15of16 | | 15: 4, 16: rest | 0 |
| | lo31of32, rnd31of32 | | 15: 2, 16: rest | 0 |
| | lo63of64, rnd63of64 | | 16: all | 0 |
| | lo3of4, rnd3of4, rnd1of2 | | 15: all | 0 |
| | rnd7of8+l1 | | 15: 256, 16: rest | 0 |
| | lo15of16+l1, lo63of64+l1 | | 15: 198, 16: rest | 0 |
| js2 3,072 | low, alias1 | 1,092 | 15: 2,010, 16: 260,096 | 0 |
| | low0, octet, block | 1,154 | 16: all | 0 |
| | alias0, fibre | 1,158 | 15: 5 | 0 |
| | coset | 1,157 | 15: 7 | 0 |
| | lo15of16, rnd15of16, rnd31of32 | 1,155 | 15: 2 | 0 |
| | rnd7of8+l1 | 1,130 | 15: 2,053 | 0 |
| | lo15of16+l1 | 1,092 | 15: 2,010 | 0 |
| js2 2,048 | low, alias1 | 1,028 | 15: 2,010, 16: 260,096 | 0 |
| | coset | 1,149 | 15: 7 | 0 |
| pay16 3,072 | low, alias1 | 1,365 | 15: 90, 16: 262,016 | 0 |
| | coset | 1,402 | 15: 7 | 0 |
| | fibre | 1,403 | 15: 5 | 0 |
| ksv17 3,072 | low | 1,750 | 15: 986, 16: 523,264 | 0 |

Minimum level-0 d_x over everything measured, honest or forced, 2,048 or 3,072: 15.
No row below 14; class S empty at level 0 everywhere; class B empty.

Mechanisms seen (descriptions of the data, not theorems):
- When 7 of the 8 rows of an octet (rows x with the same x >> 3) are opened, the 8th has
  d_x = 15 (js2 `fibre`: positions 2088..2094 opened, row 2095 at 15; same for 7759,
  34807, 36871, 90807). One linear relation among the 8 rows of an octet becomes known
  through the first fold.
- Opened level-1 rows with small index put a block of level-0 rows at 15 (js2 `low`:
  rows 38..2047, 2,010 rows). The two effects did not add: no row at 14.
- Forced sets lower a = rank(VG) (fewer distinct functionals), which does not lower d_x.

Level 1 under forced sets shows class S rows (e.g. js2 `low`: 228 level-1 rows at d = 0).
Level 1 keeps its salts in the hybrid, so this is outside the question, but it means the
level-1 salts are not removable on this evidence.

### 3.3 Model objects (exact, from `mx.c` and `matchdef.py`)

nc = non-coefficient view rows, coef = the 14 coefficient rows; "coef mod nc" = rank of
the coefficient rows modulo the span of the rest, on the pads, with the actual gamma_0;
(K0) = the same with gamma_0 := 0 on the unopened set U, out of 14; slices (A) = rank of
the nu slice vectors; matching = deficiency of the block-to-pad matching M(pi, K) and
number of dead mixed words, over the mixers of the transcripts.

| tag pads | rank(nc G) honest | coef mod nc | (K0) | slices (A) | nu, reserve, spendable | matching deficiency | dead words |
|---|---|---|---|---|---|---|---|
| ks13 3,072 | 1,281 x30 | 13 x38 | 13 of 14 | 80 of 80 x38 | 80, 1,296, 1,776 | 0 x30 | 0 x30 |
| ks13 2,048 | 1,267 x30 | 7 x31 (honest, coset); 13 x2 (low, alias1) | 7 of 14 | 80 of 80 x33 | 80, 1,296, 752 | 0 x26, 1 x4 | 0 x26, 1 x4 |
| js2 3,072 | 1,145 x30 | 13 x38 | 13 of 14 | 63 of 63 x38 | 63, 1,024, 2,048 | 0 x30 | 0 x30 |
| js2 2,048 | 1,137 x30 | 13 x33 | 13 of 14 | 63 of 63 x33 | 63, 1,024, 1,024 | 0 x30 | 0 x30 |
| pay16 3,072 | 1,390 x30 | 13 x34 | 13 of 14 | 63 of 63 x34 | 63, 1,024, 2,048 | 0 x30 | 0 x30 |
| pay16 2,048 | 1,382 x30 | 13 x30 | 13 of 14 | 63 of 63 x30 | 63, 1,024, 1,024 | 171 x30 | 0 x26, 1 x4 |
| ksv17 3,072 | 1,803 x30 | 13 x31 | 13 of 14 | 64 of 64 x31 | 64, 1,040, 2,032 | 0 x30 | 0 x30 |
| ksv17 2,048 | 1,795 x12 | 13 x12 | 13 of 14 | 64 of 64 x12 | 64, 1,040, 1,008 | 609 x12 | 0 x10, 1 x2 |

Reading:
- At 3,072 pads the spendable pads (3,072 - reserve) exceed what the matching needs in
  all four geometries: deficiency 0 and no dead word on every mixer sampled (30 each),
  also for 20 random choices of K_mix per mixer where a K' exists. At 2,048 pads the
  matching is deficient at pay16 (171) and ksv17 (609) on every mixer, and 4 of 30 ks13
  and pay16 mixers, 2 of 12 ksv17 mixers, have a dead word. This is the quantity that
  3,072 pads visibly repairs. Minimum free pads of a mixed word at 3,072: 2 to 5 (ks13),
  2 to 5 (js2), 1 to 4 (pay16), 2 to 4 (ksv17). So "no dead word" held with small margin
  per word on these samples; it is a property of the sampled mixers, not a bound on the
  probability over mixers.
- ks13 at 3,072: no K' in the sense of the L0+ theorem exists (|K_U| < del = 130; only 29
  mixed blocks, all used). The matching numbers for ks13 are for "all mixed blocks".
  Whatever proof uses K' needs a separate argument for this geometry.
- (K0) is 13 of 14, not 14 of 14, in every geometry at 3,072 (and 7 of 14 at ks13 2,048).
  If a proof needs the coefficient rows to be fully independent modulo the rest with
  gamma_0 := 0, the measured value is one short. I report the number; I did not analyse
  which of the 14 is dependent.
- O-rows modulo nc on the pads: 13 of 13 on honest dumps at 3,072; 12 of 13 on ks13
  forced `alias0` and `fibre`. For those two, a'_x - rank((nc + O + lanes x) G) = 1,
  i.e. the L0+ row decomposition is off by one there, while d_x itself stays 15 or 16.

### 3.4 Proof size and time, 2,048 vs 3,072

`mode=x5-time`, 3 runs x 8 transcripts per cell = 24, medians, 2 rayon threads, shared
machine (load 3 to 5): rough. `R/logs/timing.log`. Sizes are opening-proof bytes of the
harness claim, not full circuit proofs.

| N, data | pads | proof bytes median (min..max) | commit s | prove s | verify s |
|---|---|---|---|---|---|
| 2^13, 3,692 | 2,048 | 43,344 (42,528..43,808) | 0.0073 | 0.0095 | 0.0017 |
| | 3,072 | 43,248 (42,496..43,648) | 0.0106 | 0.0147 | 0.0034 |
| 2^16, 30,916 | 2,048 | 49,600 (48,688..49,904) | 0.220 | 0.153 | 0.0142 |
| | 3,072 | 49,360 (48,944..50,064) | 0.232 | 0.148 | 0.0095 |
| 2^16, 62,280 | 2,048 | 49,408 (48,592..49,872) | 0.211 | 0.155 | 0.0187 |
| | 3,072 | 49,488 (48,944..50,000) | 0.216 | 0.158 | 0.0186 |
| 2^17, 114,581 | 2,048 | 59,728 (59,088..60,592) | 0.415 | 0.285 | 0.0256 |
| | 3,072 | 59,664 (59,024..60,560) | 0.414 | 0.289 | 0.0324 |

Proof size: no change beyond the spread of the Merkle multiproofs (as expected: N, the
query counts and the view length do not depend on the pad count for these circuits).
Prover time: no difference I can resolve at 2^16 and 2^17 (within a few percent, inside
the noise of a shared machine). At 2^13 the medians are about 1.5x higher at 3,072 (a few
milliseconds); the noise at that scale is large and I do not claim the factor. The mask
sampling itself is 1 to 10 ms in both.

## 4. Executing prover against the model

### 4.1 Replay (linear map pads -> view, level-0 rows)

The real prover is re-run with the recorded sampled strings on iota(D) and on
G e_j + iota(D) for pad unit vectors e_j; the differences give column j of the map
pads -> (verifier view, committed level-0 probe rows). Compared entry by entry with the
harness matrices; plus random pad vectors for linearity; plus all committed level-0 rows
of `Oracle::rows` against the harness encoder.

| run (3,072 pads) | columns | view entries | probe-row symbols | random vectors | committed rows | mismatches |
|---|---|---|---|---|---|---|
| ks13 seed 9301 full | 3,072 | 1,344 x 3,072 | 76 x 16 x 3,072 | 8 | 8,192 | 0 |
| ks13 seed 9302 full | 3,072 | 1,344 x 3,072 | 75 x 16 x 3,072 | 8 | 8,192 | 0 |
| js2 seed 9102 full | 3,072 | 1,438 x 3,072 | 80 x 16 x 3,072 | 4 | 262,144 | 0 |
| js2 seed 9103 full | 3,072 | 1,438 x 3,072 | 80 x 16 x 3,072 | 4 | 262,144 | 0 |
| js2 seed 9101 | 512 | 1,438 x 512 | 80 x 16 x 512 | 4 | 262,144 | 0 |
| pay16 seed 9401 | 128 | 1,438 x 128 | 80 x 16 x 128 | 2 | 262,144 | 0 |
| ksv17 seed 9201 | 64 | 1,954 x 64 | 80 x 16 x 64 | 2 | 524,288 | 0 |
| ksv17 seed 9203 | 256 | 1,954 x 256 | 80 x 16 x 256 | 2 | 524,288 | 0 |

So for ks13 and js2 the full linear map of the executing prover at 3,072 pads was
extracted (two transcripts each) and equals the harness matrices exactly; for pay16 and
ksv17 only a subset of the pad columns was replayed (128 and 64 / 256 of 3,072).
Logs: `R/logs/replay*_p3072*.log`.

### 4.2 Standalone model `mx.c` against the harness

`mx` rebuilds V, G and the level-0 rows from the public header alone (its own field
arithmetic and FFT) and compares with the dumped harness matrices entry by entry, then
recomputes a and d.

| tag | full dumps | RESULT AGREE | entries compared | mismatches | header-only runs (a equal) |
|---|---|---|---|---|---|
| ks13 3,072 | 14 | 14 | 129,736,704 | 0 | 24 (a equal on all 38) |
| ks13 2,048 | 6 | 6 | 39,337,984 | 0 | 27 (33) |
| js2 3,072 | 14 | 14 | 137,269,248 | 0 | 24 (38) |
| js2 2,048 | 5 | 5 | 33,173,504 | 0 | 28 (33) |
| pay16 3,072 | 7 | 7 | 68,868,096 | 0 | 27 (34) |
| pay16 2,048 | 1 | 1 | 6,860,800 | 0 | 29 (30) |
| ksv17 3,072 | 2 | 2 | 23,212,032 | 0 | 29 (31) |
| ksv17 2,048 | 1 | 1 | 7,933,952 | 0 | 11 (12) |

The three replay dumps of queue 5 also give RESULT AGREE (a 1,294 / 1,158 / 1,816).
Caveat: `mx.c` descends from the same family of model code as the earlier `rkx` tools
and was written with knowledge of the Rust source; it is an independent implementation
of the arithmetic, not an independently derived specification.

## 5. What this does and does not establish

Established by execution (for the exact parameters of 1.6):
- with `PAD_WORDS = 3072` the crate builds; the list of 1.2 / 1.3 is what fails; after
  the edits of `R/fix/tests_p3072.diff` and five regenerated fixtures the hinoki suite
  passes;
- honest proofs verify at all four geometries; proof size and prover time are unchanged
  within noise;
- on the transcripts listed, the executing prover's pad map equals the model's, and every
  unopened level-0 row has d_x >= 15 (16 on all honest rows at 3,072).

Not established:
- any probability bound. "d_x >= 15 on 30 transcripts" is compatible with a bad event of
  probability 2^-10. The 2^-100 claim needs the proof; these runs only fail to refute it
  and confirm that the model the proof talks about is the one the prover executes.
- anything about adversarially chosen positions beyond the listed families.
- the ZK statement itself (simulator, hiding of the unsalted leaves); d_x >= 2 is the
  hypothesis of that argument, not its conclusion.

Gaps of this run:
1. ksv17 at 2,048 pads: 12 transcripts, not 30. All other cells have 30.
2. Forced sets were run on one transcript per tag (two seeds for ks13); pay16 and ksv17
   only a subset of variants (ksv17: `low` only).
3. Replays for pay16 and ksv17 cover 128 and 64 / 256 of the 3,072 pad columns.
4. L0+ objects (-L mode) on 2 to 11 dumps per tag, not on all 30.
5. Orchard `recovery` tests: 7 long tests not finished; other crates' test suites not
   run at 3,072; the key-switch test variant with grinding 14 not measured.
6. Harness proves a synthetic packed claim, not a circuit proof (circuit-level proofs
   were exercised only through the test suites of 1.2 / 1.3).
7. Timings on a shared machine.
8. (K0) measured 13 of 14 and ks13 has no K' - both are facts a proof at 3,072 pads has
   to accommodate; I did not check them against the current statement of the theorem.

## 6. Files

- `R/pad3072.diff`, `R/instrumentation.diff`, `R/fix/tests_p3072.diff`,
  `R/harness_changes.diff`
- `R/ws` (3,072 pads), `R/ws-fix` (3,072 pads + test fixes + regenerated fixtures)
- `R/rank/src/experiment5.rs`, `R/rank/model/mx.c`, `R/matchdef.py`, `R/summarize5.py`,
  `R/run.sh`, `R/post.sh`, `R/queue*.sh`, `R/timing.sh`
- logs `R/logs/`: `hinoki_tests_p3072.log`, `hinoki_fix_pass2.log`,
  `orchard_recovery_p3072.log`, `<tag>.rust.log` and `<tag>.mx.log` for tags
  `ks13_p3072`, `ks13_p2048`, `js2_p3072`, `js2_p2048`, `js2_p2048_b`, `pay16_p3072`,
  `pay16_p2048`, `pay16_p2048_b`, `ksv17_p3072`, `ksv17_p3072_b`, `ksv17_p2048`,
  `ksv17_p2048_b`, `ks13_p3072_extra`, `ks13_p2048_extra`, `js2_p3072_extra`,
  `replay*_p3072*.log`, `timing.log`
- tables: `python3 R/summarize5.py ks13_p3072 js2_p3072 pay16_p3072
  ksv17_p3072+ksv17_p3072_b ks13_p2048 js2_p2048+js2_p2048_b pay16_p2048+pay16_p2048_b
  ksv17_p2048+ksv17_p2048_b`
