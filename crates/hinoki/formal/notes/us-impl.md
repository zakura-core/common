# us-impl: the hybrid salt removal implemented on scratch copies, and attacked

> **Corrected after review.** This note was corrected by the consolidation according to
> `us-review.md`; the consolidated statement is `unsalt-sound.md`, which wins wherever the two differ.
> Corrections made in this note: none to the content. Reviewer's re-runs: the diff applies and the hinoki suite passes after
> regeneration (209 / 0 / 1, own copy); the decoder leniency of section 9 is confirmed. NOT re-run by
> anyone else: the 918,724 mutants, the stock suite, orchard, halo2_gadgets and the bare-metal builds.
> Section 6.2's random-oracle argument 'that I did not write out' is written out in `us-proof.md` and
> `us-model.md`.

Task line `impl` of the round "salt removal soundness". This note is about the CODE: the diff of
`hybrid.md` section 9 applied, built, tested, its fixtures regenerated, and the patched verifier (P_h)
and the stock verifier (P, control) attacked with mutated and maliciously produced proofs. It proves
nothing. A test that finds no accepted forgery is evidence about the mutations tried, not a soundness
statement; the soundness argument is the business of the other lines of this round.

Nothing under `/home/user/common/crates/*/src` was modified, nothing was committed (`git status` at the
end shows only the Lean line's two files). All work is under
`U = /tmp/claude-0/s/819529963963/scratchpad/us/impl/` (section 11). The machine has 4 cores and my
jobs ran concurrently with each other, so every wall-clock number is rough.

Status words. RUN: executed here, log named. READ: read in the source. MEASURED: numbers from runs,
for those runs only.

Builds compared:

| name | source | copy |
|---|---|---|
| stock (P) | the crate as it is | `U/ws-s` |
| hybrid (P_h) | repo + `hybrid.clean.diff` + pinned digests and fixtures regenerated | `U/ws-c` (clean), `U/ws-h` (the same + test harness) |
| hybrid-3072 | hybrid + `PAD_WORDS = 3072` + the test edits of `r3k-run.md` 1.2 | `U/ws-h3072` |
| nf | hybrid with the frame flag reverted to `0b1100_0000` (experiment only) | `U/ws-nf` |
| nfa | nf with the unsalted leaf under `HinokiA1` instead of `HinokiB1` (experiment only) | `U/ws-nfa` |

---------------------------------------------------------------------------------------------------
## 0. Summary

1. **The diff applies as it is and compiles.** `hybrid.clean.diff` (126 insertions, 47 deletions, 3
   files): `git apply --check` passes at the repository root, `patch -p1` applies without offset. No
   repair of the source hunks was needed. What it lacks is test data: 8 pinned key digests in 4 hinoki
   test files, 5 hinoki proof fixtures, and in orchard 6 pinned key digests, 1 pinned device-proof
   digest and 2 stored proofs. Final diff: `U/hybrid_final.diff` (7 files, 134 insertions, 56
   deletions, text), `U/hybrid_final_with_fixtures.patch` (+ the 5 hinoki fixtures),
   `U/hybrid_final_all.patch` (+ the 9 orchard files); `git apply --check` passes for all three.
2. **Test suites (RUN).** hinoki: stock 209 passed / 0 failed / 1 ignored; hybrid with the repository's
   digests and fixtures 201 / 8 (all 8: pinned key digest or stored proof); hybrid final 209 / 0 / 1,
   with `device-key,device-prover,merkle-batches,xof-batches,parallel-projection,
   unstable-temporary-products` 230 / 0 / 1 plus the `device_key` integration test. orchard
   `--lib recovery`: 87 passed / 34 failed before regeneration (all 34: "compiled ... key differs from
   the pinned digest"), 121 / 0 after; `--test join_split` 1 / 2 -> 3 / 0; `--test key_switch_device`
   0 / 1 -> 1 / 0. halo2_gadgets hinoki tests 53 / 0. The two bare-metal CI builds compile. No failure
   is a bug of the change. Section 2.
3. **With `PAD_WORDS = 3072` (RUN):** the same 8 failures and no others (206 / 8 of 214), then 214 / 0
   after replacing the same 8 digests and regenerating the 5 fixtures; with all features 235 / 0 / 1.
   The 8 key digests are the same strings as at 2,048 pads (the pad count is in no digest, as
   `r3k-run.md` 1.4 found). Section 2.4.
4. **Proof size (MEASURED).** The fixed part of the BEEP opening shrinks by exactly 32 bytes per level-0
   query: 1,856 bytes (58 queries, key-switch authorization) and 1,216 bytes (38 queries, both Recovery
   sizes). Stored Recovery proof 70,404 -> 68,420 bytes, stored key-switch device proof 59,062 ->
   57,782. Section 7.
5. **No accepted forgery, in either build.** Hybrid: 918,724 mutated or maliciously produced proofs
   (841,424 against the BEEP verifier at the three pinned geometries and one small one, 65,308 complete
   encoded proofs of the five hinoki fixtures, 11,992 mutants of the two real stored orchard proofs),
   0 accepted. Stock control: 210,695, 0 accepted. Of these, the random-mutation runs alone are
   102,000 at the three pinned geometries (hybrid, BEEP level) + 11,992 on the real circuits.
   Separately the Merkle multiproof verifier: every position set of every tree with 2 to 16 leaves,
   2,020,255 bad inputs, 0 accepted. Sections 4 to 6.
6. **Every derived query position is checked against the root (READ and RUN).** One multiproof check
   per level over all derived positions; every single-bit change of an opened row, a sibling or a salt
   that I tried (329,216 flips cover every bit of one whole key-switch-geometry proof) is rejected by
   the Merkle check of its level, never later. Section 5.3.
7. **Cross-protocol (RUN).** No P proof is accepted by the P_h verifier and no P_h proof by the P
   verifier: 5 hinoki fixtures and 2 orchard fixtures in both directions, 8 BEEP-level proofs per
   direction as they are and after exact reformatting (salts stripped / inserted). Frames differ in one
   bit (`0x20` of the first frame byte), all key digests differ. With the frame flag removed (nf) the
   proofs are still rejected, at the level-0 Merkle check, because of the leaf personalisation. With
   the personalisation removed as well (nfa), a P_h-style level-0 opening with its position tags written
   as salts PASSES the stock level-0 Merkle check: structurally the unsalted leaf is the salted leaf
   with salt := position tag. Section 6.
8. **Parser leniency found: one, pre-existing, harmless.** The decoder checks only that the BEEP part's
   length is in the range the policy allows (a range of sibling counts), so it decodes most P proofs
   under a P_h key and the reverse (the 32-byte salts look like siblings to it). Every such proof is
   rejected by verification, which checks the exact sibling count and that no byte is left. No trailing
   byte, truncation or resized stream was accepted (section 5.2).
9. **The repository contains no soundness proof of the salted protocol** (READ): `docs/protocol.md`
   section 11 says "A composed analysis still needs to establish round-by-round soundness, end-to-end
   classical security in the random-oracle model, and zero knowledge". Section 3.6.

What this note does not establish is in section 10.

---------------------------------------------------------------------------------------------------
## 1. Setup

Copies made with `tar` (no `target`, no `.git`, no `formal`): 45 MB each. Toolchain of the repository
(`cargo 1.97.1`). Each workspace has its own target directory.

A mistake I made and repaired: I first built `ws-h3072` into the target directory of `ws-c`. cargo
derives the same unit hash for the two copies and did not rebuild, so that run re-executed the `ws-c`
test binary (209 tests, no failure) and its "regeneration" step overwrote three `ws-c` fixtures with
other valid hybrid proofs. I restored the fixtures, renamed the five logs to `INVALID_*`, and re-ran
hybrid-3072 in its own target directory; `ws-c` was re-tested afterwards (`hinoki_clean_final_recheck.log`,
209 / 0 / 1). No number in this note comes from the invalid run.

Test harness (`U/harness_hinoki.diff`, in `ws-h` and `ws-s`, never in `ws-c`):

* `U/scripts/instrument.py`, `instrument2.py` add to `pcs/beep/mod.rs` a `trace` module: under
  `cfg(test)` the verifier records every byte segment it reads with a label and level, the query
  positions it derives, the result of each Merkle check, and a prover hook that corrupts one value the
  prover sends and lets it continue (section 5.5). In a non-test build the module is two inline
  functions, `mark` (empty) and `keep_going` (constant `false`). The verifier's control flow is
  unchanged: `keep_going` is consulted only when a witness is present.
* `pcs/beep/us_attack.rs` (BEEP level), `pcs/us_commit_attack.rs` (Merkle and hash level), a helper
  `us_full_attack` in `proof/tests/mod.rs` with callers in three test files (complete proofs), and one
  test appended to each of two orchard test files. The same files in both builds; the two builds differ
  by a constant `US_HYBRID`, a one-line shim for `commit`, and the hybrid-only hash checks.

The orchard and halo2_gadgets runs use `ws-h` with hinoki compiled as a dependency, i.e. the non-test
build in which the harness is compiled out. `ws-c`, without any harness, passes the hinoki suite.

---------------------------------------------------------------------------------------------------
## 2. The diff, the suites, regeneration

### 2.1 hinoki (RUN; `cargo test -p zakura-hinoki --release`)

| build | passed | failed | ignored | log |
|---|---|---|---|---|
| stock | 209 | 0 | 1 | `hinoki_stock.log` |
| hybrid diff only | 201 | 8 | 1 | `hinoki_hybrid_stockfixtures.log` |
| hybrid final (`ws-c`) | 209 | 0 | 1 | `hinoki_clean_final.log`, `_recheck.log` |
| hybrid final, six features | 230 (+1 `tests/device_key.rs`) | 0 | 1 | `hinoki_clean_final_features.log` |

The 8 failures of the diff alone, all expected by `hybrid.md` section 9:

| test | cause |
|---|---|
| `aligned::aligned_key_digests_and_proof_are_fixed` | 2 key digests; then `aligned.proof` |
| `binary_circuit::separated_words_verify_the_pinned_proof` | key digest; then `words.proof` |
| `binary_circuit::layered_products_verify_the_pinned_proof` | key digest; then `layered.proof` |
| `binary_circuit::prepared_verifier_accepts_original_proofs_and_rejects_changed_inputs` | `words.proof` (a P proof) does not verify |
| `known_answers::product_gate_digests_are_pinned` | key digest |
| `known_answers::binary_circuit_answers_are_pinned` | key digest; then `binary_circuit_proof.bin` |
| `known_answers::indexed_lookup_answers_are_pinned` | key digest; then `indexed_lookup_proof.bin` |
| `tests::private_advice_inlining_keeps_the_public_increment_constraint` | key digest (byte array) |

Circuit digests do not change (the frame is in the key digest, not in the relation digest). The device
tests that compare the device prover with the stock prover byte for byte pass unchanged (both sides
draw one seed fewer). The AVX2 batched leaf path (`merkle-batches`) with the new personalisation is
covered by the diff's own extension of `salted_leaf_batches_match_individual_hashes`, which passes.

Key digests before and after (RUN, `full_*` logs; frame byte 0 is `cd` -> `ed` at N = 2^13):

| key | stock | hybrid |
|---|---|---|
| words (6-8) | `51656963...bf52e` | `23ec3df1...b1e61` |
| aligned (separated) | `a2bc73b4...22cf` | `775b5c09...6437` |
| layered | `746d4f3e...c803` | `13e41887...2aec` |
| indexed lookup (6-8~14-10, 18) | `4afd4176...ed92` | `c0193a2f...e3d4` |
| binary circuit (6-8~14-10, 18) | `094a416d...60b1` | `348c6b2f...8dd6` |

### 2.2 orchard, halo2_gadgets, bare metal (RUN, on `ws-h`)

| command (`cargo test -p zakura-orchard --release ...`) | diff only | after regeneration |
|---|---|---|
| `--features recovery-circuit,zip32-addresses --lib recovery` | 87 passed, 34 failed | 121 passed, 0 failed |
| `... --test join_split` | 1 passed, 2 failed | 3 passed |
| `--features recovery-circuit,zip32-addresses,key-switch-device,test-device-key --test key_switch_device` | 0 passed, 1 failed | 1 passed |
| the same features, `--lib recovery::key_switch::authorization::tests device_key` | not run | 13 passed |

All 34 + 2 + 1 failures have one cause: the compiled key's digest differs from the pinned one (13 + 2
"Recovery key", 9 "key switch authorization key", 5 "payment key", 2 "key switch validity key", 3
digest assertions; the two `join_split` tests the same; the device test "the key is not the key switch
authorization key"). Regeneration: `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1` on the tests that write
(`key_matches_the_pinned_digest`, `keys_match_the_pinned_digests`, `stored_join_split_proof_verifies`,
`verifies_a_device_proof`, `device_key_matches_the_statement`, `--test key_switch_device`), twice,
because the digests are compiled in (`orchard_h_regen.log`). Files that changed, compared with the
repository (`U/fixtures-hybrid-orchard/`):

| file under `crates/orchard/src/circuit_data/` | repository | hybrid |
|---|---|---|
| `circuit_description_ironwood_recovery`, `_recovery_5`, `_payment`, `_payment_5`, `_key_switch_authorization`, `_key_switch_validity` | 32 bytes each | other values |
| `circuit_device_proof_digest_ironwood_key_switch_authorization` | 32 bytes | other value |
| `circuit_proof_test_case_ironwood_recovery.bin` | 70,756 bytes | 68,772 bytes (proof 70,404 -> 68,420) |
| `circuit_proof_test_case_ironwood_key_switch_authorization_device.bin` | 59,062 bytes | 57,782 bytes |

The device key (`.zst`), its digest and the device frames did not change.

`cargo test -p zakura-halo2-gadgets --release --features unstable-hinoki --lib hinoki`: 53 passed, 0
failed (`gadgets_h_hinoki.log`). `cargo build -p zakura-hinoki -p zakura-halo2-gadgets --target
thumbv7em-none-eabihf --no-default-features --features
zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki` and `cargo check -p zakura-hinoki
--no-default-features --features device-prover` on `ws-c`: both exit 0 (`thumb_c.log`).

Not run: orchard outside the filter `recovery`, `orchard-legacy`, `sensei`, `zcash_proofs`, benches.

### 2.3 What a real switch needs beyond the three source files

8 digest strings in `proof/tests/{aligned,binary_circuit,known_answers,mod}.rs`; 5 hinoki fixtures; 9
orchard files; in that order (hinoki first). All in `U/hybrid_final_all.patch`. `docs/protocol.md`
(lines 77, 337, 349: "hashes each row with a salt") and `docs/piop.md` ("Hash domains and byte
streams") would have to describe the new leaf; I did not edit docs.

### 2.4 Together with `PAD_WORDS = 3072` (RUN, `ws-h3072`)

Source: hybrid diff + `PAD_WORDS = 3072` + the test edits of `r3k-run.md` 1.2 (one hunk of that diff
needed a hand merge next to the hybrid's frame assertions: sizes 30,000 / 30,100 -> 29,000 / 29,100).
Diff against the repository: `U/hybrid3072.diff` (8 files, 219 insertions, 66 deletions, incl. the 5
regeneration helpers). First run 206 passed / 8 failed (the same 8 tests); after the digest
replacement and regeneration 214 / 0 / 1 (`hinoki_h3072_final.log`), with the six features 235 / 0 / 1
plus `device_key` (`hinoki_h3072_features.log`). Fixture sizes at 3,072 pads: `aligned.proof` 55,794,
`words.proof` 56,186, `layered.proof` 55,746, `binary_circuit_proof.bin` 50,170,
`indexed_lookup_proof.bin` 49,550 (`U/fixtures-hybrid3072/`). The two changes do not interact in the
code: one touches the mixer layout, the other the leaf hash and the wire. orchard was not run at 3,072
pads with the hybrid (`r3k-run.md` / `rp-impl.md` ran it without). The attack runs below are at 2,048
pads.

---------------------------------------------------------------------------------------------------
## 3. What the implementation does: facts the soundness argument needs (READ; RUN where said)

File names are under `crates/hinoki/src/`; line numbers are of the repository (stock) files.

### 3.1 Hashes and their domains

| use | function | personalisation | input bytes | where |
|---|---|---|---|---|
| internal node | BLAKE2s-256, unkeyed | `HinokiN1` | left (32) \|\| right (32) = 64, exactly one block | `pcs/commitment.rs` `hash_node` l.593 |
| salted leaf (P: both trees; P_h: level 1) | BLAKE2s-256, unkeyed | `HinokiA1` | salt (32) \|\| lane values, each 16 bytes little-endian; no length, no position | `hash_salted_leaf` l.607, `hash_row` l.613 |
| unsalted leaf (P_h level 0) | BLAKE2s-256, unkeyed | `HinokiB1` (new) | position as u64 LE (8) \|\| 24 zero bytes \|\| 16 lane values (256) = 288 | diff: `hash_bound_leaf`, `position_tag` |
| unsalted test leaf | the same | `HinokiL1` | row only | `cfg(test)` only, l.455 |
| every transcript, key digest, work check, mixer | BLAKE2s-256, unkeyed | `HinokiS1` | u64 LE label length \|\| label \|\| ... | `suite.rs` `domain` l.24 |
| salt, mask, binary-weight streams | keyed BLAKE2Xs, no personalisation | key = seed, message = `Hinoki/S1/...` | `suite.rs` l.39-47 |

Leaf input lengths: 288 bytes at level 0 (16 lanes, `FIRST_FOLD_LOG = 4` is a constant); 160 bytes at
level 1 for the pinned profiles (`recursive_k = 3`, 8 lanes), 288 bytes if `recursive_k = 4`.
`HinokiB1` occurs nowhere in the workspace today (grep). RUN (`us_hash_inputs_and_domains`, both
builds; `us_variant_checks`, hybrid): the library's salted leaf, node and unsalted leaf equal plain
`blake2s_simd::Params::new().personal(..).hash(..)` of the byte strings written above, for 8 and 16
lanes and 10 positions; the six personalisations (`N1`, `A1`, `B1`, `S1`, `L1`, none) give six distinct
digests of the same 64-byte and leaf-sized inputs.

Observation (pre-existing, not a defect I can exploit): in P the two trees' leaves share `HinokiA1`,
and with `recursive_k = 4` (allowed by `Policy::new`, used by no pinned profile) both leaf inputs are
288 bytes of the same format, so nothing in the hash separates a level-0 leaf from a level-1 leaf; they
are separated only by belonging to different roots. P_h separates the two trees' leaves by
personalisation for every profile.

### 3.2 The Merkle check binds the position; the tree shape is fixed by the parameters

`commitment::verify` (l.850): rejects unless the positions are non-empty, strictly increasing, below
the leaf count, as many as the leaf hashes, and the sibling count equals `sibling_count(positions)`
exactly; then recomputes the root bottom-up, placing each hash left or right by the parity of its index
at every height (`walk`, l.801), for exactly `log2(leaves)` heights, and compares with the root. So the
path determines the position, a node cannot stand for a leaf (the height is not taken from the proof),
and every supplied leaf hash is consumed. The leaf count comes from the policy, not from the proof.
In P the position enters only through the path; in P_h it is also in the leaf preimage.

RUN (`us_multiproof_exhaustive`, identical result in both builds): for every non-empty position set of
every tree with 2, 4, 8, 16 leaves (65,808 sets) the honest multiproof verifies, and 2,020,255 bad
inputs are all rejected: each opened leaf changed in one bit or replaced by another leaf of the tree,
each sibling changed, one sibling dropped at either end or one added, the same hashes claimed at the
position set shifted by one (with that set's own siblings and with the original ones), a duplicated
position, two swapped positions, a position out of range, the tree declared one level higher or
lower, and an internal node presented as a leaf (it verifies against a tree declared half as large and
never against the real size). `us_multiproof_random`: 400 trees of 2^5 to 2^12 leaves with dense
position sets (31,897 pairs of queried sibling leaves), 205,450 single changes, 0 accepted.

### 3.3 Query positions

`Transcript::positions` (`pcs/beep/mod.rs` l.699) draws field elements from the transcript and inserts
`bits & (positions - 1)` into a `BTreeSet` until it holds `queries` elements: the positions are
distinct and sorted by construction, exactly `queries` of them, and the prover has no way to supply or
repeat one. They are derived after the query proof of work and before any row is read.
RUN (`us_geometry_and_format`): at the four geometries the verifier derives 58 / 33, 38 / 28, 38 / 28
and 66 / 54 sorted distinct positions and performs exactly two Merkle checks, `(level 0, leaves)`,
`(level 1, leaves)`.

### 3.4 What is absorbed into the Fiat-Shamir transcript

Outer transcript (`proof/mod.rs` l.204): domain, relation digest, row log, instance with lengths,
**root of the level-0 tree, the 6-byte frame**, a tag, mixer seed, binding values. The opening's own
transcript (`bind_policy`, l.252): root, frame, data-word count, mixer seed; then binding values,
context, all weights, target. The ring-switch exchange (`pcs/mod.rs` l.330) absorbs root and frame
again. So the frame, and with it the hybrid's flag bit, is in every transcript from before the first
challenge.

Inside the opening every value read from the wire is absorbed with a marker and its length: DEEP
evaluations, round polynomials, nonces, the level-1 root, pin claims, the final message, **the opened
rows** (`fields`), **the siblings and the salts** (`framed_bytes`, one absorb per 32 bytes). At the
final level the omitted lane is reconstructed and the full rows are absorbed.

Order at a level: query work -> positions squeezed -> rows read and absorbed -> siblings -> salts ->
Merkle check -> (level 0 only) batch work and the next challenges. The rows, siblings and salts of
level 0 therefore influence the level-1 batching challenge; those of level 1 influence nothing.

P_h changes exactly one thing here: the 38 (58) level-0 salts are neither read nor absorbed, and
nothing is absorbed in their place. The position tags are not absorbed; they are functions of positions
the transcript already determines.

### 3.5 Which verifier checks involve a salt

One: the leaf hash fed to the Merkle check (`hash_salted_leaf(row, salt)`, l.956-961). The verifier
places no constraint on a salt's value; the prover may send any 32 bytes for which the leaf hash is
under the root. No other check, no length other than 32 bytes per query, reads a salt.

### 3.6 Decoder

`HinokiProof::from_bytes` (`proof/proof_encoding.rs` l.31): root, mixer seed, binding values, nonce
(104 bytes), three length-prefixed streams and one fixed-length block. Exact lengths are enforced for
the Pallas stream, the bit sumcheck and the reduction; for the opening only `accepts_proof_len`: the
BEEP part minus its fixed size must be a multiple of 32 within `[min, max]` siblings, and no byte may
follow the last stream. The exact sibling counts, and that the BEEP reader ends exactly at the end
(`matches!(transcript.wire, Wire::Verify([]))`, l.1035), are verification's. The hybrid changes the
fixed size by `32 * queries(level 0)` and nothing else.

### 3.7 No written soundness proof of P in the repository

`docs/protocol.md` section 11: the parameter analysis "uses BEEP Theorem 4.6 and list-decoding cutoffs
inside the Johnson radius"; "The raw query bounds give 111.03 and 111.50 bits. Summing the two error
bounds after crediting 18 bits of work per query stage gives about 128.24 bits in the work model";
and "A composed analysis still needs to establish round-by-round soundness, end-to-end classical
security in the random-oracle model, and zero knowledge." `docs/piop.md` "Error budget": "Each
challenge aims for a round-by-round error of about 2^-128, with no margin for the losses of a composed
analysis." `orchard/.../key_switch/authorization.rs` l.94: "Hinoki's complete soundness and
zero-knowledge analyses are still open." So any statement about P_h can only be relative to P, or
conditional on a soundness theorem for P that the repository does not contain. Neither document
claims knowledge soundness.

---------------------------------------------------------------------------------------------------
## 4. Geometries attacked

BEEP level (`pcs/beep/us_attack.rs`): `beep::prove` / `beep::verify` on a random message and random
weights, with exactly the policies of the pinned circuits (RUN, `us_geometry_and_format` asserts the
query counts):

| name | `Policy::new(...)` | N | queries | positions | frame stock / hybrid | BEEP bytes (one proof) |
|---|---|---|---|---|---|---|
| ks13 | `(13, [4,7], 13, 3, 3_692, Some([12,11]))` | 2^13 | 58 / 33 | 8,192 / 8,192 | `cd..` / `ed 0d 04 54 03 47` | 41,440 |
| rec16 | `(16, [6,8], 18, 3, 34_525, Some([14,10]))` | 2^16 | 38 / 28 | 262,144 / 131,072 | `d0..` / `f0 12 04 76 03 38` | 47,536 |
| rec17 | `(16, [6,8], 18, 3, 100_656, Some([14,10]))` | 2^17 | 38 / 28 | 524,288 / 262,144 | `d1..` / `f1 12 04 76 03 38` | 58,032 |
| small12 | `(12, [4,5], 0, 3, 1_000, None)` | 2^12 | 66 / 54 | 4,096 / 1,024 | `cc..` / `ec 00 04 04 03 05` | 44,080 |

small12 is pinned nowhere; it is there because its queries are dense enough for queried leaves to be
siblings of each other (11 such pairs in the 4 proofs of the structural run) and its query work is 0
bits, so a changed transcript is not stopped by a stale nonce before the positions are derived.

These proofs are honest openings of random messages, not of real witnesses; the statement
(root, mixer seed, binding values, context, weights, target) is what `pcs/mod.rs` would pass.

Complete proofs: the five hinoki fixtures (all N = 2^13; three with ladder 6-8 and no query work, two
with 6-8~14-10 and 18 bits) through `HinokiProof::from_bytes` + `HinokiKey::verify`; and the two real
stored proofs of orchard, Recovery (2^16 packed words, 34,525 data words, 6-8~14-10) through
`RecoveryKey::decode_proof` + `verify_instances`, key-switch authorization (2^13, 4-7~12-11) through
`KeySwitchAuthKey::verify`. No real proof at N = 2^17 was mutated (BEEP level only).

---------------------------------------------------------------------------------------------------
## 5. Attacks and counts (RUN)

"Accepted" means the verifier returned true for bytes different from the honest proof. In every run
below the count is 0. Logs: `U/logs/beep_{hybrid,stock}_*.log`, `full_*`, `orchard_*_attack.log`;
`grep -l ACCEPTED U/logs/*.log` is empty.

### 5.1 (a) Bit flips in every field

BEEP level, one honest proof per geometry (`us_bitflips`). The verifier's read trace gives the
segments: per level DEEP evaluations, round polynomials, fold / batch / query nonces, the opened rows,
the siblings, the salts; the level-1 root, pin claims, final message.

| geometry | hybrid: flips | scheme | stock: flips | scheme |
|---|---|---|---|---|
| ks13 | 329,216 | every bit of the 41,152-byte proof | 44,048 | one bit of every byte; every bit of roots and nonces |
| small12 | 349,312 | every bit (43,664 bytes) | 47,360 | as ks13 |
| rec16 | 25,424 | one bit of every 2nd byte, every bit of roots and nonces | 13,856 | every 4th byte |
| rec17 | 8,664 | every 8th byte | 5,116 | every 16th byte |

In the sparse schemes each opened row still receives flips (rec16: 128 per level-0 row, rec17: 32),
each sibling and each level-1 salt at least one (rec17: 4 per 32 bytes).

The statement (`us_statement_flips`): every bit of the root, the mixer seed, the binding values and
the context, every bit of the target and 128 bits spread over the weights: 1,280 per geometry, 5,120
per build, 0 accepted in both builds.

Complete proofs (`us_attack_full_*`), hybrid: `words.proof` one bit of every 2nd byte (27,821), the
other four fixtures one bit of every 16th byte (3,057 to 3,509 each); for all five every bit of the
104-byte header and of the three length prefixes (928 each). Stock: every 8th / 32nd byte.

### 5.2 (b) Wrong shapes, truncation, extension, trailing bytes

Is an internal node pair parseable as a leaf? No (READ). The verifier never reads a leaf of
prover-chosen length: it reads `queries * lanes * 16` row bytes fixed by the policy and hashes exactly
`lanes` values behind a 32-byte tag or salt. A leaf preimage is 288 or 160 bytes under `HinokiB1` /
`HinokiA1`; a node preimage is 64 bytes under `HinokiN1`; the heights are fixed. The only way to
present one as the other is to put its bytes where the other is read, which was tried:

Structural mutants at BEEP level (`us_structural`, 4 proofs per geometry; 78 per proof in the hybrid,
85 in stock, the difference being the level-0 salt cases): sibling bytes written over an opened row;
a level-1 row's bytes inside a level-0 row and the reverse; the sibling segments of the two trees
exchanged; first two siblings swapped, siblings rotated, one dropped, one duplicated; a level-1 salt
dropped, all salts stripped, all zeroed; in the hybrid 38 (58) zero salts, and the position tags as
salts, inserted where P has the level-0 salts; truncation by 1, 2, 7, 8, 15, 16, 31, 32, 33, 64, 160,
288 bytes at the end and at the start; 1, 8, 16, 32, 64 bytes of 0x00 and of 0xff appended; the last 32
bytes repeated; the empty proof; the proof twice. 312 per geometry (hybrid), 340 (stock); 0 accepted.

Complete proofs, per fixture: 96 truncations, 192 extensions and the empty proof (all rejected by the
decoder); 54 resizings of the opening stream with the length prefix adjusted so that the framing is
consistent (1 to 2,112 bytes appended, removed, or inserted before the BEEP part; one more "sibling"
appended): 20 to 29 of the 54 are rejected by the decoder, the rest decode (the length is in the
allowed range) and are rejected by verification. 0 accepted.

Salted-format proof to the unsalted verifier and the reverse: section 6.

### 5.3 (c), (e) Reuse of rows, duplicates, and "is every position checked"

* Reuse: two opened rows swapped (with and without their salts), one row copied over another (with
  and without its salt), all rows and salts rotated by one query, at both levels, three pairs each
  (part of the 312 / 340 above): all rejected by the Merkle check of that level.
* Hybrid only (`us_bound_leaf_rejects_a_row_at_another_position`): a committer builds a 64-leaf tree
  whose leaf at position p is the hash of row p under the tag of position p xor 1. The verifier's leaf
  for row p at position p, and for the neighbour's row at position p, fail the Merkle check for all 64
  positions (0 of 128 accepted); the committed leaf itself verifies (control).
* Duplicate query positions cannot be presented: the verifier derives the set (3.3), and
  `commitment::verify` rejects a non-increasing list (tested in 3.2).
* (e) READ: one `commitment::verify` call per level receives all derived positions and one leaf hash
  per position, computed from the row read for that position; there is no early exit or batching that
  drops a position (3.2). RUN: in the every-bit run on ks13 (hybrid) all 118,784 flips in level-0
  rows, 93,440 in level-0 siblings, 29,568 in level-1 rows, 8,448 in level-1 salts and 58,368 in
  level-1 siblings were rejected by the Merkle check of their own level (`rejected_at_merkle` equals
  the number of flips for these labels; the test asserts it), and none of the flips elsewhere was. The
  same equality for rows, siblings and salts holds in small12 (135,168 row flips at level 0 among
  others; this geometry has sibling pairs among the queried leaves), rec16 and rec17 for the flips
  made, and in the stock build with the level-0 salts included. (In small12, which has no query work,
  flips of the level-1 root and of the pin claims are also rejected at a Merkle check: they change the
  root or the derived positions.) The coincidence cases are covered exhaustively for trees up to 16 leaves
  (3.2).

### 5.4 (d) The two roots

Per proof: the statement root and the level-1 root on the wire exchanged; the level-1 root replaced
by the level-0 root; the statement root replaced by the level-1 root. All rejected (at the query work
check, or at the level-0 Merkle check in small12 where there is no work). Every bit of both roots is
in 5.1.

### 5.5 A prover that re-grinds (malicious prover, not a mutation)

Most random mutants die at the next proof-of-work check, because any change to the transcript
invalidates the following nonce (13 to 18 bits). To get past that, `us_regrinding_prover` runs the
real prover with one value corrupted before it is sent (one bit of a DEEP evaluation, a round
polynomial, a level-0 row, a level-0 or level-1 sibling, a salt, the level-1 root, a pin claim, the
final message), after which the prover continues with its honest witness, absorbs the corrupted value,
grinds every later nonce again and ignores its own failed checks. Such a proof has valid work
throughout and can only be rejected by a Merkle or an algebraic check. 10 proofs per label, 110 per
geometry in the hybrid (120 in stock, which also has level-0 salts), all four geometries: 440 / 480
proofs, 0 accepted. Where they were rejected (identical pattern at all geometries):

| corrupted value | rejected by |
|---|---|
| level-0 row, level-0 sibling (stock: level-0 salt) | level-0 Merkle check |
| level-1 root, level-1 sibling, level-1 salt | level-1 Merkle check |
| DEEP evaluation or round polynomial of either level, pin claim, final message | the final inner-product check `dot(weights, message) == claim` |

This harness does not search for a cheating strategy; it shows that single wrong values are caught by
the check one would expect, with the work recomputed.

### 5.6 (g) Random mutants

BEEP level (`us_fuzz`), 13 mutation kinds drawn uniformly: one bit; 2 to 4 bits; a byte replaced; a bit
in a uniformly chosen segment (so that nonces and roots are hit); two 16-byte fields of a segment
swapped; two 32-byte chunks of rows / siblings / salts / root swapped, or one copied over another;
truncation by 1 to 96 bytes; 1 to 96 random bytes appended; 16 random bytes; 16 zero bytes; 16 or 32
bytes inserted or deleted at a segment boundary; two whole opened rows swapped. Mutants equal to the
original are skipped and counted separately.

| geometry | hybrid: honest proofs | mutants | accepted | stock: mutants | accepted |
|---|---|---|---|---|---|
| ks13 | 8 | 60,000 | 0 | 30,000 | 0 |
| rec16 | 4 | 30,000 | 0 | 10,000 | 0 |
| rec17 | 3 | 12,000 | 0 | 5,000 | 0 |
| small12 | 8 | 20,000 | 0 | 10,000 | 0 |

Where the hybrid ks13 mutants were rejected: level-0 Merkle 18,027, level-1 Merkle 10,765, after the
last read (length or leftover bytes) 9,781, final inner product 861, a work check 20,566. So about half
of the random mutants reach a Merkle check.

Complete hinoki proofs, 8 kinds (bits, bytes, 32- and 16-byte swaps, 16 random or zero bytes, the
opening resized with a consistent prefix): hybrid 5,997 + 4 x about 2,995 = 17,978; stock 5,989.
Real orchard proofs (`us_attack_stored_*`, 6 kinds): Recovery 5,994 (1,003 rejected by the decoder,
4,991 by the verifier), key-switch authorization 5,998, hybrid; 5,997 and 6,000, stock. 0 accepted.

### 5.7 Totals

| | hybrid | stock |
|---|---|---|
| BEEP level, three pinned geometries (5.1 statement and proof flips, 5.2-5.4, 5.5, 5.6) | 470,410 | 113,240 |
| BEEP level, small12 | 371,014 | 59,100 |
| complete hinoki proofs, 5 fixtures | 65,308 | 26,358 |
| real orchard proofs, 2 fixtures | 11,992 | 11,997 |
| total | 918,724 | 210,695 |
| accepted | 0 | 0 |

The stock counts are smaller on purpose (machine time); the control's role is to show the harness
behaves the same on the unpatched verifier, and it does: the same rejection points, with `salts0`
where P has level-0 salts.

---------------------------------------------------------------------------------------------------
## 6. (f) Cross-protocol

### 6.1 The diff as given

* Frames: byte 0 has one more flag bit (`cd/d0/d1 -> ed/f0/f1`); the frame is absorbed into the outer
  transcript, the opening transcript and the ring-switch transcripts, and hashed into the key digest
  (`update_key_digest`). All 5 hinoki key digests printed and all 6 orchard key digests differ (2.1,
  2.2). A verifier pinned to a P key digest does not have a P_h key.
* Stored proofs (RUN): each of the 5 hinoki fixtures of one protocol under the other protocol's key
  for the same circuit: decoded in all 10 cases (the lengths are inside the other decoder's range),
  verified in none. orchard: the stock Recovery proof under the hybrid key is refused by the decoder
  (its length is above the hybrid's range), the hybrid proof under the stock key decodes and is
  rejected; the key-switch proofs are rejected in both directions.
* BEEP level (`us_cross_protocol`; each build writes 2 honest proofs per geometry with their
  statements and segment offsets, the other build reads them): 8 stock proofs under the hybrid
  verifier as they are, and with the level-0 salts removed at the exact offset and at 6 nearby ones
  (56 variants); 8 hybrid proofs under the stock verifier as they are and with 38 (58) salts inserted
  at the exact offset: the position tags, zeros, 0xff (24 variants). 0 accepted. All are rejected at
  the first work check: the frame differs, so the transcripts differ from the first challenge on.

### 6.2 If the frames were bit-identical (experiments nf and nfa; not proposed)

* nf (flag reverted, leaf still `HinokiB1(tag || row)`): the 8 stock proofs, as they are and
  reformatted, are rejected by the nf verifier **at the level-0 Merkle check**; the 8 nf proofs under
  the stock verifier, as they are and with the tags inserted as salts, are rejected at the stock
  level-0 Merkle check. With identical frames and key digests, what binds the leaf format is the leaf
  hash itself: the personalisation and the tag are in the preimage of every leaf under the root.
* nfa (flag reverted and leaf `HinokiA1(tag || row)`): the 8 stock proofs are still rejected by the nfa
  verifier at the level-0 Merkle check (a stock prover's salts are not the tags). In the other
  direction, an nfa proof with its position tags written where P expects the level-0 salts **passes
  the stock verifier's level-0 Merkle check** in all 8 cases and is rejected only at the next work
  check, because the stock verifier absorbs the 38 (58) salts and the nfa prover did not.

What 6.2 shows, as a fact about the code and not as a theorem: the unsalted position-bound leaf is the
salted leaf with the salt set to the position tag. A P prover is free to choose its salts (3.5), so a
level-0 opening of the nfa variant IS a level-0 opening of P. The actual P_h differs from "P with the
extra verifier rule salt_i = tag(position_i)" in three relabellings only: the leaf personalisation
(`B1` for `A1`), the frame bit, and the tags not being absorbed. A verifier with an extra rule rejects
at least as much; whether the three relabellings preserve the success probability exactly is a
random-oracle argument (each personalised BLAKE2s an independent oracle; for the pinned profiles the
level-0 and level-1 leaf inputs of P already differ in length, 288 against 160 bytes; the tags are a
function of the transcript prefix) that I did not write out and that no run here can establish. I pass
it on as the shortest route I can see to "P_h is at least as sound as P", including extraction, since
an extractor for P applies to a prover of the restricted protocol unchanged.

---------------------------------------------------------------------------------------------------
## 7. Proof size (MEASURED)

BEEP opening, 16 honest proofs per geometry and build (`beep_*_sizes.log`). The fixed part is exact;
the sibling part varies with the positions drawn, so totals are means.

| geometry | fixed part stock -> hybrid | difference | level-0 salts | level-1 salts (kept) | mean total stock -> hybrid | min..max hybrid |
|---|---|---|---|---|---|---|
| ks13 (key-switch authorization) | 24,032 -> 22,176 | 1,856 = 58 x 32 | 1,856 -> 0 | 1,056 | 43,178 -> 41,444 | 40,672..42,432 |
| rec16 (Recovery, 2^16) | 24,816 -> 23,600 | 1,216 = 38 x 32 | 1,216 -> 0 | 896 | 49,336 -> 48,142 | 47,792..48,528 |
| rec17 (Recovery, 2^17) | 33,072 -> 31,856 | 1,216 | 1,216 -> 0 | 896 | 59,778 -> 58,526 | 57,968..58,896 |
| small12 | 28,848 -> 26,736 | 2,112 = 66 x 32 | 2,112 -> 0 | 1,728 | 45,750 -> 43,448 | 42,416..44,304 |

The mean totals differ by 1,734 / 1,194 / 1,252 instead of 1,856 / 1,216 / 1,216 only because the two
builds drew different positions (sibling bytes: means 19,146 against 19,268, and so on).

Stored proofs (one proof each, so the sibling part is one sample): hinoki `aligned.proof` 57,170 ->
55,506, `words.proof` 57,882 -> 55,642, `layered.proof` 57,922 -> 56,130, `binary_circuit_proof.bin`
51,386 -> 49,882, `indexed_lookup_proof.bin` 50,382 -> 48,910; orchard Recovery proof 70,404 -> 68,420
(1.7% of the proof by the exact 1,216), key-switch device proof 59,062 -> 57,782 (3.1% by the exact
1,856). `hybrid.md` section 1 gives 1,216 for Recovery; for the key-switch authorization profile the
figure is 1,856, which that note does not state.

---------------------------------------------------------------------------------------------------
## 8. Observations for the soundness line

1. The verifier constrains no salt (3.5); the salt removal takes away a prover degree of freedom and
   adds none. The level-0 leaf changes from `A1(salt || row)` with prover-chosen salt to
   `B1(tag(position) || row)` with a verifier-computed tag.
2. The Merkle path binds the position in P already (3.2); the tag binds it a second time inside the
   leaf.
3. P_h absorbs fewer prover bytes: the level-0 salts were absorbed before the level-1 batching
   challenge (3.4). Nothing replaces them.
4. Leaf, node and transcript hashes are separated by BLAKE2s personalisation, not by length or prefix;
   the two trees' leaves are separated by personalisation in P_h and (for 8 lanes at level 1) by input
   length in P (3.1).
5. Frame and key digest separate P from P_h (6.1); without them the leaf hash does (6.2).
6. The decoder's length check is a range, the verifier's is exact (3.6).
7. The repository states that the soundness analysis of P is open (3.7).

---------------------------------------------------------------------------------------------------
## 9. Parser leniencies and anything accepted

* Accepted forgeries: none, in any run.
* The decoder decodes proofs of the other protocol (5 of 5 hinoki fixtures each way; the hybrid
  Recovery proof under the stock key) and proofs with up to `max - actual` extra 32-byte chunks in the
  opening when the length prefix is adjusted. All are rejected by verification. Pre-existing; the
  repository's own test `separated_words_verify_the_pinned_proof` documents the second case.
* `KeySwitchAuthProof::from_bytes` takes any bytes; `verify` decodes and rejects.
* Field elements are 16 raw bytes (every bit used), nonces 8 raw bytes, hashes 32: no non-canonical
  encodings exist in the BEEP part, and no accepted second encoding of a proof was found.

---------------------------------------------------------------------------------------------------
## 10. What this note does not establish

* Soundness. Mutation and single-fault tests cannot find an attack that needs a designed false
  codeword, a grinding search over salts or challenges, or a hash collision. They show the absence of
  implementation slips of the kind listed (a skipped path, a missing length or domain check, a leaf
  accepted at another position, a confusable format).
* Nothing here measures or bounds a probability.
* The real circuits were attacked through two stored proofs only (Recovery at 2^16, key-switch
  authorization at 2^13). The Recovery 2^17 geometry and the exact-policy runs are BEEP-level on random
  messages. The ring switch, BitZ and sumcheck parts were mutated only as bytes of complete proofs.
* The stock control has smaller counts than the hybrid.
* BEEP-level and complete-proof hinoki tests ran against the test build that contains the harness;
  orchard and halo2_gadgets ran against the non-test build with the harness compiled out; the clean
  copy `ws-c` passed the suites but was not itself attacked. The harness does not change a verifier
  decision (1), by reading; I did not prove that either.
* x86-64 only. The NEON leaf batching (aarch64) was not built or run; the AVX2 batching was
  (`merkle-batches`). The device prover ran on the host and in the two bare-metal builds (compile
  only).
* orchard with hybrid + 3,072 pads, and anything outside the test filters of 2.2, was not run.
* The diff was exercised, not reviewed line by line as production code.

---------------------------------------------------------------------------------------------------
## 11. Files (all under `U = /tmp/claude-0/s/819529963963/scratchpad/us/impl/`)

| path | content |
|---|---|
| `hybrid.clean.orig.diff` | the diff of `hybrid.md` section 9, byte-identical to `formal/experiments/models/hyb/thm/hybrid.clean.diff` |
| `hybrid_final.diff` | **the final diff, text**: the three source files + the 8 pinned digests in 4 test files; apply with `git apply` at the repository root |
| `hybrid_final_with_fixtures.patch` | the same + the 5 hinoki fixtures as git binary patches (12 files) |
| `hybrid_final_all.patch` | the same + the 9 orchard `circuit_data` files (21 files) |
| `hybrid3072.diff` | hybrid + `PAD_WORDS = 3072` + test edits and regeneration helpers, text |
| `fixtures-stock/`, `fixtures-hybrid/`, `fixtures-hybrid3072/` | the 5 hinoki fixtures of each build |
| `fixtures-stock-orchard/`, `fixtures-hybrid-orchard/` | the 2 stored orchard proofs of the repository; the 9 regenerated orchard files |
| `harness_hinoki.diff` | everything `ws-h` has beyond `ws-c` in hinoki: instrumentation and tests |
| `tests/us_attack.rs`, `us_commit_attack.rs`, `variant_{stock,hybrid}.rs`, `us_full.rs`, `orchard_{js,ks}.rs` | the test sources |
| `scripts/` | `instrument.py`, `instrument2.py`, `fixdigests.py`, `regen_helpers.py`, the queue scripts, `summary.sh` |
| `bin/hinoki-{beep,full}-{hybrid,stock}`, `hinoki-beep-{nf,nfa}` | the test binaries the long runs used |
| `exchange/`, `exchange-nf/`, `exchange-nfa/` | proofs, statements and segment offsets for the cross-protocol runs |
| `ws-s`, `ws-h`, `ws-c`, `ws-h3072`, `ws-nf`, `ws-nfa` | the scratch workspaces |
| `logs/` | every log cited; `INVALID_*` are the five logs of the mistaken run of section 1 |

To repeat one run: `cd U/ws-h && US_GEOM=ks13 U/bin/hinoki-beep-hybrid us_bitflips --nocapture`
(environment: `US_GEOM`, `US_FUZZ`, `US_PROOFS`, `US_STRIDE`, `US_ALLBITS_MAX_LOG`, `US_REGRIND`,
`US_SEED`, `US_EXCHANGE`, `US_WRITE`; for complete proofs `US_FULL_STRIDE`, `US_FULL_FUZZ`,
`US_OTHER_FIXTURES`; for orchard `US_ORCHARD_FUZZ`).
