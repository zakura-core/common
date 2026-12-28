# rp-impl: rule P_80 ("private reserve") implemented and run on scratch copies

Task line `impl` of the round "formally prove the mixer rule change, and tell me its impacts on the rest of
the system". This note is about the CODE: the rule compiled, tested, timed, replayed and attacked on scratch
copies. It proves nothing about (CV); every probability statement about the rule is in `rs-mixer.md`
section 5 / `rankstmt.md` 3.4 and is only quoted here.

Nothing under `/home/user/common/crates/*/src` was modified, nothing was committed. All work is under
`R = /tmp/claude-0/s/819529963963/scratchpad/rp/impl/` (section 9). The machine (4 cores) was shared with other
jobs of the same session; load average 7 to 20 for most of the run, about 2 during the real-circuit
timing of section 4.2. Every wall-clock number is rough (section 4 says how rough).

Status words. RUN: executed here, log named. READ: read in the source. MEASURED: numbers from runs, for
those runs only. EXACT: exact computation over GF(2^128) or over the integers with my own or a named
program. QUOTED: taken from another note, not re-derived here.

The three builds compared everywhere:

| name | source | pads | candidate list of final lane lam |
|---|---|---|---|
| repo | the crate as it is (`R/ws-2048`) | 2,048 | pads in [0, 2048) not congruent to lam |
| stock-3072 | repo + `PAD_WORDS = 3072` + the test edits of `r3k-run.md` 1.2 (`R/ws-3072`) | 3,072 | pads in [0, 3072) not congruent to lam |
| rule P | stock-3072 + rule P_80 (`R/ws-p`); the deliverable diff `R/rule_p80.diff` | 3,072 | pads in [1280, 3072) not congruent to lam |

---------------------------------------------------------------------------------------------------
## 0. Summary

1. **The rule is implemented, compiles and runs.** Final diff `R/rule_p80.diff` (3 source files, 218 lines, 90 insertions and 16 deletions;
   not applied to the repository) plus 5 regenerated hinoki proof fixtures (`R/fixtures-ruleP/`). The
   patch in the repository, `private_reserve_rule.diff`, does NOT apply (its second hunk header is
   malformed: `patch` stops with "malformed patch at line 22", `git apply --check` with "corrupt patch at
   line 23"); the rule it describes is the one implemented.
2. **hinoki test suite (RUN):** rule P with regenerated fixtures: 215 passed, 0 failed, 1 ignored
   (212 of stock-3072 + 3 new tests of the rule); with `device-key,device-prover`: 233 passed + the
   `device_key` integration test. With the stock-3072 fixtures: 6 failures, all "stored proof made under
   the old rule does not verify" (section 2.2). No failure is a bug of the rule.
3. **Key digests and frames do not change** (READ and RUN): neither `PAD_WORDS` nor the reserve bound
   enters `Policy::frame()`, `update_key_digest` or `bind_policy`. Every pinned key / circuit digest test
   passes unchanged. **Every proof changes**: a proof made under one rule is rejected by a verifier using
   the other (both directions RUN on the 5 hinoki fixtures), because the opening equation fails and not
   because of domain separation. This is a completeness / version-skew matter, not a soundness one
   (section 2.4).
4. **Real circuits (RUN):** orchard `--lib recovery` under rule P with the repository fixtures: 119
   passed, 2 failed; `--test join_split`: 3 passed; `--test key_switch_device`: 0 passed, 1 failed. The 3
   failures are 2 stored old-rule proofs and 1 pinned digest of the deterministic device proof; after
   regenerating those 3 files in the scratch copy all three tests pass. All eight pinned circuits (3,692;
   30,916 / 34,525 / 51,931 / 62,280; 69,332 / 100,656 / 114,581) prove and verify under rule P; no
   policy is refused; all pinned key digests pass unchanged (section 3).
5. **Cost (MEASURED, noisy):** no difference between rule P, stock-3072 and the repository build
   that my measurements resolve, in prover time, verifier time, peak memory or proof size, on seven of
   the eight real circuits (4 to 12 proofs per circuit and build, quiet machine, scatter 5 to 25%) and
   on the opening alone (40 samples per cell, loaded machine). Proof sizes are the same distribution
   (differences of a few hundred bytes in the Merkle multiproof, both signs). The only effect I would
   call measured is that the mask step is not slower than at 2,048 pads (0.7 to 8.5 ms). Section 4.
6. **Exact q = 0 kernel tests on the rule-P prover (RUN, EXACT):** 32 transcripts of the executing prover (12 at N = 2^13,
   10 at 2^16, 10 at 2^17, all eight data sizes): pad rank = n - k* in all 32 (1,294; 1,158 / 1,186 /
   1,322 / 1,403; 1,462 / 1,707 / 1,816), leak dimension 0, left kernel = structural identities + claim
   relation. Evidence for 32 instances; no probability content.
7. **Row model against the rule-P prover (RUN, EXACT):** 11 prover dumps over all eight data sizes; the
   model's rows composed with the mixer of the dump agree with the executing prover's pad matrix on all
   n x 3,072 entries of each dump (0 mismatches); in every dump the mixer selects no pad below 1,280.
8. **Forced-failure families (RUN, EXACT; 47 instances):** every family that leaked under the stock rule
   (SH(0), SH(2), NEG at N = 2^13; CAP at 2^13 / 2^16 / 2^17; BOOL at 2^13 / 2^16 / 2^17) leaks under the
   stock rule on my seeds and **cannot be instantiated under rule P** (its target pads are all below
   1,280); the same position sets with an honest rule-P mixer hold; the same shapes translated to the
   first selectable pads are instantiable and hold. The dead-word event of Theorem U cannot occur. **One
   family is NOT removed**: many whole blocks on few pads (TB; 7 blocks on 8 pads at 3,692 data words
   leak 4 dimensions under both rules). It is a Hall violator, i.e. inside the event Theorem P bounds by
   2^-310 (QUOTED), and it is slightly MORE likely under rule P than under the stock rule, because the
   candidate pool per lane shrinks from 3,048 to 1,778 (section 6.3). Repaired after review
   (`rp-review.md` section 7): TB(7,8) has probability at most 2^-7645 under rule P and is NOT the
   cheapest pad collapse; 52 mixed words on 7 pads leak one dimension (at most 2^-7263 for the
   sub-family the reviewer enumerated).
9. **Edge cases (READ, EXACT, RUN):** no pinned circuit and no existing test hits the new limit. The only
   layouts that `Policy::new` newly refuses are N = 2^18 with 128-word final blocks and more than
   227,584 data words (stock-3072 accepts up to 259,072 there; the repository build up to 260,096). The
   `None` branch of `Layout::visit` is unreachable through `Policy::new`. The device / no_std prover path
   has no second copy of the mixer and compiles (section 7).

What this note does not establish is in section 8.

---------------------------------------------------------------------------------------------------
## 1. The change

### 1.1 The patch in the repository does not apply

`formal/experiments/models/rs/mixer/private_reserve_rule.diff` against a copy with `PAD_WORDS = 3072`
(RUN): `patch -p1 --dry-run`: hunk 1 of `compact_mask.rs` "succeeded at 18 with fuzz 1", then
"malformed patch at line 22"; `git apply --check`: "corrupt patch at line 23". Cause: the hunk for
`beep/mod.rs` is headed `@@ -129,2 +129,3 @@` but carries 2 removed and 2 added lines. The file says of
itself "NOT applied anywhere, NOT compiled"; this is the first compile. Its content (a constant
`RESERVE_WORDS = 1280`, the candidate range `RESERVE_WORDS..PAD_WORDS`, and the guard
`selectable - selectable.div_ceil(final_lanes)` in `Policy::new`) is what I implemented by hand.

### 1.2 What the final diff contains (`R/rule_p80.diff`, against the repository at HEAD 449d3e2)

`crates/hinoki/src/pcs/beep/compact_mask.rs`
* `PAD_WORDS: 2048 -> 3072`.
* `pub(super) const RESERVE_WORDS: usize = 1280;` with a compile-time assertion that it is a multiple of
  256 (both final block lengths, 128 and 256) and below `PAD_WORDS`.
* `pub(super) const fn selectable_pads_per_lane(final_lanes)` = S - ceil(S / final_lanes),
  S = `PAD_WORDS - RESERVE_WORDS` = 1,792: 1,778 for 128 lanes, 1,785 for 256 lanes. EXACT
  (`R/scripts/layout.py`): for both lane counts every lane has exactly this many candidates (the formula
  is exact because 1,280 and 3,072 are multiples of 256; for a bound that is not, `div_ceil` still
  gives a lower bound on every lane's count, so the guard would stay safe).
* `Layout::visit`: `available.extend((RESERVE_WORDS..PAD_WORDS).filter(|i| i % final_lanes != lane))`,
  capacity `PAD_WORDS - RESERVE_WORDS`. Nothing else in `visit`, `mask`, `extend_weights` changes: same
  domain string `Halo2 BEEP compact mixer v1`, same byte stream (8 bytes per selection, 16 per scale,
  zero scales redrawn), same partial Fisher-Yates.
* Tests: the three synthetic layouts are moved so that first_block >= 3,072 (as in `r3k-run.md`); the
  independent replay in `buffered_mixer_matches_the_unbuffered_stream` uses the new candidate list (so
  that test is an in-crate second implementation of the rule, read with small unbuffered reads);
  `reweights_...` additionally asserts that every selected pad lies in [1280, 3072). Two new tests:
  `reserve_pads_mask_only_their_own_word` (no pad below 1,280 is ever selected and the extended opening
  weights vanish on [0, 1280)) and `a_lane_refuses_more_words_than_it_has_selectable_pads` (1,778 blocks
  of 128 words are mixed; 1,779 make `visit` return `None`).

`crates/hinoki/src/pcs/beep/mod.rs`
* `Policy::new`: `hidden_pads_per_lane = compact_mask::selectable_pads_per_lane(layout.final_lanes)`.
  This is the layout check the notes ask for ("ceil(data/128) <= SP - SP/128"): the guard is
  `data_words.div_ceil(final_lanes) > hidden_pads_per_lane => None`, and ceil(data/final_lanes) is exactly
  the number of mixed blocks, i.e. of draws per lane (EXACT for the eight circuits, `layout.py`).
  The second guard, `view_count() > PAD_WORDS`, is left as it is (see 7.4).
* Tests: the stand-in sizes of `smaller_compact_profile_...` (30,000 -> 29,000 etc., as in `r3k-run.md`);
  new test `data_must_fit_the_selectable_pads_of_a_lane` (N = 2^18, 128-word blocks: 227,584 data words
  accepted and masked, 227,585 refused; 256-word blocks: the largest size 259,072 accepted).

`crates/hinoki/src/proof/tests/binary_circuit.rs`: the fp64 boundary constants of `r3k-run.md` 1.2
item 5 (a consequence of 3,072 pads, not of the rule).

Binary files, not in the text diff: 5 proof fixtures, `R/fixtures-ruleP/` (section 2.3).

The diff splits into "3,072 pads" (the `PAD_WORDS` line, the five test-constant edits, already described
in `r3k-run.md`) and "the rule" (everything that mentions `RESERVE_WORDS` or
`selectable_pads_per_lane`). The rule alone is 2 changed lines of non-test code in `visit`, 1 in
`Policy::new`, and the constant with its helper.

---------------------------------------------------------------------------------------------------
## 2. hinoki tests, fixtures, digests, binding

### 2.1 Runs (`cargo test -p zakura-hinoki --release`, default features unless said; logs `R/logs/`)

| build | fixtures | result | log |
|---|---|---|---|
| repo (2,048) | repository | 209 passed, 0 failed, 1 ignored | `hinoki_tests_2048.log` |
| stock-3072 | regenerated under the stock rule at 3,072 (`R/fixtures-stock3072/`, from `r3k-run`) | 212 passed, 0 failed, 1 ignored (3 of the 212 are the temporary regeneration helpers of `r3k-run`) | `hinoki_tests_3072.log` |
| rule P | stock-3072 fixtures | 209 passed, **6 failed**, 1 ignored | `hinoki_tests_p_stockfixtures.log` |
| rule P | regenerated under rule P (`R/fixtures-ruleP/`) | **215 passed, 0 failed**, 1 ignored | `hinoki_tests_p_regen.log` |
| rule P, `--features device-key,device-prover` | rule P | **233 passed, 0 failed**, 1 ignored; `tests/device_key.rs`: 1 passed | `hinoki_features_p.log` |
| stock-3072 | rule-P fixtures (the reverse cross-check, 7 selected tests) | 1 passed, 6 failed | `hinoki_3072stock_verifier_ruleP_fixtures.log` |

The final diff of section 1.2 does not contain the three temporary helpers, so the suite it produces has
212 tests in the default build (209 of the repository + 3 new); that exact tree was checked separately: a fresh
copy of the repository, `git apply rule_p80.diff`, the 5 fixtures copied in: `cargo fmt --check` clean,
`cargo clippy --all-targets` reports nothing in the two changed source files, `cargo test -p zakura-hinoki
--release`: **212 passed, 0 failed, 1 ignored** (`final_check.log`).

Failures that the constant `PAD_WORDS = 3072` alone causes (11 tests: 4 unit-test constants, the fp64
boundary test, 6 tests on 5 stored proofs) are listed in `r3k-run.md` 1.2 and are not repeated; they are
fixed in all the 3,072-pad trees here.

### 2.2 Every failure the RULE causes, with its cause

With the stock-3072 fixtures in place, rule P fails exactly these 6 tests, all at the line that verifies
a stored proof (`assertion failed: key.verify(..)`):

| test | file verified | kind |
|---|---|---|
| `proof::tests::aligned::aligned_key_digests_and_proof_are_fixed` | `aligned.proof` | fixture (proof made under the old rule) |
| `proof::tests::binary_circuit::separated_words_verify_the_pinned_proof` | `words.proof` | fixture |
| `proof::tests::binary_circuit::prepared_verifier_accepts_original_proofs_and_rejects_changed_inputs` | `words.proof` | fixture |
| `proof::tests::binary_circuit::layered_products_verify_the_pinned_proof` | `layered.proof` | fixture |
| `proof::tests::known_answers::binary_circuit_answers_are_pinned` | `binary_circuit_proof.bin` | fixture |
| `proof::tests::known_answers::indexed_lookup_answers_are_pinned` | `indexed_lookup_proof.bin` | fixture |

Failures by constant: none (the rule needs no further test-constant edit beyond those of 3,072 pads).
Failures by a real bug: none found. In the two `known_answers` tests `check_digests` (pinned circuit
and key digests) runs before the stored proof is verified and passes; `product_gate_digests_are_pinned`
and `key_digest_binds_the_domain_and_opening_parameters` pass.

### 2.3 Fixtures regenerated in the scratch copy; what would have to be regenerated in the repository

Regenerated under rule P with the crate's own switch `HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS`
(`layered.proof`, `binary_circuit_proof.bin`, `indexed_lookup_proof.bin`) and with the two temporary
helpers of `r3k-run` (`aligned.proof`, `words.proof`, which the crate reads with `include_bytes!` and
has no switch for). Bytes, repository / stock-3072 / rule P:

| file | repo (2,048) | stock-3072 | rule P |
|---|---|---|---|
| `aligned.proof` | 57,170 | 57,426 | 56,690 |
| `words.proof` | 57,882 | 58,202 | 57,722 |
| `layered.proof` | 57,922 | 57,858 | 57,314 |
| `binary_circuit_proof.bin` | 51,386 | 51,834 | 51,706 |
| `indexed_lookup_proof.bin` | 50,382 | 50,158 | 50,574 |

The differences are the spread of the Merkle multiproofs (each row is one proof with fresh randomness);
they are not an effect of the rule (section 4).

In the repository a switch to rule P needs, for hinoki: these 5 files. For orchard: section 3.
No pinned digest file changes (2.4).

### 2.4 Is the reserve bound bound into anything the verifier checks?

READ (`beep/mod.rs`): `Policy::frame()` = [packed_log | flags, query_work, first lanes_log, first rate
byte, second lanes_log, second rate byte]; `update_key_digest` = frame, TARGET, FIELD_BITS,
JOHNSON_SLACK_LOG, BINDING_SAMPLES, slack logs; `bind_policy` = root, frame, data_words, mixer seed. The
mixer stream is `domain("Halo2 BEEP compact mixer v1")` over the seed alone. **Neither `PAD_WORDS` nor
`RESERVE_WORDS` nor any version of the selection rule enters the frame, the key digest, the transcript
or the mixer's domain string.** (For `PAD_WORDS` this was already found in `r3k-run.md` 1.4.)

The rule is a public rule that both sides compute: there is one implementation, `Layout::visit`, used by
`mask` (prover, builds the message), and by `extend_weights`, which `prove_or_verify` calls for the
prover and for the verifier alike (`beep/mod.rs` l.783). There is no second copy of the selection in the
low-memory / device prover or in another crate (grep over `crates/*/src`: `PAD_WORDS` and the mixer
domain string occur only in `pcs/beep/`).

RUN, both directions, on the 5 hinoki fixtures:
* proofs of an old-rule prover (stock-3072) against the rule-P verifier: all rejected (the 6 failures of 2.2);
* proofs of a rule-P prover against the stock-3072 verifier: all rejected
  (`hinoki_3072stock_verifier_ruleP_fixtures.log`: 6 failed, the digest-only test passed).
The rejection is by the opening equation: the verifier extends the claim weights with ITS pad
selection; a message masked with another selection satisfies <ext(q), m> = <q, D> only if the pad terms
cancel by accident (probability about 2^-128 per proof over the pads; not computed more precisely).

Does it matter?
* Soundness: no. The verifier's rule defines which linear functional of the committed message is opened;
  a prover that masks differently is simply a prover whose proof fails. Nothing in the soundness
  argument refers to the prover's selection.
* Zero knowledge: it is a property of what the honest prover does. An old-rule prover gets the old
  analysis (and a rejected proof), a rule-P prover the new one. The verifier cannot tell from the frame
  or the key which rule a proof was made under, only whether it verifies.
* Completeness / deployment: yes. A prover and a verifier on different sides of the change disagree on
  every proof while holding identical keys and key digests, and the failure is indistinguishable from an
  invalid proof. If the rule ships, a version of the selection rule (and the pad count) should be bound
  into the frame or key digest so that the mismatch is a key mismatch. That changes every pinned key
  digest once and is a design decision; I did not implement it (a cheaper variant, a new mixer domain
  string, would change no digest and would only make old and new mixers unrelated streams; it does not
  make the mismatch detectable either).

---------------------------------------------------------------------------------------------------
## 3. orchard tests that touch proofs

Run on the instrumented rule-P tree `R/ti-p` (identical to `R/ws-p` plus timing prints), repository
fixtures in place (they are 2,048-pad proofs, so they fail under any 3,072-pad build, with or without
the rule: `r3k-run.md` 1.3 found the same two failures for stock-3072).

### 3.1 Runs

| command (`cargo test -p zakura-orchard --release ...`) | result under rule P | log |
|---|---|---|
| `--features recovery-circuit,zip32-addresses --lib recovery` | **119 passed, 2 failed** (827 s; all 121 tests finished) | `orchard_p_lib_recovery.log` |
| `--features recovery-circuit,zip32-addresses --test join_split` | 3 passed | `orchard_p_join_split.log` |
| `--features recovery-circuit,zip32-addresses,key-switch-device,test-device-key --test key_switch_device` | **0 passed, 1 failed** | `orchard_p_key_switch_device.log` |

Failures and causes (all three: fixture; no constant, no bug):

| test | cause |
|---|---|
| `recovery::ironwood_join_split::tests::fixtures::stored_join_split_proof_verifies` | stored proof `circuit_proof_test_case_ironwood_recovery.bin` was made with the repository's mask |
| `recovery::key_switch::authorization::tests::verifies_a_device_proof` | stored proof `circuit_proof_test_case_ironwood_key_switch_authorization_device.bin`, the same |
| `a_device_build_proves_the_pinned_proof` (`tests/key_switch_device.rs`) | the device prover is deterministic under the test's fixed randomness and its proof is pinned by a BLAKE2b digest (`circuit_device_proof_digest_ironwood_key_switch_authorization`); the proof bytes change with the mask, so the digest does. The device prover itself ran and produced a proof (59,926 bytes) |

Everything else passes unchanged, in particular every pinned key-digest test
(`keys_match_the_pinned_digests`, `recovery_circuit_and_verifying_key_are_pinned`,
`key_switch::authorization::tests::key_matches_the_pinned_digest`,
`key_switch::validity::tests::key_matches_the_pinned_digest`): **no key digest changes.**

### 3.2 Regeneration in the scratch copy

RUN (`orchard_p_regen.log`), in `R/ti-p` with features
`recovery-circuit,zip32-addresses,key-switch-device,test-device-key`:

1. `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test ... --lib -- recovery::key_switch::authorization::tests stored_join_split_proof_verifies`: 14 passed (rewrites the two stored proofs);
2. `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test ... --test key_switch_device`: 1 passed (rewrites the digest);
3. without the variable: the same library filter plus every test with `pinned` or `digest` in its name:
   25 passed, 0 failed; `--test key_switch_device`: 1 passed (the device proof, 59,926 bytes, is
   accepted by the phone-side verifier `KeySwitchAuthKey::verify`).

`diff -rq` of `crates/orchard/src` against the repository afterwards names exactly three files, all
under `src/circuit_data/` (copies in `R/fixtures-ruleP-orchard/`):

| file | repository | rule P |
|---|---|---|
| `circuit_proof_test_case_ironwood_recovery.bin` | 70,756 bytes | 69,988 bytes |
| `circuit_proof_test_case_ironwood_key_switch_authorization_device.bin` | 59,062 bytes | 59,958 bytes |
| `circuit_device_proof_digest_ironwood_key_switch_authorization` | 32 bytes | 32 bytes, other value |

No key file (`circuit_device_key_*`, verifying-key digests) changed: regeneration did not touch them
and the pinned-digest tests pass against the repository's values.

**What the repository would need** beyond `rule_p80.diff`: the 5 hinoki fixtures of 2.3 and these 3
orchard files, regenerated in this order (hinoki first; for orchard the device key is unchanged, so the
order "key before digest" that the test's comment asks for is satisfied without rewriting the key).
The same 8 files change for stock-3072 without the rule (`r3k-run.md`), so the rule adds no fixture to
that list; it changes their bytes once more.

### 3.3 Policies that key generation built during these tests (instrumented, `RPPOLICY` lines)

| ladder | recursive_k | grinding | data words | N | frame | count |
|---|---|---|---|---|---|---|
| 4-7~12-11 | 3 | 13 (and 14 once) | 3,692 | 2^13 | cd 0d 04 54 03 47 (0e for grinding 14) | 4 |
| 6-8~14-10 | 3 | 18 | 1,819 / 1,938 (test circuits) | 2^13 | cd 12 04 76 03 38 | 2 |
| 6-8~14-10 | 3 | 18 | 22,834 (test circuit) | 2^15 | cf 12 04 76 03 38 | 1 |
| 6-8~14-10 (and 6-8 once) | 3 | 18 | 30,916 | 2^16 | d0 12 04 76 03 38 | 16 |
| 6-8~14-10 | 3 | 18 | 34,525 / 51,931 / 62,280 | 2^16 | d0 12 04 76 03 38 | 12 / 7 / 5 |
| 6-8~14-10 | 3 | 18 | 69,332 / 100,656 / 114,581 | 2^17 | d1 12 04 76 03 38 | 3 / 2 / 4 |

No policy was refused ("REFUSED" occurs 0 times). The frames are those of `rankstmt.md` / `r3k-run.md`:
the rule does not enter them.

### 3.4 Real proofs made and verified under rule P in that run

Proofs by the real prover that the real verifier accepted, per data size (from the `RPTIME` lines of the
library run; "prove-error" lines, 80 in all, are the negative tests in which the prover refuses a wrong
witness, every one with the message "ring switch failed, as when a binary gate or cell binding does not
hold", none with a masking error):

| N | data words | circuit | proofs made | accepted verifications |
|---|---|---|---|---|
| 2^13 | 3,692 | key-switch authorization | 10 | 8 |
| 2^13 | 1,819 | test circuit | 1 | 1 |
| 2^16 | 30,916 | IronwoodJoinSplit<2> (Recovery) | 12 | 12 |
| 2^16 | 34,525 | OrchardRecovery | 8 | 8 |
| 2^16 | 51,931 | SaplingRecovery | 10 | 10 |
| 2^16 | 62,280 | payment, first key | 4 | 5 |
| 2^17 | 69,332 | IronwoodJoinSplit<5> | 2 | 2 |
| 2^17 | 100,656 | payment, second key | 1 | 2 |
| 2^17 | 114,581 | key-switch validity | 6 | 6 |

So **all eight pinned circuits prove and verify under rule P** on the scratch build.

### 3.5 `halo2_gadgets`

`cargo test --release -p zakura-halo2-gadgets --features unstable-hinoki,hinoki/multicore --lib -- hinoki`
on the rule-P tree (RUN, `gadgets_p_hinoki.log`): **53 passed, 0 failed** (67 filtered out). These tests
made 22 proofs and 22 accepted verifications, all at N = 2^13 with 846 to 3,924 data words; no policy
was refused. The crate has no stored hinoki proof (its `.bin` fixtures are halo2 proofs).

NOT run: the orchard tests outside the filter `recovery` (I did not check whether any of them uses
hinoki), `halo2_proofs` tests with `unstable-hinoki`, `orchard-legacy`, `zcash_proofs`, the benches.

---------------------------------------------------------------------------------------------------
## 4. Prover time, verifier time, memory, proof size

All numbers of this section were taken on a 4-core machine shared with other jobs of the session (load
average 7 to 20 throughout). Wall-clock times of single runs scatter by a factor of 1.5 to 2 (compare
minimum and median below), so **differences below about 20% between builds are not resolved by these
measurements**, and I make no claim about them. What the code change predicts: nothing but the mask step
changes (the candidate vector per lane has 1,778 entries instead of 3,048 or 2,032; the draws, the XOF
bytes, the encoding, the Merkle trees, the folds and the queries are the same), so proof size, verifier
work and memory are unchanged and the mask step is marginally cheaper than at stock-3072.

### 4.1 The opening alone (replay harness, `mode=x5-time`; `R/logs/timing_harness.log`, `R/scripts/tsum.py`)

The crate's `mask`, `commit_salted`, `bind`, `prove`, `verify` on a synthetic claim at the real
geometry; 5 repetitions x 8 openings = 40 samples per cell, the three builds interleaved, same seeds, 2
rayon threads, load average 7.5 to 8.9. Times in milliseconds as minimum / median; proof = opening-proof
bytes as median (min..max).

| N, data | build | proof bytes | mask (the step the rule touches) | commit | prove | verify |
|---|---|---|---|---|---|---|
| 2^13, 3,692 | repo 2,048 | 43,264 (41,952..44,192) | 0.70 / 0.80 | 4.3 / 8.3 | 6.6 / 11.1 | 1.7 / 1.7 |
| | stock-3072 | 43,296 (42,272..43,936) | 1.00 / 1.10 | 5.2 / 10.0 | 7.8 / 12.7 | 1.9 / 2.0 |
| | rule P | 43,184 (42,144..43,904) | 0.70 / 0.80 | 4.4 / 9.5 | 6.7 / 10.0 | 1.6 / 1.7 |
| 2^16, 30,916 | repo 2,048 | 49,408 (48,560..49,968) | 2.7 / 2.8 | 161 / 206 | 93 / 123 | 8.6 / 12.0 |
| | stock-3072 | 49,440 (48,752..50,160) | 3.0 / 3.1 | 170 / 209 | 98 / 123 | 8.8 / 13.0 |
| | rule P | 49,392 (48,752..50,000) | 2.6 / 2.8 | 172 / 215 | 93 / 127 | 8.6 / 13.2 |
| 2^16, 62,280 | repo 2,048 | 49,424 (48,752..50,096) | 4.8 / 5.2 | 160 / 228 | 98 / 144 | 10.6 / 19.1 |
| | stock-3072 | 49,456 (48,496..50,000) | 5.1 / 5.6 | 172 / 218 | 97 / 125 | 11.0 / 15.4 |
| | rule P | 49,504 (48,528..49,936) | 4.8 / 5.2 | 174 / 222 | 101 / 135 | 10.8 / 15.0 |
| 2^17, 114,581 | repo 2,048 | 59,856 (58,672..60,368) | 8.7 / 9.9 | 346 / 437 | 185 / 261 | 21.1 / 30.5 |
| | stock-3072 | 59,952 (59,312..60,336) | 8.7 / 9.6 | 359 / 426 | 185 / 251 | 21.3 / 29.6 |
| | rule P | 59,744 (58,864..60,176) | 8.5 / 12.8 | 357 / 433 | 197 / 276 | 20.6 / 28.7 |

Reading. Proof size: the three builds are the same distribution (the ranges overlap almost entirely;
the spread within a build, about 1,500 bytes, is the Merkle multiproof). The mask step under rule P is
as fast as in the 2,048-pad build and slightly faster than stock-3072 on the minima at N <= 2^16 (a
shorter candidate list to fill, 128 times), which is the only difference I would call measured; it is
under 1 ms at N = 2^16 against 250 ms of commit + prove. Commit, prove and verify show no difference
between the builds beyond the scatter.

Peak resident memory of one harness process (3 openings; `R/scripts/rss.py`, `R/logs/rss_harness.log`;
kB, two runs per cell):

| N, data | repo 2,048 | stock-3072 | rule P |
|---|---|---|---|
| 2^13, 3,692 | 9,272 / 9,272 | 9,144 / 9,144 | 9,272 / 9,144 |
| 2^16, 30,916 | 39,480 / 39,312 | 39,304 / 39,696 | 39,528 / 39,516 |
| 2^16, 62,280 | 41,316 / 41,344 | 41,360 / 41,392 | 41,464 / 41,524 |
| 2^17, 114,581 | 78,580 / 78,616 | 79,004 / 78,572 | 79,056 / 78,720 |

No difference (within 0.6%).

### 4.2 Real circuits (orchard tests on the instrumented builds)

One orchard test per data size, each in its own process with `--test-threads=1`, 4 rounds, the three
builds interleaved test by test (`R/scripts/q9.sh`, logs `timing_real_{2048,3072,p}.log`, summary
`timing_real_summary.txt` by `R/scripts/realsum.py`). 84 test processes, all passed. The machine was
quiet for this run (load average at process start: minimum 1.19, median 1.8, maximum 5.3), rayon used
all 4 cores. Times are of `Key::prove` and `Key::verify` only (keygen and synthesis excluded); "cpu" is
process CPU time over the call; "peak" is the peak resident set of the whole test process at the end of
the call (it includes key generation and the witness, which dominate it: compare 337 MB for 62,280 words
with 1,155 MB for 51,931).

| N | data words (test) | build | proofs | prove wall s, min / median | prove cpu s, min / median | verify wall s, min / median (accepted) | proof bytes, median (min..max) | peak MB, min / median |
|---|---|---|---|---|---|---|---|---|
| 2^13 | 3,692 (key-switch authorization, `proves_each_vector`) | repo 2,048 | 12 | 0.19 / 0.22 | 0.30 / 0.36 | 0.06 / 0.06 (12) | 59,670 (58,806..60,086) | 110 / 111 |
| | | stock-3072 | 12 | 0.21 / 0.24 | 0.30 / 0.40 | 0.06 / 0.06 (12) | 59,558 (58,774..60,054) | 111 / 111 |
| | | rule P | 12 | 0.21 / 0.23 | 0.31 / 0.39 | 0.06 / 0.06 (12) | 59,638 (59,062..60,342) | 111 / 112 |
| 2^16 | 30,916 (IronwoodJoinSplit<2>, `a_validator_accepts_only_...`) | repo 2,048 | 4 | 1.53 / 1.76 | 3.66 / 4.03 | 0.22 / 0.23 (4) | 69,444 (69,156..70,212) | 555 / 559 |
| | | stock-3072 | 4 | 1.48 / 1.69 | 3.63 / 3.77 | 0.23 / 0.26 (4) | 69,668 (69,412..69,828) | 556 / 559 |
| | | rule P | 4 | 1.50 / 1.82 | 3.79 / 4.02 | 0.23 / 0.28 (4) | 69,732 (69,540..69,924) | 556 / 558 |
| 2^16 | 34,525 (OrchardRecovery, `spends_orchard_notes_of_both_scopes`) | repo 2,048 | 4 | 1.79 / 1.81 | 4.16 / 4.73 | 0.23 / 0.32 (4) | 70,848 (70,752..71,040) | 627 / 627 |
| | | stock-3072 | 4 | 1.47 / 1.79 | 4.01 / 4.38 | 0.22 / 0.28 (4) | 70,464 (70,368..70,816) | 626 / 626 |
| | | rule P | 4 | 1.52 / 1.54 | 3.31 / 4.30 | 0.23 / 0.24 (4) | 70,720 (70,272..71,072) | 627 / 628 |
| 2^16 | 51,931 (SaplingRecovery, `recovers_sapling_notes_under_a_spending_key`) | repo 2,048 | 8 | 1.58 / 1.90 | 4.40 / 5.03 | 0.22 / 0.24 (8) | 70,998 (70,726..71,270) | 1,154 / 1,155 |
| | | stock-3072 | 8 | 1.83 / 1.90 | 4.06 / 5.28 | 0.22 / 0.26 (8) | 70,550 (70,214..71,334) | 1,152 / 1,155 |
| | | rule P | 8 | 1.79 / 1.99 | 4.45 / 5.31 | 0.22 / 0.27 (8) | 70,886 (70,054..71,462) | 1,153 / 1,156 |
| 2^16 | 62,280 (payment of two notes) | repo 2,048 | 4 | 2.92 / 3.21 | 6.00 / 6.83 | 0.43 / 0.51 (8) | 71,232 (70,656..71,648) | 337 / 338 |
| | | stock-3072 | 4 | 2.77 / 3.47 | 6.36 / 6.85 | 0.41 / 0.64 (8) | 70,896 (70,688..71,392) | 331 / 333 |
| | | rule P | 4 | 2.88 / 3.27 | 5.73 / 6.44 | 0.47 / 0.56 (8) | 71,184 (71,072..71,424) | 318 / 329 |
| 2^17 | 100,656 (payment of five notes) | repo 2,048 | 4 | 4.55 / 5.55 | 10.68 / 11.57 | 0.65 / 0.87 (8) | 83,124 (82,820..83,492) | 510 / 552 |
| | | stock-3072 | 4 | 4.52 / 5.47 | 10.27 / 10.57 | 0.62 / 0.74 (8) | 83,396 (83,236..83,780) | 516 / 561 |
| | | rule P | 4 | 4.30 / 4.72 | 9.83 / 10.86 | 0.66 / 0.72 (8) | 83,444 (82,884..83,844) | 524 / 562 |
| 2^17 | 114,581 (key-switch validity, `a_proof_binds_every_public_input`) | repo 2,048 | 4 | 3.89 / 3.98 | 9.25 / 10.27 | 0.50 / 0.57 (4) | 83,504 (83,280..83,792) | 664 / 678 |
| | | stock-3072 | 4 | 3.52 / 4.26 | 9.00 / 10.47 | 0.56 / 0.59 (4) | 83,600 (83,216..83,664) | 673 / 723 |
| | | rule P | 4 | 3.37 / 4.11 | 8.54 / 9.82 | 0.49 / 0.52 (4) | 83,264 (83,024..83,440) | 668 / 689 |

Noise, honestly. With 4 proofs per cell (12 and 8 in two rows) the minimum and the median of one cell
differ by up to 25% (62,280 stock-3072: 2.77 vs 3.47 s), and the order of the three builds changes from
row to row and between minimum and median (rule P is the fastest median in three rows, the slowest in
three). The largest gap between two builds' medians is 17% (34,525: rule P 1.54 s against 1.80 s), in
the direction "rule P faster", with 4 samples each; I do not believe it is an effect of the rule,
because the mask step is of the order of 3 ms at that size (4.1). **Conclusion I can support: any
effect of rule P on prover or verifier time of the real circuits is below the 10 to 25% scatter of
these runs; none is expected from the code; proof size and peak memory are unchanged within their own
scatter** (proof bytes: build medians differ by at most 450 bytes, 0.6%, both signs; peak memory: at
most 7% in the two rows with a noisy minimum, under 1% in the others). A proper benchmark (criterion,
pinned cores, idle machine) was NOT run.

Not timed across builds: 69,332 data words (IronwoodJoinSplit<5>); under rule P alone, in the loaded
library run of section 3, it proved twice in 6.6 and 6.9 s and verified in 0.6 and 0.8 s (82,086 bytes
median).

Device prover (the low-memory code path, `tests/key_switch_device.rs`, std build, one proof of the
3,692-word circuit with the test's fixed randomness; one run per build, so no noise estimate):

| build | prove wall s | process peak at the end of the first device proof | proof bytes |
|---|---|---|---|
| repo 2,048 | 0.39 | 13,680 kB | 59,702 |
| stock-3072 | 0.37 | 13,548 kB | 59,606 |
| rule P | 0.52 (0.50 and 0.54 on the two later proofs of the same test) | 13,596 kB | 59,926 |

The peak is that of the whole test process and is the same to 1%; the three sizes are single
deterministic proofs whose Merkle multiproofs differ. The 0.52 s against 0.38 s is one run each on a
machine that was running another build of mine at the time; it is not a measurement of the rule.

---------------------------------------------------------------------------------------------------
## 5. Replay harness on the rule-P build

Harness: the session's replay harness with modes x5 / x6 (`formal/experiments/models/cv/geoms/harness`,
scratch copy `R/rank/`), built with `HINOKI_SRC=R/ws-p/crates/hinoki/src HINOKI_X4_REPLAY=1`. It compiles
the crate's own `commit_salted`, `bind`, `prove`, `verify`, `Layout::visit` from that source, so the
mixer is the rule-P mixer with no change to the harness. (One printed line of the harness, "hidden pads
per lane 3048", is computed by the harness from `PAD_WORDS` and is stale under the rule; it is a label,
not used.) Policy arguments as in `rankstmt.md` 1.1. Single rayon thread.

### 5.1 Exact q = 0 kernel tests (`mode=x6-run q=zero`; logs `R/logs/kern_*.log`; summary `R/scripts/summ.py`)

| N | data words | transcripts | n | pad rank a = rank(V G) | k = n - a | k* (`rankstmt.md` 1.1) | rank of K V on F^N | s = rank(K V iota) | LEAK | structural check |
|---|---|---|---|---|---|---|---|---|---|---|
| 2^13 | 3,692 | 12 | 1,344 | 1,294 | 50 | 50 | 11 | 0 | 0 | 49 identities, all in the left kernel, all vanish on a random honest message, rank 49 = k - 1 |
| 2^16 | 30,916 | 4 | 1,438 | 1,158 | 280 | 280 | 246 | 0 | 0 | 279, the same |
| 2^16 | 34,525 | 2 | 1,438 | 1,186 | 252 | 252 | 218 | 0 | 0 | 251 |
| 2^16 | 51,931 | 2 | 1,438 | 1,322 | 116 | 116 | 82 | 0 | 0 | 115 |
| 2^16 | 62,280 | 2 | 1,438 | 1,403 | 35 | 35 | 1 | 0 | 0 | 34 |
| 2^17 | 69,332 | 3 | 1,954 | 1,462 | 492 | 492 | 458 | 0 | 0 | 491 |
| 2^17 | 100,656 | 3 | 1,954 | 1,707 | 247 | 247 | 213 | 0 | 0 | 246 |
| 2^17 | 114,581 | 4 | 1,954 | 1,816 | 138 | 138 | 104 | 0 | 0 | 137 |

32 transcripts of the executing rule-P prover (12 at N = 2^13, 10 at 2^16, 10 at 2^17; all eight data
sizes; fresh seeds 2712401..2712408): **in all 32 the pad rank is n - k*, the leak dimension is 0, and the
left kernel of V G is exactly the structural identities plus the claim relation.** The rank of K V on
F^N equals Z, the number of zero blocks (11 / 246 / 218 / 82 / 1 / 458 / 213 / 104): those are the
zero-block identities, which are nonzero functionals on F^N and vanish on the message space; the other
identities vanish on F^N. On the message space K V has rank 0 for q = 0 (s = 0 and "nonzero on a random
message of the message space: 0" in every STRUCT line). All values are the same as under the stock rule
(`rankstmt.md` 11.4: 1,158 / 1,403 / 1,816), as they must be when nothing degenerates: the rule changes
G, not V.

Bookkeeping: I planned 10 transcripts per data size and cut it to 10 per N when the shared machine
turned out to need 100 to 300 seconds per transcript; `kern_ksv17.log` is the first run, stopped by me
after trial 0, `kern_ksv17b.log` continues the same seed with trials 1 to 3; `kern_ks13.log` completed
its 12 trials but has no EXIT line because I stopped its launcher script. Every other log ends with
EXIT 0. No trial was discarded.

What one such test is: the real prover makes a proof, the real verifier accepts it, the harness replays
the proof as the verifier, recomputes every disclosed field element as an explicit linear functional of
the message and asserts equality with the proof ("vals=Some(true)"), computes the left kernel K of V G
exactly by elimination over GF(2^128), and then: a = rank(V G) (pad rank), k = n - a, the rank of K V on
F^N, s = rank(K V iota) (the dimension of data functionals that pad-free combinations of the view carry;
for q = 0 the claim relation carries none), LEAK = s minus (1 if q != 0). "STRUCT" checks that the k - 1
structural identities (lane, DEEP, zero-block) lie in the left kernel, vanish on a random honest
message, and have rank k - 1, so the left kernel is the structural identities plus the claim relation.

### 5.2 The row model against prover dumps, entry by entry (`mode=x5-run dump=1`, then `R/model/rforceP dump=.. res=1280`; log `R/logs/validate_p.log`)

Model: `rforceP.c` = the audit's `rforce2.c` (rs-force's row model, the one used for every forced run of
`rs-review.md` and of `rankstmt.md` section 11) with an option `res=` (section 6.1). In `dump=` mode
the positions, challenges, q and the mixer (position, pad, scale) are read from the dump the harness
wrote from the executing prover; the model builds its own rows, composes them with G of that mixer, and
compares with the harness's matrix V G (every row of which the harness has checked against the value in
the real proof). With `res=1280` the loader also checks that no selected pad is below 1,280, that no pad
is congruent to its lane and that each lane is injective ("mixer_ok").

| N | data | q | entries compared | mismatches | mixer_ok (res = 1280) | pad rank harness = model | rank_M(V) / rank_M(nc) | leak |
|---|---|---|---|---|---|---|---|---|
| 2^13 | 3,692 | 0 | 1,344 x 3,072 | 0 | 1 | 1,294 | 1,294 / 1,281 | 0 |
| 2^13 | 3,692 | random | 1,344 x 3,072 | 0 | 1 | 1,294 | 1,295 / 1,281 | 0 |
| 2^16 | 30,916 | 0 | 1,438 x 3,072 | 0 | 1 | 1,158 | 1,158 / 1,145 | 0 |
| 2^16 | 30,916 | random | 1,438 x 3,072 | 0 | 1 | 1,158 | 1,159 / 1,145 | 0 |
| 2^16 | 34,525 | random | 1,438 x 3,072 | 0 | 1 | 1,186 | 1,187 / 1,173 | 0 |
| 2^16 | 51,931 | 0 | 1,438 x 3,072 | 0 | 1 | 1,322 | 1,322 / 1,309 | 0 |
| 2^16 | 62,280 | random | 1,438 x 3,072 | 0 | 1 | 1,403 | 1,404 / 1,390 | 0 |
| 2^17 | 69,332 | 0 | 1,954 x 3,072 | 0 | 1 | 1,462 | 1,462 / 1,449 | 0 |
| 2^17 | 100,656 | random | 1,954 x 3,072 | 0 | 1 | 1,707 | 1,708 / 1,694 | 0 |
| 2^17 | 114,581 | random | 1,954 x 3,072 | 0 | 1 | 1,816 | 1,817 / 1,803 | 0 |
| 2^17 | 114,581 | 0 | 1,954 x 3,072 | 0 | 1 | 1,816 | 1,816 / 1,803 | 0 |

11 dumps, 18,570 x 3,072 = 57,047,040 entries, 0 mismatches. In all 11: rank(V G) = n - k* =
rank_M(nc) + 13 (statement (O')), (CV) holds for the q of the dump. rank_M is the rank on the message
space (pads and data), computed by the model; for q != 0 it is one more than the pad rank, the claim row.

Controls (`R/logs/mixcheck.log`, my own Python reader of the dump header, independent of the C model):
on a rule-P dump (3,692 words) the smallest selected pad index is 1,281, 1,570 of the 1,792 selectable
pads are used, the most used pad 9 times, no zero scale, lane rule and per-lane injectivity hold; on a
stock-3072 dump of the same seed the same check fails (a pad below 1,280 is selected) and the C loader
reports mixer_ok = 0 with `res=1280`, while its entrywise comparison still gives 0 mismatches.

Limits, unchanged from the earlier rounds: the comparison is of the pad side (V G); the data side
V iota of the model is not compared with the prover (the dump has no such matrix). The harness's own
check "every functional reproduces the proof value on the real message" covers pads and data together
but belongs to the harness, not to the C model.

---------------------------------------------------------------------------------------------------
## 6. The forced-failure families under rule P

### 6.1 Tool

`R/model/rforceP.c` (diff against the audit's `rforce2.c`: 12 lines changed into 15, `R/model/rforceP.diff`):
* `res=K`: the ideal-law mixer draws each lane's injection from the pads in [K, 3072) not congruent to
  the lane; `force_into` refuses a target pad below K and reports "NOT INSTANTIABLE" when no admissible
  target is left for a coordinate; `check_mixer` rejects any pad below K; random target sets of the
  tight-word / tight-block forcings are drawn from [K, 3072).
* `dead=` with `res >= 1008`: reported as impossible (the reserve R0 of Theorem U lies in pad words below
  63, i.e. pads below 1,008).
* `capbase=B`: capture target sets are [B, B + size) instead of [0, size) (translated analogues).
When a forcing is not instantiable the run continues with the unforced rule-P mixer and the same
positions and challenges, so each such line also is one exact instance "this position set, honest rule-P
mixer". Everything is exact arithmetic in GF(2^128); "leak" is dim(Lambda mod q), the quantity of
`rs-force.md`. Script `R/scripts/forced.sh`, logs `R/logs/forced13.log`, `forced16.log`, `forced17.log`
(22 + 14 + 11 = 47 exact instances, fresh seeds 2712301..2712326). Each family was run with `res=0` (stock
candidate list) and `res=1280` on the same seed.

### 6.2 Results

| family (note) | N, data | stock rule (res = 0) | rule P (res = 1280), same forcing | rule P, same shape translated to pads [1280, ..) |
|---|---|---|---|---|
| SH(2): level 1 contains [32,64), level 0 contains [0,4), word (60,3) on pads [0,64) (`rs-review.md` 4.1) | 2^13, 3,692 | **leak 1** | **not instantiable**; honest mixer: holds (7 data-free identities) | word on [1280,1344): instantiable, **holds** |
| SH(0): level 0 contains {0}, word (57,6) on pads [0,16) | 2^13, 3,692 | **leak 1** | **not instantiable**; holds (3 identities) | word on [1280,1296): **holds** |
| NEG: level 0 contains [0,32), word (35,3) on pads [0,512), q random (`rs-mixer.md` section 4) | 2^13, 3,692 | **leak 1** | **not instantiable**; holds (25 identities) | word (42,3) (partner pad block 10) on [1280,1792): **holds** |
| CAP(2): level 0 contains [0,4), one block on pads [0,64) (`rs-force.md`) | 2^13, 3,692 | **leak 1** | **not instantiable**; holds | block on [1280,1344): **holds** |
| BOOL(2,2): x_5 = x_6 = 0, 32 lanes of a block on [0,64) | 2^13, 3,692 | **leak 1** | **not instantiable**; holds | [1280,1344): **holds** |
| lowest 58 + 33 positions, one block on [1280,1792) | 2^13, 3,692 | - | - | **holds** (114 data-free identities) |
| dead words for the reserve R0: 8 random / 8 consecutive (q random) | 2^16, 30,916 | holds (as in every earlier run) | **impossible** (no pad of R0 is selectable); holds | - |
| 40 dead words | 2^16, 62,280 | holds | **impossible**; holds | - |
| CAP(2) | 2^16, 30,916 | **leak 1** | **not instantiable**; holds | [1280,1344): **holds** |
| BOOL(2,2) | 2^16, 30,916 | **leak 1** | **not instantiable**; holds | [1280,1344): **holds** |
| level 0 contains [0,32), one block on [1280,1792) | 2^16, 62,280 | - | - | **holds** (4 identities) |
| 8 dead words / 8 consecutive (q random) | 2^17, 114,581 / 69,332 | holds | **impossible**; holds | - |
| BOOL(2,2) | 2^17, 114,581 | **leak 1** | **not instantiable**; holds | [1280,1344): **holds** |
| CAP(4) | 2^17, 69,332 | **leak 1** | **not instantiable**; holds | [1280,1536): **holds** |
| two words of one block with all 32 coordinates on one pad (the leading term of Theorem P) | 2^13 / 2^16 / 2^17 | holds (2^13) | instantiable, **holds** (3 instances) | - |
| TB: 7 whole blocks on 8 pads | 2^13, 3,692 | **leak 4** | instantiable, **leak 4** | - |
| TB: 6 whole blocks on 7 pads | 2^13, 3,692 | holds | holds | - |

Every stock-rule outcome agrees with `rs-force.md`, `rs-review.md` 4 and `rankstmt.md` 11.4 (leak 1 for
SH, NEG, CAP, BOOL; no rank loss for dead words; leak 4 / holds for 7-on-8 / 6-on-7 blocks).

### 6.3 Reading

* **Why the leaking families are not instantiable.** Each needs mixed coordinates whose pads are "in
  the clear", and the pads those families put in the clear are the pads below 16 * 2^b that the level-0
  positions [0, 2^b) open; 2^b is at most the number of level-0 queries (58 / 38 / 38), so b <= 5 and the
  target pads are below 512. Under rule P no mixed coordinate has a pad below 1,280. This is an argument
  about these families, not a proof that nothing else leaks: the general statements are Theorem P and its
  corollaries (QUOTED; under them, for T = span(nc), no nc-only leak exists at N = 2^13 except with
  probability 2^-114.7 per position set, and at N = 2^16 / 2^17 the corollaries P16 / P17 apply).
* **Translated analogues hold** on every instance run: moving the captured pads to [1280, ..) does not
  put them in the clear (no level-0 position set of 38 or 58 rows opens them in these runs). 8 instances;
  evidence for those instances.
* **The dead-word event** (a mixed word with all 16 pads in the proof's reserve R0, 99% of the 2^-17.12 /
  2^-16.87 of Theorem U) is impossible by construction: R0 is inside [0, 1008) and no pad below 1,280 is
  selected. This is the mechanism by which Theorem P removes that term.
* **TB is not removed and gets (slightly) more likely.** 7 whole blocks on 8 pads is a pure
  pad-selection event and leaks 4 dimensions under either rule. It is a Hall violator (56 words on 8
  pads), so it is one of the events whose total probability Theorem P bounds by 2^-310.05 (QUOTED). A
  crude union bound for this particular configuration at 3,692 data words (EXACT arithmetic, my
  formula: C(29,7) C(pool,8) (8/cand)^896, lane rule ignored): at most 2^-7584 under the stock rule and
  2^-6894 under rule P. REPAIRED (review, repair 2): 2^-6894 is valid but loose; with the exact per-lane
  injection probabilities (falling factorials) and the union over all C(29,7) C(1792,8) configurations the
  bound under rule P is at most 2^-7645 (one fixed configuration 2^-7736.8). And TB(7,8) is not the
  cheapest pad collapse: 52 mixed words in distinct blocks, at most 7 per level-1 lane group, with all 832
  coordinates on 7 pads leak one dimension (2 of 2 seeds; 51 on 7 holds); one fixed configuration
  2^-7485.1, crude union over the reviewer's balanced sub-family at most 2^-7262.9. Measured under the
  rule at 3,692 data words: leak = max(0, j - 44 - c) for j mixed words on c pads (a fit to 21 forced
  shapes, not a theorem). All of these are Hall violators inside the event Theorem P bounds. The direction is general: rule P shrinks every lane's candidate pool from 3,048
  to 1,778, so every event of the form "E mixed coordinates fall into a set of tau pads" becomes more
  likely by up to (3048/1778)^E = 2^(0.78 E). For the events that mattered under the stock rule the
  exchange is hugely favourable (the dominant ones needed the reserve and are gone); for Hall violators
  among selectable pads it is unfavourable, and Theorem P's 2^-310 is the bound that already accounts
  for it.
* The Hall-tight instance "two words on one pad", which is the largest term of Theorem P's union bound,
  loses no rank in the three instances run. So, as for the stock rule's dead words at 2^16 / 2^17, the
  leading term of the bound is, on these instances, an artefact of the proof and not a leak.

---------------------------------------------------------------------------------------------------
## 7. Edge cases in the code path

### 7.1 `first_block < PAD_WORDS`

READ: `Policy::new` raises packed_log to ceil_log2(data_words + PAD_WORDS), so words >= data + 3,072,
start = words - data >= 3,072, and first_block = start rounded down to a multiple of final_lanes (128 or
256) is >= 3,072 because 3,072 is a multiple of both. So the `None` of `visit` on
`first_block < PAD_WORDS` is unreachable through `Policy::new`; it is reachable only from unit tests
that build a `Layout` by hand. The rule does not touch this check: the reserve is inside the pads. The
three unit-test layouts that violated it at 3,072 pads were already moved in `r3k-run.md`; the rule
needs no further move.

### 7.2 Fewer candidates than mixed positions per lane

READ + EXACT (`R/scripts/layout.py`, `R/logs/layout.log`): a lane draws B = ceil(data / final_lanes)
distinct pads and has 1,778 (128 lanes) or 1,785 (256 lanes) candidates. `visit` returns `None` at the
first draw with no candidate left (`remaining` = 0); `Policy::new` refuses the same layouts beforehand,
so with the diff the `None` branch of the draw loop is unreachable through `Policy::new` (RUN: the new
unit tests exercise both the guard and the branch).

| packed_log | final_lanes | largest data (size limit 2^packed_log - 3,072) | lane limit, rule P | lane limit, stock-3072 | newly refused by rule P |
|---|---|---|---|---|---|
| 12..17 | 128 | 1,024 .. 128,000 | 227,584 | 390,144 | nothing |
| 12..18 | 256 | 1,024 .. 259,072 | 456,960 | 783,360 | nothing |
| 18 | 128 | 259,072 | 227,584 | 390,144 | **data in (227,584, 259,072]** |

(The repository build, 2,048 pads: lane limit 260,096 = its size limit at 2^18; nothing refused.)
So the only layouts that stop proving are N = 2^18 with second_fold_log = 3 and more than 227,584 data
words (1,778 blocks). Without the `Policy::new` change those keys would be generated and then every
proof would fail in `prepare_message` ("could not commit to the masked fp64 witness"); with it, key
generation fails with "invalid BEEP parameters".

Which existing circuits or tests are affected: **none.** The eight pinned circuits use 29 to 896 blocks
per lane (margin 882 at the largest, 114,581 words; table in `layout.log`). Every policy that key
generation built during the hinoki-related orchard tests is listed in section 3 (instrumented run): the
largest is 114,581 words at N = 2^17. The hinoki suite passes in full, including the fp64 boundary test
that builds keys up to 2^15 words. No test in hinoki or in the orchard recovery tests builds a 2^18
layout with 128-word blocks other than the two new unit tests.

Small circuits and unit-test geometries: at N = 2^12 .. 2^17 a lane has at most N/128 - 24 <= 1,000
blocks, below 1,778, so small circuits are never short of candidates; the smallest policies seen in
tests (1,819 and 1,938 data words at N = 2^13: 15 and 16 blocks) are far from it.

### 7.3 no_std / device / low-memory prover

* `cargo check -p zakura-hinoki --no-default-features --features device-prover` (the no_std
  configuration; `compact_mask.rs` then uses its unbuffered reader): compiles (RUN,
  `hinoki_features_p.log`). `--no-default-features` alone does not compile, in the repository build too:
  the crate says so itself ("Without `std` this crate proves on a device: enable `device-prover`").
* `--features device-key`, `--features device-key,device-prover`,
  `--features merkle-batches,xof-batches,parallel-projection,unstable-temporary-products`: compile (RUN).
* Tests with `device-key,device-prover` (the low-memory prover's tests run inside the unit tests): 233
  passed (2.1).
* Only one implementation of the selection exists (2.4); the low-memory path calls the same
  `prepare_message`. Memory of the rule itself: the candidate vector shrinks from 3,072 to 1,792 `usize`.
* Bare-metal builds, the two CI commands for `thumbv7em-none-eabihf` (`ci.yml` l.1141 and l.1239), on the
  rule-P tree (RUN, `thumb_p.log`): `cargo build -p zakura-hinoki -p zakura-halo2-gadgets --target
  thumbv7em-none-eabihf --no-default-features --features
  zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki`: builds;
  `cargo build -p zakura-orchard --no-default-features --features backend-halo2,key-switch-device --target
  thumbv7em-none-eabihf`: builds.
* The device prover (std build of the device code path, `tests/key_switch_device.rs`) ran under rule P
  and made a proof for the key-switch authorization circuit (section 3.1; time and peak memory in 4.2).
* NOT done: a run on a device or on an emulator of the bare-metal target.

### 7.4 The guard `view_count() > PAD_WORDS`

Left unchanged. It compares the number of disclosed functionals with the number of pads; under rule P
the pads of the reserve are still pads (each masks its own word), so the count is the same. Whether the
budget should instead be stated in terms of the rank the rule can deliver is a question for the proof
lines (`rs-mixer.md` 5.6 gives the counting margin: the rank on pads is at most 1,816 of 3,072); the
code change does not need it. All eight pinned circuits have view_count 1,311 to 1,926.

### 7.5 What else I looked for and did not find

* A place where the reserve bound should depend on the geometry: `RESERVE_WORDS` is one constant for all
  policies; 1,280 = 16 * 80 covers nu = 80 (N = 2^13), 63, 64 (QUOTED from `rs-mixer.md`). A policy with
  more level-0 slice vectors than 80 would not be covered by Theorem P's reserve; the code cannot check
  that and I did not add a check (nu is a quantity of the proof, not of the code).
* 256-lane final blocks (second_fold_log = 4): the rule is implemented and unit-tested there (1,785
  candidates; `reweights_...` uses 256 lanes), but no pinned circuit uses them and no theorem of
  `rs-mixer.md` is stated for them.

---------------------------------------------------------------------------------------------------
## 8. What this note does and does not establish

Established (RUN / EXACT, for the code of the diff):
* the rule compiles in every feature configuration tried and passes the hinoki suite after 5 fixtures
  are regenerated; the selection really never uses a pad below 1,280 (unit tests, an in-crate replay of
  the stream, 11 prover dumps, an independent reader of one dump);
* prover and verifier compute the same rule from one function; the rule is bound into nothing;
* the measurements of sections 3 to 6.

Not established here:
* **Anything about probabilities.** eps_CV under rule P is Theorem P and Corollaries P16 / P17 / P13
  (QUOTED: 2^-113.11 .. 2^-114.07 at N = 2^16, 2^-112.58 .. 2^-113.54 at 2^17 by TRANSFER, 2^-110.90 at
  2^13 under the unproved H51). The kernel tests are 32 + 11 instances with no failure: that is
  evidence against a gross error in the rule or its implementation, and says nothing below about
  1 / (number of instances).
* The forced runs show that the known leaking families need reserve pads. They do not show that no
  other family exists; TB shows that pure pad-selection failures remain possible (with negligible
  probability by Theorem P, QUOTED).
* The model's data side is not validated against the prover (as before).
* Timing: section 4.1 on a loaded machine, 4.2 on a quiet one with 4 to 12 proofs per cell; no
  benchmark harness, no pinned cores. Differences under about 20% are not resolved.
* No device and no emulator was used; the two bare-metal CI builds compile (7.3).
* Of the other crates only the hinoki tests of `halo2_gadgets` were run (section 3.5); `halo2_proofs`
  with `unstable-hinoki`, `orchard-legacy`, `zcash_proofs`, the benches and the orchard tests outside
  the filter `recovery` were not.
* The frame / key-digest binding of the rule is a recommendation, not implemented.
* 2,048 pads with a reserve: not considered (a 1,280-pad reserve would leave 768 selectable pads).

---------------------------------------------------------------------------------------------------
## 9. Files (all under `R = /tmp/claude-0/s/819529963963/scratchpad/rp/impl/`)

| path | content |
|---|---|
| `rule_p80.diff` | **the deliverable diff** (3,072 pads + rule P_80 + tests), against the repository; apply with `git apply` or `patch -p1` from the repository root; then copy `fixtures-ruleP/*` to `crates/hinoki/src/proof/tests/` |
| `rule_p80_with_fixtures.patch` | the same diff with the 5 hinoki fixtures as git binary patches (`git apply`), 692,909 bytes |
| `fixtures-ruleP-orchard/` | the 3 orchard files of section 3.2 regenerated under rule P |
| `fixtures-ruleP/` | the 5 hinoki proof fixtures regenerated under rule P; `fixtures-stock3072/`: the stock-rule ones at 3,072 pads |
| `ws-2048/`, `ws-3072/`, `ws-p/` | scratch workspaces of the three builds (`ws-p` = the diff + 3 temporary regeneration helpers) |
| `ti-2048/`, `ti-3072/`, `ti-p/` | the same with timing instrumentation (`scripts/instrument.py`, `instrument2.py`: `RPTIME` / `RPPOLICY` lines when `RP_TIME` is set); not part of the diff |
| `rank/` | scratch copy of the replay harness (x5 / x6); binaries `tgt-h2048`, `tgt-h3072`, `tgt-hp` |
| `model/rforceP.c`, `rforceP.diff` | the row model with `res=`, `capbase=` |
| `scripts/` | `layout.py`, `forced.sh`, `kernel.sh`, `kernel2.sh`, `dumps.sh`, `mixcheck.py`, `timing.sh`, `cross.sh`, `summ.py`, the queue scripts |
| `logs/` | every log cited above |
