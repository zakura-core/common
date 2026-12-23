# ZIP 248 vector oracle

`oracle.py` is an independent implementation of the ZIP 248 v7 transaction
identifier, authorizing data commitment, and variant 0 signature digests,
written from the ZIP text, plus the post-quantum input and output lists this
implementation adds to the transparent bundle. For the transparent authorization
digest it uses the proposed v7 personalization `ZTxAuthTransH_v7`. It checks the frozen vectors in
`crates/zcash_primitives/src/transaction/v7/tests/vectors.rs`, which
`scripts/tests/test_zip248_vectors.py` runs with the other script tests:

```sh
python3 scripts/zip248/oracle.py crates/zcash_primitives/src/transaction/v7/tests/vectors.rs \
    crates/zcash_primitives/src/transaction/v7/tests/envelope_vectors.rs
```

The second file is optional. Its envelope vectors edit frozen vectors so that the typed
layer rejects them while their txid and authorizing data commitment stay defined, and
the oracle checks only those two digests for them, accepting any `sighashInfo`. The
Rust test `envelope_digests_match_the_oracle_where_typed_decoding_fails` applies each
edit again and checks that it reproduces the frozen bytes. To compute the digests of a
new envelope vector, pass its transaction bytes in hex:

```sh
python3 scripts/zip248/oracle.py --envelope-digests <transaction hex>
```

To regenerate the vectors, dump them from the Rust generator, then check and
format the dump:

```sh
V7_VECTOR_DUMP=/tmp/v7_vectors.txt cargo test -p zakura-primitives --lib \
    --features transparent-inputs,test-dependencies,non-standard-fees -- --ignored dump_vectors_for_oracle
python3 scripts/zip248/oracle.py /tmp/v7_vectors.txt
python3 scripts/zip248/format_vectors.py /tmp/v7_vectors.txt \
    crates/zcash_primitives/src/transaction/v7/tests/vectors.rs
cargo fmt --all
```

The vectors of the prototype Ironwood opaque payload variant, `(4, 2)`, live in
`opaque_payload_vectors.rs` next to `vectors.rs`, in the prototype NU9 consensus branch.
After the flags, one canonical `compactSize` field, `opaquePayloadLen`, gives the
length of every payload in `vOpaquePayloads` (0–2,048 bytes). Payloads follow in
Action order. At length zero the only byte after the flags is `00`. The digest
still includes one hash of the empty byte string per Action. Variant 0 omits both
the length and the payload digest. The [opaque payload draft](https://github.com/zcash/zips/pull/1605)
uses `ZTxIdIrnPaylLeaf` for each payload, `ZTxIdIrnPaylList` for the ordered
list and `ZTxIdIrnV2Effect` for the variant 2 effects digest.

The independent Python oracle checks six vectors. Four cover 2,048, 1, 253 and
1,088 bytes. Two cover empty payloads with one and two Actions. The variant
number and NU9 branch ID are provisional. Regenerate the vectors when assigned.

```sh
V7_OPAQUE_PAYLOAD_VECTOR_DUMP=/tmp/v7_opaque_payload_vectors.txt cargo test -p zakura-primitives --lib \
    --features transparent-inputs,test-dependencies -- --ignored dump_opaque_payload_vectors_for_oracle
python3 scripts/zip248/oracle.py /tmp/v7_opaque_payload_vectors.txt
python3 scripts/zip248/format_vectors.py --opaque-payloads /tmp/v7_opaque_payload_vectors.txt \
    crates/zcash_primitives/src/transaction/v7/tests/opaque_payload_vectors.rs
cargo fmt --all
```

## Signed PQ transparent transactions

Run `python3 scripts/pq_eval.py verify` from the workspace root with the pinned
Rust toolchain and Python 3.10 or later. The runner checks these properties
and replays the saved differential cases, including two controls that must
produce a disagreement with the deliberately modified reference.

| Rule | Independent expectation | Common path |
| --- | --- | --- |
| ZIP 248 encoding, identifiers and signing messages | Python encodes the ordered outpoints, deltas and authorizations, then hashes them | v7 builder, writer, reader and signing requests |
| ZIP 273 scripts and value balance | Python builds the single-key and sorted threshold bodies, verifies commitments and balances the amounts | PQ input preparation and verification |
| ZIP 317 fees | Weigh the finalized legacy and PQ inputs together, round once and check the output floor | Standard builder fee |
| ZIP 374 signing | Independent signers combine partial signatures to reproduce the frozen transaction | PCZT signer, combiner, finalizer and extractor |
| ZIP 273 and ZIP 316 receivers | Address vectors and independent receiver codec | PQ lookup and Unified Address tests |
| Signing batches | All-or-nothing responses and retained state on refusal | Builder and PCZT tests, wallet replay |

The portable v1 JSON in `crates/zcash_primitives/tests/pq_vectors.json` uses
raw wire-order hex, zatoshis, Bonsai v1 (format 0, scheme 1), and the
`ZcashT` context. All inputs are synthetic. The sole output receives the
balance after fees. The encoder measures the supplied legacy script signature.
The local fee rate is 5,000 zatoshis per action except in the paired NU9
examples below. The builder estimates the fee before signing, so the encoder
checks the final action count independently. Each case also fixes the upgrade,
authorization mode, input counts, number of distinct keys and signing threshold.
Rust reconstructs each transaction and verifies every PQ transparent input.
The differential verifier shares Bonsai with production. This is not
independent verification of the signature primitive or legacy ECDSA.

For intentional specification changes, run the following from the root.
Review the candidate separately from the implementation before replacing
the frozen JSON. Require another maintainer's approval of changed expectations.

```sh
export PQ_VECTOR_OUTPUT="$(mktemp -d)/candidate.json"
cargo test --locked -p zakura-primitives --features transparent-inputs,test-dependencies,non-standard-fees \
  --test pq_conformance -- --ignored --exact export_signed_vectors
python3 -c 'import os,pathlib; from scripts.zip248.pq_signed import verify_file; print(verify_file(pathlib.Path(os.environ["PQ_VECTOR_OUTPUT"])))'
```

## Shared authorization

The NU9 fixtures use the local NU9 branch ID from Common #925 and
the shared authorization draft in zcash/zips#1586. The first script carries
all required signatures and subsequent scripts are empty. The independent
encoder checks eligibility and recomputes the shared signing message.
The paired examples pay 110,000 zatoshis in both modes using marginal fees
of 5,500 (individual) and 10,000 (shared). They isolate the signing mode
while keeping all effects fixed. All other examples and measurements use
Common's local rate of 5,000 zatoshis per action. At the fee reduction height,
[ZIP 2009](https://zips.z.cash/zip-2009) reduces the conventional rate to
1,000 zatoshis per action. Multiply the reported action count by 1,000 to
compare payments at that rate. The serialized examples retain their original fees.

### Review the property results and payment examples

Find the report at `zakura-core.github.io/common/`. To check when it last
published, look for the deployment step in the [CI runs on main](https://github.com/zakura-core/common/actions/workflows/ci.yml?query=branch%3Amain+event%3Apush).

Run `python3 scripts/pq_pages.py /tmp/pq-report` from a clean checkout and
open `/tmp/pq-report/index.html`. The script runs the quick property tests
with seed zero and their default case counts. Each Rust comparison records
its claim, example, expected and observed values and source line. A skipped
comparison records its reason. Each completed test writes a separate file
in a fresh temporary directory. The page links to the combined results in
`properties.json` and shows how to rerun each group at the same revision.

The renderer checks the inventory in `properties.py` against each sample.
A failed test, missing comparison, unexpected skip or claim with no applicable
cases stops the build. The last published page can still show an earlier
revision. Review the Rust expectations against the linked draft rules.
Counts describe the cases run and cannot establish that a rule is correct
for every payment.

The two fixed input counts are listed separately. The seven frozen payments
are worked examples. Python checks their encoding and Rust reconstructs them
before the script compares every field and writes the report.

CI verifies the report in a dedicated job when wallet library checks apply.
Pull requests only build the report. On a push to `main`, GitHub Pages can
publish the verified report as soon as that job passes. Other CI checks may
still be running or may fail independently. The aggregate CI check includes
report verification. Publishing requires GitHub Actions as the Pages source.

### Review one payment by hand

Start with the [draft rules for shared spending](https://github.com/valargroup/zips/blob/63fbedc72c864ba8019da03ee43d3b1e6556b1f7/zips/draft-valargroup-shared-pq-authorization.md#L205-L284).
Two coins have the same lock and sequence. The wallet spends 1,000,000 and
1,000,001 zatoshis to pay 1,890,001, leaving 110,000 for the fee. Predict the
results before opening the last two [signed examples](../../crates/zcash_primitives/tests/pq_vectors.json).

| What to compare | Individual | Shared |
| --- | ---: | ---: |
| Signatures for this single key | 2 | 1 |
| First authorization record | 7,863 bytes | 7,863 bytes |
| Second authorization record | 7,863 bytes | 3 bytes |
| Whole transaction | 15,903 bytes | 8,043 bytes |

A full record uses two bytes for the signing mode, three for the length and
7,858 for the script. The second shared record is `01 01 00`. Its empty
script saves 7,860 bytes. Both examples keep the same effects and transaction
ID. The authorization commitments differ. This comparison holds the paid fee
fixed by using different marginal rates, so it measures size savings only.

**What did the signer approve?** The shared message commits to the transaction
ID and the ordered list of spent coins. Swap the two unequal coin values in
the signing context while keeping the transaction and total fixed. The
signing message must change. This isolates what the spent coins contribute.
A two-of-three lock still needs two distinct signers, even if a coordinator
receives the same reply twice.

The Rust tests exercise Common’s signer and verifier together. The Python
encoder provides a separate calculation for the signed examples. Neither
establishes that a node retrieved the right coins, that an external signer
displayed the right payment, or that Bonsai itself is correct.

### Exploring generated shared payments

`python3 scripts/pq_eval.py verify` uses a fixed seed and a small sample. To run
more examples of each property, use `python3 scripts/pq_eval.py explore --seed 42 --cases 100`.
The case count applies to each generated property. Signed payments are slower
than size calculations. Failures report a reduced example and a command with
`--property` to replay that property on the same revision with the same seed.
Keep the example itself when adding a regression, since generators can change.

Each generated signing sequence runs with both a single key and a two-of-three
policy. The model tracks distinct signers and the presence of final scripts
through retries, reordered replies, reconstruction from public fields and
extraction. It checks the PQ transparent section in Common. Saving a complete
PCZT file requires the wallet codec.

## Measuring Common

Run `python3 scripts/pq_eval.py bench --profile smoke` to exercise the operations
once. Use `--profile full` on an idle machine for three serial Criterion runs
after warm-up. Add `--component signing`, `--component pczt` or
`--component verification` to focus a run. The printed results directory
contains raw samples, the build identity, summary.json and report.md.
Regenerate the report with `python3 scripts/pq_eval.py report --results DIR`.

The complete payment timer spends preselected synthetic coins to one PQ
transparent output, then signs, encodes, reads and verifies the PQ inputs.
Mixed payments sign the legacy input and include it in the transaction.
The verification timers and complete payment timer skip legacy ECDSA verification.
The fee check uses the serialized signed inputs and outputs. The single-key
payment uses one input. Larger payments use the same-key or distinct-key cases.
The destination receives the balance less the fee. Regular keys are ready
before timing. Single-key payments use external signing with a software key.
Threshold payments combine independent PCZT replies. Verification receives
the previous outputs in memory. There is no network, disk lookup or device.
Each report requires every selected operation for every applicable workload.
Individual stage times overlap and should not be added. The one-input check
includes script execution. Verification starts with a fresh verifier each time.

The heap executable counts allocations separately using the system allocator.
Its peak is additional live Rust heap above setup. It excludes stack and native
allocations and models reallocations as a new allocation followed by a free.
A spread over 10% is flagged for investigation, never used to gate CI.
The 320,000-byte relay budget is a workload assumption.
