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
    --features transparent-inputs,test-dependencies -- --ignored dump_vectors_for_oracle
python3 scripts/zip248/oracle.py /tmp/v7_vectors.txt
python3 scripts/zip248/format_vectors.py /tmp/v7_vectors.txt \
    crates/zcash_primitives/src/transaction/v7/tests/vectors.rs
cargo fmt --all
```

The vectors of the prototype Ironwood delivery variant, `(4, 2)`, live in
`delivery_vectors.rs` next to `vectors.rs`, in the prototype NU9 consensus branch.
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
V7_DELIVERY_VECTOR_DUMP=/tmp/v7_delivery_vectors.txt cargo test -p zakura-primitives --lib \
    --features transparent-inputs,test-dependencies -- --ignored dump_delivery_vectors_for_oracle
python3 scripts/zip248/oracle.py /tmp/v7_delivery_vectors.txt
python3 scripts/zip248/format_vectors.py --delivery /tmp/v7_delivery_vectors.txt \
    crates/zcash_primitives/src/transaction/v7/tests/delivery_vectors.rs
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
The examples use Common's local fee rate of 5,000 zatoshis per action. The
builder estimates the fee before signing, so the encoder checks the final
action count independently. Each case also fixes the input counts, number
of distinct keys and signing threshold.
Rust reconstructs each transaction and verifies every PQ transparent input.
The differential verifier shares Bonsai with production. This is not
independent verification of the signature primitive or legacy ECDSA.

For intentional specification changes, run the following from the root.
Review the candidate separately from the implementation before replacing
the frozen JSON. Require another maintainer's approval of changed expectations.

```sh
export PQ_VECTOR_OUTPUT="$(mktemp -d)/candidate.json"
cargo test --locked -p zakura-primitives --features transparent-inputs,test-dependencies \
  --test pq_conformance -- --ignored --exact export_signed_vectors
python3 -c 'import os,pathlib; from scripts.zip248.pq_signed import verify_file; print(verify_file(pathlib.Path(os.environ["PQ_VECTOR_OUTPUT"])))'
```
