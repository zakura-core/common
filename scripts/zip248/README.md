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
Each bundle of the variant ends its effecting data with one `compactSize` length,
`deliveryLen`, from 1 to 2048, then one entry of exactly that many bytes per action. The
oracle parses that encoding and computes the delivery digest from the variant's
specification (see the docstring of `oracle.py`), not from the Rust code. There are
four vectors, one for each entry length that matters at the edges of the encoding: 2048
bytes (the longest, in a transaction that spends from every pool), 1 byte (the
shortest), 253 bytes (the shortest whose length takes a three-byte `compactSize`) and
1,088 bytes (an ML-KEM-768 ciphertext, again spending from every pool). Regenerate them
the same way; both the variant number and the NU9 branch ID are placeholders, so the
vectors change when those are assigned:

```sh
V7_DELIVERY_VECTOR_DUMP=/tmp/v7_delivery_vectors.txt cargo test -p zakura-primitives --lib \
    --features transparent-inputs,test-dependencies -- --ignored dump_delivery_vectors_for_oracle
python3 scripts/zip248/oracle.py /tmp/v7_delivery_vectors.txt
python3 scripts/zip248/format_vectors.py --delivery /tmp/v7_delivery_vectors.txt \
    crates/zcash_primitives/src/transaction/v7/tests/delivery_vectors.rs
cargo fmt --all
```
