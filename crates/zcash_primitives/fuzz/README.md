# Differential fuzzing of the post-quantum code

These cargo-fuzz targets compare Common's post-quantum (Bonsai) code with an
independent reference written from the specifications: ZIP 248 (the v7 transaction format
and its digests), ZIP 273 (PQ inputs, scripts and the Unified Address receiver), and ZIP 316
(Unified Address encoding). The reference lives in `src/reference/` and shares only the
Bonsai spend check (`zpq_blake2_160::verify`) with production. The shielded bundles have a
model of their own in `tests/pq-model`, which `pq_shielded` uses. For wallet responses the
harness predicts acceptance from the answer it generated. The builder tests use a fixed
signature for a specific transaction to cover a valid but noncanonical response.

| Target | Production code it compares with the reference |
|--------|-----------------------------------------------|
| `pq_script` | one input script against one coin: `PqOutput::verify_spend`, the bare interpreter (`SpendingInput::scan`, `eval_script`), `authenticate_spend` and `sig_op_count`, `check_body`, `committing_to`, `single_key` |
| `pq_spend` | whole v7 transactions: `Transaction::read`, `prepare_pq_inputs` and `PreparedPqInputs::verify`, the signer's `pq_signature_hash`, and `verify_spend` under the signer's digest |
| `pq_address` | `pq_lookup::parse` and `encode`, `unified::Address::decode` and `encode`, and the wallet's `UnifiedAddress` decode, encode and `from_pq_transparent_receiver` |
| `pq_shielded` | Sapling withdrawals, key switches and payments: the v7 reader, digests, transaction rules, fee quotes, coin preparation and the wallet's constructors, against `tests/pq-model` |
| `pq_wallet` | the builder's `build_for_pq_signing`, `apply_pq_signatures` and `finish`, and the PCZT section's Signer, Spend Finalizer and Transaction Extractor |
| `v7_envelope` | untrusted v7 wire envelopes (arbitrary bytes and mutated signed/NU8 fixtures): `Envelope::read`, canonical `write`/`read` round-trip, `txid`, `auth_digest`, `value_pool_delta`, `effect_bundles`, and `auth_bundles` |
| `v7_ironwood` | NU9 PQ shielded transaction parsing (arbitrary bytes and mutated signed fixtures): `Transaction::from_v7_envelope_with_pq_shielded`, `Transaction::pq_shielded` (`Operation::{Payment, KeySwitch, SaplingWithdrawal}`), nullifier uniqueness, and canonical round-trips |

A target panics, with a dump of the case, when production and the reference disagree on a
verdict, a digest or a string; when production accepts an input that checked a signature
after a byte its signature commits to changed; or when re-encoding a decoded address does
not give back its canonical spelling.

## Running

The crate is outside the workspace and needs a nightly toolchain and `cargo-fuzz`:

```sh
cd crates/zcash_primitives
cargo +nightly fuzz build -O
cargo +nightly fuzz run -O pq_script fuzz/corpus/pq_script fuzz/seeds/pq_script -- -fork=4
```

`fuzz/corpus/` collects new inputs. The committed examples live in `fuzz/seeds/`.
Run `pq_spend` and `pq_wallet` with `-max_len=512`: their inputs are edit scripts, and a
case signs with full-size Bonsai keys, so they run at about 150 and 25 cases a second.

From `crates/zcash_primitives`, enter the helper's workspace to regenerate or replay the examples.

```sh
cd fuzz
cargo run --release --bin pq_fuzz_tool -- corpus seeds
cargo run --release --bin pq_fuzz_tool -- replay pq_wallet seeds/pq_wallet
cargo run --release --bin pq_fuzz_tool -- random pq_address 100000 7
```

## Environment

- `PQ_FUZZ_SEED`: a decimal `u64` from which the harness derives its keys and fixed
  digests (default 0). A run is reproducible from this seed and its inputs.
- `PQ_FUZZ_PLANT`: plants one bug in the reference, so that a run shows the targets catch
  it. The names are in `src/planted.rs`.
- `PQ_MODEL_PLANT`: the same for `pq_shielded`. The names are in `tests/pq-model/src/mutations/mod.rs`.
- `BONSAI_SOAK_DIR`: when set, each target but `pq_shielded` appends one `fuzz` row a minute to
  `$BONSAI_SOAK_DIR/ledger/common_pq.jsonl`, in the signature soak lab's row format, with
  totals across the workers of one invocation and one more row when a case fails.
  Each invocation starts fresh counters even when it reuses the directory.
  `BONSAI_SOAK_HOST` names the host in those rows.
