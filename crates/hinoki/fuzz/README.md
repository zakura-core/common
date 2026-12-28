# Fuzzing the Hinoki proof decoder and verifier

These cargo-fuzz targets exercise `HinokiVerifier::decode_proof` and
`HinokiVerifier::verify` across three representative circuits:

| Fixture | Index | Circuit | Profile |
|---------|-------|---------|---------|
| `product_gate` | 0 | Pallas product gate with fixed/constant/advice equality and public inputs | `6-8` (fast, generated once) |
| `indexed_lookup` | 1 | Mixed indexed and plain lookups with compact opening work | `6-8~14-10`, 18-bit grinding (pinned proof) |
| `binary_circuit` | 2 | Separated binary gates bound to Halo2 cells with bounded public input | `6-8~14-10`, 18-bit grinding (pinned proof) |

| Target | What it tests |
|--------|---------------|
| `hinoki_decode_verify` | Arbitrary byte slices fed to `decode_proof` and `verify` (including mutated public instances and cross-key verification). Checks for panics, hangs, memory blowups, and round-trip length preservation. |
| `hinoki_mutated_proof` | Edit-script mutations (bit flips, slice overwrites, truncations, extensions, `u32::MAX` length prefixes) applied to valid proofs so libFuzzer reaches deep into every verifier stage. Asserts no modified proof is ever accepted. |

## Running

This crate sits outside the Common workspace (like `crates/zcash_primitives/fuzz`)
and requires a nightly toolchain and `cargo-fuzz`:

```sh
cd crates/hinoki
cargo +nightly fuzz build -O
cargo +nightly fuzz run -O hinoki_decode_verify fuzz/corpus/hinoki_decode_verify fuzz/seeds/hinoki_decode_verify -- -rss_limit_mb=2048 -timeout=10
cargo +nightly fuzz run -O hinoki_mutated_proof fuzz/corpus/hinoki_mutated_proof fuzz/seeds/hinoki_mutated_proof -- -rss_limit_mb=2048 -timeout=10
```

To replay the non-libFuzzer regression test on stable Rust:

```sh
cd crates/hinoki/fuzz
cargo test --release
```
