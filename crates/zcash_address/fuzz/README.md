# `zakura-address-fuzz`

Standalone `cargo-fuzz` harness for `zakura-address` (not part of the root workspace).

## Targets

- **`address_decode`** (`fuzz_targets/address_decode.rs`): feeds UTF-8 and alphabet-mapped strings to `ZcashAddress::try_from_encoded`, `unified::{Address, Ufvk, Uivk}::decode`, and `unified::pq_lookup::parse`, checking for panics, hangs, memory blowups, and round-trip / canonicality mismatches.
- **`unified_containers`** (`fuzz_targets/unified_containers.rs`): builds structured Revision 0 and Revision 2 `unified::{Address, Ufvk, Uivk}` containers (including PQ receivers, BIP 388-like P2SH items, and metadata), encodes them without panicking, checks round-trips, and tests uppercase, mixed-case, truncation, and bit-flip mutations.

## Running

```sh
cd crates/zcash_address/fuzz
cargo +nightly fuzz run address_decode corpus/address_decode seeds/address_decode -- -max_total_time=30
cargo +nightly fuzz run unified_containers corpus/unified_containers seeds/unified_containers -- -max_total_time=30
```

## Regression Replay

```sh
cd crates/zcash_address/fuzz
cargo test --offline --release
```
