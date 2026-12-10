#![no_main]
//! Unified Addresses with a PQ receiver, and lookup strings; see `src/targets/address.rs`.

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    zakura_primitives_fuzz::targets::address::run(data);
});
