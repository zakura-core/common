#![no_main]
//! Unified Addresses with a PQ receiver, and lookup strings; see `src/targets/address.rs`.

use zakura_primitives_fuzz::targets::address;

libfuzzer_sys::fuzz_target!(init: address::STATS.start(true), |data: &[u8]| {
    address::run(data);
});
