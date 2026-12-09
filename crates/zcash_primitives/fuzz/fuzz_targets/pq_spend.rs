#![no_main]
//! PQ inputs inside whole v7 transactions; see `src/targets/spend.rs`.

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    zakura_primitives_fuzz::targets::spend::run(data);
});
