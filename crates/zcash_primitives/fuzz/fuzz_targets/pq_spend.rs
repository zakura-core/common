#![no_main]
//! PQ inputs inside whole v7 transactions; see `src/targets/spend.rs`.

use zakura_primitives_fuzz::targets::spend;

libfuzzer_sys::fuzz_target!(init: spend::STATS.start(true), |data: &[u8]| {
    spend::run(data);
});
