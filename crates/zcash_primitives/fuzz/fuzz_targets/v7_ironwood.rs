#![no_main]
//! V7 Ironwood JoinSplit and closed-pool withdrawal parsing; see `src/targets/v7_ironwood.rs`.

use zakura_primitives_fuzz::targets::v7_ironwood;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    v7_ironwood::run(data);
});
