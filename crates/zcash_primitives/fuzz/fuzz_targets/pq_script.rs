#![no_main]
//! One PQ input against one coin under a fixed digest; see `src/targets/script.rs`.

use zakura_primitives_fuzz::targets::script;

libfuzzer_sys::fuzz_target!(init: script::STATS.start(true), |data: &[u8]| {
    script::run(data);
});
