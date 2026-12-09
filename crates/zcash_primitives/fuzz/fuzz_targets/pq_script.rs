#![no_main]
//! One PQ input against one coin under a fixed digest; see `src/targets/script.rs`.

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    zakura_primitives_fuzz::targets::script::run(data);
});
