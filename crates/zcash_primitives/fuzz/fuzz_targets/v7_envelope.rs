#![no_main]
//! V7 transaction envelope decoding and round-trip fuzzing; see `src/targets/v7_envelope.rs`.

use zakura_primitives_fuzz::targets::v7_envelope;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    v7_envelope::run(data);
});
