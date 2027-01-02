#![no_main]
//! Arbitrary bytes fed to `HinokiVerifier::decode_proof` and `verify`.

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    zakura_hinoki_fuzz::fuzz_decode_and_verify(data);
});
