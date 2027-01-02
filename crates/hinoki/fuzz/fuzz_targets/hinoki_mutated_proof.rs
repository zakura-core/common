#![no_main]
//! Edit-script mutations on valid Hinoki proofs to reach deep verifier stages.

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    zakura_hinoki_fuzz::fuzz_mutated_valid_proof(data);
});
