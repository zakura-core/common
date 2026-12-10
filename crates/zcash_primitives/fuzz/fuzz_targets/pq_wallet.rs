#![no_main]
//! The wallet's PQ signing paths: the builder and the PCZT section; see
//! `src/targets/wallet.rs`.

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    zakura_primitives_fuzz::targets::wallet::run(data);
});
