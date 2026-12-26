#![no_main]
//! The wallet's PQ signing paths: the builder and the PCZT section; see
//! `src/targets/wallet.rs`.

use zakura_primitives_fuzz::targets::wallet;

libfuzzer_sys::fuzz_target!(init: wallet::STATS.start(true), |data: &[u8]| {
    wallet::run(data);
});
