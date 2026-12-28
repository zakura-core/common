#![no_main]
//! Transactions with PQ shielded bundles; see `crates/pq-model`.

use std::sync::LazyLock;

use zakura_pq_model::{Report, generate::Shapes};

static SHAPES: LazyLock<Shapes> = LazyLock::new(Shapes::default);

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    if let Err(failure) = Report::default().check_bytes(data, &SHAPES) {
        panic!("{failure}");
    }
});
