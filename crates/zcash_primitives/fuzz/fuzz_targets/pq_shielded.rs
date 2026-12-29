#![no_main]
//! Replay the same generated transactions as the model tests.

use std::sync::LazyLock;
use zakura_pq_model::{CoverageReport, cases::BundleShapes, mutations::RuleMutation};

static SHAPES: LazyLock<BundleShapes> = LazyLock::new(BundleShapes::default);
static MUTATION: LazyLock<Option<RuleMutation>> = LazyLock::new(RuleMutation::from_environment);

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    if let Err(failure) = CoverageReport::new(*MUTATION).check_bytes(data, &SHAPES) {
        panic!("{failure}");
    }
});
