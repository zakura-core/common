pub(in crate::pq_shielded) mod joinsplit;
use proptest::{
    prelude::*,
    test_runner::{RngAlgorithm, TestRng, TestRunner},
};
use std::{cell::Cell, fmt::Debug, string::String, vec::Vec};

/// Runs `check` on random values of each kind, the same ones each time, and on as many of
/// one kind as of another. Set `PQ_STATEMENT_CASES` for more cases of each kind, and
/// `PQ_STATEMENT_SEED` for other ones.
pub(in super::super) fn on_random_claims<T: Debug>(
    cases: u32,
    kinds: Vec<BoxedStrategy<T>>,
    check: impl Fn(T) -> Result<(), TestCaseError>,
) {
    let cases = std::env::var("PQ_STATEMENT_CASES").map_or(cases, |cases| {
        cases.parse().expect("PQ_STATEMENT_CASES is a number")
    });
    let seed = std::env::var("PQ_STATEMENT_SEED").map_or(0, |seed| {
        seed.parse::<u64>().expect("PQ_STATEMENT_SEED is a number")
    });
    let config = ProptestConfig {
        cases,
        failure_persistence: None,
        // A case takes a good part of a second, so shrinking has to end early.
        max_shrink_iters: 64,
        ..ProptestConfig::default()
    };
    for (index, kind) in (0u8..).zip(kinds) {
        // A runner counts the cases of all its runs, so each kind needs its own.
        let mut bytes = [index; 32];
        for (byte, seed) in bytes.iter_mut().zip(seed.to_le_bytes()) {
            *byte ^= seed;
        }
        let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
        let mut runner = TestRunner::new_with_rng(config.clone(), rng);
        let ran = Cell::new(0);
        let result = runner.run(&kind, |claim| {
            ran.set(ran.get() + 1);
            check(claim)
        });
        if let Err(error) = result {
            panic!("PQ_STATEMENT_SEED={seed}: {error}");
        }
        assert_eq!(ran.get(), cases);
    }
}

/// Values at the edges of what a note of a closed pool can have.
pub(in super::super) fn arb_closed_value() -> impl Strategy<Value = u64> {
    const MAX_MONEY: u64 = 21_000_000 * 100_000_000;
    prop_oneof![Just(0), Just(1), Just(MAX_MONEY), 0..=MAX_MONEY]
}

/// Fails unless the constraints take a witness exactly if what it claims is true.
pub(in super::super) fn assert_agreement<E: Debug>(
    expected: &Result<(), String>,
    actual: &Result<(), E>,
) -> Result<(), TestCaseError> {
    prop_assert_eq!(
        actual.is_ok(),
        expected.is_ok(),
        "the constraints: {:?}, the claim: {:?}",
        actual,
        expected
    );
    Ok(())
}
