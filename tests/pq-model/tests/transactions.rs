//! Compare production with the model and require every listed combination.

#[cfg(feature = "histories")]
mod support;

use std::{cell::RefCell, thread};

use proptest::{
    collection::vec,
    prelude::any,
    test_runner::{Config, RngAlgorithm, TestCaseError, TestRng, TestRunner},
};
use zakura_pq_model::mutations::RuleMutation;
use zakura_pq_model::{
    CoverageReport, Failure, cases::BundleShapes, coverage::CoverageRequirement, every_change,
    every_shape, seed,
};

/// Raise it for a longer run.
const CASES_VARIABLE: &str = "PQ_MODEL_CASES";
/// Replays one random case, from the hexadecimal bytes that a failure shows.
const REPLAY_VARIABLE: &str = "PQ_MODEL_REPLAY";
const THREADS: u8 = 4;

fn passed(result: Result<CoverageReport, Failure>) -> CoverageReport {
    result.unwrap_or_else(|failure| panic!("{failure}"))
}

/// Checks random cases. A failure shrinks to a small one.
fn random_cases(thread: u8, cases: u32, mutation: Option<RuleMutation>) -> CoverageReport {
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    let mut bytes = [0; 32];
    bytes[0] = thread;
    bytes[1..9].copy_from_slice(&seed().to_le_bytes());
    let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
    let (report, shapes) = (
        RefCell::new(CoverageReport::new(mutation)),
        BundleShapes::default(),
    );
    TestRunner::new_with_rng(config, rng)
        .run(&vec(any::<u8>(), 0..512), |bytes| {
            let checked = report.borrow_mut().check_bytes(&bytes, &shapes);
            checked.map_err(|failure| {
                let bytes = hex::encode(&bytes);
                TestCaseError::fail(format!("{failure}replay: {REPLAY_VARIABLE}={bytes}\n"))
            })
        })
        .unwrap_or_else(|error| panic!("{error}"));
    report.into_inner()
}

#[test]
fn every_combination_agrees() {
    let mutation = RuleMutation::from_environment();
    if let Ok(bytes) = std::env::var(REPLAY_VARIABLE) {
        let bytes = hex::decode(bytes).expect("the bytes are hexadecimal");
        let mut report = CoverageReport::new(mutation);
        let checked = report.check_bytes(&bytes, &BundleShapes::default());
        println!("{:#?}", passed(checked.map(|()| report)));
        return;
    }
    let cases = std::env::var(CASES_VARIABLE).map_or(40_000, |n| n.parse().expect("a number"));
    let report = thread::scope(|scope| {
        let shapes = scope.spawn(|| passed(every_shape(seed(), mutation)));
        let changes = scope.spawn(|| passed(every_change(seed(), mutation)));
        let random = (0..THREADS).map(|thread| {
            scope.spawn(move || random_cases(thread, cases / u32::from(THREADS), mutation))
        });
        let mut runs: Vec<_> = random.collect();
        runs.extend([shapes, changes]);
        let mut report = CoverageReport::new(mutation);
        for run in runs {
            report.merge(run.join().expect("production and the model agree"));
        }
        report
    });
    let missed = report.missed();
    assert!(missed.is_empty(), "never reached: {missed:#?}");
    assert!(report.skipped > 0, "no out-of-scope inputs generated");
    let comparisons = CoverageRequirement::required();
    println!(
        "{} cases, {} compared, {} skipped as out of scope, all {} required comparisons reached",
        report.cases,
        report.cases - report.skipped,
        report.skipped,
        comparisons.len()
    );
    #[cfg(feature = "histories")]
    support::report("comparisons.json", comparisons);
}
