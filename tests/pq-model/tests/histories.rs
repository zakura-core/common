//! Histories of many transactions keep every invariant, and the runs reach every event.

mod support;

use std::{cell::RefCell, thread};

use proptest::{
    collection::vec,
    prelude::any,
    test_runner::{Config, RngAlgorithm, TestCaseError, TestRng, TestRunner},
};
use zakura_pq_model::{
    history::{
        Report,
        coverage::Reached,
        export, first_failure,
        mutations::{HistoryMutation, Mistake},
        runner::History,
    },
    input::Input,
    random_bytes, seed,
};

/// The histories of the mistakes. The random ones take [`seed`].
const SEED: u8 = 1;
/// Raise it for a longer run.
const HISTORIES_VARIABLE: &str = "PQ_MODEL_HISTORIES";
/// Replays one history, from the hexadecimal bytes that a failure shows.
const REPLAY_VARIABLE: &str = "PQ_MODEL_HISTORY_REPLAY";
/// A directory for some histories as JSON.
const EXPORT_VARIABLE: &str = "PQ_MODEL_EXPORT";
const THREADS: u8 = 4;
/// The histories that each mistake gets.
const PER_MISTAKE: u64 = 400;

/// Runs random histories. A failure shrinks to a short one.
fn random_histories(thread: u8, histories: u32) -> Report {
    let config = Config {
        cases: histories,
        failure_persistence: None,
        // Each attempt runs a history again.
        max_shrink_time: 20_000,
        ..Config::default()
    };
    let mut bytes = [0; 32];
    bytes[0] = thread;
    bytes[1..9].copy_from_slice(&seed().to_le_bytes());
    let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
    let report = RefCell::new(Report::default());
    TestRunner::new_with_rng(config, rng)
        .run(&vec(any::<u8>(), 256..1024), |bytes| {
            let ran = report.borrow_mut().run(&bytes);
            ran.map_err(|disagreement| {
                let bytes = hex::encode(&bytes);
                let replay = format!("{REPLAY_VARIABLE}={bytes}");
                TestCaseError::fail(format!("{disagreement}\nreplay: {replay}\n"))
            })
        })
        .unwrap_or_else(|error| panic!("{error}"));
    report.into_inner()
}

#[test]
fn every_history_keeps_the_invariants() {
    if let Ok(bytes) = std::env::var(REPLAY_VARIABLE) {
        let bytes = hex::decode(bytes).expect("the bytes are hexadecimal");
        let mut report = Report::default();
        let ran = report.run(&bytes);
        ran.unwrap_or_else(|disagreement| panic!("{disagreement}"));
        println!("{:#?}", report.reached);
        return;
    }
    let histories = std::env::var(HISTORIES_VARIABLE).map_or(400, |n| n.parse().expect("a number"));
    let report = thread::scope(|scope| {
        let runs: Vec<_> = (0..THREADS)
            .map(|thread| {
                scope.spawn(move || random_histories(thread, histories / u32::from(THREADS)))
            })
            .collect();
        let mut report = Report::default();
        for run in runs {
            report.merge(run.join().expect("every history keeps the invariants"));
        }
        report
    });
    println!(
        "{} transactions in {} histories: {:#?}",
        report.transactions, report.histories, report.reached
    );
    let missed = report.missed();
    assert!(missed.is_empty(), "never reached: {missed:#?}");
    let events = Reached::required();
    println!("reached all {} required events", events.len());
    support::report("events.json", events);
}

/// Without a mistake the same histories pass, so what is caught is the mistake.
#[test]
fn nothing_is_caught_without_a_mutation() {
    thread::scope(|scope| {
        for thread in 0..u64::from(THREADS) {
            scope.spawn(move || {
                let mut report = Report::default();
                for index in (thread..PER_MISTAKE).step_by(THREADS.into()) {
                    let ran = report.run(&random_bytes(SEED.into(), index));
                    ran.unwrap_or_else(|failure| panic!("history {index}: {failure}"));
                }
            });
        }
    });
}

#[test]
fn every_mutation_is_caught() {
    let missed: Vec<_> = thread::scope(|scope| {
        let threads: Vec<_> = (0..usize::from(THREADS))
            .map(|thread| {
                scope.spawn(move || {
                    let mine = HistoryMutation::ALL.iter().skip(thread);
                    mine.step_by(THREADS.into())
                        .filter(|mutation| {
                            let failure = first_failure(SEED.into(), PER_MISTAKE, Some(**mutation));
                            if let Some(failure) = &failure {
                                println!("{}: {failure}", mutation.name());
                            }
                            failure.is_none()
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        (threads.into_iter())
            .flat_map(|thread| thread.join().expect("no history panics"))
            .collect()
    });
    assert!(missed.is_empty(), "not caught: {missed:?}");
    support::report(
        "history-mistakes.json",
        HistoryMutation::ALL
            .iter()
            .map(|m| m.name())
            .collect::<Vec<_>>(),
    );
}

/// The export has every transaction with its verdict. With [`EXPORT_VARIABLE`] it also writes
/// histories for a node to replay.
#[test]
fn a_history_exports_as_json() {
    let directory = std::env::var(EXPORT_VARIABLE).ok();
    let count = if directory.is_some() { 32 } else { 1 };
    for index in 0..count {
        let bytes = random_bytes(SEED.into(), index);
        let history = History::run(&mut Input::new(&bytes), Mistake::default()).unwrap();
        let json = export::json(&history.chain);
        let events = json["events"].as_array().unwrap();
        let transactions = events
            .iter()
            .filter(|event| event["transaction"].is_string());
        assert_eq!(transactions.count(), history.chain.transactions());
        let again = History::run(&mut Input::new(&bytes), Mistake::default()).unwrap();
        assert_eq!(
            json,
            export::json(&again.chain),
            "the same bytes, another history"
        );
        if let Some(directory) = &directory {
            let path = std::path::Path::new(directory).join(format!("history-{index}.json"));
            std::fs::write(path, serde_json::to_vec_pretty(&json).unwrap()).unwrap();
        }
    }
}
