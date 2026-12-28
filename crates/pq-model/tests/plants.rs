//! The checks notice every planted bug, so they would notice the same bug in production.

use zakura_pq_model::{
    first_failure,
    plants::{self, Plant},
};

const SEED: u64 = 1;
const CASES: u64 = 40_000;
const THREADS: usize = 4;

#[test]
fn every_planted_bug_is_caught() {
    let missed: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..THREADS)
            .map(|thread| {
                scope.spawn(move || {
                    let mine = Plant::ALL.iter().skip(thread).step_by(THREADS);
                    mine.filter(|plant| {
                        let failure = plants::with(**plant, || first_failure(SEED, CASES));
                        if let Some(failure) = &failure {
                            println!("{}: {}", plant.name(), failure.disagreement);
                        }
                        failure.is_none()
                    })
                    .collect::<Vec<_>>()
                })
            })
            .collect();
        (threads.into_iter())
            .flat_map(|thread| thread.join().expect("no check panics"))
            .collect()
    });
    assert!(missed.is_empty(), "not caught: {missed:?}");
}
