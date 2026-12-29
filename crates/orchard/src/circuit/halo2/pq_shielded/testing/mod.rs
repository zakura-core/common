//! Check both the compiled Hinoki relation and the original Halo2 assignments.
//! After a mutation, update dependent inputs so a stale copy cannot hide a missing rule.
pub(super) mod coverage;
pub(super) mod generators;
pub(super) mod mutations;
pub(super) mod reference;
use coverage::MutationReport;
pub(super) use generators::{arb_closed_value, assert_agreement, on_random_claims};

use crate::backend::{
    halo2_gadgets::utilities::hinoki::{blake2b::binary::CapturedHash, rigidity},
    halo2_proofs::{
        dev::MockProver,
        plonk::{Circuit, Error},
    },
    pasta_curves::pallas::Base as Fp,
};
use hinoki::{
    HinokiKey,
    testing::{AdviceTrace, CheckError, CircuitChecker},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    panic::{AssertUnwindSafe, catch_unwind},
    string::{String, ToString},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    vec::Vec,
};

/// Update any private or public inputs that depend on a mutated assignment.
pub(super) trait MutationAdapter<C>: Sync {
    /// The circuit with the private inputs that have to agree with the assigned cells, if
    /// they no longer do.
    fn circuit(&self, _: &AdviceTrace) -> Option<C> {
        None
    }

    /// Sets the public inputs that no cell is copied to. Those that a cell is copied to
    /// follow it already.
    fn instance(&self, _: &AdviceTrace, _: &mut [Vec<Fp>]) {}
}

/// A statement whose cells and public inputs all already reflect each mutation.
impl<C> MutationAdapter<C> for () {}

/// A statement and a witness for it.
pub(super) struct Statement<'a, C, F> {
    pub(super) key: &'a HinokiKey,
    pub(super) row_log: u32,
    pub(super) circuit: &'a C,
    /// The public inputs, before they follow the witness.
    pub(super) instance: Vec<Vec<Fp>>,
    /// The inputs of the binary circuit. Those that are bound to a cell follow the cell.
    pub(super) inputs: Vec<bool>,
    pub(super) adapter: F,
}

pub(super) struct Assignment {
    pub(super) trace: AdviceTrace,
    pub(super) instance: Vec<Vec<Fp>>,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum ConstraintFailure {
    Hinoki(String),
    Halo2(String),
}

#[derive(Debug)]
pub(super) enum SynthesisFailure {
    Unassigned,
    Panicked,
    Advice(String),
}

pub(super) enum CheckOutcome {
    Accepted(Assignment),
    Rejected(Assignment, ConstraintFailure),
    SynthesisFailed(SynthesisFailure),
}

impl CheckOutcome {
    /// A claim comparison needs a completed assignment, even for a false claim.
    pub(super) fn into_checked(self) -> (Assignment, Result<(), ConstraintFailure>) {
        match self {
            Self::Accepted(assignment) => (assignment, Ok(())),
            Self::Rejected(assignment, reason) => (assignment, Err(reason)),
            Self::SynthesisFailed(SynthesisFailure::Advice(reason)) => {
                panic!("advice synthesis failed: {reason}")
            }
            Self::SynthesisFailed(reason) => {
                panic!("no constraint verdict for this claim: {reason:?}")
            }
        }
    }
}

/// A configuration error is a broken test, never evidence against a claim.
fn classify(
    result: Result<(), CheckError>,
) -> Result<Result<(), ConstraintFailure>, SynthesisFailure> {
    match result {
        Ok(()) => Ok(Ok(())),
        Err(CheckError::Rejected(reason)) => Ok(Err(ConstraintFailure::Hinoki(reason))),
        Err(CheckError::Synthesis(reason)) => Err(SynthesisFailure::Advice(reason)),
        Err(CheckError::Configuration(reason)) => panic!("invalid checker configuration: {reason}"),
    }
}

pub(super) fn checked_verdict(result: Result<(), CheckError>) -> Result<(), ConstraintFailure> {
    classify(result).expect("a generated claim must synthesize")
}

fn synthesis_error(error: Error) -> SynthesisFailure {
    match error {
        Error::Synthesis => SynthesisFailure::Unassigned,
        other => panic!("unexpected circuit configuration error: {other:?}"),
    }
}

const MAX_WORKERS: usize = 4;

fn with_mutation<T>(mutation: Option<usize>, run: impl FnOnce() -> T) -> T {
    let Some(index) = mutation else { return run() };
    let (result, applied) = rigidity::lie(index, run);
    assert!(applied.is_some(), "assignment {index} was not mutated");
    result
}

impl<C: Circuit<Fp> + Sync, F: MutationAdapter<C>> Statement<'_, C, F> {
    fn trace(&self, circuit: &C) -> Result<AdviceTrace, Error> {
        let instance: Vec<_> = self.instance.iter().map(Vec::as_slice).collect();
        AdviceTrace::from_circuit(self.row_log, circuit, &instance)
    }

    fn assign(
        &self,
        circuit: &C,
        mutation: Option<usize>,
    ) -> Result<AdviceTrace, SynthesisFailure> {
        // Only circuit synthesis can fail on an invalid point. Keep the assertion
        // that the requested assignment was reached outside the panic handler.
        let trace = match mutation {
            None => self.trace(circuit),
            Some(_) => with_mutation(mutation, || {
                catch_unwind(AssertUnwindSafe(|| self.trace(circuit)))
            })
            .map_err(|_| SynthesisFailure::Panicked)?,
        };
        trace.map_err(synthesis_error)
    }

    pub(super) fn check(&self, mutation: Option<usize>) -> CheckOutcome {
        self.evaluate(mutation)
            .unwrap_or_else(CheckOutcome::SynthesisFailed)
    }

    fn evaluate(&self, mutation: Option<usize>) -> Result<CheckOutcome, SynthesisFailure> {
        let mut trace = self.assign(self.circuit, mutation)?;
        let adapted = mutation.and_then(|_| self.adapter.circuit(&trace));
        let circuit = if let Some(circuit) = &adapted {
            trace = self.assign(circuit, mutation)?;
            circuit
        } else {
            self.circuit
        };
        let mut instance = trace.instance().to_vec();
        self.adapter.instance(&trace, &mut instance);
        let columns: Vec<_> = instance.iter().map(Vec::as_slice).collect();
        let result = with_mutation(mutation, || {
            CircuitChecker::new(self.key).check_with_rebound_inputs(circuit, &columns, &self.inputs)
        });
        let assignment = Assignment { trace, instance };
        if let Err(reason) = classify(result)? {
            return Ok(CheckOutcome::Rejected(assignment, reason));
        }
        // Compilation substitutes some cells away. Halo2 checks their original assignments.
        let mock = with_mutation(mutation, || {
            MockProver::run(self.row_log, circuit, assignment.instance.clone())
        })
        .map_err(synthesis_error)?;
        Ok(match mock.verify() {
            Ok(()) => CheckOutcome::Accepted(assignment),
            Err(errors) => {
                CheckOutcome::Rejected(assignment, ConstraintFailure::Halo2(errors[0].to_string()))
            }
        })
    }

    /// Sample the first and last assignments and a deterministic subset in between.
    /// Keep the existing PQ_SWEEP_LIES override for larger runs.
    pub(super) fn check_mutations(
        &self,
        samples_per_site: usize,
        accepted: impl Fn(&str, &AdviceTrace, &[Vec<Fp>]) + Sync,
    ) -> MutationReport {
        let samples_per_site = std::env::var("PQ_SWEEP_LIES").map_or(samples_per_site, |count| {
            count.parse().expect("PQ_SWEEP_LIES is a number")
        });
        self.check(None)
            .into_checked()
            .1
            .expect("the original witness");
        let (trace, sites) = rigidity::sites(|| self.trace(self.circuit));
        trace.expect("enumerating the mutation sites");
        assert!(!sites.is_empty(), "no mutation sites recorded");
        let mut assignments = BTreeMap::<&str, Vec<usize>>::new();
        for (assignment, site) in sites.iter().enumerate() {
            assignments.entry(site).or_default().push(assignment);
        }
        let mut mutations = Vec::new();
        for (&site, assignments) in &assignments {
            let count = assignments.len();
            let mut picked = BTreeSet::from([0, count - 1]);
            let mut state = count as u64;
            while picked.len() < samples_per_site.min(count) {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                picked.insert((state >> 33) as usize % count);
            }
            mutations.extend(picked.into_iter().map(|index| (site, assignments[index])));
        }

        let next = AtomicUsize::new(0);
        let results = Mutex::new(MutationReport::default());
        let workers = std::thread::available_parallelism().map_or(1, usize::from);
        let workers = workers.min(MAX_WORKERS);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    while let Some(&(site, index)) =
                        mutations.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        let outcome = self.check(Some(index));
                        if let CheckOutcome::Accepted(assignment) = &outcome {
                            accepted(site, &assignment.trace, &assignment.instance);
                        }
                        results.lock().unwrap().record(site, index, outcome);
                    }
                });
            }
        });
        results.into_inner().unwrap()
    }
}

/// The preimage of each delegated hash, from the cells that the binary circuit takes it from.
pub(super) fn preimages(trace: &AdviceTrace, hashes: &[CapturedHash]) -> Vec<Vec<u8>> {
    use crate::backend::ff::PrimeField;

    const NIBBLES_PER_BYTE: usize = 2;
    let preimage = |hash: &CapturedHash| {
        let nibbles: Vec<u8> = (hash.bindings())
            .take(NIBBLES_PER_BYTE * hash.message_bytes())
            .map(|(cell, _)| {
                let nibble = trace.value(cell).expect("an assigned nibble").to_repr();
                assert!(nibble[0] < 16 && nibble[1..] == [0; 31]);
                nibble[0]
            })
            .collect();
        let (bytes, []) = nibbles.as_chunks::<NIBBLES_PER_BYTE>() else {
            unreachable!("each byte has two nibbles");
        };
        bytes.iter().map(|[low, high]| low | high << 4).collect()
    };
    hashes.iter().map(preimage).collect()
}

#[test]
fn synthesis_failure_is_not_a_constraint_rejection() {
    assert!(matches!(
        classify(Err(CheckError::Synthesis("missing value".into()))),
        Err(SynthesisFailure::Advice(_))
    ));
    assert!(matches!(
        classify(Err(CheckError::Rejected("binding".into()))),
        Ok(Err(ConstraintFailure::Hinoki(_)))
    ));
}

#[test]
#[should_panic(expected = "invalid checker configuration")]
fn a_misconfigured_check_fails_the_test() {
    let _ = checked_verdict(Err(CheckError::Configuration("missing input".into())));
}

#[test]
fn a_claim_and_its_verdict_must_agree_in_both_directions() {
    let rejected = Err(String::from("rejected"));
    let accepted = Ok(());
    assert!(assert_agreement(&accepted, &rejected).is_err());
    assert!(assert_agreement(&rejected, &accepted).is_err());
    assert!(assert_agreement(&accepted, &accepted).is_ok());
    assert!(assert_agreement(&rejected, &rejected).is_ok());
}

#[test]
fn each_kind_of_claim_gets_the_same_reproducible_sample() {
    use proptest::strategy::Strategy;
    let sample = || {
        let values = std::cell::RefCell::new(Vec::new());
        let kinds = [false, true].map(|kind| {
            arb_closed_value()
                .prop_map(move |value| (kind, value))
                .boxed()
        });
        on_random_claims(4, Vec::from(kinds), |case| {
            values.borrow_mut().push(case);
            Ok(())
        });
        values.into_inner()
    };
    let values = sample();
    assert_eq!(values, sample());
    let count = values.iter().filter(|(kind, _)| *kind).count();
    assert!(count > 0);
    assert_eq!(count * 2, values.len());
}
