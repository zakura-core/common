//! Whole statements, checked without a proof.
//!
//! A mock prover checks the field circuit of a statement and nothing of its binary
//! circuit. A proof checks both, and takes too long to make one for every value that a
//! circuit assigns. The check here covers both and makes none
//! ([`HinokiKey::check_circuit_following_cells`]).
//!
//! It judges a prover who changes something and then follows it through: the public inputs
//! take the values that the witness exposes, and the binary circuit gets the bits of the
//! cells that it is bound to. Without that, nearly every change would be refused for a
//! public input that no longer matches, and a missing constraint would go unnoticed.

use std::{
    collections::{BTreeMap, BTreeSet},
    string::{String, ToString},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    vec::Vec,
};

use crate::backend::{
    halo2_gadgets::utilities::hinoki::{blake2b::binary::CapturedHash, rigidity},
    halo2_proofs::{dev::MockProver, plonk::Circuit},
    pasta_curves::pallas::Base as Fp,
};
use hinoki::{AdviceTrace, HinokiKey};

/// What a prover who follows a lie through also changes, past the cells that the circuit
/// computes from it.
pub(super) trait Follow<C>: Sync {
    /// The circuit with the private inputs that have to agree with the assigned cells, if
    /// they no longer do.
    fn circuit(&self, _: &AdviceTrace) -> Option<C> {
        None
    }

    /// Sets the public inputs that no cell is copied to. Those that a cell is copied to
    /// follow it already.
    fn instance(&self, _: &AdviceTrace, _: &mut [Vec<Fp>]) {}
}

/// A statement whose cells and public inputs all follow a lie by themselves.
impl<C> Follow<C> for () {}

/// A statement and a witness for it.
pub(super) struct Statement<'a, C, F> {
    pub(super) key: &'a HinokiKey,
    pub(super) row_log: u32,
    pub(super) circuit: &'a C,
    /// The public inputs, before they follow the witness.
    pub(super) instance: Vec<Vec<Fp>>,
    /// The inputs of the binary circuit. Those that are bound to a cell follow the cell.
    pub(super) inputs: Vec<bool>,
    pub(super) follow: F,
}

/// What the constraints say of a witness.
pub(super) struct Judged {
    pub(super) verdict: Result<(), String>,
    /// The assigned cells and the public inputs that follow them, unless the circuit could
    /// not assign the witness.
    pub(super) witness: Option<(AdviceTrace, Vec<Vec<Fp>>)>,
}

/// Runs a synthesis with the lie, if there is one.
fn told<T>(lie: Option<usize>, synthesis: impl FnOnce() -> T) -> T {
    let Some(assignment) = lie else {
        return synthesis();
    };
    let (result, lie) = rigidity::lie(assignment, synthesis);
    assert!(lie.is_some(), "assignment {assignment} was not made");
    result
}

/// How often the constraints accepted a lie about a site, and how often one was told.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Lies {
    pub(super) accepted: usize,
    pub(super) told: usize,
}

impl<C, F> Statement<'_, C, F>
where
    C: Circuit<Fp> + Sync,
    F: Follow<C>,
{
    fn trace(&self, circuit: &C) -> Result<AdviceTrace, String> {
        let instance: Vec<_> = self.instance.iter().map(Vec::as_slice).collect();
        AdviceTrace::from_circuit(self.row_log, circuit, &instance)
            .map_err(|error| error.to_string())
    }

    /// Judges the witness, with the value of one assignment replaced if `lie` names one.
    pub(super) fn judge(&self, lie: Option<usize>) -> Judged {
        let mut follower = None;
        let trace = told(lie, || self.trace(self.circuit)).and_then(|trace| {
            follower = lie.and_then(|_| self.follow.circuit(&trace));
            match &follower {
                Some(circuit) => told(lie, || self.trace(circuit)),
                None => Ok(trace),
            }
        });
        let circuit = follower.as_ref().unwrap_or(self.circuit);
        let trace = match trace {
            Ok(trace) => trace,
            Err(error) => {
                return Judged {
                    verdict: Err(error),
                    witness: None,
                };
            }
        };
        let mut instance = trace.instance().to_vec();
        self.follow.instance(&trace, &mut instance);
        let columns: Vec<_> = instance.iter().map(Vec::as_slice).collect();
        let verdict = told(lie, || {
            self.key
                .check_circuit_following_cells(circuit, &columns, &self.inputs)
        })
        .and_then(|()| {
            // The key substitutes some cells out of its equations, so a lie about one of
            // them is not in what it checks. The mock prover reads every cell.
            let mock = told(lie, || {
                MockProver::run(self.row_log, circuit, instance.clone())
            });
            let failures = mock.map_err(|error| error.to_string())?.verify();
            failures.map_err(|failures| failures[0].to_string())
        });
        Judged {
            verdict,
            witness: Some((trace, instance)),
        }
    }

    /// Lies about assignments of every site of the circuit, and returns how many of the
    /// lies the constraints accepted at each. `accepted` sees each of those, and fails if
    /// what the public inputs then claim is false.
    ///
    /// It tells `lies_per_site` lies at a site, or one for each assignment if it has fewer:
    /// about the first, about the last, and about a deterministic sample between them. Set
    /// `PQ_SWEEP_LIES` to tell more.
    pub(super) fn sweep(
        &self,
        lies_per_site: usize,
        accepted: impl Fn(&str, &AdviceTrace, &[Vec<Fp>]) + Sync,
    ) -> BTreeMap<String, Lies> {
        let lies_per_site = std::env::var("PQ_SWEEP_LIES").map_or(lies_per_site, |lies| {
            lies.parse().expect("PQ_SWEEP_LIES is a number")
        });
        self.judge(None).verdict.expect("the honest witness");
        let (_, sites) = rigidity::sites(|| self.trace(self.circuit));
        let mut assignments = BTreeMap::<&str, Vec<usize>>::new();
        for (assignment, site) in sites.iter().enumerate() {
            assignments.entry(site).or_default().push(assignment);
        }
        let mut lies = Vec::new();
        for (&site, assignments) in &assignments {
            let count = assignments.len();
            let mut picked = BTreeSet::from([0, count - 1]);
            let mut state = count as u64;
            while picked.len() < lies_per_site.min(count) {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                picked.insert((state >> 33) as usize % count);
            }
            lies.extend(picked.into_iter().map(|index| (site, assignments[index])));
        }

        let next = AtomicUsize::new(0);
        let results = Mutex::new(BTreeMap::<String, Lies>::new());
        let workers = std::thread::available_parallelism().map_or(1, usize::from);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    while let Some(&(site, lie)) = lies.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let judged = self.judge(Some(lie));
                        let took = judged.verdict.is_ok();
                        if took {
                            let (trace, instance) = judged.witness.expect("an accepted witness");
                            accepted(site, &trace, &instance);
                        }
                        let mut results = results.lock().unwrap();
                        let lies = results.entry(site.to_string()).or_default();
                        lies.told += 1;
                        lies.accepted += usize::from(took);
                    }
                });
            }
        });
        results.into_inner().unwrap()
    }
}

/// The sites at which the constraints accepted a lie.
pub(super) fn accepting(sweep: &BTreeMap<String, Lies>) -> Vec<&str> {
    sweep
        .iter()
        .filter(|(_, lies)| lies.accepted != 0)
        .map(|(site, _)| site.as_str())
        .collect()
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
