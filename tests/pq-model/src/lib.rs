//! Independent transaction rules for Sapling withdrawals, key switches and Ironwood payments.
//! Proofs are opaque bytes here. Circuit tests check what they prove.

//! Start with `reference` for the rules and `cases` for the inputs. The comparison
//! calls the production reader and builder. Only the test and fuzz entry points
//! can request a deliberate mistake through `mutations`.
//! `history` puts many of these transactions on one chain, with mistakes of its own.

pub mod cases;
mod comparison;
pub mod coverage;
#[cfg(feature = "histories")]
pub mod history;
pub mod input;
pub mod mutations;
mod production;
pub mod reference;

use std::collections::BTreeMap;

use cases::{BundleShapes, EncodingChange, InputChange, TransactionCase};
use coverage::CoverageRequirement;

/// What a run reached, with the number of times.
#[derive(Clone, Debug, Default)]
pub struct CoverageReport {
    model: mutations::Evaluation,
    pub requirements: BTreeMap<CoverageRequirement, u64>,
    /// All generated cases, including those outside the reference model.
    pub cases: u64,
    /// Inputs for which the model cannot predict the reader's response.
    pub skipped: u64,
}

pub use comparison::{Check, Failure};

impl CoverageReport {
    /// Use `None` for the ordinary comparison. Input generation is the same in either mode.
    pub fn new(mutation: Option<mutations::RuleMutation>) -> Self {
        Self {
            model: mutations::Evaluation(mutation),
            ..Self::default()
        }
    }

    /// Checks one case through both the node's reader and the wallet's API.
    pub fn check(&mut self, case: &TransactionCase) -> Result<(), Failure> {
        let outcome = comparison::compare(self.model, case)?;
        self.cases += 1;
        if matches!(outcome, comparison::Outcome::OutOfScope) {
            self.skipped += 1;
        }
        for requirement in CoverageRequirement::reached(&outcome) {
            *self.requirements.entry(requirement).or_default() += 1;
        }
        Ok(())
    }

    /// Checks the case that a generator makes of these bytes.
    pub fn check_bytes(&mut self, bytes: &[u8], shapes: &BundleShapes) -> Result<(), Failure> {
        self.check(&TransactionCase::any(&mut input::Input::new(bytes), shapes))
    }

    /// Adds what another run reached.
    pub fn merge(&mut self, other: Self) {
        self.cases += other.cases;
        self.skipped += other.skipped;
        for (requirement, count) in other.requirements {
            *self.requirements.entry(requirement).or_default() += count;
        }
    }

    /// The combinations that it had to reach and did not.
    pub fn missed(&self) -> Vec<CoverageRequirement> {
        (CoverageRequirement::required().into_iter())
            .filter(|requirement| !self.requirements.contains_key(requirement))
            .collect()
    }
}

/// The seed of a run of random cases: `PQ_MODEL_SEED`, or else always the same one.
pub fn seed() -> u64 {
    std::env::var("PQ_MODEL_SEED").map_or(1, |seed| seed.parse().expect("the seed is a number"))
}

/// Bytes for a generator that depend only on `seed` and `index`.
pub fn random_bytes(seed: u64, index: u64) -> Vec<u8> {
    const BLOCK: usize = 64;
    (0..8u64)
        .flat_map(|block| {
            let hash = (blake2b_simd::Params::new().hash_length(BLOCK).to_state())
                .update(&seed.to_le_bytes())
                .update(&index.to_le_bytes())
                .update(&block.to_le_bytes())
                .finalize();
            hash.as_bytes().to_vec()
        })
        .collect()
}

/// Checks every shape once, and that exactly the legal ones are accepted.
pub fn every_shape(
    seed: u64,
    mutation: Option<mutations::RuleMutation>,
) -> Result<CoverageReport, Failure> {
    let mut report = CoverageReport::new(mutation);
    for (index, shape) in BundleShapes::default().all.iter().enumerate() {
        let bytes = random_bytes(seed, index as u64);
        let case = TransactionCase::from_shape(shape, &mut input::Input::new(&bytes));
        report.check(&case)?;
        let accepted = case.tx.broken_rules().is_empty();
        if accepted != shape.is_legal() {
            let reason = format!("the rules accept it: {accepted}, but the list says otherwise");
            return Err(Failure {
                disagreement: comparison::Disagreement::new(Check::Shape, reason),
                case: Box::new(case),
            });
        }
    }
    Ok(report)
}

/// Checks each change alone, in every legal shape.
pub fn every_change(
    seed: u64,
    mutation: Option<mutations::RuleMutation>,
) -> Result<CoverageReport, Failure> {
    let mut report = CoverageReport::new(mutation);
    for (index, shape) in BundleShapes::default().legal.iter().enumerate() {
        let bytes = random_bytes(seed, index as u64);
        let bytes = &mut input::Input::new(&bytes);
        let case = TransactionCase::from_shape(shape, bytes);
        for fault in InputChange::ALL {
            let mut case = case.clone();
            if fault.apply(&mut case, bytes).is_some() {
                report.check(&case)?;
            }
        }
        for edit in EncodingChange::ALL {
            let mut case = case.clone();
            case.edit = Some(*edit);
            report.check(&case)?;
        }
    }
    Ok(report)
}
