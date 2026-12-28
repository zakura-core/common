//! An independent model of the transactions that move money into and within the
//! post-quantum Ironwood pool, and checks that compare it with production.
//!
//! Four operations are covered. A *withdrawal* moves Sapling notes to one PQ transparent
//! coin, which a payment can then shield: Sapling has no direct path. A *key switch* moves
//! old Ironwood and Orchard notes to PQ addresses. A *payment* spends PQ Ironwood notes in
//! JoinSplits of two inputs and two outputs, or of five and five, and may also spend and
//! make transparent coins.
//!
//! # What may change
//!
//! An agent works on this suite, so its parts are divided by what a change can hide.
//!
//! - **FROZEN**: [`spec`], [`check`], [`plants`] and [`matrix`]. They say what is correct,
//!   what is compared, and what a run must reach. A person approves each change to them.
//! - **LIQUID**: [`generate`]. It chooses the inputs. A change here can miss a bug but
//!   cannot call one correct, so it is kept if the suite then catches as many planted bugs
//!   and reaches as many combinations as before.
//!
//! The coverage of production code is not a goal, because inputs can raise it without
//! checking anything.

pub mod adapter;
pub mod check;
pub mod generate;
pub mod input;
pub mod matrix;
pub mod plants;
pub mod spec;

use std::{collections::BTreeMap, fmt};

use generate::{Case, Edit, Fault, Shapes};
use matrix::Cell;

/// What a run reached, with the number of times.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub cells: BTreeMap<Cell, u64>,
    pub cases: u64,
}

/// A case on which production and the model differ.
#[derive(Clone, Debug)]
pub struct Failure {
    pub disagreement: check::Disagreement,
    pub case: Box<Case>,
}

/// Shows the parts that tell cases apart. The bytes of the case have the rest.
impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Case { tx, coins, edit } = &*self.case;
        // What was sent, if the change to the encoding left something that decodes.
        let sent = spec::Tx::decode(&self.case.encode());
        let tx = sent.as_ref().unwrap_or(tx);
        writeln!(f, "{}", self.disagreement)?;
        writeln!(
            f,
            "  the model finds {:?} and {:?}",
            tx.broken_rules(),
            tx.broken_transaction_rules()
        )?;
        writeln!(f, "  change to the encoding: {edit:?}")?;
        writeln!(
            f,
            "  branch {:x}, expiry {}, deltas {:?}",
            tx.branch, tx.expiry, tx.deltas
        )?;
        let legacy: Vec<_> = coins.legacy.iter().map(|coin| coin.value).collect();
        let pq: Vec<_> = coins.pq.iter().map(|coin| coin.value).collect();
        writeln!(
            f,
            "  spends legacy coins of {legacy:?} and PQ coins of {pq:?}"
        )?;
        if let Some(b) = &tx.transparent {
            let scripts = |inputs: &[spec::Input]| -> Vec<_> {
                inputs
                    .iter()
                    .map(|input| (input.sequence, input.script.len()))
                    .collect()
            };
            let made: Vec<_> = b
                .outputs
                .iter()
                .map(|out| (out.value, out.script.len()))
                .collect();
            let pq: Vec<_> = b.pq_outputs.iter().map(|out| out.value).collect();
            writeln!(
                f,
                "  inputs {:?}, PQ inputs {:?} (shared: {}), outputs {made:?}, PQ outputs {pq:?}, \
                 lock time {}",
                scripts(&b.inputs),
                scripts(&b.pq_inputs),
                b.shared,
                b.lock_time,
            )?;
        }
        if let Some(b) = &tx.sapling {
            writeln!(f, "  Sapling proof of {} bytes", b.proof.len())?;
        }
        let lengths = |proofs: &[Vec<u8>]| proofs.iter().map(Vec::len).collect::<Vec<_>>();
        if let Some(b) = &tx.orchard {
            let balances: Vec<_> = b.spends.iter().map(|spend| spend.balance).collect();
            writeln!(f, "  Orchard {balances:?}, proofs {:?}", lengths(&b.proofs))?;
        }
        if let Some(b) = &tx.ironwood {
            let joinsplits: Vec<_> = (b.joinsplits.iter())
                .map(|js| (js.nullifiers.len(), js.outputs.len(), js.balance))
                .collect();
            writeln!(
                f,
                "  JoinSplits {joinsplits:?}, key switch: {}, proofs {:?}, approval {:?}",
                b.commitment.is_some(),
                lengths(&b.proofs),
                b.approval.as_ref().map(Vec::len),
            )?;
        }
        Ok(())
    }
}

impl Report {
    /// Checks one case through both the node's reader and the wallet's API.
    pub fn check(&mut self, case: &Case) -> Result<(), Failure> {
        let compare = || {
            let outcome = check::bytes(&case.encode(), &case.coins)?;
            if case.edit.is_none() {
                check::build(&case.tx, &case.coins)?;
            }
            Ok(outcome)
        };
        let outcome = compare().map_err(|disagreement| Failure {
            disagreement,
            case: Box::new(case.clone()),
        })?;
        self.cases += 1;
        for cell in Cell::reached(&outcome) {
            *self.cells.entry(cell).or_default() += 1;
        }
        Ok(())
    }

    /// Checks the case that a generator makes of these bytes.
    pub fn check_bytes(&mut self, bytes: &[u8], shapes: &Shapes) -> Result<(), Failure> {
        self.check(&Case::any(&mut input::Input::new(bytes), shapes))
    }

    /// Adds what another run reached.
    pub fn merge(&mut self, other: Self) {
        self.cases += other.cases;
        for (cell, count) in other.cells {
            *self.cells.entry(cell).or_default() += count;
        }
    }

    /// The combinations that it had to reach and did not.
    pub fn missed(&self) -> Vec<Cell> {
        (Cell::required().into_iter())
            .filter(|cell| !self.cells.contains_key(cell))
            .collect()
    }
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
pub fn every_shape(seed: u64) -> Result<Report, Failure> {
    let mut report = Report::default();
    for (index, shape) in Shapes::default().all.iter().enumerate() {
        let bytes = random_bytes(seed, index as u64);
        let case = Case::legal(shape, &mut input::Input::new(&bytes));
        report.check(&case)?;
        let accepted = case.tx.broken_rules().is_empty();
        if accepted != shape.is_legal() {
            let reason = format!("the rules accept it: {accepted}, but the list says otherwise");
            return Err(Failure {
                disagreement: check::Disagreement(reason),
                case: Box::new(case),
            });
        }
    }
    Ok(report)
}

/// Checks each change alone, in every legal shape.
pub fn every_change(seed: u64) -> Result<Report, Failure> {
    let mut report = Report::default();
    for (index, shape) in Shapes::default().legal.iter().enumerate() {
        let bytes = random_bytes(seed, index as u64);
        let bytes = &mut input::Input::new(&bytes);
        let case = Case::legal(shape, bytes);
        for fault in Fault::ALL {
            let mut case = case.clone();
            if fault.apply(&mut case, bytes).is_some() {
                report.check(&case)?;
            }
        }
        for edit in Edit::ALL {
            let mut case = case.clone();
            case.edit = Some(*edit);
            report.check(&case)?;
        }
    }
    Ok(report)
}

/// Checks random cases.
pub fn random_cases(seed: u64, cases: std::ops::Range<u64>) -> Result<Report, Failure> {
    let (mut report, shapes) = (Report::default(), Shapes::default());
    for index in cases {
        report.check_bytes(&random_bytes(seed, index), &shapes)?;
    }
    Ok(report)
}

/// The first disagreement that a run finds, or `None`. It runs on this thread alone, which
/// is where [`plants::with`] has an effect.
pub fn first_failure(seed: u64, cases: u64) -> Option<Failure> {
    (every_shape(seed).err())
        .or_else(|| every_change(seed).err())
        .or_else(|| random_cases(seed, 0..cases).err())
}
