//! Histories: many transactions on one chain, from wallets that receive what others send.
//!
//! The wallets are production's: its notes, trees, witnesses, encryption and transaction
//! builders. Each transaction then goes through the checks of production and the model and through a
//! [`ledger`] that applies the rules a node needs the chain for. The proofs are
//! [ideal], so that a history takes milliseconds.
//!
//! A [`Chain`](chain::Chain) also keeps the truth that a real one hides: which note each
//! input spends and what it is worth. After every transaction it must hold that
//!
//! - what each pool has is what its unspent notes are worth, and nothing is made or lost;
//! - no note with value is spent twice, by whatever kinds of transaction;
//! - every nullifier is recorded, and one that stands for no note is no note's nullifier;
//! - the recipient of each output, and its sender, decrypt the note that was made;
//! - only a transaction that its owners made enters the chain;
//! - after a reorganization the chain is what its remaining transactions make.
//!
//! [`ledger`], [`ideal`], [`tree`] and [`chain`] say what is correct, and [`coverage`] what a
//! run must reach. Generators choose actions and the [`runner`] checks what happened.

pub mod chain;
pub mod coverage;
pub mod export;
mod generators;
pub mod ideal;
pub mod ledger;
pub mod mutations;
pub mod runner;
mod start;
pub mod tree;
pub mod wallet;

use std::collections::BTreeMap;

use crate::{comparison::Disagreement, input::Input};
use coverage::Reached;
use mutations::{HistoryMutation, Mistake};

/// What histories reached, with the number of times.
#[derive(Clone, Debug, Default)]
pub struct Report {
    mistake: Mistake,
    pub reached: BTreeMap<Reached, u64>,
    pub histories: u64,
    pub transactions: u64,
}

impl Report {
    /// Use `None` for the ordinary checks. The histories are the same in either mode.
    pub fn new(mutation: Option<HistoryMutation>) -> Self {
        Self {
            mistake: Mistake(mutation),
            ..Self::default()
        }
    }

    /// Runs the history that a generator makes of these bytes.
    pub fn run(&mut self, bytes: &[u8]) -> Result<(), Disagreement> {
        let history = runner::History::run(&mut Input::new(bytes), self.mistake)?;
        self.histories += 1;
        self.transactions += history.chain.transactions() as u64;
        for reached in history.reached {
            *self.reached.entry(reached).or_default() += 1;
        }
        Ok(())
    }

    /// Adds what another run reached.
    pub fn merge(&mut self, other: Self) {
        self.histories += other.histories;
        self.transactions += other.transactions;
        for (reached, count) in other.reached {
            *self.reached.entry(reached).or_default() += count;
        }
    }

    /// The events that the histories had to reach and did not.
    pub fn missed(&self) -> Vec<Reached> {
        (Reached::required().into_iter())
            .filter(|event| !self.reached.contains_key(event))
            .collect()
    }
}

/// The first disagreement in these histories, or `None`. It runs on this thread alone.
pub fn first_failure(
    seed: u64,
    histories: u64,
    mutation: Option<HistoryMutation>,
) -> Option<Disagreement> {
    let mut report = Report::new(mutation);
    (0..histories).find_map(|index| report.run(&crate::random_bytes(seed, index)).err())
}
