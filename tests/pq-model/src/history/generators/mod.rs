//! Choose actions and construct drafts. Only the runner submits them and records coverage.

mod attacks;
mod migration;
mod payments;

use super::{
    chain::Chain,
    ledger::{Coin, Outpoint, Pool},
    runner::{Action, Orphan},
    start,
    wallet::{self, Draft, JoinSplitPlan, NoteTree, Payee, PaymentPart, Received, Terms},
};
use crate::{
    comparison::{Check, Disagreement},
    input::Input as Bytes,
    reference::{Coins, Input, LegacyOutput, PqCoin, Transaction, Transparent},
};
use rand::rngs::StdRng;
use std::collections::BTreeSet;

pub(super) struct Generator<'a> {
    pub chain: &'a mut Chain,
    pub rng: &'a mut StdRng,
    pub orphans: &'a [Orphan],
    pub accepted: &'a [Draft],
    pub withdrawn: &'a BTreeSet<Outpoint>,
}

type Choice = Result<Option<Action>, Disagreement>;

fn failed(what: &str) -> impl Fn(String) -> Disagreement {
    move |error| {
        Disagreement::new(
            Check::History,
            format!("the wallet cannot build {what}: {error}"),
        )
    }
}

/// Any amount up to `most`, often at an edge.
pub(super) fn amount(bytes: &mut Bytes<'_>, most: u64) -> u64 {
    match bytes.below(8) {
        0 => 0,
        1 => most.min(1),
        2 => most,
        3 => most / 2,
        _ => bytes.u64() % (most + 1),
    }
}

/// Divides `total` into `parts`. The last takes what is left.
fn divide(bytes: &mut Bytes<'_>, total: u64, parts: usize) -> Vec<u64> {
    let mut left = total;
    (1..=parts)
        .map(|part| {
            let share = if part == parts {
                left
            } else {
                amount(bytes, left)
            };
            left -= share;
            share
        })
        .collect()
}

fn value(note: &Received) -> u64 {
    note.note.value().inner()
}

impl Generator<'_> {
    pub(super) fn choose(&mut self, bytes: &mut Bytes<'_>) -> Choice {
        match bytes.below(16) {
            0..=2 => Ok(Some(Action::Mine)),
            3 => {
                let depth = self.chain.ledger.depth();
                Ok(Some(Action::Reorganize(1 + bytes.below(depth.clamp(1, 4)))))
            }
            4 => Ok(Some(Action::Resubmit)),
            5..=9 => Ok(Some(Action::Submit(Box::new(self.plan(bytes)?)))),
            10 => self.unreadable(bytes),
            11 | 12 => self.spend_again(bytes),
            13 => self.change(bytes),
            _ => self.attack(bytes),
        }
    }

    /// A transaction that an honest wallet can make now.
    fn plan(&mut self, bytes: &mut Bytes<'_>) -> Result<Draft, Disagreement> {
        let plan = match bytes.below(6) {
            0 => self.plan_withdrawal(bytes)?,
            1 | 2 => self.plan_switch(bytes)?,
            _ => None,
        };
        match plan {
            Some(plan) => Ok(plan),
            None => self.plan_payment(bytes),
        }
    }

    fn terms(&self, bytes: &mut Bytes<'_>, fee: u64) -> Terms {
        let next = self.chain.ledger.state.height + 1;
        Terms {
            fee: fee as i64,
            expiry: [0, next, next + 2, next + 40][bytes.below(4)],
        }
    }

    /// The Ironwood tree of the last block, or of one before it.
    fn tree(&mut self, bytes: &mut Bytes<'_>) -> NoteTree {
        let mut lengths: Vec<_> = self.chain.lengths().collect();
        let last = lengths.pop().expect("the start has notes");
        let length = match bytes.one_in(4) && !lengths.is_empty() {
            true => lengths[bytes.below(lengths.len())],
            false => last,
        };
        NoteTree::new(&self.chain.ledger.state.notes[..length]).expect("it has notes")
    }

    /// The notes of `owner` that a transaction with this tree can spend.
    fn spendable(&self, owner: usize, pq: bool, tree: &NoteTree) -> Vec<Received> {
        let wallet = &self.chain.wallets[owner];
        let revealed = &self.chain.ledger.state.nullifiers[&Pool::Ironwood];
        (wallet.received.iter())
            .filter(|note| (note.position as usize) < tree.len())
            .filter(|note| wallet.is_pq(&note.note) == Some(pq))
            .filter(|note| match value(note) {
                0 => {
                    let nullifier = note.note.nullifier(wallet.keys.viewing(pq));
                    !revealed.contains(&nullifier.to_bytes())
                }
                _ => {
                    let id = (Pool::Ironwood, note.position);
                    self.chain.truth.unspent.contains_key(&id)
                }
            })
            .copied()
            .collect()
    }

    fn payee(&mut self, bytes: &mut Bytes<'_>, sender: usize, value: u64) -> Payee {
        let choice = bytes.u8();
        let person = usize::from(choice) % self.chain.wallets.len();
        // Few payments still go to an old address.
        let pq = choice & 0x70 != 0;
        self.payee_at(person, pq, choice & 0x80 != 0, sender, value)
    }

    fn payee_at(&self, to: usize, pq: bool, change: bool, sender: usize, value: u64) -> Payee {
        use orchard::keys::{Diversifier, Scope};
        let scope = if change {
            Scope::Internal
        } else {
            Scope::External
        };
        let keys = &self.chain.wallets[to].keys;
        let sender = &self.chain.wallets[sender].keys.old;
        Payee {
            address: (keys.viewing(pq)).address(Diversifier::from_bytes([to as u8; 11]), scope),
            value,
            memo: [value as u8; 512],
            sender: (!value.is_multiple_of(3)).then(|| sender.to_ovk(scope)),
        }
    }

    fn fee(&self, bytes: &mut Bytes<'_>, total: u64) -> u64 {
        [0, 1, 40_000, total / 4][bytes.below(4)].min(total)
    }
}
