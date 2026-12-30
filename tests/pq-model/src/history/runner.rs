//! Execute generated actions. The runner owns rejection checks and coverage.

use super::{
    chain::{Chain, Route},
    coverage::{Attack, Reached, only},
    generators::Generator,
    ledger::{Leaf, Outpoint, Pool, Refusal},
    mutations::Mistake,
    start,
    wallet::{Draft, Received},
};
use crate::{
    comparison::{Check, Disagreement},
    input::Input as Bytes,
    reference::{Kind, Transaction},
};
use rand::{SeedableRng, rngs::StdRng};
use std::collections::{BTreeMap, BTreeSet};

pub(super) enum Action {
    Submit(Box<Draft>),
    Unreadable(Box<Draft>),
    Attack(Attack, Box<Draft>),
    SpendAgain(Box<Draft>, Pool, u32),
    Changed(Vec<u8>),
    Mine,
    Reorganize(usize),
    Resubmit,
}

/// The most steps of one history.
const STEPS: usize = 24;

type Step = Result<(), Disagreement>;

/// A history as it goes on.
pub struct History {
    pub chain: Chain,
    pub(super) reached: Vec<Reached>,
    rng: StdRng,
    /// The chains that a reorganization left.
    orphans: Vec<Orphan>,
    /// The transactions that a reorganization undid.
    undone: Vec<Vec<u8>>,
    /// Every accepted transaction.
    accepted: Vec<Draft>,
    withdrawn: BTreeSet<Outpoint>,
    /// The kind of transaction that made each Ironwood note.
    makers: BTreeMap<u32, Route>,
}

/// The end of a chain that a reorganization left.
#[derive(Clone)]
pub(super) struct Orphan {
    /// Its Ironwood notes.
    pub notes: Vec<Leaf>,
    /// The notes that each wallet had found there.
    pub found: Vec<(usize, Received)>,
}

fn refused(what: &str, refusals: &BTreeSet<Refusal>) -> Disagreement {
    Disagreement::new(
        Check::History,
        format!("{what} is not refused as it should be: {refusals:?}"),
    )
}

impl History {
    /// The history that these bytes choose.
    pub fn run(bytes: &mut Bytes<'_>, mistake: Mistake) -> Result<Self, Disagreement> {
        let mut rng = StdRng::from_seed({
            let mut seed = [0; 32];
            seed[..8].copy_from_slice(&bytes.array::<8>());
            seed
        });
        let chain = start::chain(bytes, &mut rng, mistake)?;
        let mut history = Self {
            chain,
            reached: vec![],
            rng,
            orphans: vec![],
            undone: vec![],
            accepted: vec![],
            withdrawn: BTreeSet::new(),
            makers: BTreeMap::new(),
        };
        for _ in 0..STEPS {
            if bytes.is_empty() {
                break;
            }
            if let Some(action) = history.generator().choose(bytes)? {
                history.execute(action)?;
            }
        }
        Ok(history)
    }

    fn generator(&mut self) -> Generator<'_> {
        Generator {
            chain: &mut self.chain,
            rng: &mut self.rng,
            orphans: &self.orphans,
            accepted: &self.accepted,
            withdrawn: &self.withdrawn,
        }
    }

    fn execute(&mut self, action: Action) -> Step {
        match action {
            Action::Mine => self.chain.mine(),
            Action::Reorganize(count) => return self.reorganize(count),
            Action::Resubmit => return self.resubmit(),
            Action::Submit(draft) => self.offer(&draft)?,
            Action::Unreadable(draft) => {
                self.offer(&draft)?;
                self.reached.push(Reached::UnreadableOutput);
            }
            Action::Attack(attack, draft) => {
                let refusals = self.submit(&draft)?;
                if !attack.is_refused(&refusals) {
                    return Err(refused(&format!("{attack:?}"), &refusals));
                }
                self.reached.push(Reached::Attack(attack));
            }
            Action::SpendAgain(draft, pool, position) => {
                let first = self.chain.truth.spent[&(pool, position)];
                let refusals = self.submit(&draft)?;
                let then = Route::from(draft.tx.kind());
                if !only(&refusals, Refusal::Nullifier(pool)) {
                    let what = format!("a {then:?} of a note of {pool:?} that a {first:?} spent");
                    return Err(refused(&what, &refusals));
                }
                self.reached.push(Reached::SpendAgain { pool, first, then });
            }
            Action::Changed(changed) => {
                let refusals = self.chain.submit(&changed)?;
                if refusals.is_empty() {
                    return Err(refused("a changed transaction", &refusals));
                }
                self.reached.push(Reached::Changed);
            }
        }
        Ok(())
    }

    /// Submits what an honest wallet made, which must be accepted.
    fn offer(&mut self, draft: &Draft) -> Step {
        let refusals = self.submit(draft)?;
        if !refusals.is_empty() {
            let kind = draft.tx.kind();
            return Err(Disagreement::new(
                Check::History,
                format!("an honest {kind:?} is refused: {refusals:?}"),
            ));
        }
        Ok(())
    }

    fn submit(&mut self, draft: &Draft) -> Result<BTreeSet<Refusal>, Disagreement> {
        let first = self.chain.ledger.state.notes.len();
        let refusals = self.chain.submit(&draft.bytes())?;
        if refusals.is_empty() {
            let made = first..self.chain.ledger.state.notes.len();
            self.reached.extend(Reached::accepted(
                &draft.tx,
                &self.chain,
                &self.makers,
                &self.withdrawn,
            ));
            let route = Route::from(draft.tx.kind());
            (self.makers).extend(made.map(|position| (position as u32, route)));
            if draft.tx.kind() == Kind::Withdrawal {
                let mut outpoint = [0; 36];
                outpoint[..32].copy_from_slice(&draft.tx.txid());
                self.withdrawn.insert(outpoint);
            }
            self.accepted.push(draft.clone());
        }
        Ok(refusals)
    }

    fn reorganize(&mut self, count: usize) -> Step {
        let depth = self.chain.ledger.depth();
        let notes = self.chain.ledger.state.notes.clone();
        // Only the notes of finished blocks had an anchor.
        let anchored = self.chain.lengths().last().expect("the start has notes");
        let found = (self.chain.wallets.iter().enumerate())
            .flat_map(|(owner, wallet)| wallet.received.iter().map(move |note| (owner, *note)))
            .filter(|(_, note)| (note.position as usize) < anchored)
            .collect();
        self.orphans.push(Orphan {
            notes: notes[..anchored].to_vec(),
            found,
        });
        let undone = self.chain.roll_back(count)?;
        self.undone.extend(undone);
        let kept = self.chain.ledger.state.notes.len() as u32;
        self.makers.retain(|position, _| *position < kept);
        if self.chain.ledger.depth() < depth {
            self.reached.push(Reached::Reorganized);
        }
        // The other chain is longer.
        self.chain.mine();
        Ok(())
    }

    /// Offers a transaction that a reorganization undid. Its anchor or its coins may be gone.
    fn resubmit(&mut self) -> Step {
        if self.undone.is_empty() {
            return Ok(());
        }
        let bytes = self.undone.remove(0);
        let tx = Transaction::decode(&bytes).expect("it was accepted");
        let coins = self.chain.ledger.coins(&tx).unwrap_or_default();
        let refusals = self.submit(&Draft { tx, coins })?;
        let accepted = refusals.is_empty();
        self.reached.push(Reached::Resubmitted { accepted });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn start() -> History {
        History::run(&mut Bytes::new(&[]), Mistake::default()).unwrap()
    }

    #[test]
    fn only_a_removed_block_counts_as_a_reorganization() {
        let mut history = start();
        history.execute(Action::Reorganize(1)).unwrap();
        assert!(!history.reached.contains(&Reached::Reorganized));
        history.execute(Action::Reorganize(1)).unwrap();
        assert_eq!(history.reached, [Reached::Reorganized]);
    }

    #[test]
    fn choosing_an_older_anchor_only_counts_after_acceptance() {
        let mut history = start();
        // Choose a payment with no transparent inputs and the earliest available tree.
        let payment = || Bytes::new(&[5, 3, 0, 0, 0, 0]);
        let first = history.generator().choose(&mut payment()).unwrap().unwrap();
        history.execute(first).unwrap();
        history.execute(Action::Mine).unwrap();
        let next = history.generator().choose(&mut payment()).unwrap().unwrap();
        assert!(!history.reached.contains(&Reached::OlderAnchor));
        history.execute(next).unwrap();
        assert!(history.reached.contains(&Reached::OlderAnchor));
    }
}
