//! A chain with everything that its proofs hide, and what must always hold.

use std::collections::{BTreeMap, BTreeSet};

use orchard::keys::OutgoingViewingKey;

use super::{
    ideal::{Moves, Proofs},
    ledger::{self, Ledger, Pool, Refusal, State},
    mutations::Mistake,
    wallet::{self, Received, Wallet},
};
use crate::{
    comparison::{Check, Disagreement, Outcome},
    mutations::Evaluation,
    production,
    reference::{Coins, Kind, Transaction},
};

/// A way to spend a note. The first is an ordinary spend, from before the history.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
pub enum Route {
    Ordinary,
    Withdrawal,
    Switch,
    Payment,
}

impl From<Kind> for Route {
    fn from(kind: Kind) -> Self {
        match kind {
            Kind::Withdrawal => Self::Withdrawal,
            Kind::KeySwitch => Self::Switch,
            Kind::Payment => Self::Payment,
        }
    }
}

/// A note by its pool and its position there.
pub type NoteId = (Pool, u32);

/// What the public fields do not show.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Truth {
    /// The value of each note that has some and is not spent.
    pub unspent: BTreeMap<NoteId, u64>,
    /// How each spent note with value was spent.
    pub spent: BTreeMap<NoteId, Route>,
}

/// What the maker of an output put into it.
#[derive(Clone, Debug)]
pub struct Sealed {
    /// `None` if the maker published bytes that nobody can decrypt.
    pub memo: Option<[u8; 512]>,
    /// The key that can recover it for its sender.
    pub sender: Option<OutgoingViewingKey>,
}

/// Something that happened, for the replay in a node.
#[derive(Clone, Debug)]
pub enum Event {
    Submitted {
        bytes: Vec<u8>,
        coins: Coins,
        /// Whether its proofs and its scripts hold, which a node cannot tell of ideal ones.
        authorized: bool,
        refusals: BTreeSet<Refusal>,
    },
    Mined,
    RolledBack(usize),
}

pub struct Chain {
    pub ledger: Ledger,
    pub proofs: Proofs,
    pub truth: Truth,
    pub wallets: Vec<Wallet>,
    pub start: State,
    pub events: Vec<Event>,
    /// The truth after each block.
    truths: Vec<Truth>,
    /// The accepted transactions of each block, and those of the next one last.
    blocks: Vec<Vec<Vec<u8>>>,
    /// The nullifier of every note of a closed pool that has value.
    closed_nullifiers: BTreeSet<(Pool, [u8; 32])>,
    /// Every transaction that its owners made, by identifier and authorizing digest.
    made: BTreeMap<([u8; 32], [u8; 32]), Vec<Sealed>>,
}

fn require(holds: bool, what: impl Into<String>) -> Result<(), Disagreement> {
    holds
        .then_some(())
        .ok_or_else(|| Disagreement::new(Check::History, what.into()))
}

impl Chain {
    pub fn new(
        start: State,
        closed: BTreeMap<Pool, [u8; 32]>,
        truth: Truth,
        closed_nullifiers: BTreeSet<(Pool, [u8; 32])>,
        wallets: Vec<Wallet>,
        mistake: Mistake,
    ) -> Result<Self, Disagreement> {
        let ledger = Ledger::new(start, closed, mistake);
        let chain = Self {
            start: ledger.state.clone(),
            ledger,
            proofs: Proofs::new(mistake),
            truths: vec![truth.clone()],
            truth,
            wallets,
            events: vec![],
            blocks: vec![vec![]],
            closed_nullifiers,
            made: BTreeMap::new(),
        };
        chain.balances()?;
        Ok(chain)
    }

    /// Records that the owners of what `tx` spends made it, with what they put into its
    /// outputs.
    pub fn owners_made(&mut self, tx: &Transaction, sealed: Vec<Sealed>) {
        self.made.insert((tx.txid(), tx.auth_commitment()), sealed);
    }

    /// The number of Ironwood notes after each block, from the first that had some.
    pub fn lengths(&self) -> impl Iterator<Item = usize> {
        self.ledger.lengths()
    }

    /// The transactions in the chain, with those of the next block.
    pub fn in_chain(&self) -> BTreeSet<Vec<u8>> {
        self.blocks.iter().flatten().cloned().collect()
    }

    /// The number of transactions that were submitted.
    pub fn transactions(&self) -> usize {
        let submitted = |event: &&Event| matches!(event, Event::Submitted { .. });
        self.events.iter().filter(submitted).count()
    }

    /// Offers a transaction to the next block, and returns every reason against it. Without
    /// one it is in the chain.
    pub fn submit(&mut self, bytes: &[u8]) -> Result<BTreeSet<Refusal>, Disagreement> {
        let decoded = Transaction::decode(bytes).ok();
        let coins = (decoded.as_ref())
            .and_then(|tx| self.ledger.coins(tx))
            .unwrap_or_default();
        let outcome = production::compare_reader(Evaluation::default(), bytes, &coins)?;
        let (tx, mut refusals) = match outcome {
            Outcome::Read { tx, broken, .. } if broken.is_empty() => {
                let refusals = self.ledger.refusals(&tx);
                (tx, refusals)
            }
            _ => {
                let refusals = BTreeSet::from([Refusal::Invalid]);
                self.log(bytes, coins, false, &refusals);
                return Ok(refusals);
            }
        };
        // The digest that the proofs sign covers the coins, so there is none without them.
        let moves = match refusals.contains(&Refusal::Coin) {
            true => Err("a coin is missing".to_string()),
            false => self.proofs.verify(&tx, tx.sighash(&coins)),
        };
        if moves.is_err() && !refusals.contains(&Refusal::Coin) {
            refusals.insert(Refusal::Proof);
        }
        let signed = self.proofs.signs_coins(&tx);
        if !signed {
            refusals.insert(Refusal::Script);
        }
        self.log(bytes, coins, moves.is_ok() && signed, &refusals);
        if let (Ok(moves), true) = (moves, refusals.is_empty()) {
            self.accept(bytes, &tx, moves)?;
        }
        Ok(refusals)
    }

    fn log(&mut self, bytes: &[u8], coins: Coins, valid: bool, refusals: &BTreeSet<Refusal>) {
        self.events.push(Event::Submitted {
            bytes: bytes.to_vec(),
            coins,
            authorized: valid,
            refusals: refusals.clone(),
        });
    }

    fn accept(&mut self, bytes: &[u8], tx: &Transaction, moves: Moves) -> Result<(), Disagreement> {
        let sealed = (self.made.get(&(tx.txid(), tx.auth_commitment())))
            .cloned()
            .ok_or_else(|| {
                Disagreement::new(
                    Check::History,
                    "a transaction that nobody made is accepted".into(),
                )
            })?;
        let first = self.ledger.state.notes.len();
        self.ledger.apply(tx);
        self.blocks
            .last_mut()
            .expect("there is a next block")
            .push(bytes.to_vec());

        for (pool, nullifier) in ledger::nullifiers(tx) {
            let recorded = self.ledger.state.nullifiers[&pool].contains(&nullifier);
            require(recorded, format!("a nullifier of {pool:?} is not recorded"))?;
        }
        for filler in &moves.fillers {
            let real = self.closed_nullifiers.contains(filler);
            require(!real, "an input without value reveals a note's nullifier")?;
        }
        for (pool, position, value) in moves.spent {
            let known = self.truth.unspent.remove(&(pool, position));
            require(
                known == Some(value),
                format!("note {position} of {pool:?} is spent again, or was never made"),
            )?;
            let route = tx.kind().into();
            self.truth.spent.insert((pool, position), route);
        }
        for (index, note) in moves.made.iter().enumerate() {
            let (_, rho) = self.ledger.state.notes[first + index];
            require(
                note.rho().to_bytes() == rho,
                "a note is made that nobody can spend",
            )?;
            if note.value().inner() != 0 {
                let id = (Pool::Ironwood, (first + index) as u32);
                self.truth.unspent.insert(id, note.value().inner());
            }
        }
        self.balances()?;
        self.deliver(bytes, first, &moves.made, &sealed)
    }

    /// Whether each pool has what its unspent notes and coins are worth, and all of it is
    /// what the history started with.
    fn balances(&self) -> Result<(), Disagreement> {
        let state = &self.ledger.state;
        for pool in Pool::ALL {
            let notes = self.truth.unspent.iter().filter(|((of, _), _)| *of == pool);
            let worth: i128 = notes.map(|(_, value)| i128::from(*value)).sum();
            let has = state.pools[&pool];
            require(
                worth == has,
                format!("{pool:?} has {has}, but its notes are worth {worth}"),
            )?;
        }
        let coins = state.coins.values().map(|coin| i128::from(coin.value()));
        require(
            coins.sum::<i128>() == state.transparent,
            "the coins are not worth what the transparent pool has",
        )?;
        require(
            state.total() == self.start.total(),
            "money was made or lost",
        )
    }

    /// Gives each wallet the transaction, and checks that it finds exactly its own notes.
    fn deliver(
        &mut self,
        bytes: &[u8],
        first: usize,
        made: &[orchard::Note],
        sealed: &[Sealed],
    ) -> Result<(), Disagreement> {
        let outputs = wallet::outputs(bytes);
        require(
            outputs.len() == made.len() && sealed.len() == made.len(),
            "the transaction has other outputs than its proofs",
        )?;
        for (index, (output, (note, sealed))) in
            outputs.iter().zip(made.iter().zip(sealed)).enumerate()
        {
            for wallet in &mut self.wallets {
                let owned = wallet.owns(note) && sealed.memo.is_some();
                let found = wallet.decrypt(output);
                let expected = owned.then(|| (*note, sealed.memo.unwrap_or([0; 512])));
                require(
                    found == expected,
                    "a wallet does not find exactly the notes that are its own",
                )?;
                if owned {
                    wallet.received.push(Received {
                        note: *note,
                        position: (first + index) as u32,
                    });
                }
            }
            if let (Some(key), Some(memo)) = (&sealed.sender, sealed.memo) {
                let recovered = output.recover(key);
                require(
                    recovered == Some((*note, memo)),
                    "the sender does not recover the output",
                )?;
            }
        }
        Ok(())
    }

    /// Ends the block.
    pub fn mine(&mut self) {
        self.ledger.mine();
        self.truths.push(self.truth.clone());
        self.blocks.push(vec![]);
        self.events.push(Event::Mined);
    }

    /// Removes the last `count` blocks, and returns the transactions that this undoes.
    pub fn roll_back(&mut self, count: usize) -> Result<Vec<Vec<u8>>, Disagreement> {
        let count = count.min(self.ledger.depth());
        self.ledger.roll_back(count);
        let kept = self.truths.len() - count;
        self.truths.truncate(kept);
        self.truth = self.truths[kept - 1].clone();
        let undone = self.blocks.split_off(kept - 1);
        self.blocks.push(vec![]);
        self.events.push(Event::RolledBack(count));
        let notes = self.ledger.state.notes.len();
        for wallet in &mut self.wallets {
            wallet
                .received
                .retain(|note| (note.position as usize) < notes);
        }
        self.balances()?;
        self.replay()?;
        Ok(undone.concat())
    }

    /// Whether the transactions in the chain, applied from the start, give its state.
    fn replay(&self) -> Result<(), Disagreement> {
        let mut again = Ledger::new(
            self.start.clone(),
            self.ledger.closed.clone(),
            self.ledger.mistake,
        );
        for (index, block) in self.blocks.iter().enumerate() {
            for bytes in block {
                let tx = Transaction::decode(bytes).expect("it was accepted");
                again.apply(&tx);
            }
            if index + 1 < self.blocks.len() {
                again.mine();
            }
        }
        require(
            again.state == self.ledger.state,
            "the chain is not what its transactions make",
        )
    }
}
