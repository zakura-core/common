//! What a node keeps of the chain, and what it checks a transaction against.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    mutations::{HistoryMutation, Mistake},
    tree::Tree,
};
use crate::reference::*;

/// A shielded pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
pub enum Pool {
    Sapling,
    Orchard,
    Ironwood,
}

impl Pool {
    pub const ALL: [Self; 3] = [Self::Sapling, Self::Orchard, Self::Ironwood];

    fn bundle(self) -> u32 {
        match self {
            Self::Sapling => SAPLING.0,
            Self::Orchard => ORCHARD.0,
            Self::Ironwood => IRONWOOD.0,
        }
    }
}

/// Why a transaction may not enter the chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Refusal {
    /// It is not a transaction, or it breaks a rule that needs no chain.
    Invalid,
    Expired,
    /// It spends a coin that does not exist, or that is spent.
    Coin,
    /// Its coins are not worth what it says.
    Unfunded,
    /// The owner of a coin did not sign this transaction.
    Script,
    /// It reveals a nullifier again.
    Nullifier(Pool),
    /// Its anchor is no root that the pool's tree had.
    Anchor(Pool),
    /// A proof does not hold.
    Proof,
    /// The pool does not have the value that it takes.
    Pool(Pool),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Coin {
    Legacy(LegacyOutput),
    Pq(PqCoin),
}

impl Coin {
    pub fn value(&self) -> i64 {
        match self {
            Self::Legacy(coin) => coin.value,
            Self::Pq(coin) => coin.value,
        }
    }
}

/// The transaction and index that made a coin.
pub type Outpoint = [u8; 36];

/// An Ironwood note as the chain shows it: its commitment and its `rho`.
pub type Leaf = ([u8; 32], [u8; 32]);

/// The chain after some transaction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// The height of the last block.
    pub height: u32,
    pub coins: BTreeMap<Outpoint, Coin>,
    /// The nullifiers that each pool's spends have revealed.
    pub nullifiers: BTreeMap<Pool, BTreeSet<[u8; 32]>>,
    /// The Ironwood notes in order. The other pools are closed.
    pub notes: Vec<Leaf>,
    /// The roots of the Ironwood tree after each block.
    pub anchors: BTreeSet<[u8; 32]>,
    pub transparent: i128,
    pub pools: BTreeMap<Pool, i128>,
    pub fees: i128,
}

impl State {
    pub fn tree(&self) -> Option<Tree> {
        let leaves: Vec<_> = (self.notes.iter())
            .map(|(cmx, rho)| [*cmx, *rho].concat())
            .collect();
        Tree::new(Pool::Ironwood, leaves.iter().map(Vec::as_slice))
    }

    /// Everything that exists, which no transaction changes.
    pub fn total(&self) -> i128 {
        self.transparent + self.fees + self.pools.values().sum::<i128>()
    }
}

/// A chain of blocks that can lose its last ones.
#[derive(Clone, Debug)]
pub struct Ledger {
    /// The chain with the transactions of the next block so far.
    pub state: State,
    /// The chain after each block. The first is where the history starts.
    blocks: Vec<State>,
    /// The final roots of the closed pools.
    pub closed: BTreeMap<Pool, [u8; 32]>,
    pub(super) mistake: Mistake,
}

/// Every nullifier that `tx` reveals, with its pool.
pub fn nullifiers(tx: &Transaction) -> Vec<(Pool, [u8; 32])> {
    let sapling = tx.sapling.iter().flat_map(|b| b.nullifiers);
    let orchard = (tx.orchard.iter()).flat_map(|b| b.spends.iter().flat_map(|s| s.nullifiers));
    let ironwood = (tx.ironwood.iter()).flat_map(|b| &b.joinsplits);
    let ironwood = ironwood.flat_map(|js| js.nullifiers.iter().copied());
    (sapling.map(|nf| (Pool::Sapling, nf)))
        .chain(orchard.map(|nf| (Pool::Orchard, nf)))
        .chain(ironwood.map(|nf| (Pool::Ironwood, nf)))
        .collect()
}

/// The notes that `tx` makes. Each takes the nullifier at its position as its `rho`.
pub fn made_notes(tx: &Transaction) -> Vec<Leaf> {
    let joinsplits = tx.ironwood.iter().flat_map(|b| &b.joinsplits);
    joinsplits
        .flat_map(|js| js.outputs.iter().map(|o| o.cmx).zip(js.nullifiers.clone()))
        .collect()
}

/// The coins that `tx` makes. PQ outputs count on after the legacy ones.
fn made_coins(tx: &Transaction) -> impl Iterator<Item = (Outpoint, Coin)> {
    let bundle = tx.transparent.clone().unwrap_or_default();
    let id = tx.txid();
    let coins = (bundle.outputs.into_iter().map(Coin::Legacy))
        .chain(bundle.pq_outputs.into_iter().map(Coin::Pq));
    coins.enumerate().map(move |(index, coin)| {
        let mut outpoint = [0; 36];
        outpoint[..32].copy_from_slice(&id);
        outpoint[32..].copy_from_slice(&(index as u32).to_le_bytes());
        (outpoint, coin)
    })
}

impl Ledger {
    pub fn new(mut start: State, closed: BTreeMap<Pool, [u8; 32]>, mistake: Mistake) -> Self {
        start.anchors.extend(start.tree().map(|tree| tree.root()));
        Self {
            blocks: vec![start.clone()],
            state: start,
            closed,
            mistake,
        }
    }

    /// The coins that `tx` spends, or `None` if one is missing.
    pub fn coins(&self, tx: &Transaction) -> Option<Coins> {
        let bundle = tx.transparent.clone().unwrap_or_default();
        let find = |input: &Input| self.state.coins.get(&input.prevout);
        Some(Coins {
            legacy: (bundle.inputs.iter())
                .map(|input| match find(input)? {
                    Coin::Legacy(coin) => Some(coin.clone()),
                    Coin::Pq(_) => None,
                })
                .collect::<Option<_>>()?,
            pq: (bundle.pq_inputs.iter())
                .map(|input| match find(input)? {
                    Coin::Pq(coin) => Some(*coin),
                    Coin::Legacy(_) => None,
                })
                .collect::<Option<_>>()?,
        })
    }

    /// Every reason in the chain against `tx`, which breaks no other rule.
    pub fn refusals(&self, tx: &Transaction) -> BTreeSet<Refusal> {
        let mut refusals = BTreeSet::new();
        if tx.expiry != 0 && self.state.height + 1 > tx.expiry {
            refusals.insert(Refusal::Expired);
        }
        match self.coins(tx) {
            None => {
                refusals.insert(Refusal::Coin);
            }
            Some(coins) if tx.kind() == Kind::Payment && !tx.is_funded_by(&coins) => {
                refusals.insert(Refusal::Unfunded);
            }
            Some(_) => {}
        }
        for (pool, nullifier) in nullifiers(tx) {
            let unchecked = self.mistake.is(HistoryMutation::RespentAcrossTransactions);
            if !unchecked && self.state.nullifiers[&pool].contains(&nullifier) {
                refusals.insert(Refusal::Nullifier(pool));
            }
        }
        let sapling = tx.sapling.as_ref().map(|b| (Pool::Sapling, b.root));
        let orchard = tx.orchard.as_ref().map(|b| (Pool::Orchard, b.anchor));
        for (pool, anchor) in sapling.into_iter().chain(orchard) {
            if self.closed[&pool] != anchor {
                refusals.insert(Refusal::Anchor(pool));
            }
        }
        if let Some(bundle) = &tx.ironwood
            && !self.state.anchors.contains(&bundle.anchor)
            && !self.mistake.is(HistoryMutation::AnyAnchor)
        {
            refusals.insert(Refusal::Anchor(Pool::Ironwood));
        }
        for pool in Pool::ALL {
            if self.state.pools[&pool] < i128::from(tx.delta(pool.bundle())) {
                refusals.insert(Refusal::Pool(pool));
            }
        }
        refusals
    }

    /// Adds `tx` to the next block.
    pub fn apply(&mut self, tx: &Transaction) {
        let bundle = tx.transparent.clone().unwrap_or_default();
        for input in bundle.inputs.iter().chain(&bundle.pq_inputs) {
            if !self.mistake.is(HistoryMutation::CoinsStay) {
                self.state.coins.remove(&input.prevout);
            }
        }
        self.state.coins.extend(made_coins(tx));
        for (pool, nullifier) in nullifiers(tx) {
            if self.mistake.is(HistoryMutation::ClosedSpendsUnrecorded) && pool != Pool::Ironwood {
                continue;
            }
            let known = self.state.nullifiers.entry(pool).or_default();
            known.insert(nullifier);
        }
        self.state.notes.extend(made_notes(tx));
        self.state.transparent -= i128::from(tx.delta(TRANSPARENT.0));
        self.state.fees -= i128::from(tx.delta(FEE.0));
        for pool in Pool::ALL {
            let delta = i128::from(tx.delta(pool.bundle()));
            *self.state.pools.entry(pool).or_default() -= delta;
        }
    }

    /// Ends the block. Its root is an anchor from the next one on.
    pub fn mine(&mut self) {
        self.state.height += 1;
        let root = self.state.tree().map(|tree| tree.root());
        self.state.anchors.extend(root);
        self.blocks.push(self.state.clone());
    }

    /// Only completed blocks set anchors. Pending outputs do not age the latest root.
    pub(super) fn is_older_anchor(&self, anchor: [u8; 32]) -> bool {
        self.state.anchors.len() > 1
            && self.state.anchors.contains(&anchor)
            && self
                .blocks
                .last()
                .and_then(State::tree)
                .is_some_and(|tree| tree.root() != anchor)
    }

    /// The number of Ironwood notes after each block.
    pub fn lengths(&self) -> impl Iterator<Item = usize> {
        self.blocks.iter().map(|block| block.notes.len())
    }

    /// The number of blocks that a reorganization can remove.
    pub fn depth(&self) -> usize {
        self.blocks.len() - 1
    }

    /// Removes the last `count` blocks, with the transactions of the next one.
    pub fn roll_back(&mut self, count: usize) {
        let kept = self.blocks.len().saturating_sub(count).max(1);
        self.blocks.truncate(kept);
        let lost = std::mem::replace(&mut self.state, self.blocks[kept - 1].clone());
        if self.mistake.is(HistoryMutation::AnchorsSurviveReorg) {
            self.state.anchors.extend(lost.anchors);
        }
        if self.mistake.is(HistoryMutation::NullifiersSurviveReorg) {
            self.state.nullifiers = lost.nullifiers;
        }
    }
}
