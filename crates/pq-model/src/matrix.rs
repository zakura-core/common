//! The combinations that a run must reach. FROZEN: see the crate documentation.
//!
//! A combination that a generator cannot reach is one that it does not test, so a run that
//! misses one fails. This list never gets shorter to make a run pass.

use std::collections::BTreeSet;

use crate::{
    check::Outcome,
    spec::{
        FEE, Kind, MAX_EXPIRY, MAX_MONEY, NU8, NU9, TRANSPARENT, Tx,
        decode::Malformed,
        rules::{Rule, TransactionRule},
    },
};

/// The transparent coins that a transaction spends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Spends {
    None,
    Legacy,
    Pq,
    /// Two or more PQ coins with one signature.
    Shared,
    LegacyAndPq,
}

/// The transparent coins that it makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Makes {
    None,
    Legacy,
    Pq,
    LegacyAndPq,
}

/// Which bundles a transaction has, and of what size, whether or not it may.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Shape {
    pub branch: u32,
    pub spends: Spends,
    pub makes: Makes,
    pub sapling: bool,
    /// The number of Orchard proofs, each for ten notes.
    pub orchard: usize,
    /// The inputs and outputs of each JoinSplit.
    pub joinsplits: Vec<(usize, usize)>,
    /// Whether the JoinSplits have the commitment of a key switch.
    pub switch: bool,
}

const SPENDS: [Spends; 5] = [
    Spends::None,
    Spends::Legacy,
    Spends::Pq,
    Spends::Shared,
    Spends::LegacyAndPq,
];
const MAKES: [Makes; 4] = [Makes::None, Makes::Legacy, Makes::Pq, Makes::LegacyAndPq];

/// The JoinSplits of a payment, alone and together in either order.
const PAYMENTS: [&[(usize, usize)]; 6] = [
    &[(2, 2)],
    &[(5, 5)],
    &[(2, 2), (2, 2)],
    &[(5, 5), (5, 5)],
    &[(2, 2), (5, 5)],
    &[(5, 5), (2, 2)],
];
/// Those of a key switch.
const SWITCHES: [&[(usize, usize)]; 3] = [
    &[(10, 2)],
    &[(10, 2), (10, 2)],
    &[(10, 2), (10, 2), (10, 2)],
];
/// Those that no transaction has.
const NEITHER: [&[(usize, usize)]; 6] = [
    &[],
    &[(10, 2), (2, 2)],
    &[(5, 5), (10, 2)],
    &[(2, 5)],
    &[(5, 2)],
    &[(1, 1)],
];

impl Shape {
    /// Every combination of bundles, legal or not.
    pub fn all() -> Vec<Self> {
        let mut shapes = vec![];
        for branch in [NU9, NU8] {
            for spends in SPENDS {
                for makes in MAKES {
                    for sapling in [false, true] {
                        for orchard in 0..=3 {
                            let mut add = |joinsplits: &[(usize, usize)], switch| {
                                shapes.push(Self {
                                    branch,
                                    spends,
                                    makes,
                                    sapling,
                                    orchard,
                                    joinsplits: joinsplits.to_vec(),
                                    switch,
                                });
                            };
                            for joinsplits in PAYMENTS.iter().chain(&SWITCHES).chain(&NEITHER) {
                                add(joinsplits, false);
                                add(joinsplits, true);
                            }
                        }
                    }
                }
            }
        }
        shapes
    }

    /// Whether these bundles may appear together. This says it a second time, apart from
    /// the rules, so that a mistake in either shows.
    pub fn is_legal(&self) -> bool {
        let withdrawal = self.sapling
            && self.spends == Spends::None
            && self.makes == Makes::Pq
            && self.orchard == 0
            && self.joinsplits.is_empty()
            && !self.switch;
        let switch = self.switch
            && !self.sapling
            && self.spends == Spends::None
            && self.makes == Makes::None
            && SWITCHES.contains(&&self.joinsplits[..]);
        let payment = !self.switch
            && !self.sapling
            && self.orchard == 0
            && PAYMENTS.contains(&&self.joinsplits[..]);
        self.branch == NU9 && (withdrawal || switch || payment)
    }

    /// The shape of `tx`, if this list has its number of coins.
    fn of(tx: &Tx) -> Option<Self> {
        let bundle = tx.transparent.clone().unwrap_or_default();
        let spends = match (bundle.inputs.len(), bundle.pq_inputs.len(), bundle.shared) {
            (0, 0, _) => Spends::None,
            (_, 0, _) => Spends::Legacy,
            (0, _, false) => Spends::Pq,
            (0, _, true) => Spends::Shared,
            (_, _, false) => Spends::LegacyAndPq,
            (_, _, true) => return None,
        };
        let makes = match (bundle.outputs.len(), bundle.pq_outputs.len()) {
            (0, 0) => Makes::None,
            (_, 0) => Makes::Legacy,
            (0, _) => Makes::Pq,
            _ => Makes::LegacyAndPq,
        };
        let joinsplits = tx.ironwood.iter().flat_map(|bundle| &bundle.joinsplits);
        Some(Self {
            branch: tx.branch,
            spends,
            makes,
            sapling: tx.sapling.is_some(),
            orchard: tx.orchard.as_ref().map_or(0, |bundle| bundle.spends.len()),
            joinsplits: joinsplits
                .map(|js| (js.nullifiers.len(), js.outputs.len()))
                .collect(),
            switch: tx.kind() == Kind::KeySwitch,
        })
    }
}

/// An amount at the edge of what is allowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Amount {
    Fee(i64),
    JoinSplit(i64),
    Orchard(i64),
    TransparentDelta(i64),
    Withdrawn(i64),
}

/// Something that a run reached.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    /// A transaction that breaks no rule, and whose coins fund it.
    Accepted(Shape),
    /// One that breaks this rule and no other, so that nothing else can have refused it.
    Refused(Rule),
    /// One that a node reads and that then breaks this rule alone.
    RefusedLater(TransactionRule),
    /// One that breaks no rule, but that the coins do not fund.
    Unfunded(Spends),
    Malformed(Malformed),
    /// An accepted transaction with this amount.
    Edge(Amount),
    LastExpiry,
    /// An accepted key switch with one nullifier in both pools.
    NullifierInBothPools,
}

impl Cell {
    /// What a checked transaction reached.
    pub fn reached(outcome: &Outcome) -> Vec<Self> {
        let (tx, broken, funded) = match outcome {
            Outcome::Malformed(reason) => return vec![Self::Malformed(*reason)],
            Outcome::Refused(rules) => {
                return match (rules.first(), rules.len()) {
                    (Some(rule), 1) => vec![Self::Refused(*rule)],
                    _ => vec![],
                };
            }
            Outcome::Read { tx, broken, funded } => (tx, broken, *funded),
        };
        match (broken.first(), broken.len()) {
            (None, _) => {}
            (Some(rule), 1) => return vec![Self::RefusedLater(*rule)],
            _ => return vec![],
        }
        let Some(shape) = Shape::of(tx) else {
            return vec![];
        };
        if !funded {
            return vec![Self::Unfunded(shape.spends)];
        }
        let mut cells = vec![Self::Accepted(shape)];
        cells.push(Self::Edge(Amount::Fee(-tx.delta(FEE.0))));
        cells.push(Self::Edge(Amount::TransparentDelta(
            tx.delta(TRANSPARENT.0),
        )));
        for joinsplit in tx.ironwood.iter().flat_map(|bundle| &bundle.joinsplits) {
            cells.push(Self::Edge(Amount::JoinSplit(joinsplit.balance)));
        }
        let mut orchard = BTreeSet::new();
        for spend in tx.orchard.iter().flat_map(|bundle| &bundle.spends) {
            cells.push(Self::Edge(Amount::Orchard(spend.balance)));
            orchard.extend(spend.nullifiers);
        }
        let mut ironwood = (tx.ironwood.iter())
            .flat_map(|bundle| &bundle.joinsplits)
            .flat_map(|js| &js.nullifiers);
        if ironwood.any(|nullifier| orchard.contains(nullifier)) {
            cells.push(Self::NullifierInBothPools);
        }
        if tx.kind() == Kind::Withdrawal {
            let paid = -tx.delta(TRANSPARENT.0);
            cells.push(Self::Edge(Amount::Withdrawn(paid)));
        }
        if tx.expiry == MAX_EXPIRY {
            cells.push(Self::LastExpiry);
        }
        cells
    }

    /// What every full run must reach.
    pub fn required() -> BTreeSet<Self> {
        let mut cells: BTreeSet<_> = (Shape::all().into_iter())
            .filter(Shape::is_legal)
            .map(Self::Accepted)
            .collect();
        cells.extend(
            [
                Rule::Branch,
                Rule::Expiry,
                Rule::Bundles,
                Rule::Shape,
                Rule::DuplicateNullifier,
                Rule::NonCanonical,
                Rule::Amount,
                Rule::Balance,
                Rule::Proofs,
                Rule::Withdrawal,
            ]
            .map(Self::Refused),
        );
        cells.extend(
            [
                TransactionRule::NullPrevout,
                TransactionRule::DuplicatePrevout,
                TransactionRule::OutputTotal,
                TransactionRule::Delta,
                TransactionRule::ScriptSize,
                TransactionRule::Shared,
            ]
            .map(Self::RefusedLater),
        );
        cells.extend(
            [
                Malformed::OutOfScope,
                Malformed::Version,
                Malformed::Truncated,
                Malformed::TrailingBytes,
                Malformed::Size,
                Malformed::Maps,
                Malformed::ZeroDelta,
                Malformed::ForeignBundle,
                Malformed::MissingAuthorization,
                Malformed::Tag,
                Malformed::SighashInfo,
                Malformed::PqScheme,
                Malformed::EmptyTransparent,
            ]
            .map(Self::Malformed),
        );
        cells.extend(SPENDS.map(Self::Unfunded));
        cells.extend([0, 1, MAX_MONEY].map(|n| Self::Edge(Amount::Fee(n))));
        cells.extend([0, 1, MAX_MONEY].map(|n| Self::Edge(Amount::Orchard(n))));
        for n in [-MAX_MONEY, -1, 0, 1, MAX_MONEY] {
            cells.insert(Self::Edge(Amount::JoinSplit(n)));
            cells.insert(Self::Edge(Amount::TransparentDelta(n)));
        }
        cells.extend([1, MAX_MONEY - 1].map(|n| Self::Edge(Amount::Withdrawn(n))));
        cells.extend([Self::LastExpiry, Self::NullifierInBothPools]);
        cells
    }
}
