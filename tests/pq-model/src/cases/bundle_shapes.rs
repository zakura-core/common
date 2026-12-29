use crate::reference::{Kind, NU8, NU9, Transaction};
/// The transparent coins that a transaction spends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "histories", derive(serde::Serialize))]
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
#[cfg_attr(feature = "histories", derive(serde::Serialize))]
pub enum Makes {
    None,
    Legacy,
    Pq,
    LegacyAndPq,
}

/// Which bundles a transaction has, and of what size, whether or not it may.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "histories", derive(serde::Serialize))]
pub struct BundleShape {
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

impl BundleShape {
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
    pub(crate) fn of(tx: &Transaction) -> Option<Self> {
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

/// The lists of shapes, which are slow to make for each case.
pub struct BundleShapes {
    pub all: Vec<BundleShape>,
    pub legal: Vec<BundleShape>,
}

impl Default for BundleShapes {
    fn default() -> Self {
        let all = BundleShape::all();
        let legal = all.iter().filter(|s| s.is_legal()).cloned().collect();
        Self { all, legal }
    }
}
