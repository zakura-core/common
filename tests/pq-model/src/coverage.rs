//! The combinations that a run must reach.
//!
//! A combination that a generator cannot reach is one that it does not test, so a run that
//! misses one fails.

use std::collections::BTreeSet;

use crate::{
    cases::{BundleShape, Makes, Spends},
    comparison::Outcome,
    reference::{
        FEE, Kind, MAX_EXPIRY, MAX_MONEY, NU9, TRANSPARENT,
        decode::Malformed,
        rules::{Rule, TransactionRule},
    },
};

// Keep these expectations independent of the generator's menus. A missing case must
// still be required even when no input can generate it.
const REQUIRED_SPENDS: [Spends; 5] = [
    Spends::None,
    Spends::Legacy,
    Spends::Pq,
    Spends::Shared,
    Spends::LegacyAndPq,
];

fn required_shapes() -> BTreeSet<BundleShape> {
    let withdrawal = BundleShape {
        branch: NU9,
        spends: Spends::None,
        makes: Makes::Pq,
        sapling: true,
        orchard: 0,
        joinsplits: vec![],
        switch: false,
    };
    let mut shapes = BTreeSet::from([withdrawal]);
    for orchard in 0..=3 {
        for count in 1..=3 {
            shapes.insert(BundleShape {
                branch: NU9,
                spends: Spends::None,
                makes: Makes::None,
                sapling: false,
                orchard,
                joinsplits: vec![(10, 2); count],
                switch: true,
            });
        }
    }
    for spends in REQUIRED_SPENDS {
        for makes in [Makes::None, Makes::Legacy, Makes::Pq, Makes::LegacyAndPq] {
            for first in [(2, 2), (5, 5)] {
                for second in [None, Some((2, 2)), Some((5, 5))] {
                    shapes.insert(BundleShape {
                        branch: NU9,
                        spends,
                        makes,
                        sapling: false,
                        orchard: 0,
                        joinsplits: std::iter::once(first).chain(second).collect(),
                        switch: false,
                    });
                }
            }
        }
    }
    shapes
}

/// An amount at the edge of what is allowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "histories", derive(serde::Serialize))]
pub enum Amount {
    Fee(i64),
    JoinSplit(i64),
    Orchard(i64),
    TransparentDelta(i64),
    Withdrawn(i64),
}

/// Something that a run reached.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "histories", derive(serde::Serialize))]
pub enum CoverageRequirement {
    /// A transaction that breaks no rule, and whose coins fund it.
    Accepted(BundleShape),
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

impl CoverageRequirement {
    /// What a checked transaction reached.
    pub(crate) fn reached(outcome: &Outcome) -> Vec<Self> {
        let (tx, broken, funded) = match outcome {
            Outcome::OutOfScope => return vec![],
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
        let Some(shape) = BundleShape::of(tx) else {
            return vec![];
        };
        if !funded {
            return vec![Self::Unfunded(shape.spends)];
        }
        let mut requirements = vec![Self::Accepted(shape)];
        requirements.push(Self::Edge(Amount::Fee(-tx.delta(FEE.0))));
        requirements.push(Self::Edge(Amount::TransparentDelta(
            tx.delta(TRANSPARENT.0),
        )));
        for joinsplit in tx.ironwood.iter().flat_map(|bundle| &bundle.joinsplits) {
            requirements.push(Self::Edge(Amount::JoinSplit(joinsplit.balance)));
        }
        let mut orchard = BTreeSet::new();
        for spend in tx.orchard.iter().flat_map(|bundle| &bundle.spends) {
            requirements.push(Self::Edge(Amount::Orchard(spend.balance)));
            orchard.extend(spend.nullifiers);
        }
        let mut ironwood = (tx.ironwood.iter())
            .flat_map(|bundle| &bundle.joinsplits)
            .flat_map(|js| &js.nullifiers);
        if ironwood.any(|nullifier| orchard.contains(nullifier)) {
            requirements.push(Self::NullifierInBothPools);
        }
        if tx.kind() == Kind::Withdrawal {
            let paid = -tx.delta(TRANSPARENT.0);
            requirements.push(Self::Edge(Amount::Withdrawn(paid)));
        }
        if tx.expiry == MAX_EXPIRY {
            requirements.push(Self::LastExpiry);
        }
        requirements
    }

    /// What every full run must reach.
    pub fn required() -> BTreeSet<Self> {
        let mut requirements: BTreeSet<_> =
            required_shapes().into_iter().map(Self::Accepted).collect();
        requirements.extend(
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
        requirements.extend(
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
        requirements.extend(
            [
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
                Malformed::WithdrawalLength,
            ]
            .map(Self::Malformed),
        );
        requirements.extend(REQUIRED_SPENDS.map(Self::Unfunded));
        requirements.extend([0, 1, MAX_MONEY].map(|n| Self::Edge(Amount::Fee(n))));
        requirements.extend([0, 1, MAX_MONEY].map(|n| Self::Edge(Amount::Orchard(n))));
        for n in [-MAX_MONEY, -1, 0, 1, MAX_MONEY] {
            requirements.insert(Self::Edge(Amount::JoinSplit(n)));
            requirements.insert(Self::Edge(Amount::TransparentDelta(n)));
        }
        requirements.extend([1, MAX_MONEY - 1].map(|n| Self::Edge(Amount::Withdrawn(n))));
        requirements.extend([Self::LastExpiry, Self::NullifierInBothPools]);
        requirements
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cases::BundleShapes;

    #[test]
    fn generator_covers_the_required_shapes() {
        let shapes = BundleShapes::default();
        let legal: BTreeSet<_> = shapes.legal.into_iter().collect();
        let required = required_shapes();
        assert_eq!(required.len(), 133);
        assert_eq!(
            required.difference(&legal).next(),
            None,
            "missing legal shape"
        );
        assert_eq!(
            legal.difference(&required).next(),
            None,
            "unexpected legal shape"
        );
        // Include invalid combinations, even those that break several rules.
        assert_eq!(shapes.all.into_iter().collect::<BTreeSet<_>>().len(), 9_600);
    }

    #[test]
    fn out_of_scope_is_never_a_verified_rejection() {
        assert!(CoverageRequirement::reached(&Outcome::OutOfScope).is_empty());
    }
}
