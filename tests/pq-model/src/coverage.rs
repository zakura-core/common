//! The combinations that a run must reach.
//!
//! A combination that a generator cannot reach is one that it does not test, so a run that
//! misses one fails.

use std::collections::BTreeSet;

use crate::{
    cases::{BundleShape, SPENDS, Spends},
    comparison::Outcome,
    reference::{
        FEE, Kind, MAX_EXPIRY, MAX_MONEY, TRANSPARENT,
        decode::Malformed,
        rules::{Rule, TransactionRule},
    },
};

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
        let mut requirements: BTreeSet<_> = (BundleShape::all().into_iter())
            .filter(BundleShape::is_legal)
            .map(Self::Accepted)
            .collect();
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
        requirements.extend(SPENDS.map(Self::Unfunded));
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
