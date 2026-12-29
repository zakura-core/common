//! What a run of histories must reach.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    chain::{Chain, Route},
    ideal::{Authority, Witness},
    ledger::{Outpoint, Pool, Refusal},
};
use crate::{
    cases::{BundleShape, Spends},
    reference::{Kind, Transaction},
};

/// A transaction that must be refused, made by someone who can build and prove anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
pub enum Attack {
    /// A transaction that is in the chain, again.
    Replay,
    /// A payment from a coin that is spent.
    SpendCoinAgain,
    /// A note in a tree that only the attacker has.
    ForgedTree,
    /// An anchor of a block that a reorganization removed.
    OrphanAnchor,
    /// A transaction after the last height that it names.
    Expired,
    /// A proof of a balance that the notes do not have.
    MoreValue,
    /// Another's note, with the attacker's spending key.
    OtherSpendingKey,
    /// Another's note, with a signature of another transaction.
    StaleSignature,
    /// A signature that leaves out an input.
    PartialSignature,
    /// A note that is in no tree, under an anchor that the chain has.
    NoteNotInTree,
    /// Another's old notes, in a key switch that the attacker approves.
    OtherOwner,
    /// An output with a `rho` that is not its input's nullifier.
    OtherRho,
    /// The proof of another part, or of another transaction.
    SwappedProof,
    /// A changed script of a coin's owner.
    ChangedScript,
}

impl Attack {
    pub const ALL: [Self; 14] = [
        Self::Replay,
        Self::SpendCoinAgain,
        Self::ForgedTree,
        Self::OrphanAnchor,
        Self::Expired,
        Self::MoreValue,
        Self::OtherSpendingKey,
        Self::StaleSignature,
        Self::PartialSignature,
        Self::NoteNotInTree,
        Self::OtherOwner,
        Self::OtherRho,
        Self::SwappedProof,
        Self::ChangedScript,
    ];

    /// Whether the chain refuses it for the reason that it should. A closed pool may also
    /// lack the value, which hides nothing.
    pub fn is_refused(self, refusals: &BTreeSet<Refusal>) -> bool {
        let reason = match self {
            Self::Replay => {
                return refusals.iter().any(|r| matches!(r, Refusal::Nullifier(_)));
            }
            Self::SpendCoinAgain => Refusal::Coin,
            Self::ForgedTree | Self::OrphanAnchor => Refusal::Anchor(Pool::Ironwood),
            Self::Expired => Refusal::Expired,
            Self::ChangedScript => Refusal::Script,
            Self::MoreValue
            | Self::OtherSpendingKey
            | Self::StaleSignature
            | Self::PartialSignature
            | Self::NoteNotInTree
            | Self::OtherOwner
            | Self::OtherRho
            | Self::SwappedProof => Refusal::Proof,
        };
        only(refusals, reason)
    }
}

/// Whether `reason` is why the chain refuses it, and the only one but for the pool's value.
pub fn only(refusals: &BTreeSet<Refusal>, reason: Refusal) -> bool {
    refusals.contains(&reason)
        && (refusals.iter()).all(|r| *r == reason || matches!(r, Refusal::Pool(_)))
}

/// Something that happened in a history.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
pub enum Reached {
    /// An accepted withdrawal of this many notes.
    Withdrawal(usize),
    /// An accepted key switch with this many JoinSplits and Orchard proofs.
    Switch {
        joinsplits: usize,
        orchard: usize,
    },
    /// An accepted payment with JoinSplits of these sizes, and these coins.
    Payment {
        two: bool,
        five: bool,
        spends: Spends,
    },
    /// A payment by several people, each of whom signs only their own inputs.
    SeveralPayers,
    /// A payment from old notes, with the spending key.
    PaysOldNotes,
    /// A payment that shields the coin of a withdrawal.
    ShieldsWithdrawal,
    /// An accepted spend of a note that this kind of transaction made.
    SpendsNoteOf(Route),
    /// Paths to a tree that has grown since.
    OlderAnchor,
    /// An output that its maker did not encrypt.
    UnreadableOutput,
    /// A spend of a note that was spent, by two kinds of transaction.
    SpendAgain {
        pool: Pool,
        first: Route,
        then: Route,
    },
    Attack(Attack),
    /// A change to one field of a transaction, or to its bytes.
    Changed,
    Reorganized,
    /// A transaction that a reorganization undid, offered again.
    Resubmitted {
        accepted: bool,
    },
}

impl Reached {
    /// The events that every full run has.
    pub fn required() -> BTreeSet<Self> {
        use Route::{Ordinary, Payment, Switch, Withdrawal};
        let mut all = BTreeSet::from([
            Self::Withdrawal(1),
            Self::Withdrawal(2),
            Self::SeveralPayers,
            Self::PaysOldNotes,
            Self::ShieldsWithdrawal,
            Self::SpendsNoteOf(Switch),
            Self::SpendsNoteOf(Payment),
            Self::OlderAnchor,
            Self::UnreadableOutput,
            Self::Changed,
            Self::Reorganized,
            Self::Resubmitted { accepted: true },
            Self::Resubmitted { accepted: false },
        ]);
        all.extend(Attack::ALL.map(Self::Attack));
        for joinsplits in 1..=3 {
            for orchard in 0..=3 {
                all.insert(Self::Switch {
                    joinsplits,
                    orchard,
                });
            }
        }
        for spends in [
            Spends::None,
            Spends::Legacy,
            Spends::Pq,
            Spends::Shared,
            Spends::LegacyAndPq,
        ] {
            for (two, five) in [(true, false), (false, true), (true, true)] {
                all.insert(Self::Payment { two, five, spends });
            }
        }
        let routes = [
            (Pool::Sapling, vec![Ordinary, Withdrawal], vec![Withdrawal]),
            (Pool::Orchard, vec![Ordinary, Switch], vec![Switch]),
            (
                Pool::Ironwood,
                vec![Ordinary, Switch, Payment],
                vec![Switch, Payment],
            ),
        ];
        for (pool, firsts, thens) in routes {
            for first in firsts {
                for then in &thens {
                    all.insert(Self::SpendAgain {
                        pool,
                        first,
                        then: *then,
                    });
                }
            }
        }
        all
    }
}

impl Reached {
    /// Count what the accepted transaction and its verified inputs actually used.
    pub(super) fn accepted(
        tx: &Transaction,
        chain: &Chain,
        makers: &BTreeMap<u32, Route>,
        withdrawn: &BTreeSet<Outpoint>,
    ) -> Vec<Self> {
        let witness = |proof: &[u8]| &chain.proofs.find(proof).expect("verified proof").witness;
        if let Some(bundle) = &tx.sapling {
            let Witness::Withdrawal { inputs, .. } = witness(&bundle.proof) else {
                unreachable!("a verified withdrawal has a withdrawal witness")
            };
            return vec![Self::Withdrawal(inputs.len())];
        }

        let bundle = tx
            .ironwood
            .as_ref()
            .expect("a switch or payment has JoinSplits");
        let shape = BundleShape::of(tx).expect("verified transparent input kinds");
        let mut events = vec![if tx.kind() == Kind::KeySwitch {
            Self::Switch {
                joinsplits: shape.joinsplits.len(),
                orchard: shape.orchard,
            }
        } else {
            Self::Payment {
                two: shape.joinsplits.contains(&(2, 2)),
                five: shape.joinsplits.contains(&(5, 5)),
                spends: shape.spends,
            }
        }];
        if chain.ledger.is_older_anchor(bundle.anchor) {
            events.push(Self::OlderAnchor);
        }
        if tx
            .transparent
            .iter()
            .flat_map(|b| &b.pq_inputs)
            .any(|i| withdrawn.contains(&i.prevout))
        {
            events.push(Self::ShieldsWithdrawal);
        }
        let mut payers = BTreeSet::new();
        let mut first = 0;
        for proof in &bundle.proofs {
            let Witness::JoinSplit {
                inputs, authority, ..
            } = witness(proof)
            else {
                unreachable!("a verified JoinSplit has a JoinSplit witness")
            };
            let last = first + inputs.len() as u16;
            if let Authority::Signature {
                public_key,
                inputs: signed,
            } = authority
                && *signed == (first..last)
                && inputs.iter().any(|(_, p)| p.is_some())
            {
                payers.insert(public_key);
            }
            first = last;
            for (note, place) in inputs {
                if note.value().inner() == 0 {
                    continue;
                }
                if matches!(authority, Authority::SpendingKey(_)) {
                    events.push(Self::PaysOldNotes);
                }
                if let Some(route) = place.as_ref().and_then(|p| makers.get(&p.position)) {
                    events.push(Self::SpendsNoteOf(*route));
                }
            }
        }
        if payers.len() > 1 {
            events.push(Self::SeveralPayers);
        }
        events
    }
}
