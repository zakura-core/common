//! What a transaction must satisfy, beyond having an encoding.

use std::collections::BTreeSet;

use super::*;
use crate::plants::{Plant, planted};

/// A rule that [`Tx::broken_rules`] checks. A node refuses to read a transaction that
/// breaks one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rule {
    /// Only NU9 has these bundles.
    Branch,
    Expiry,
    /// Bundles that may not appear together.
    Bundles,
    /// A JoinSplit of a size that its kind of transaction does not have, or none.
    Shape,
    /// A nullifier that repeats within its pool.
    DuplicateNullifier,
    /// A nullifier or note commitment that is not the encoding of a field element.
    NonCanonical,
    /// An amount that is no amount of money.
    Amount,
    /// Deltas that are not those of the bundles, or that do not pay the fee.
    Balance,
    /// Not exactly one nonempty proof for each statement.
    Proofs,
    /// A withdrawal that does not fund one positive output and a positive fee.
    Withdrawal,
}

/// A rule that [`Tx::broken_transaction_rules`] checks. A node checks these on a transaction
/// it has read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TransactionRule {
    NullPrevout,
    DuplicatePrevout,
    /// The outputs are worth more than all money.
    OutputTotal,
    /// A delta that no coins could give.
    Delta,
    /// A PQ input's script is too long.
    ScriptSize,
    /// The inputs do not fit one shared authorization.
    Shared,
    /// The script interpreter cannot read the first shared script. The model takes
    /// production's word for it, because the interpreter has a fuzz target of its own.
    UnreadableScript,
}

/// The longest script of a PQ input.
const MAX_PQ_SCRIPT: usize = 170 * 1024;

fn money(value: i64) -> bool {
    (0..=MAX_MONEY).contains(&value)
}

fn repeats<'a>(items: impl IntoIterator<Item = &'a [u8; 32]>) -> bool {
    let mut seen = BTreeSet::new();
    items.into_iter().any(|item| !seen.insert(item))
}

impl Tx {
    /// Every rule that it breaks, so that a test can tell which one refuses it.
    pub fn broken_rules(&self) -> BTreeSet<Rule> {
        let mut broken = BTreeSet::new();
        let mut require = |rule, holds: bool| {
            if !holds {
                broken.insert(rule);
            }
        };
        require(
            Rule::Branch,
            self.branch == NU9 || (planted(Plant::AnyBranch) && self.branch == NU8),
        );
        let last = MAX_EXPIRY + u32::from(planted(Plant::ExpiryPlusOne));
        require(Rule::Expiry, self.expiry <= last);
        require(Rule::Bundles, self.bundles_fit());
        require(Rule::Proofs, self.proofs_fit());
        require(Rule::Amount, self.amounts_fit());
        require(Rule::NonCanonical, self.is_canonical());
        require(Rule::DuplicateNullifier, !self.repeats_a_nullifier());
        require(Rule::Shape, self.shapes_fit());
        if self.sapling.is_some() {
            require(Rule::Withdrawal, self.withdrawal_is_funded());
        } else {
            require(Rule::Balance, self.is_balanced());
        }
        broken
    }

    fn bundles_fit(&self) -> bool {
        if let Some(transparent) = &self.transparent {
            // It would have no encoding as an entry of the map.
            if !transparent.has_inputs()
                && transparent.outputs.is_empty()
                && transparent.pq_outputs.is_empty()
            {
                return false;
            }
        }
        if self.sapling.is_some() {
            let one_coin = self.transparent.as_ref().is_some_and(|bundle| {
                !bundle.has_inputs()
                    && (bundle.outputs.is_empty() || planted(Plant::WithdrawalPaysLegacyToo))
                    && bundle.pq_outputs.len() == 1
            });
            return one_coin && self.orchard.is_none() && self.ironwood.is_none();
        }
        let Some(ironwood) = &self.ironwood else {
            return false;
        };
        match ironwood.commitment {
            // Only a key switch moves notes of the closed pool.
            None => self.orchard.is_none() || planted(Plant::PaymentSpendsOrchard),
            // It moves a wallet's old notes, and nothing else.
            Some(_) => self.transparent.is_none() || planted(Plant::SwitchTakesCoins),
        }
    }

    fn shapes_fit(&self) -> bool {
        let spends = (self.orchard.as_ref()).is_none_or(|bundle| !bundle.spends.is_empty());
        let joinsplits = self.ironwood.as_ref().is_none_or(|bundle| {
            !bundle.joinsplits.is_empty()
                && bundle.joinsplits.iter().all(|js| {
                    let shape = (js.nullifiers.len(), js.outputs.len());
                    match bundle.commitment {
                        _ if planted(Plant::MixedShapes) => {
                            [(10, 2), (2, 2), (5, 5)].contains(&shape)
                        }
                        Some(_) => shape == (10, 2),
                        None => shape == (2, 2) || shape == (5, 5),
                    }
                })
        });
        spends && joinsplits
    }

    fn proofs_fit(&self) -> bool {
        let complete = |proofs: &[Vec<u8>], statements| {
            proofs.len() == statements
                && (planted(Plant::EmptyProof) || proofs.iter().all(|proof| !proof.is_empty()))
        };
        (self.sapling.as_ref()).is_none_or(|bundle| !bundle.proof.is_empty())
            && (self.orchard.as_ref())
                .is_none_or(|bundle| complete(&bundle.proofs, bundle.spends.len()))
            && self.ironwood.as_ref().is_none_or(|bundle| {
                complete(&bundle.proofs, bundle.joinsplits.len())
                    && bundle.approval.is_some() == bundle.commitment.is_some()
                    && (bundle.approval.iter()).all(|proof| !proof.is_empty())
            })
    }

    fn amounts_fit(&self) -> bool {
        let coins = self.transparent.as_ref().is_none_or(|bundle| {
            (bundle.outputs.iter().map(|out| out.value))
                .chain(bundle.pq_outputs.iter().map(|out| out.value))
                .all(money)
        });
        let spends = self.orchard.as_ref().is_none_or(|bundle| {
            (bundle.spends.iter()).all(|spend| {
                money(spend.balance)
                    || (planted(Plant::NegativeOrchard) && money(spend.balance.saturating_neg()))
            })
        });
        let joinsplits = self.ironwood.as_ref().is_none_or(|bundle| {
            (bundle.joinsplits.iter()).all(|js| js.balance.unsigned_abs() <= MAX_MONEY as u64)
        });
        coins && spends && joinsplits
    }

    fn is_canonical(&self) -> bool {
        let spends = (self.orchard.iter()).flat_map(|b| b.spends.iter().flat_map(|s| s.nullifiers));
        let joinsplits = self.ironwood.iter().flat_map(|b| &b.joinsplits);
        let nullifiers = joinsplits.clone().flat_map(|js| js.nullifiers.clone());
        let commitments = joinsplits.flat_map(|js| js.outputs.iter().map(|output| output.cmx));
        (spends.chain(nullifiers)).all(|bytes| canonical(&bytes) || planted(Plant::AnyNullifier))
            && commitments.into_iter().all(|bytes| canonical(&bytes))
    }

    fn repeats_a_nullifier(&self) -> bool {
        let sapling = (self.sapling.as_ref()).is_some_and(|b| b.nullifiers[0] == b.nullifiers[1]);
        let orchard = self.orchard.iter().flat_map(|b| &b.spends);
        let ironwood = self.ironwood.iter().flat_map(|b| &b.joinsplits);
        if planted(Plant::OneNullifierSet) {
            let all =
                (orchard.flat_map(|s| &s.nullifiers)).chain(ironwood.flat_map(|js| &js.nullifiers));
            return sapling || repeats(all);
        }
        if planted(Plant::NullifiersPerJoinSplit) {
            return sapling
                || repeats(orchard.flat_map(|s| &s.nullifiers))
                || ironwood.into_iter().any(|js| repeats(&js.nullifiers));
        }
        // Each pool has nullifiers of its own.
        sapling
            || repeats(orchard.flat_map(|s| &s.nullifiers))
            || repeats(ironwood.flat_map(|js| &js.nullifiers))
    }

    /// Whether the deltas are what the withdrawal needs: Sapling funds one positive output
    /// and a positive fee, and nothing is left.
    fn withdrawal_is_funded(&self) -> bool {
        let bundle = self.transparent.clone().unwrap_or_default();
        let [output] = bundle.pq_outputs[..] else {
            return false;
        };
        let paid = bundle.created();
        let fee = -i128::from(self.delta(FEE.0));
        let least = i128::from(!planted(Plant::WithdrawalWithoutFee));
        let mut deltas = vec![(TRANSPARENT, -paid), (SAPLING, paid + fee), (FEE, -fee)];
        deltas.retain(|(_, value)| *value != 0);
        output.value > 0
            && (least..=MAX_MONEY.into()).contains(&fee)
            && paid + fee <= MAX_MONEY.into()
            && self.stated_deltas() == deltas
    }

    fn stated_deltas(&self) -> Vec<(Id, i128)> {
        (self.deltas.iter())
            .map(|(id, value)| (*id, i128::from(*value)))
            .filter(|(id, _)| !planted(Plant::ExtraDelta) || *id != (6, 0))
            .collect()
    }

    /// Whether each delta is that of its bundle, and what leaves the pools is the fee.
    fn is_balanced(&self) -> bool {
        let spends = self.orchard.iter().flat_map(|b| &b.spends);
        let orchard: i128 = spends.map(|spend| i128::from(spend.balance)).sum();
        let joinsplits = self.ironwood.iter().flat_map(|b| &b.joinsplits);
        let ironwood: i128 = joinsplits.map(|js| i128::from(js.balance)).sum();
        let transparent = i128::from(self.delta(TRANSPARENT.0));
        let fee = -i128::from(self.delta(FEE.0));

        let mut deltas = vec![
            (TRANSPARENT, transparent),
            (ORCHARD, orchard),
            (IRONWOOD, ironwood),
            (FEE, -fee),
        ];
        deltas.retain(|(_, value)| *value != 0);
        let within = |value: i128| value.unsigned_abs() <= MAX_MONEY as u128;
        [transparent, orchard, ironwood].into_iter().all(within)
            && within(transparent + orchard + ironwood)
            && (0..=i128::from(MAX_MONEY)).contains(&fee)
            && transparent + orchard + ironwood == fee
            && (transparent == 0 || self.transparent.is_some())
            && self.stated_deltas() == deltas
    }

    pub fn broken_transaction_rules(&self) -> BTreeSet<TransactionRule> {
        let mut broken = BTreeSet::new();
        let Some(bundle) = &self.transparent else {
            return broken;
        };
        let mut require = |rule, holds: bool| {
            if !holds {
                broken.insert(rule);
            }
        };
        let mut prevouts = BTreeSet::new();
        let mut distinct = true;
        for input in bundle.inputs.iter().chain(&bundle.pq_inputs) {
            distinct &= prevouts.insert(input.prevout);
        }
        let mut null = [0; 36];
        null[32..].fill(0xff);
        require(TransactionRule::NullPrevout, !prevouts.contains(&null));
        require(TransactionRule::DuplicatePrevout, distinct);
        let (created, delta) = (bundle.created(), i128::from(self.delta(TRANSPARENT.0)));
        require(TransactionRule::OutputTotal, created <= MAX_MONEY.into());
        require(
            TransactionRule::Delta,
            match bundle.has_inputs() {
                true => delta >= -created,
                false => delta == -created,
            },
        );
        require(
            TransactionRule::ScriptSize,
            (bundle.pq_inputs.iter()).all(|input| input.script.len() <= MAX_PQ_SCRIPT),
        );
        require(TransactionRule::Shared, bundle.shares_correctly());
        broken
    }

    /// Whether there is a coin for each input, each worth an amount of money, and together
    /// worth what the transaction says that they add.
    pub fn adds_up(&self, coins: &Coins) -> bool {
        let bundle = self.transparent.clone().unwrap_or_default();
        let delta = i128::from(self.delta(TRANSPARENT.0));
        let exist = (coins.legacy.iter().map(|coin| coin.value))
            .chain(coins.pq.iter().map(|coin| coin.value))
            .all(money);
        exist
            && coins.legacy.len() == bundle.inputs.len()
            && coins.pq.len() == bundle.pq_inputs.len()
            && (coins.value() - bundle.created() == delta || planted(Plant::UnfundedDelta))
    }

    /// Whether the inputs can spend these coins: they add up, and coins that share an
    /// authorization have one lock.
    pub fn is_funded_by(&self, coins: &Coins) -> bool {
        let same_lock = |pair: &[PqCoin]| pair[0].commitment == pair[1].commitment;
        self.adds_up(coins)
            && self.transparent.as_ref().is_none_or(|bundle| {
                !bundle.shared || (bundle.shares_correctly() && coins.pq.windows(2).all(same_lock))
            })
    }
}

impl Transparent {
    /// Whether the PQ inputs can share an authorization, if they say that they do: two or
    /// more, alone, with one sequence number, and a script on the first only.
    fn shares_correctly(&self) -> bool {
        if !self.shared {
            return true;
        }
        let [first, later @ ..] = &self.pq_inputs[..] else {
            return false;
        };
        !later.is_empty()
            && self.inputs.is_empty()
            && !first.script.is_empty()
            && later.iter().all(|input| {
                input.sequence == first.sequence
                    && (input.script.is_empty() || planted(Plant::LaterSharedScript))
            })
    }
}
