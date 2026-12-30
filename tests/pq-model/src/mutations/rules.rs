//! Each variant replaces one decision. Keep other reasons for rejection intact.
use super::{Evaluation, RuleMutation::*};
use crate::reference::{
    rules::{Rule, TransactionRule},
    *,
};
use std::collections::BTreeSet;

impl Evaluation {
    pub(crate) fn broken_rules(self, tx: &Transaction) -> BTreeSet<Rule> {
        let mut broken = tx.broken_rules();
        let Some(change) = self.0 else { return broken };
        // Recheck only the affected rule on a private copy. The production
        // reader and builder always receive the original transaction.
        let (rule, holds) = match change {
            AnyBranch if tx.branch == NU8 => (Rule::Branch, true),
            ExpiryPlusOne if tx.expiry == MAX_EXPIRY + 1 => (Rule::Expiry, true),
            PaymentSpendsOrchard if tx.kind() == Kind::Payment && tx.sapling.is_none() => {
                let mut copy = tx.clone();
                copy.orchard = None;
                (Rule::Bundles, copy.bundles_fit())
            }
            SwitchTakesCoins if tx.kind() == Kind::KeySwitch && tx.sapling.is_none() => {
                let mut copy = tx.clone();
                copy.transparent = None;
                (Rule::Bundles, copy.bundles_fit())
            }
            WithdrawalPaysLegacyToo if tx.sapling.is_some() => {
                let mut copy = tx.clone();
                if let Some(bundle) = &mut copy.transparent {
                    bundle.outputs.clear();
                }
                (Rule::Bundles, copy.bundles_fit())
            }
            MixedShapes => {
                let spends = tx.orchard.as_ref().is_none_or(|b| !b.spends.is_empty());
                let allowed = tx.ironwood.as_ref().is_none_or(|b| {
                    !b.joinsplits.is_empty()
                        && b.joinsplits.iter().all(|js| {
                            matches!(
                                (js.nullifiers.len(), js.outputs.len()),
                                (10, 2) | (2, 2) | (5, 5)
                            )
                        })
                });
                (Rule::Shape, spends && allowed)
            }
            EmptyProof => {
                let mut copy = tx.clone();
                let orchard = copy.orchard.iter_mut().flat_map(|b| &mut b.proofs);
                let ironwood = copy.ironwood.iter_mut().flat_map(|b| &mut b.proofs);
                for proof in orchard.chain(ironwood) {
                    if proof.is_empty() {
                        proof.push(0);
                    }
                }
                (Rule::Proofs, copy.proofs_fit())
            }
            NegativeOrchard => {
                let mut copy = tx.clone();
                for spend in copy.orchard.iter_mut().flat_map(|b| &mut b.spends) {
                    spend.balance = spend.balance.saturating_abs();
                }
                (Rule::Amount, copy.amounts_fit())
            }
            AnyNullifier => {
                let mut outputs = tx
                    .ironwood
                    .iter()
                    .flat_map(|b| &b.joinsplits)
                    .flat_map(|js| &js.outputs);
                (Rule::NonCanonical, outputs.all(|o| canonical(&o.cmx)))
            }
            OneNullifierSet | NullifiersPerJoinSplit => {
                let sapling = tx
                    .sapling
                    .as_ref()
                    .is_some_and(|s| s.nullifiers[0] == s.nullifiers[1]);
                let orchard = tx
                    .orchard
                    .iter()
                    .flat_map(|b| &b.spends)
                    .flat_map(|s| &s.nullifiers);
                let mut joinsplits = tx.ironwood.iter().flat_map(|b| &b.joinsplits);
                let duplicate = if change == OneNullifierSet {
                    rules::repeats(orchard.chain(joinsplits.flat_map(|js| &js.nullifiers)))
                } else {
                    rules::repeats(orchard) || joinsplits.any(|js| rules::repeats(&js.nullifiers))
                };
                (Rule::DuplicateNullifier, !sapling && !duplicate)
            }
            WithdrawalWithoutFee if tx.sapling.is_some() && tx.delta(FEE.0) == 0 => {
                let bundle = tx.transparent.clone().unwrap_or_default();
                let paid = bundle.created();
                let valid = matches!(&bundle.pq_outputs[..], [coin] if coin.value > 0)
                    && paid <= i128::from(MAX_MONEY)
                    && tx.deltas == [(TRANSPARENT, -(paid as i64)), (SAPLING, paid as i64)];
                (Rule::Withdrawal, valid)
            }
            ExtraDelta => {
                let mut copy = tx.clone();
                copy.deltas.retain(|(id, _)| *id != (6, 0));
                if tx.sapling.is_some() {
                    (Rule::Withdrawal, copy.withdrawal_is_funded())
                } else {
                    (Rule::Balance, copy.is_balanced())
                }
            }
            _ => return broken,
        };
        if holds {
            broken.remove(&rule);
        } else {
            broken.insert(rule);
        }
        broken
    }

    pub(crate) fn transaction_rules(self, tx: &Transaction) -> BTreeSet<TransactionRule> {
        self.shared_inputs(tx).broken_transaction_rules()
    }

    fn shared_inputs(self, tx: &Transaction) -> std::borrow::Cow<'_, Transaction> {
        let mut inputs = std::borrow::Cow::Borrowed(tx);
        if self.0 == Some(LaterSharedScript)
            && let Some(bundle) = &mut inputs.to_mut().transparent
        {
            for input in bundle.pq_inputs.iter_mut().skip(1) {
                input.script.clear();
            }
        }
        inputs
    }

    pub(crate) fn adds_up(self, tx: &Transaction, coins: &Coins) -> bool {
        if self.0 == Some(UnfundedDelta) {
            tx.has_matching_coins(coins)
        } else {
            tx.adds_up(coins)
        }
    }

    pub(crate) fn funded(self, tx: &Transaction, coins: &Coins) -> bool {
        match self.0 {
            Some(UnfundedDelta | LaterSharedScript) => {
                self.adds_up(tx, coins) && self.shared_inputs(tx).locks_match(coins)
            }
            _ => tx.is_funded_by(coins),
        }
    }
}
