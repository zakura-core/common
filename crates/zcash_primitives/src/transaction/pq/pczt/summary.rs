//! What a transaction pays, for the review before its post-quantum inputs are signed.

use alloc::vec::Vec;

use transparent::{address::Script, bundle::TxOut, pq::ParameterSet};
use zcash_protocol::{
    ShieldedPool,
    value::{ZatBalance, Zatoshis},
};

use crate::transaction::{Authorization, TransactionData, v7::PqTxOut};

/// What a transaction pays: every output with its value, the value it spends, and its fee.
///
/// A [`PqSigningRequest`](crate::transaction::builder::PqSigningRequest) carries a digest
/// and nothing a person can read. The digest commits to the whole transaction, so the
/// policy layer of a hardware security module (an exchange's withdrawal limits, an address
/// allowlist, a person approving on a screen) must review the payment through the PCZT,
/// which carries the whole transaction, and sign only if it approves.
/// [`PreparedSigner::payment_summary`](super::PreparedSigner::payment_summary) gives this
/// summary, and only after the signer checked that the transaction's effects match the PQ
/// section and that the claimed values of the spent coins match the transparent value pool
/// delta that every signature digest commits to. This is the view that policy layer should
/// show and check:
///
/// - each recipient and amount in [`Self::outputs`], with the wallet's own change
///   recognized by [`PaymentOutput::pays_single_key`] or the legacy script it expects;
/// - the [`Self::fee`], against the fee the wallet expects;
/// - [`Self::input_total`], against the total value the wallet expects to spend. To approve specific
///   coins, also check the transaction's input outpoints against the wallet's records;
/// - [`Self::shielded_activity`], the shielded pools the transaction spends from or pays
///   into, which the rest of the summary cannot show in full.
///
/// The input total, the outputs, the fee and [`Self::removed_from_circulation`] always
/// balance: the input total is the sum of the other three.
///
/// The summary binds to the digests only inside the process that computed both. Run
/// `prepare_signing` within the policy boundary, from the PCZT, and sign the requests of
/// that same `PreparedSigner`. A summary that arrives beside a signing request batch from
/// a host the policy layer does not trust says nothing about the digests in that batch.
///
/// Shielded recipients and amounts are encrypted, so shielded values appear only as each
/// pool's net balance: a pool appears in [`Self::outputs`] only with the net value the
/// transaction moves into it, and a pool the transaction takes value out of adds that net
/// value to the input total instead. A pool whose spends and payments cancel out, or that
/// pays out more than it takes in, makes shielded payments that no output shows, and the
/// netting also hides how much the transaction spends from that pool. A policy that must
/// review every recipient should therefore refuse a transaction whose
/// [`Self::shielded_activity`] is not empty, since it cannot review those payments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PaymentSummary {
    outputs: Vec<PaymentOutput>,
    input_total: Zatoshis,
    fee: Zatoshis,
    removed_from_circulation: Zatoshis,
    shielded_activity: Vec<ShieldedPool>,
}

/// One destination of a transaction's value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PaymentOutput {
    kind: PaymentOutputKind,
    value: Zatoshis,
}

/// Where a [`PaymentOutput`] sends its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PaymentOutputKind {
    /// A legacy transparent output, which pays this script.
    Transparent(Script),
    /// A post-quantum output, which pays the script this commitment names under this
    /// parameter set. [`PaymentOutput::pays_single_key`] tells whether it pays a given
    /// key.
    Pq {
        /// The parameter set that a spend of the output signs under.
        parameters: ParameterSet,
        /// The commitment to the script that a spend must reveal.
        commitment: [u8; 32],
    },
    /// The net value the transaction moves into a shielded pool. The pool's recipients
    /// are encrypted, so the summary cannot name them.
    Shielded(ShieldedPool),
}

impl PaymentSummary {
    /// Summarizes `tx`, given the claimed coins of its legacy and PQ inputs.
    ///
    /// Returns `None` for a coinbase transaction, which pays no fee, when a total falls
    /// outside the range of amounts, and when no rules define the format and scheme pair
    /// of a PQ output, which then names no parameter set.
    pub(super) fn new<A: Authorization>(
        tx: &TransactionData<A>,
        legacy_coins: &[TxOut],
        pq_coins: &[PqTxOut],
    ) -> Option<Self> {
        if tx.is_coinbase() {
            return None;
        }
        let deltas = tx.v7_fields().map(|fields| &fields.value_deltas)?;

        let mut outputs = Vec::new();
        if let Some(bundle) = tx.transparent_bundle() {
            outputs.extend(bundle.vout.iter().map(|txout| PaymentOutput {
                kind: PaymentOutputKind::Transparent(txout.script_pubkey().clone()),
                value: txout.value(),
            }));
        }
        if let Some(parts) = tx.pq_parts() {
            for txout in parts.outputs() {
                outputs.push(PaymentOutput {
                    kind: PaymentOutputKind::Pq {
                        parameters: txout.parameters()?,
                        commitment: *txout.commitment(),
                    },
                    value: txout.value(),
                });
            }
        }

        // At most a few hundred thousand values of at most 2^63 each, so no sum of them
        // overflows an i128.
        let mut input_total = legacy_coins
            .iter()
            .map(|coin| i128::from(coin.value().into_u64()))
            .chain(
                pq_coins
                    .iter()
                    .map(|coin| i128::from(coin.value().into_u64())),
            )
            .sum::<i128>();
        let shielded_activity = [
            (
                ShieldedPool::Sapling,
                tx.sapling_bundle().is_some_and(|bundle| {
                    !bundle.shielded_spends().is_empty() || !bundle.shielded_outputs().is_empty()
                }),
            ),
            (
                ShieldedPool::Orchard,
                tx.orchard_bundle()
                    .is_some_and(|bundle| !bundle.actions().is_empty()),
            ),
            (
                ShieldedPool::Ironwood,
                tx.ironwood_bundle()
                    .is_some_and(|bundle| !bundle.actions().is_empty()),
            ),
        ]
        .into_iter()
        .filter_map(|(pool, active)| active.then_some(pool))
        .collect();

        let shielded = tx.shielded_balances();
        for (pool, balance) in [
            (ShieldedPool::Sapling, shielded.sapling),
            (ShieldedPool::Orchard, shielded.orchard),
            (ShieldedPool::Ironwood, shielded.ironwood),
        ] {
            // A pool's value balance is the value leaving it, so a negative balance is
            // value the transaction pays into the pool.
            let balance = i64::from(balance);
            if balance > 0 {
                input_total += i128::from(balance);
            } else if balance < 0 {
                outputs.push(PaymentOutput {
                    kind: PaymentOutputKind::Shielded(pool),
                    value: zatoshis(-i128::from(balance))?,
                });
            }
        }

        Some(Self {
            outputs,
            input_total: zatoshis(input_total)?,
            fee: negated(deltas.fee)?,
            removed_from_circulation: negated(deltas.nsm)?,
            shielded_activity,
        })
    }

    /// Every output, in this order: the legacy transparent outputs, the post-quantum
    /// outputs, each in transaction order, then the shielded pools the transaction pays
    /// into, Sapling before Orchard before Ironwood.
    pub fn outputs(&self) -> &[PaymentOutput] {
        &self.outputs
    }

    /// The value the transaction spends: the claimed values of the coins its legacy and
    /// post-quantum inputs spend, and the net value it takes out of shielded pools.
    ///
    /// The coins' values are the PCZT's claims. Every signature digest commits to them, so
    /// a false claim makes every signature, and the transaction, invalid rather than
    /// paying more than this shows.
    pub fn input_total(&self) -> Zatoshis {
        self.input_total
    }

    /// The fee the transaction states it pays (ZIP 2002).
    pub fn fee(&self) -> Zatoshis {
        self.fee
    }

    /// The value the transaction removes from circulation (ZIP 233). Usually zero.
    pub fn removed_from_circulation(&self) -> Zatoshis {
        self.removed_from_circulation
    }

    /// Each shielded pool the transaction spends from or pays into, whatever its net
    /// balance, Sapling before Orchard before Ironwood.
    ///
    /// The summary shows a pool's value only as its net balance, so a pool listed here
    /// may make payments that [`Self::outputs`] does not show. A policy that must review
    /// every recipient should refuse a transaction for which this is not empty.
    pub fn shielded_activity(&self) -> &[ShieldedPool] {
        &self.shielded_activity
    }
}

impl PaymentOutput {
    /// Where the output sends its value.
    pub fn kind(&self) -> &PaymentOutputKind {
        &self.kind
    }

    /// The output's value.
    pub fn value(&self) -> Zatoshis {
        self.value
    }

    /// Returns `true` if this is a post-quantum output that commits to the single-key
    /// script of `public_key` under the output's parameter set.
    ///
    /// This recomputes the commitment with
    /// [`single_key::commitment`](transparent::pq::single_key::commitment), so it answers
    /// for the key itself, not for a label a host attached to the output. A policy layer
    /// uses it to recognize the wallet's change, or a recipient whose public key it holds.
    pub fn pays_single_key(&self, public_key: &[u8]) -> bool {
        match &self.kind {
            PaymentOutputKind::Pq {
                parameters,
                commitment,
            } => transparent::pq::single_key::commitment(*parameters, public_key)
                .is_ok_and(|expected| expected == *commitment),
            _ => false,
        }
    }
}

/// `value` as an amount, if it is one.
fn zatoshis(value: i128) -> Option<Zatoshis> {
    Zatoshis::from_u64(u64::try_from(value).ok()?).ok()
}

/// The amount a delta that takes value from the transaction moves, if it does.
fn negated(delta: ZatBalance) -> Option<Zatoshis> {
    zatoshis(-i128::from(i64::from(delta)))
}
