use super::{
    BundleData, BundleId, BundleType, Envelope, Error, IRONWOOD_JOINSPLIT, MAX_V7_EXPIRY_HEIGHT,
    Pair,
    closed::{ORCHARD, SAPLING},
};
use crate::transaction::v7::WithdrawalSource;
use orchard::ClosedPoolStatement;
use zcash_protocol::value::{ZatBalance, Zatoshis};

/// The two inputs and amount withdrawn from a closed pool.
#[derive(Clone, Copy)]
pub struct Withdrawal<'a> {
    source: WithdrawalSource,
    fields: &'a [[u8; 32]; 3],
    proof: &'a [u8],
    balance: ZatBalance,
}

/// Fixed-size fields retained when moving the wire buffers into typed slots.
pub(in crate::transaction::v7) struct WithdrawalFields {
    pub(in crate::transaction::v7) source: WithdrawalSource,
    pub(in crate::transaction::v7) fields: [[u8; 32]; 3],
    pub(in crate::transaction::v7) balance: ZatBalance,
}

impl<'a> Withdrawal<'a> {
    /// Sapling or Orchard recovery.
    pub fn bundle(&self) -> BundleId {
        self.source.id()
    }
    pub(in crate::transaction) fn source(&self) -> WithdrawalSource {
        self.source
    }
    /// Root, nullifiers and withdrawal amount.
    pub fn statement(&self) -> ClosedPoolStatement {
        ClosedPoolStatement {
            root: self.fields[0],
            nullifiers: [self.fields[1], self.fields[2]],
            balance: self.balance.into(),
        }
    }
    /// Exact effect bytes committed to by the transaction identifier.
    pub fn effects(&self) -> &'a [u8] {
        self.fields.as_flattened()
    }
    /// Raw authorizing bytes for the withdrawal. Reading them does not verify the proof.
    pub fn proof(&self) -> &'a [u8] {
        self.proof
    }
}

/// One Ironwood bundle, including any padding pairs in their original order.
#[derive(Clone, Copy)]
pub struct JoinSplit<'a> {
    effects: &'a [u8],
    proof: &'a [u8],
    balance: ZatBalance,
}

impl<'a> JoinSplit<'a> {
    /// Exact effect bytes, including encrypted outputs.
    pub fn effects(&self) -> &'a [u8] {
        self.effects
    }
    /// Raw authorizing bytes for the JoinSplit. Reading them does not verify the proof.
    pub fn proof(&self) -> &'a [u8] {
        self.proof
    }
    /// The signed Ironwood delta, zero when omitted.
    pub fn value_balance(&self) -> i64 {
        self.balance.into()
    }
    /// Ironwood recovery root.
    pub fn anchor(&self) -> [u8; 32] {
        self.effects[1..33].try_into().expect("checked root")
    }
    fn records(&self) -> &'a [[u8; Pair::LEN]] {
        self.effects[33..].as_chunks::<{ Pair::LEN }>().0
    }

    /// One inline opaque payload per pair, including padding, in tree order.
    pub fn opaque_payloads(&self) -> impl ExactSizeIterator<Item = &'a [u8]> + use<'a> {
        self.records()
            .iter()
            .map(|pair| &pair[Pair::LEN - super::OPAQUE_PAYLOAD_LEN..])
    }

    /// Inputs and encrypted outputs in tree order.
    pub fn pairs(&self) -> impl ExactSizeIterator<Item = Pair> + 'a {
        self.records()
            .iter()
            .map(|b| Pair::decode(b).expect("checked pair"))
    }
}

/// A structurally checked payment or withdrawal. No proofs have been verified.
/// For withdrawals use `closed::Transfer::verify` to check both proofs together.
#[derive(Clone, Copy)]
pub struct RecoveryBundles<'a> {
    withdrawal: Option<Withdrawal<'a>>,
    joinsplit: JoinSplit<'a>,
}

impl Envelope {
    /// Borrows the NU9 recovery bundles after checking their structure and balances.
    /// Returns `None` for envelopes without recovery entries, and an error for those of
    /// [bonsai_joinsplit](crate::transaction::v7::bonsai_joinsplit). Callers must still
    /// check network activation, anchors and nullifiers. Verify standalone payments
    /// with `Transaction::verify` and withdrawals with `closed::Transfer::verify`.
    /// Checking only the Ironwood proof cannot authorize a withdrawal.
    pub fn recovery_bundles(&self) -> Result<Option<RecoveryBundles<'_>>, Error> {
        if !self.effect_bundles().iter().any(|b| b.bundle.is_recovery())
            && !self
                .value_pool_deltas()
                .iter()
                .any(|d| d.bundle.is_recovery())
        {
            return Ok(None);
        }
        RecoveryBundles::parse(self).map(Some)
    }
}

impl<'a> RecoveryBundles<'a> {
    /// Closed pool inputs, absent for a standalone payment.
    pub fn withdrawal(&self) -> Option<Withdrawal<'a>> {
        self.withdrawal
    }
    /// The payment or deposit.
    pub fn joinsplit(&self) -> JoinSplit<'a> {
        self.joinsplit
    }

    // Keep only the validated fixed-width metadata before consuming the
    // envelope. The large JoinSplit effects and both proofs are moved.
    pub(in crate::transaction::v7) fn into_metadata(
        self,
    ) -> (Option<WithdrawalFields>, ZatBalance) {
        (
            self.withdrawal.map(|w| WithdrawalFields {
                source: w.source,
                fields: *w.fields,
                balance: w.balance,
            }),
            self.joinsplit.balance,
        )
    }

    pub(super) fn parse(envelope: &'a Envelope) -> Result<Self, Error> {
        super::check_branch(envelope.header())?;
        let (withdrawal, effects, auth) = match (envelope.effect_bundles(), envelope.auth_bundles())
        {
            ([effects], [auth]) if effects.bundle == IRONWOOD_JOINSPLIT => {
                match envelope.value_pool_deltas() {
                    [] => {}
                    [a, b]
                        if a.bundle == IRONWOOD_JOINSPLIT
                            && b.bundle == BundleId::FEE
                            && Zatoshis::from_nonnegative_i64(a.value.get()).is_ok()
                            && b.value.get() == -a.value.get() => {}
                    _ => return Err(Error::Balance),
                }

                (None, effects, auth)
            }
            ([source, effects], [proof, auth]) if effects.bundle == IRONWOOD_JOINSPLIT => {
                let pool = WithdrawalSource::from_id(source.bundle).ok_or(Error::Bundles)?;
                if proof.data.is_empty() {
                    return Err(Error::MissingProof);
                }
                let withdrawal = withdrawal(envelope, pool, source, &proof.data)?;
                (Some(withdrawal), effects, auth)
            }
            _ => return Err(Error::Bundles),
        };
        // Envelope ordering and variant checks pair each proof with its effect.
        if auth.data.is_empty() {
            return Err(Error::MissingProof);
        }
        if envelope.header().expiry_height > MAX_V7_EXPIRY_HEIGHT {
            return Err(Error::Expiry);
        }
        if !valid_effect_length(effects) || (withdrawal.is_some() && effects.data[0] != 2) {
            return Err(Error::Shape);
        }
        let (records, _) = effects.data[33..].as_chunks::<{ Pair::LEN }>();
        for (i, pair) in records.iter().enumerate() {
            if records[..i].iter().any(|p| p[..32] == pair[..32]) {
                return Err(Error::DuplicateInput);
            }
        }
        Ok(Self {
            withdrawal,
            joinsplit: JoinSplit {
                effects: &effects.data,
                proof: &auth.data,
                balance: ZatBalance::from_i64(envelope.value_pool_delta(BundleType::IRONWOOD))
                    .map_err(|_| Error::Balance)?,
            },
        })
    }
}

pub(in crate::transaction::v7) fn valid_effect_length(effect: &BundleData) -> bool {
    match effect.bundle {
        SAPLING | ORCHARD => effect.data.len() == 96,
        IRONWOOD_JOINSPLIT => {
            matches!(effect.data.first(), Some(&n @ (2 | 5)) if effect.data.len() == 33 + usize::from(n) * Pair::LEN)
        }
        _ => false,
    }
}

fn withdrawal<'a>(
    envelope: &Envelope,
    pool: WithdrawalSource,
    source: &'a BundleData,
    proof: &'a [u8],
) -> Result<Withdrawal<'a>, Error> {
    let [withdraw, deposit, fee] = envelope.value_pool_deltas() else {
        return Err(Error::Balance);
    };
    let balance = withdraw.value.get();
    if withdraw.bundle != source.bundle
        || deposit.bundle != IRONWOOD_JOINSPLIT
        || fee.bundle != BundleId::FEE
        || Zatoshis::from_nonnegative_i64(balance).is_err()
        || deposit.value.get() >= 0
        || fee.value.get() >= 0
        || balance
            .checked_add(deposit.value.get())
            .and_then(|x| x.checked_add(fee.value.get()))
            != Some(0)
    {
        return Err(Error::Balance);
    }
    let (fields, remainder) = source.data.as_chunks::<32>();
    let fields: &[[u8; 32]; 3] = fields.try_into().map_err(|_| Error::Shape)?;
    if !remainder.is_empty() {
        return Err(Error::Shape);
    }
    if fields[1] == fields[2] {
        return Err(Error::DuplicateInput);
    }
    Ok(Withdrawal {
        source: pool,
        fields,
        proof,
        balance: ZatBalance::from_i64(balance).map_err(|_| Error::Balance)?,
    })
}

impl super::super::fields::WithdrawalData {
    fn view(&self, source: WithdrawalSource) -> Withdrawal<'_> {
        Withdrawal {
            source,
            fields: &self.fields,
            proof: &self.proof,
            balance: self.balance,
        }
    }
}

impl<A: crate::transaction::Authorization> crate::transaction::TransactionData<A> {
    /// The selected recovery variants. Ordinary shielded accessors only
    /// return standard bundles. Proof verification is a separate step.
    pub fn recovery_bundles(&self) -> Option<RecoveryBundles<'_>> {
        use crate::transaction::v7::{IronwoodBundle, OrchardBundle, SaplingBundle};
        let IronwoodBundle::JoinSplit(output) = self.ironwood_bundle.as_ref()? else {
            return None;
        };
        let withdrawal = match (&self.sapling_bundle, &self.orchard_bundle) {
            (Some(SaplingBundle::Withdrawal(w)), _) => Some(w.view(WithdrawalSource::Sapling)),
            (_, Some(OrchardBundle::Withdrawal(w))) => Some(w.view(WithdrawalSource::Orchard)),
            _ => None,
        };
        Some(RecoveryBundles {
            withdrawal,
            joinsplit: JoinSplit {
                effects: &output.effects,
                proof: &output.proof,
                balance: output.balance,
            },
        })
    }
}
