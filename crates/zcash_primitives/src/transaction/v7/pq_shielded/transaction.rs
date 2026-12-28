//! Assemble and decode a JoinSplit transaction, including any Orchard spends.
use super::encoding::{PayloadBudget, total};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxVersion,
    txid::{TxIdDigester, to_txid},
    v7::{
        BundleData, BundleId, BundleType, Envelope, Header, IronwoodBundle, MAX_V7_EXPIRY_HEIGHT,
        OrchardBundle, V7Fields,
        ironwood_joinsplit::{EncryptedJoinSplit, Error, IronwoodJoinSplits},
        orchard_key_switch::{OrchardKeySwitch, OrchardSpend},
    },
};
use alloc::vec::Vec;
use orchard::Proof;
use zcash_protocol::{
    TxId,
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};

/// What the Ironwood JoinSplits authorize.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JoinSplitKind {
    /// Spends notes at addresses that commit to a Bonsai key, with a signature that the
    /// proofs check and do not reveal.
    Payment,
    /// Moves a wallet's old notes to such addresses, authorized by a proof that whoever
    /// holds its spending key approved the transaction.
    KeySwitch {
        /// The commitment to the wallet's keys that every proof opens.
        commitment: [u8; 64],
        /// The Orchard notes that it spends. Often none.
        orchard: Vec<OrchardSpend>,
    },
}

/// A transaction without its proofs, which don't change its identifier.
// The bundles inside have no proofs yet, so only `authorize` lets the data out.
#[derive(Clone, Debug)]
pub struct Effects(TransactionData<Authorized>);

/// The proofs of a transaction, and the anchors that they are for.
#[derive(Clone, Debug)]
pub struct Authorization {
    /// The root of the Ironwood recovery tree that every JoinSplit spends from.
    pub anchor: [u8; 32],
    /// The proof of each JoinSplit.
    pub proofs: Vec<Proof>,
    /// What only a key switch has.
    pub key_switch: Option<KeySwitchAuthorization>,
}

/// The rest of a key switch's proofs.
#[derive(Clone, Debug)]
pub struct KeySwitchAuthorization {
    /// The proof that whoever holds the spending key approved the transaction.
    pub proof: Vec<u8>,
    /// The final root of the Orchard recovery tree and the proof of each Orchard spend, if
    /// it has any.
    pub orchard: Option<([u8; 32], Vec<Proof>)>,
}

impl Effects {
    /// Checks the transaction effects and the size of each encoded bundle.
    /// Each JoinSplit contributes its payloads in output order.
    pub fn new(
        header: Header,
        fee: Zatoshis,
        kind: JoinSplitKind,
        encrypted: Vec<EncryptedJoinSplit>,
    ) -> Result<Self, Error> {
        let (commitment, orchard) = match kind {
            JoinSplitKind::Payment => (None, Vec::new()),
            JoinSplitKind::KeySwitch {
                commitment,
                orchard,
            } => (Some(commitment), orchard),
        };
        let joinsplits = IronwoodJoinSplits::from_encrypted(encrypted, commitment)?;
        let orchard = (!orchard.is_empty())
            .then(|| OrchardKeySwitch::new(orchard))
            .transpose()?;
        joinsplits.write_effects(PayloadBudget::new())?;
        if let Some(bundle) = &orchard {
            bundle.write_effects(PayloadBudget::new())?;
        }
        Self::from_bundles(header, fee, orchard, joinsplits)
    }

    /// Checks what relates the bundles to each other and to the rest of the transaction.
    fn from_bundles(
        header: Header,
        fee: Zatoshis,
        orchard: Option<OrchardKeySwitch>,
        joinsplits: IronwoodJoinSplits,
    ) -> Result<Self, Error> {
        if header.consensus_branch_id != u32::from(BranchId::Nu9) {
            return Err(Error::Branch);
        }
        if header.expiry_height > MAX_V7_EXPIRY_HEIGHT {
            return Err(Error::Expiry);
        }
        // Only a key switch spends Orchard notes.
        if orchard.is_some() && joinsplits.commitment().is_none() {
            return Err(Error::Bundles);
        }
        let balances = [
            Some(joinsplits.balance),
            orchard.as_ref().map(|orchard| orchard.balance),
        ];
        if total(balances.into_iter().flatten())? != fee.into() {
            return Err(Error::Balance);
        }
        let mut fields = V7Fields::default();
        fields.value_deltas.fee = -ZatBalance::from(fee);
        Ok(Self(TransactionData {
            version: TxVersion::V7,
            branch: BranchId::Nu9.into(),
            lock_time: 0,
            expiry_height: header.expiry_height.into(),
            transparent_bundle: None,
            sprout_bundle: None,
            sapling_bundle: None,
            orchard_bundle: orchard.map(OrchardBundle::KeySwitch),
            ironwood_bundle: Some(IronwoodBundle::JoinSplit(alloc::boxed::Box::new(
                joinsplits,
            ))),
            v7: Some(fields),
            pq: None,
        }))
    }

    /// The transaction identifier, which the proofs do not change.
    pub fn txid(&self) -> TxId {
        to_txid(self.0.version, self.0.branch, &self.0.digest(TxIdDigester))
    }

    /// Attaches the proofs, checking their number and each bundle's encoded size.
    /// The proofs remain unverified.
    pub fn authorize(mut self, authorization: Authorization) -> Result<Transaction, Error> {
        let (proof, orchard) = match authorization.key_switch {
            None => (None, None),
            Some(key_switch) => (Some(key_switch.proof), key_switch.orchard),
        };
        let Some(IronwoodBundle::JoinSplit(joinsplits)) = &mut self.0.ironwood_bundle else {
            return Err(Error::Bundles);
        };
        joinsplits.authorize(authorization.anchor, authorization.proofs, proof)?;
        joinsplits.write_auth(PayloadBudget::new())?;
        match (&mut self.0.orchard_bundle, orchard) {
            (None, None) => {}
            (Some(OrchardBundle::KeySwitch(spends)), Some((anchor, proofs))) => {
                spends.authorize(anchor, proofs)?;
                spends.write_auth(PayloadBudget::new())?
            }
            _ => return Err(Error::Proofs),
        }
        Ok(self.0.freeze()?)
    }
}

/// The Orchard bundle, if any, and the JoinSplit bundle of a map that has no others.
fn split_bundles(map: &[BundleData]) -> Result<(Option<&BundleData>, &BundleData), Error> {
    match map {
        [joinsplits] if joinsplits.bundle == BundleId::IRONWOOD_JOINSPLIT => Ok((None, joinsplits)),
        [orchard, joinsplits]
            if orchard.bundle == BundleId::ORCHARD_KEY_SWITCH
                && joinsplits.bundle == BundleId::IRONWOOD_JOINSPLIT =>
        {
            Ok((Some(orchard), joinsplits))
        }
        _ => Err(Error::Bundles),
    }
}

/// Reads a transaction that has these bundles and no others.
pub(in crate::transaction::v7) fn read_joinsplit(
    envelope: &Envelope,
) -> Result<Transaction, Error> {
    let (orchard, joinsplits) = split_bundles(envelope.effect_bundles())?;
    let (orchard_auth, joinsplits_auth) = split_bundles(envelope.auth_bundles())?;
    let orchard = match (orchard, orchard_auth) {
        (None, None) => None,
        (Some(effects), Some(auth)) => {
            let mut orchard = effects.decode(OrchardKeySwitch::read_effects)?;
            auth.decode(|reader| orchard.read_auth(reader))?;
            Some(orchard)
        }
        _ => return Err(Error::Proofs),
    };
    let mut joinsplits = joinsplits.decode(IronwoodJoinSplits::read_effects)?;
    joinsplits_auth.decode(|reader| joinsplits.read_auth(reader))?;

    let fee = envelope.value_pool_delta(BundleType::FEE).checked_neg();
    let fee = fee
        .and_then(|fee| Zatoshis::from_nonnegative_i64(fee).ok())
        .ok_or(Error::Balance)?;
    let Effects(data) = Effects::from_bundles(*envelope.header(), fee, orchard, joinsplits)?;
    if data.value_pool_deltas().as_deref() != Some(envelope.value_pool_deltas()) {
        return Err(Error::Balance);
    }
    Ok(data.freeze()?)
}
