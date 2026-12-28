//! Assemble and decode a JoinSplit transaction, including any Orchard spends and
//! transparent bundle.
use super::encoding::{PayloadBudget, total};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxVersion,
    sighash::{SighashError, V7SignatureHashes},
    sighash_v7::SpentOutputs,
    txid::{TxIdDigester, to_txid},
    v7::{
        BundleData, BundleId, BundleType, Envelope, Header, IronwoodBundle, MAX_V7_EXPIRY_HEIGHT,
        OrchardBundle, PqParts, PqTxOut, V7Fields,
        ironwood_joinsplit::{EncryptedJoinSplit, Error, IronwoodJoinSplits},
        orchard_key_switch::{OrchardKeySwitch, OrchardSpend},
        transaction::transparent_bundle,
        transparent::Parts,
    },
};
use alloc::vec::Vec;
use orchard::Proof;
use transparent::{
    address::Script,
    bundle::{self as legacy, TxIn, TxOut},
    sighash::TransparentAuthorizingContext,
};
use zcash_protocol::{
    TxId,
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};

/// What the Ironwood JoinSplits authorize.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JoinSplitKind {
    /// Spends notes with their spending key, or with a signature by the Bonsai key that their
    /// addresses commit to. The proofs check it and do not reveal which it is.
    Payment,
    /// Moves a wallet's old notes to addresses that commit to a Bonsai key, authorized by a
    /// proof that whoever holds its spending key approved the transaction.
    KeySwitch {
        /// The commitment to the wallet's keys that every proof opens.
        commitment: [u8; 64],
        /// The Orchard notes that it spends. Often none.
        orchard: Vec<OrchardSpend>,
    },
}

/// A transaction without its proofs, which don't change its identifier.
// The bundles inside have no proofs or scripts yet, so only `authorize` lets the data out.
#[derive(Clone, Debug)]
pub struct Effects {
    data: TransactionData<Authorized>,
    /// What the transparent inputs spend.
    pub(in crate::transaction::v7) spent: SpentOutputs,
}

/// The transparent bundle of a payment before its inputs are signed, with the coins that
/// they spend. The lock time is 0.
#[derive(Clone, Debug)]
pub struct UnsignedTransparent {
    /// Its inputs have empty scripts.
    pub(super) parts: Parts,
    spent: SpentOutputs,
    /// The value of the coins it spends less that of its outputs.
    delta: ZatBalance,
}

impl UnsignedTransparent {
    /// Value spent less value created across legacy and PQ coins, before fees.
    /// A positive balance funds the payment. A negative one must be covered by the notes.
    pub fn value_balance(&self) -> ZatBalance {
        self.delta
    }

    /// Takes the legacy inputs and outputs, whose authorization has the coins that the inputs
    /// spend, and the post-quantum ones, whose inputs spend `pq_coins` in order.
    pub fn new<A: TransparentAuthorizingContext>(
        bundle: Option<legacy::Bundle<A>>,
        pq: Option<PqParts<A>>,
        pq_coins: &[PqTxOut],
    ) -> Result<Self, Error> {
        let pq_inputs = pq.as_ref().map_or(0, |pq| pq.inputs().len());
        let spent = SpentOutputs::from_context(bundle.as_ref(), pq_inputs, pq_coins)
            .map_err(|_| Error::TransparentInputs)?;
        let created = (bundle.iter())
            .flat_map(|bundle| bundle.vout.iter().map(TxOut::value))
            .chain((pq.iter()).flat_map(|pq| pq.outputs().iter().map(PqTxOut::value)))
            .map(|value| -ZatBalance::from(value));
        let delta = total(spent.values().map(ZatBalance::from).chain(created))?;
        let bundle = bundle.map(|bundle| legacy::Bundle {
            vin: (bundle.vin.iter())
                .map(|input| {
                    TxIn::from_parts(input.prevout().clone(), Script::default(), input.sequence())
                })
                .collect(),
            vout: bundle.vout,
            authorization: legacy::Authorized,
        });
        Ok(Self {
            parts: Parts {
                bundle,
                pq: pq.map(|pq| pq.map_script_sigs(|_| Script::default())),
            },
            spent,
            delta,
        })
    }
}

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
        Self::build(header, fee, kind, encrypted, None)
    }

    /// Checks the effects of a payment with a transparent bundle, as [`Self::new`] does
    /// without one. Sign its inputs over [`Self::signature_hashes`].
    pub fn with_transparent(
        header: Header,
        fee: Zatoshis,
        encrypted: Vec<EncryptedJoinSplit>,
        transparent: UnsignedTransparent,
    ) -> Result<Self, Error> {
        let kind = JoinSplitKind::Payment;
        Self::build(header, fee, kind, encrypted, Some(transparent))
    }

    /// Checks the effects of either.
    fn build(
        header: Header,
        fee: Zatoshis,
        kind: JoinSplitKind,
        encrypted: Vec<EncryptedJoinSplit>,
        transparent: Option<UnsignedTransparent>,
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
        let (transparent, spent) = match transparent {
            None => (None, SpentOutputs::default()),
            Some(UnsignedTransparent {
                parts,
                spent,
                delta,
            }) => (Some((parts, 0, delta)), spent),
        };
        let data = from_bundles(header, fee, transparent, orchard, joinsplits)?;
        Ok(Self { data, spent })
    }

    /// The transaction identifier, which the proofs and scripts do not change.
    pub fn txid(&self) -> TxId {
        let data = &self.data;
        to_txid(data.version, data.branch, &data.digest(TxIdDigester))
    }

    /// What the signatures of the transparent inputs cover.
    pub fn signature_hashes(&self) -> Result<V7SignatureHashes<'_, Authorized>, SighashError> {
        let txid_parts = self.data.digest(TxIdDigester);
        V7SignatureHashes::with_spent_outputs(&self.data, &txid_parts, self.spent.clone())
    }

    /// Attaches the proofs, checking their number and each bundle's encoded size.
    /// The proofs remain unverified.
    pub fn authorize(self, authorization: Authorization) -> Result<Transaction, Error> {
        self.authorize_with_transparent(authorization, Vec::new())
    }

    /// Attaches the proofs, as [`Self::authorize`] does, and the `scriptSig` of each legacy
    /// input and then of each post-quantum one. The scripts remain unverified too.
    pub fn authorize_with_transparent(
        mut self,
        authorization: Authorization,
        script_sigs: Vec<Script>,
    ) -> Result<Transaction, Error> {
        if script_sigs.len() != self.spent.values().count() {
            return Err(Error::TransparentInputs);
        }
        let mut script_sigs = script_sigs.into_iter();
        let mut next = || script_sigs.next().expect("there is one for each input");
        for input in (self.data.transparent_bundle.iter_mut()).flat_map(|bundle| &mut bundle.vin) {
            *input = TxIn::from_parts(input.prevout().clone(), next(), input.sequence());
        }
        self.data.pq = (self.data.pq.take()).map(|pq| pq.map_script_sigs(|_| next()));

        let (proof, orchard) = match authorization.key_switch {
            None => (None, None),
            Some(key_switch) => (Some(key_switch.proof), key_switch.orchard),
        };
        let Some(IronwoodBundle::JoinSplit(joinsplits)) = &mut self.data.ironwood_bundle else {
            return Err(Error::Bundles);
        };
        joinsplits.authorize(authorization.anchor, authorization.proofs, proof)?;
        joinsplits.write_auth(PayloadBudget::new())?;
        match (&mut self.data.orchard_bundle, orchard) {
            (None, None) => {}
            (Some(OrchardBundle::KeySwitch(spends)), Some((anchor, proofs))) => {
                spends.authorize(anchor, proofs)?;
                spends.write_auth(PayloadBudget::new())?
            }
            _ => return Err(Error::Proofs),
        }
        Ok(self.data.freeze()?)
    }
}

/// Checks what relates the bundles to each other and to the rest of the transaction.
/// `transparent` comes with the lock time and the value that leaves it.
fn from_bundles(
    header: Header,
    fee: Zatoshis,
    transparent: Option<(Parts, u32, ZatBalance)>,
    orchard: Option<OrchardKeySwitch>,
    joinsplits: IronwoodJoinSplits,
) -> Result<TransactionData<Authorized>, Error> {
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
    // A key switch moves only a wallet's old notes.
    if transparent.is_some() && joinsplits.commitment().is_some() {
        return Err(Error::Bundles);
    }
    let balances = [
        transparent.as_ref().map(|(_, _, delta)| *delta),
        Some(joinsplits.balance),
        orchard.as_ref().map(|orchard| orchard.balance),
    ];
    if total(balances.into_iter().flatten())? != fee.into() {
        return Err(Error::Balance);
    }
    let mut fields = V7Fields::default();
    fields.value_deltas.fee = -ZatBalance::from(fee);
    let (Parts { bundle, pq }, lock_time, delta) =
        transparent.unwrap_or((Parts::default(), 0, ZatBalance::zero()));
    fields.value_deltas.transparent = delta;
    Ok(TransactionData {
        version: TxVersion::V7,
        branch: BranchId::Nu9.into(),
        lock_time,
        expiry_height: header.expiry_height.into(),
        transparent_bundle: bundle,
        sprout_bundle: None,
        sapling_bundle: None,
        orchard_bundle: orchard.map(OrchardBundle::KeySwitch),
        ironwood_bundle: Some(IronwoodBundle::JoinSplit(alloc::boxed::Box::new(
            joinsplits,
        ))),
        v7: Some(fields),
        pq,
    })
}

/// The transparent and Orchard bundles, if any, and the JoinSplit bundle of a map that has no
/// others.
type Bundles<'a> = (
    Option<&'a BundleData>,
    Option<&'a BundleData>,
    &'a BundleData,
);

/// Splits a map into these bundles.
fn split_bundles(map: &[BundleData]) -> Result<Bundles<'_>, Error> {
    let (transparent, map) = match map {
        [first, rest @ ..] if first.bundle == BundleId::TRANSPARENT => (Some(first), rest),
        _ => (None, map),
    };
    match map {
        [joinsplits] if joinsplits.bundle == BundleId::IRONWOOD_JOINSPLIT => {
            Ok((transparent, None, joinsplits))
        }
        [orchard, joinsplits]
            if orchard.bundle == BundleId::ORCHARD_KEY_SWITCH
                && joinsplits.bundle == BundleId::IRONWOOD_JOINSPLIT =>
        {
            Ok((transparent, Some(orchard), joinsplits))
        }
        _ => Err(Error::Bundles),
    }
}

/// Reads a transaction that has these bundles and no others.
pub(in crate::transaction::v7) fn read_joinsplit(
    envelope: &Envelope,
) -> Result<Transaction, Error> {
    let (transparent, orchard, joinsplits) = split_bundles(envelope.effect_bundles())?;
    let (transparent_auth, orchard_auth, joinsplits_auth) = split_bundles(envelope.auth_bundles())?;
    let transparent = match (transparent, transparent_auth) {
        (None, None) => None,
        (Some(effects), auth) => {
            let (mut parts, lock_time) = transparent_bundle(effects, auth)?;
            // Nodes retain this payment beside their own index of its coins.
            // Keep the lists proportional to their lengths, including short outputs.
            if let Some(bundle) = &mut parts.bundle {
                bundle.vin.shrink_to_fit();
                bundle.vout.shrink_to_fit();
            }
            if let Some(pq) = &mut parts.pq {
                pq.shrink_to_fit();
            }
            let delta = envelope.value_pool_delta(BundleType::TRANSPARENT);
            let delta = ZatBalance::from_i64(delta).map_err(|_| Error::Balance)?;
            Some((parts, lock_time, delta))
        }
        (None, Some(_)) => return Err(Error::Bundles),
    };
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
    let data = from_bundles(*envelope.header(), fee, transparent, orchard, joinsplits)?;
    if data.value_pool_deltas().as_deref() != Some(envelope.value_pool_deltas()) {
        return Err(Error::Balance);
    }
    Ok(data.freeze()?)
}
