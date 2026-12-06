//! The sighash variant 0 signature digest of [ZIP 248].
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248

use alloc::vec::Vec;

use blake2b_simd::{Hash as Blake2bHash, Params, State};
use corez::io::Write;

use ::transparent::{
    address::Script,
    sighash::{SighashType, TransparentAuthorizingContext},
};
use zcash_protocol::{consensus::BranchId, encoding::Array, value::Zatoshis};

use crate::{
    encoding::StateWrite,
    transaction::{
        Authorization, TransactionData, TxDigests,
        sighash::{SighashError, SignableInput},
        txid::to_hash_v7,
        v7::{BundleId, BundleVariant, ShieldedBundleType, ShieldedSignature, write_bundle_id},
    },
};

/// `signature_digest` personalization.
const SIGHASH_V7_PERSONALIZATION: &[u8; 16] = b"ZcashSigHash_v7_";
/// S.3 `amounts_sig_digest`.
const AMOUNTS_PERSONALIZATION: &[u8; 16] = b"ZTxTrAmountsHash";
/// S.4 `scriptpubkeys_sig_digest`.
const SCRIPTS_PERSONALIZATION: &[u8; 16] = b"ZTxTrScriptsHash";
/// `sighashVariant` of the only variant ZIP 248 defines.
const SIGHASH_VARIANT_0: u8 = 0;
/// The digest of the outputs that a transaction's post-quantum inputs spend, which each
/// PQ signature's context commits to.
const PQ_SPENT_OUTPUTS_PERSONALIZATION: &[u8; 16] = b"ZTxPqSpentOutHsh";
/// The tag that begins a post-quantum input's signature context. PQ and legacy inputs
/// sign in the same bundle, the transparent bundle (0, 0), so the tag keeps their
/// contexts apart: a legacy input's context begins with its previous output's txid.
const PQ_SIGNATURE_CONTEXT_TAG: &[u8; 16] = b"ZTxPqSigContext_";

fn hasher(personal: &[u8; 16]) -> StateWrite {
    StateWrite(Params::new().hash_length(32).personal(personal).to_state())
}

/// The part of the variant 0 signature digest that every signature of a transaction
/// shares: S.1 through S.4.
///
/// Each signature digest continues a copy of this hash state with the signature's bundle
/// and context, so the transaction-wide digests are computed once per transaction.
#[derive(Clone, Debug)]
pub(crate) struct SighashPrefix {
    individual: State,
    grouped: State,
}

#[cfg(all(
    test,
    feature = "std",
    feature = "circuits",
    feature = "transparent-inputs"
))]
std::thread_local! {
    pub(super) static PREFIXES_COMPUTED: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

impl SighashPrefix {
    pub(crate) fn new(
        consensus_branch_id: BranchId,
        txid_parts: &TxDigests<Blake2bHash>,
        spent: &SpentOutputs,
    ) -> Result<Self, SighashError> {
        #[cfg(all(
            test,
            feature = "std",
            feature = "circuits",
            feature = "transparent-inputs"
        ))]
        PREFIXES_COMPUTED.with(|count| count.set(count.get() + 1));
        let txid =
            to_hash_v7(consensus_branch_id, txid_parts).ok_or(SighashError::MissingV7Digests)?;
        let amounts = spent.amounts_sig_digest();
        let scripts = spent.scriptpubkeys_sig_digest();
        let prefix = |variant| {
            let mut h = hasher(SIGHASH_V7_PERSONALIZATION);
            h.write_all(&[variant]).unwrap();
            h.write_all(txid.as_bytes()).unwrap();
            h.write_all(amounts.as_bytes()).unwrap();
            h.write_all(scripts.as_bytes()).unwrap();
            h.0
        };
        Ok(Self {
            individual: prefix(SIGHASH_VARIANT_0),
            grouped: prefix(super::v7::pq::GROUP_VARIANT),
        })
    }

    /// Completes the digest of a signature in `bundle` with `signature_context` (S.5-S.7).
    pub(crate) fn digest(&self, bundle: BundleId, signature_context: &[u8]) -> Blake2bHash {
        let mut h = StateWrite(self.individual.clone());
        write_bundle_id(&mut h, bundle).unwrap();
        h.write_all(signature_context).unwrap();
        h.finalize()
    }

    /// Variant 1 commits to all spent coins and the exact ordered PQ input
    /// positions. The txid already commits to every outpoint and sequence.
    pub(crate) fn group_digest(
        &self,
        spent: &Blake2bHash,
        positions: &[usize],
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let mut h = StateWrite(self.grouped.clone());
        write_bundle_id(&mut h, BundleId::TRANSPARENT).unwrap();
        h.write_all(b"ZTxPqGroupContext").unwrap();
        h.write_all(spent.as_bytes()).unwrap();
        zcash_protocol::encoding::CompactSize::write(&mut h, positions.len()).unwrap();
        for &position in positions {
            h.write_all(&index_bytes(position)?).unwrap();
        }
        Ok(super::sighash::SignatureHash(h.finalize()))
    }

    /// Completes the digest that the signatures of the post-quantum input at `index`
    /// sign, which spends `spent_output` through `prevout` with sequence number
    /// `sequence`. `spent_outputs_digest` is [`pq_spent_outputs_digest`] of the outputs
    /// that all of the transaction's PQ inputs spend. The digest is in the transparent
    /// bundle, and its context begins with the PQ signature context tag.
    ///
    /// The work is proportional to this one input, so a verifier that keeps the prefix
    /// and the spent outputs digest checks every input of a transaction in linear time.
    pub(crate) fn pq_digest(
        &self,
        spent_outputs_digest: &Blake2bHash,
        prevout: &::transparent::bundle::OutPoint,
        spent_output: &super::v7::PqTxOut,
        sequence: u32,
        index: usize,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let mut context = Vec::new();
        context.write_all(PQ_SIGNATURE_CONTEXT_TAG).unwrap();
        context.write_all(spent_outputs_digest.as_bytes()).unwrap();
        prevout.write(&mut context).unwrap();
        spent_output.write(&mut context).unwrap();
        context.write_all(&sequence.to_le_bytes()).unwrap();
        context.write_all(&index_bytes(index)?).unwrap();
        Ok(super::sighash::SignatureHash(
            self.digest(BundleId::TRANSPARENT, &context),
        ))
    }
}

/// The digest of the outputs that a transaction's post-quantum inputs spend, one per
/// input in input order, which every PQ signature's context commits to first.
pub(crate) fn pq_spent_outputs_digest(spent_outputs: &[super::v7::PqTxOut]) -> Blake2bHash {
    let mut h = hasher(PQ_SPENT_OUTPUTS_PERSONALIZATION);
    for output in spent_outputs {
        output.write(&mut h).unwrap();
    }
    h.finalize()
}

/// Computes the variant 0 signature digest of a signature in a v7 transaction.
///
/// Every signature commits to the transaction identifier, to the amounts and script
/// public keys of all transparent inputs, to the bundle that contains it, and to its
/// position in that bundle.
pub(crate) fn v7_signature_hash<
    TA: TransparentAuthorizingContext,
    A: Authorization<TransparentAuth = TA>,
>(
    tx: &TransactionData<A>,
    signable_input: &SignableInput<'_>,
    txid_parts: &TxDigests<Blake2bHash>,
) -> Result<super::sighash::SignatureHash, SighashError> {
    V7SignatureHashes::from_parts(tx, txid_parts)?.signature_hash(signable_input)
}

/// Prepared variant-0 signature hashes for one v7 transaction. Preparation reads
/// the previous outputs from its transparent authorizing context once. The caller
/// must supply the actual spent outputs through that context, in input order.
pub struct V7SignatureHashes<'a, A: Authorization> {
    tx: &'a TransactionData<A>,
    spent: SpentOutputs,
    prefix: SighashPrefix,
}

impl<'a, A: Authorization> V7SignatureHashes<'a, A>
where
    A::TransparentAuth: TransparentAuthorizingContext,
{
    /// Computes the transaction ID and the two spent-output commitments once.
    pub fn new(tx: &'a TransactionData<A>) -> Result<Self, SighashError> {
        if tx.version() != super::TxVersion::V7 {
            return Err(SighashError::SignerVersionMismatch);
        }
        Self::from_parts(tx, &tx.digest(super::TxIdDigester))
    }

    fn from_parts(
        tx: &'a TransactionData<A>,
        txid_parts: &TxDigests<Blake2bHash>,
    ) -> Result<Self, SighashError> {
        let spent = SpentOutputs::of(tx)?;
        Self::with_spent_outputs(tx, txid_parts, spent)
    }
}

impl<'a, A: Authorization> V7SignatureHashes<'a, A> {
    /// Prepares the signature digests of `tx` from the outputs its transparent inputs
    /// spend, `spent`, which a verifier supplies from its set of unspent outputs instead
    /// of the transaction's authorization.
    pub(super) fn with_spent_outputs(
        tx: &'a TransactionData<A>,
        txid_parts: &TxDigests<Blake2bHash>,
        spent: SpentOutputs,
    ) -> Result<Self, SighashError> {
        let prefix = SighashPrefix::new(tx.consensus_branch_id, txid_parts, &spent)?;
        Ok(Self { tx, spent, prefix })
    }

    /// Collects the spend authorization and binding digests of one shielded bundle.
    /// Reuse this prepared transaction to request the digests for each pool.
    ///
    /// Returns an error if the pool is absent or a spend index exceeds two bytes.
    pub fn shielded_sighashes(
        &self,
        bundle_type: ShieldedBundleType,
    ) -> Result<V7ShieldedSighashes, SighashError> {
        let count = shielded_signature_count(self.tx, bundle_type)?;
        let digest = |signature| {
            self.signature_hash(&SignableInput::V7Shielded {
                bundle_type,
                signature,
            })
            .map(|digest| *digest.as_ref())
        };
        Ok(V7ShieldedSighashes {
            bundle_type,
            spend_auth: (0..count)
                .map(|index| digest(ShieldedSignature::SpendAuth { index }))
                .collect::<Result<_, _>>()?,
            binding: digest(ShieldedSignature::Binding)?,
        })
    }

    /// Computes the digest for a single signer using the prepared commitments.
    pub fn signature_hash(
        &self,
        signable_input: &SignableInput<'_>,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let tx = self.tx;
        let spent = &self.spent;
        let (bundle, context) = match signable_input {
            SignableInput::Shielded => return Err(SighashError::SignerVersionMismatch),
            SignableInput::Transparent(input) => {
                // Variant 0 replaces the transparent sighash types: a signature verified
                // with it must use SIGHASH_ALL.
                if *input.hash_type() != SighashType::ALL {
                    return Err(SighashError::UnsupportedHashType(
                        input.hash_type().encode(),
                    ));
                }
                let index = *input.index();
                // The signer's description of the spent output must agree with the one that
                // every signature commits to through S.3 and S.4.
                if spent.amounts.get(index) != Some(input.value())
                    || spent.script_pubkeys.get(index) != Some(*input.script_pubkey())
                {
                    return Err(SighashError::SpentOutputMismatch);
                }
                (
                    BundleId::TRANSPARENT,
                    transparent_context(tx, spent, index)?,
                )
            }
            SignableInput::V7Shielded {
                bundle_type,
                signature,
            } => {
                let count = shielded_signature_count(tx, *bundle_type)?;
                (
                    BundleId::new((*bundle_type).into(), BundleVariant::V0),
                    shielded_context(*signature, count)?,
                )
            }
        };
        Ok(super::sighash::SignatureHash(
            self.prefix.digest(bundle, &context),
        ))
    }

    /// Computes the digest that the signatures of the post-quantum input at `index` sign.
    ///
    /// `spent_outputs` are the PQ outputs that the transaction's PQ inputs spend, one per
    /// input in input order. The digest continues the shared prefix, which commits to the
    /// transaction identifier (so to every PQ input and output) and to the outputs the
    /// legacy transparent inputs spend, with the transparent bundle's identifier (0, 0)
    /// and this context:
    ///
    /// - the 16-byte tag `ZTxPqSigContext_`;
    /// - a digest of every PQ spent output's value, format, scheme and commitment;
    /// - the input's previous output, and its spent output's value, format, scheme and
    ///   commitment;
    /// - the input's sequence number and its two-byte position among the PQ inputs.
    ///
    /// The tag keeps this context apart from a legacy transparent input's, which begins
    /// with its previous output, so a signature for one cannot verify as the other. Only
    /// `SIGHASH_ALL` exists for PQ signatures, so the digest takes no hash type.
    ///
    /// Legacy transparent and shielded signatures do not commit to the values of the PQ
    /// coins spent, only to their outpoints through the transaction identifier. They need
    /// not: the identifier commits to every value pool delta, the transparent delta and
    /// the fee among them, so a signer knows exactly what the transaction moves and pays
    /// whatever the PQ coins hold, and a validator rejects the transaction unless the
    /// transparent delta is the value balance of the coins actually spent.
    ///
    /// Returns [`SighashError::IndexOutOfRange`] if the transaction has no PQ input at
    /// `index`, and [`SighashError::SpentOutputMismatch`] if `spent_outputs` does not have
    /// one output per PQ input.
    pub fn pq_signature_hash(
        &self,
        index: usize,
        spent_outputs: &[super::v7::PqTxOut],
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        // Checked before `PqSpentOutputs::new` hashes every spent output.
        let input = self.pq_input(index, spent_outputs.len())?;
        let spent = PqSpentOutputs::new(spent_outputs);
        if let Some(first) = input.group_first() {
            let parts = self.tx.pq_parts().ok_or(SighashError::IndexOutOfRange)?;
            let groups = super::pq::groups::members(
                parts
                    .inputs()
                    .iter()
                    .map(|i| (i.group_first(), i.sequence(), None)),
            )
            .map_err(|_| SighashError::IndexOutOfRange)?;
            super::pq::groups::check_coins(&groups, spent_outputs)
                .map_err(|_| SighashError::SpentOutputMismatch)?;
            self.prefix
                .group_digest(&spent.digest, &groups[usize::from(first)])
        } else {
            self.pq_signature_hash_with(index, &spent)
        }
    }

    #[cfg(any(feature = "pczt", feature = "circuits"))]
    pub(crate) fn pq_authorization_hash(
        &self,
        index: usize,
        positions: &[usize],
        spent: &PqSpentOutputs<'_>,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        if positions.is_empty() {
            self.pq_signature_hash_with(index, spent)
        } else {
            self.prefix.group_digest(&spent.digest, positions)
        }
    }

    /// Computes the digest of [`Self::pq_signature_hash`] from `spent`, whose digest of
    /// every PQ spent output is computed once. A caller that computes the digests of
    /// several PQ inputs of one transaction reuses `spent`, so each digest takes time
    /// proportional to its own input.
    pub(crate) fn pq_signature_hash_with(
        &self,
        index: usize,
        spent: &PqSpentOutputs<'_>,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let input = self.pq_input(index, spent.outputs.len())?;
        self.prefix.pq_digest(
            &spent.digest,
            input.prevout(),
            &spent.outputs[index],
            input.sequence(),
            index,
        )
    }

    /// Returns the PQ input at `index`, or the errors [`Self::pq_signature_hash`]
    /// documents if there is none or the transaction does not have `spent_outputs` PQ
    /// inputs.
    fn pq_input(
        &self,
        index: usize,
        spent_outputs: usize,
    ) -> Result<&'a super::v7::PqTxIn<A::TransparentAuth>, SighashError> {
        let bundle = self.tx.pq.as_ref().ok_or(SighashError::IndexOutOfRange)?;
        let input = bundle
            .inputs()
            .get(index)
            .ok_or(SighashError::IndexOutOfRange)?;
        if spent_outputs != bundle.inputs().len() {
            return Err(SighashError::SpentOutputMismatch);
        }
        Ok(input)
    }
}

/// The PQ outputs that a transaction's PQ inputs spend, one per input in input order,
/// with their [`pq_spent_outputs_digest`], which every PQ signature's context commits
/// to.
pub(crate) struct PqSpentOutputs<'a> {
    outputs: &'a [super::v7::PqTxOut],
    digest: Blake2bHash,
}

impl<'a> PqSpentOutputs<'a> {
    /// Computes the digest of `outputs`.
    pub(crate) fn new(outputs: &'a [super::v7::PqTxOut]) -> Self {
        Self {
            outputs,
            digest: pq_spent_outputs_digest(outputs),
        }
    }
}

/// The amounts and script public keys of the outputs that a transaction's transparent
/// inputs spend, in input order.
pub(crate) struct SpentOutputs {
    amounts: Vec<Zatoshis>,
    script_pubkeys: Vec<Script>,
}

impl SpentOutputs {
    /// Reads the spent outputs from the transaction's authorizing context, which must
    /// describe one output per input.
    pub(crate) fn of<TA: TransparentAuthorizingContext, A: Authorization<TransparentAuth = TA>>(
        tx: &TransactionData<A>,
    ) -> Result<Self, SighashError> {
        let Some(bundle) = &tx.transparent_bundle else {
            return Ok(Self {
                amounts: Vec::new(),
                script_pubkeys: Vec::new(),
            });
        };
        Self::from_context(bundle.vin.len(), &bundle.authorization)
    }

    /// The amounts and script public keys that `context` gives for `count` transparent
    /// inputs, or [`SighashError::SpentOutputMismatch`] if it does not give one of each
    /// per input.
    pub(super) fn from_context(
        count: usize,
        context: &impl TransparentAuthorizingContext,
    ) -> Result<Self, SighashError> {
        let amounts = context.input_amounts();
        let script_pubkeys = context.input_scriptpubkeys();
        if amounts.len() != count || script_pubkeys.len() != count {
            return Err(SighashError::SpentOutputMismatch);
        }
        Ok(Self {
            amounts,
            script_pubkeys,
        })
    }

    /// S.3: the amounts of the coins spent by all transparent inputs.
    fn amounts_sig_digest(&self) -> Blake2bHash {
        let mut h = hasher(AMOUNTS_PERSONALIZATION);
        Array::write(&mut h, &self.amounts, |w, amount| {
            w.write_all(&amount.to_i64_le_bytes())
        })
        .unwrap();
        h.finalize()
    }

    /// S.4: the script public keys of the coins spent by all transparent inputs.
    fn scriptpubkeys_sig_digest(&self) -> Blake2bHash {
        let mut h = hasher(SCRIPTS_PERSONALIZATION);
        Array::write(&mut h, &self.script_pubkeys, |w, script| script.write(w)).unwrap();
        h.finalize()
    }
}

/// The number of spend authorization signatures of a v7 shielded bundle.
pub(crate) fn shielded_signature_count<A: Authorization>(
    tx: &TransactionData<A>,
    bundle_type: ShieldedBundleType,
) -> Result<usize, SighashError> {
    match bundle_type {
        ShieldedBundleType::Sapling => tx
            .sapling_bundle
            .as_ref()
            .map(|b| b.shielded_spends().len()),
        ShieldedBundleType::Orchard => tx.orchard_bundle.as_ref().map(|b| b.actions().len()),
        ShieldedBundleType::Ironwood => tx.ironwood_bundle.as_ref().map(|b| b.actions().len()),
    }
    .ok_or(SighashError::MissingBundle(bundle_type))
}

/// S.7 for a shielded signature: the spend's two-byte position, or nothing for the
/// binding signature.
pub(crate) fn shielded_context(
    signature: ShieldedSignature,
    count: usize,
) -> Result<Vec<u8>, SighashError> {
    match signature {
        ShieldedSignature::Binding => Ok(Vec::new()),
        ShieldedSignature::SpendAuth { index } if index < count => Ok(index_bytes(index)?.to_vec()),
        ShieldedSignature::SpendAuth { .. } => Err(SighashError::IndexOutOfRange),
    }
}

/// S.7 for a transparent input: its previous output, value, script public key, sequence
/// number, and position.
fn transparent_context<A: Authorization>(
    tx: &TransactionData<A>,
    spent: &SpentOutputs,
    index: usize,
) -> Result<Vec<u8>, SighashError> {
    let txin = tx
        .transparent_bundle
        .as_ref()
        .and_then(|b| b.vin.get(index))
        .ok_or(SighashError::IndexOutOfRange)?;

    let mut context = Vec::new();
    txin.prevout().write(&mut context).unwrap();
    context
        .write_all(&spent.amounts[index].to_i64_le_bytes())
        .unwrap();
    spent.script_pubkeys[index].write(&mut context).unwrap();
    context.write_all(&txin.sequence().to_le_bytes()).unwrap();
    context.write_all(&index_bytes(index)?).unwrap();
    Ok(context)
}

/// Encodes a signature's position in its bundle as the two-byte little-endian integer
/// of its context.
fn index_bytes(index: usize) -> Result<[u8; 2], SighashError> {
    u16::try_from(index)
        .map(u16::to_le_bytes)
        .map_err(|_| SighashError::IndexOutOfRange)
}

/// The digests that the signatures of one Sapling, Orchard, or Ironwood bundle of a v7
/// transaction sign: one per spend authorization signature, and one for the binding
/// signature.
///
/// Obtain these digests from [`V7SignatureHashes::shielded_sighashes`], and convert them
/// with [`Self::into_sapling_digests`] or [`Self::into_orchard_digests`] for the bundle's
/// PCZT roles, builder, or batch validator. Those accept them only for a bundle with as
/// many spends or actions as these digests describe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7ShieldedSighashes {
    bundle_type: ShieldedBundleType,
    spend_auth: Vec<[u8; 32]>,
    binding: [u8; 32],
}

impl V7ShieldedSighashes {
    /// Returns the digest that each spend authorization signature signs, in the order of
    /// the bundle's spends (Sapling) or actions (Orchard and Ironwood).
    pub fn spend_auth(&self) -> &[[u8; 32]] {
        &self.spend_auth
    }

    /// Returns the digest that the binding signature signs.
    pub fn binding(&self) -> [u8; 32] {
        self.binding
    }

    /// Returns these digests for the Sapling bundle.
    ///
    /// Returns [`SighashError::IncompatibleShieldedPool`] if they are the digests of the
    /// Orchard or Ironwood bundle.
    pub fn into_sapling_digests(self) -> Result<sapling::bundle::SignatureDigests, SighashError> {
        self.expect_bundle(ShieldedBundleType::Sapling)?;
        Ok(sapling::bundle::SignatureDigests::per_signature(
            self.spend_auth,
            self.binding,
        ))
    }

    /// Returns these digests for the bundle of `pool`, the Orchard or Ironwood bundle.
    ///
    /// The result carries `pool`, so the bundle of the other pool refuses it.
    ///
    /// Returns [`SighashError::IncompatibleShieldedPool`] if they are the digests of
    /// another bundle.
    pub fn into_orchard_digests(
        self,
        pool: orchard::ValuePool,
    ) -> Result<orchard::bundle::SignatureDigests, SighashError> {
        self.expect_bundle(pool.into())?;
        Ok(orchard::bundle::SignatureDigests::per_signature_for_pool(
            pool,
            self.spend_auth,
            self.binding,
        ))
    }

    fn expect_bundle(&self, expected: ShieldedBundleType) -> Result<(), SighashError> {
        if self.bundle_type == expected {
            Ok(())
        } else {
            Err(SighashError::IncompatibleShieldedPool {
                expected,
                actual: self.bundle_type,
            })
        }
    }
}
