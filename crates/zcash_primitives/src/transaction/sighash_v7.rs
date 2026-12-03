//! The sighash variant 0 signature digest of [ZIP 248], and the variant 1 digest of a
//! group of transparent inputs, a proposed extension to it.
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248

use alloc::{borrow::Cow, vec::Vec};

use blake2b_simd::{Hash as Blake2bHash, Params, State};
use corez::io::Write;

use ::transparent::{
    address::Script,
    bundle::Bundle,
    sighash::{SighashType, TransparentAuthorizingContext},
};
use zcash_protocol::{consensus::BranchId, encoding::Array, value::Zatoshis};

use crate::{
    encoding::StateWrite,
    transaction::{
        Authorization, TransactionData, TxDigests,
        sighash::{SighashError, SignableInput},
        txid::to_hash_v7,
        v7::{
            BundleId, BundleVariant, ShieldedBundleType, ShieldedSignature, TransparentSigningMode,
            TransparentSigningModes, write_bundle_id,
        },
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
/// `sighashVariant` of the group variant, a proposed extension to ZIP 248.
const SIGHASH_VARIANT_GROUP: u8 = 1;
/// The fewest inputs a group covers.
const MIN_GROUP_INPUTS: usize = 2;

fn hasher(personal: &[u8; 16]) -> StateWrite {
    StateWrite(Params::new().hash_length(32).personal(personal).to_state())
}

/// The part of the signature digest that every signature of a transaction shares: S.1
/// through S.4.
///
/// Each signature digest continues a copy of the hash state of its sighash variant with
/// the signature's bundle and context, so the transaction-wide digests are computed once
/// per transaction. The variant is the first byte hashed, so each variant has its own
/// state over the same digests.
pub(crate) struct SighashPrefix {
    variant_0: State,
    group: State,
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
        let script_pubkeys = spent.scriptpubkeys_sig_digest();
        let state = |sighash_variant: u8| {
            let mut h = hasher(SIGHASH_V7_PERSONALIZATION);
            h.write_all(&[sighash_variant]).unwrap();
            h.write_all(txid.as_bytes()).unwrap();
            h.write_all(amounts.as_bytes()).unwrap();
            h.write_all(script_pubkeys.as_bytes()).unwrap();
            h.0
        };
        Ok(Self {
            variant_0: state(SIGHASH_VARIANT_0),
            group: state(SIGHASH_VARIANT_GROUP),
        })
    }

    /// Completes the variant 0 digest of a signature in `bundle` with `signature_context`
    /// (S.5-S.7).
    pub(crate) fn digest(&self, bundle: BundleId, signature_context: &[u8]) -> Blake2bHash {
        Self::complete(&self.variant_0, bundle, signature_context)
    }

    /// Completes the digest that authorizes a group of transparent inputs, whose
    /// `signature_context` lists the inputs of the group.
    fn group_digest(&self, signature_context: &[u8]) -> Blake2bHash {
        Self::complete(&self.group, BundleId::TRANSPARENT, signature_context)
    }

    fn complete(state: &State, bundle: BundleId, signature_context: &[u8]) -> Blake2bHash {
        let mut h = StateWrite(state.clone());
        write_bundle_id(&mut h, bundle).unwrap();
        h.write_all(signature_context).unwrap();
        h.finalize()
    }
}

/// Computes the signature digest of a signature in a v7 transaction: the variant 0
/// digest, or for [`SignableInput::V7TransparentGroup`] the digest of a group.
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

/// Prepared signature hashes for one v7 transaction. Preparation reads
/// the previous outputs from its transparent authorizing context once. The caller
/// must supply the actual spent outputs through that context, in input order.
pub struct V7SignatureHashes<'a, A: Authorization> {
    tx: &'a TransactionData<A>,
    spent: Cow<'a, SpentOutputs>,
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

    /// Prepares the signature hashes of `tx` from `spent`, a description of the outputs
    /// that its transparent inputs spend that the caller has already read from its
    /// authorizing context. The context is not read again, so a caller that applies
    /// rules to `spent` and takes digests from the result has both from one read.
    ///
    /// Returns an error if `tx` is not a v7 transaction, or if `spent` does not describe
    /// one output for each transparent input of `tx`.
    #[cfg(feature = "pq")]
    pub(crate) fn with_spent_outputs(
        tx: &'a TransactionData<A>,
        spent: &'a SpentOutputs,
    ) -> Result<Self, SighashError> {
        if tx.version() != super::TxVersion::V7 {
            return Err(SighashError::SignerVersionMismatch);
        }
        let inputs = tx.transparent_bundle.as_ref().map_or(0, |b| b.vin.len());
        if !spent.describes(inputs) {
            return Err(SighashError::SpentOutputMismatch);
        }
        let prefix = SighashPrefix::new(
            tx.consensus_branch_id,
            &tx.digest(super::TxIdDigester),
            spent,
        )?;
        Ok(Self {
            tx,
            spent: Cow::Borrowed(spent),
            prefix,
        })
    }

    fn from_parts(
        tx: &'a TransactionData<A>,
        txid_parts: &TxDigests<Blake2bHash>,
    ) -> Result<Self, SighashError> {
        let spent = SpentOutputs::of(tx)?;
        let prefix = SighashPrefix::new(tx.consensus_branch_id, txid_parts, &spent)?;
        Ok(Self {
            tx,
            spent: Cow::Owned(spent),
            prefix,
        })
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

    /// Computes the digest that the signatures authorizing a group of transparent inputs
    /// sign, using the prepared commitments. Groups are a proposed extension to ZIP 248,
    /// which gives them sighash variant 1.
    ///
    /// `positions` are the positions of all the inputs of the group among the
    /// transparent inputs, the first included. The digest is the ZIP 248 signature
    /// digest with `sighashVariant = 1`, the transparent bundle's type and variant, and
    /// as `signature_context` the number of positions followed by each position, all as
    /// two-byte little-endian integers. It commits to the previous output, value, script
    /// public key and sequence number of every input through the transaction identifier
    /// and the two spent-output digests.
    ///
    /// Returns an error unless:
    ///
    /// - `hash_type` is `SIGHASH_ALL`;
    /// - there are at least two positions, in strictly increasing order: the order is
    ///   part of the message, so a list in another order is rejected, not sorted;
    /// - each is the position of a transparent input of the transaction;
    /// - the positions are exactly a group that the transaction's signing modes declare:
    ///   the mode of each names the first of them as its group's first input, and no
    ///   other input's mode does. A subset or a superset of a group, and a list of
    ///   inputs that sign individually, have no digest.
    ///
    /// This checks the request against the declared signing modes only, not the other
    /// rules on groups. It does not check that the first input has a `scriptSig` and
    /// the others none, or that their sequence numbers are equal. A decoded or frozen
    /// transaction satisfies those, and
    /// [`TransactionData::transparent_input_groups`] checks them for data that was
    /// constructed and not frozen, such as a transaction being signed. It does not
    /// check the rules on the spent outputs either: that the inputs of a group spend
    /// outputs with one script, and that the script is a PQ output. So a digest from
    /// here is not enough to verify a group. A verifier calls
    /// `pq_authorization::verify_pq_authorization`, which applies every rule and
    /// passes each group's
    /// [`positions`](crate::transaction::v7::TransparentInputGroup::positions) here.
    ///
    /// The work is proportional to the number of positions, up to a logarithmic factor
    /// in the number of inputs in groups, so the digests of all the groups of a
    /// transaction take time that is near-linear in its number of inputs.
    pub fn transparent_group_signature_hash(
        &self,
        hash_type: SighashType,
        positions: &[usize],
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        if hash_type != SighashType::ALL {
            return Err(SighashError::UnsupportedHashType(hash_type.encode()));
        }
        if positions.len() < MIN_GROUP_INPUTS || !positions.is_sorted_by(|a, b| a < b) {
            return Err(SighashError::InvalidGroupPositions);
        }
        // The positions increase, so the last is the largest.
        if positions
            .last()
            .is_some_and(|last| *last >= self.spent.amounts.len())
        {
            return Err(SighashError::IndexOutOfRange);
        }
        let first = u16::try_from(positions[0]).map_err(|_| SighashError::IndexOutOfRange)?;
        let declared = TransparentSigningMode::Group { first };
        let signing_modes = self.signing_modes();
        // Every listed input is in the group, and the group has no input that is not
        // listed: the positions are distinct, and as many as the group's inputs.
        if signing_modes.group_size(first) != positions.len()
            || positions
                .iter()
                .any(|position| signing_modes.get(*position) != declared)
        {
            return Err(SighashError::UndeclaredGroup);
        }
        let mut context = Vec::with_capacity((1 + positions.len()) * size_of::<u16>());
        context.extend(index_bytes(positions.len())?);
        for position in positions {
            context.extend(index_bytes(*position)?);
        }
        Ok(super::sighash::SignatureHash(
            self.prefix.group_digest(&context),
        ))
    }

    /// The signing modes of the transaction's transparent inputs.
    fn signing_modes(&self) -> &TransparentSigningModes {
        &self
            .tx
            .v7
            .as_ref()
            .expect("the prepared transaction is a v7 transaction, which has v7 fields")
            .transparent_signing_modes
    }

    /// Computes the digest for a single signer using the prepared commitments.
    ///
    /// The digest follows the signing mode that the transaction declares for the signer,
    /// as ZIP 248 requires: a transparent input in a group has no variant 0 digest, so
    /// [`SignableInput::Transparent`] returns [`SighashError::InputInGroup`] for it.
    ///
    /// That refusal is defence in depth. It reaches only an input whose script requests
    /// a digest, so it does not make a verifier that ignores groups safe: decoding does,
    /// by rejecting groups unless asked to accept them
    /// ([`GroupedAuthorization`](crate::transaction::v7::GroupedAuthorization)).
    pub fn signature_hash(
        &self,
        signable_input: &SignableInput<'_>,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let tx = self.tx;
        let spent: &SpentOutputs = &self.spent;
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
                // The input's sighashInfo selects its digest, so an input in a group has
                // no variant 0 digest. A script that checks no signature never asks, so
                // this does not replace the decoder's rejection of groups.
                if self.signing_modes().get(index) != TransparentSigningMode::Individual {
                    return Err(SighashError::InputInGroup);
                }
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
            SignableInput::V7TransparentGroup {
                hash_type,
                positions,
            } => return self.transparent_group_signature_hash(*hash_type, positions),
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
}

/// The amounts and script public keys of the outputs that a transaction's transparent
/// inputs spend, in input order.
#[derive(Clone, Default)]
pub(crate) struct SpentOutputs {
    amounts: Vec<Zatoshis>,
    script_pubkeys: Vec<Script>,
}

impl SpentOutputs {
    /// Reads the outputs that the inputs of `bundle` spend from its authorizing context,
    /// each list once. Nothing is checked: the caller asks [`Self::describes`] whether
    /// there is one output for each input.
    pub(crate) fn read<TA: TransparentAuthorizingContext>(bundle: &Bundle<TA>) -> Self {
        Self {
            amounts: bundle.authorization.input_amounts(),
            script_pubkeys: bundle.authorization.input_scriptpubkeys(),
        }
    }

    /// Reads the spent outputs from the transaction's authorizing context, which must
    /// describe one output per input.
    pub(crate) fn of<TA: TransparentAuthorizingContext, A: Authorization<TransparentAuth = TA>>(
        tx: &TransactionData<A>,
    ) -> Result<Self, SighashError> {
        let Some(bundle) = &tx.transparent_bundle else {
            return Ok(Self::default());
        };
        let spent = Self::read(bundle);
        if !spent.describes(bundle.vin.len()) {
            return Err(SighashError::SpentOutputMismatch);
        }
        Ok(spent)
    }

    /// Whether this describes one output for each of `inputs` transparent inputs.
    pub(crate) fn describes(&self, inputs: usize) -> bool {
        self.amounts.len() == inputs && self.script_pubkeys.len() == inputs
    }

    /// The values of the spent outputs, in input order.
    #[cfg(feature = "pq")]
    pub(crate) fn amounts(&self) -> &[Zatoshis] {
        &self.amounts
    }

    /// The scripts of the spent outputs, in input order.
    #[cfg(feature = "pq")]
    pub(crate) fn script_pubkeys(&self) -> &[Script] {
        &self.script_pubkeys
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

/// Encodes a signature's position in its bundle, or a count of positions, as the
/// two-byte little-endian integer of its context.
fn index_bytes(index: usize) -> Result<[u8; 2], SighashError> {
    u16::try_from(index)
        .map(u16::to_le_bytes)
        .map_err(|_| SighashError::IndexOutOfRange)
}

/// The digests that the signatures of one Sapling, Orchard, or Ironwood bundle of a v7
/// transaction sign: one per spend authorization signature, and one for the binding
/// signature.
///
/// Obtain these digests from [`V7SignatureHashes::shielded_sighashes`] and pass them
/// to the corresponding bundle's builder or batch validator, which accept them only for
/// a bundle with as many spends or actions as these digests describe. The Orchard
/// conversion preserves the pool for Orchard and Ironwood digests.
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
}

impl From<V7ShieldedSighashes> for sapling::bundle::SignatureDigests {
    fn from(sighashes: V7ShieldedSighashes) -> Self {
        Self::per_signature(sighashes.spend_auth, sighashes.binding)
    }
}

impl From<&V7ShieldedSighashes> for sapling::bundle::SignatureDigests {
    fn from(sighashes: &V7ShieldedSighashes) -> Self {
        sighashes.clone().into()
    }
}

impl From<V7ShieldedSighashes> for orchard::bundle::SignatureDigests {
    fn from(sighashes: V7ShieldedSighashes) -> Self {
        let pool = match sighashes.bundle_type {
            ShieldedBundleType::Orchard => orchard::ValuePool::Orchard,
            ShieldedBundleType::Ironwood => orchard::ValuePool::Ironwood,
            ShieldedBundleType::Sapling => {
                return Self::per_signature(sighashes.spend_auth, sighashes.binding);
            }
        };
        Self::per_signature_for_pool(pool, sighashes.spend_auth, sighashes.binding)
    }
}

impl From<&V7ShieldedSighashes> for orchard::bundle::SignatureDigests {
    fn from(sighashes: &V7ShieldedSighashes) -> Self {
        sighashes.clone().into()
    }
}

#[cfg(all(test, feature = "pq"))]
mod tests {
    use alloc::vec::Vec;

    use ::transparent::{
        address::Script,
        bundle::{Bundle, OutPoint, TxIn},
        sighash::TransparentAuthorizingContext,
    };
    use zcash_protocol::{
        consensus::BranchId,
        value::{ZatBalance, Zatoshis},
    };

    use super::{SpentOutputs, V7SignatureHashes};
    use crate::transaction::{
        Authorization, TransactionData, TxVersion, sighash::SighashError, v7::V7Fields,
    };

    const INPUTS: u32 = 2;

    /// A context that describes one 100-zatoshi output with an empty script for each
    /// input.
    #[derive(Debug)]
    struct SpendsHundreds;

    impl ::transparent::bundle::Authorization for SpendsHundreds {
        type ScriptSig = Script;
    }

    impl TransparentAuthorizingContext for SpendsHundreds {
        fn input_amounts(&self) -> Vec<Zatoshis> {
            (0..INPUTS).map(|_| Zatoshis::const_from_u64(100)).collect()
        }

        fn input_scriptpubkeys(&self) -> Vec<Script> {
            (0..INPUTS).map(|_| Script::default()).collect()
        }
    }

    struct Unauthorized;

    impl Authorization for Unauthorized {
        type TransparentAuth = SpendsHundreds;
        type SaplingAuth = ::sapling::bundle::Authorized;
        type OrchardAuth = ::orchard::bundle::Authorized;
    }

    /// A bundle of [`INPUTS`] inputs and no output.
    fn bundle() -> Bundle<SpendsHundreds> {
        Bundle {
            vin: (0..INPUTS)
                .map(|index| TxIn::from_parts(OutPoint::new([7; 32], index), Script::default(), 0))
                .collect(),
            vout: Vec::new(),
            authorization: SpendsHundreds,
        }
    }

    /// A v7 transaction that spends the bundle and pays all of it as the fee.
    fn v7() -> TransactionData<Unauthorized> {
        let released = i64::from(INPUTS) * 100;
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::const_from_i64(released);
        fields.value_deltas.fee = ZatBalance::const_from_i64(-released);
        TransactionData::from_parts_v7(
            BranchId::Nu7_1,
            0,
            100u32.into(),
            Some(bundle()),
            None,
            None,
            None,
            fields,
        )
        .expect("a transparent-only transaction with a matching delta meets the v7 rules")
    }

    /// Why hashes cannot be prepared for `tx` from `spent`, if they cannot.
    fn refusal(tx: &TransactionData<Unauthorized>, spent: &SpentOutputs) -> Option<SighashError> {
        V7SignatureHashes::with_spent_outputs(tx, spent).err()
    }

    #[test]
    fn hashes_are_prepared_from_spent_outputs_for_a_v7_transaction_only() {
        let spent = SpentOutputs::read(&bundle());
        assert_eq!(refusal(&v7(), &spent), None);

        let v5: TransactionData<Unauthorized> = TransactionData::from_parts(
            TxVersion::V5,
            BranchId::Nu5,
            0,
            100u32.into(),
            Some(bundle()),
            None,
            None,
            None,
        );
        assert_eq!(
            refusal(&v5, &spent),
            Some(SighashError::SignerVersionMismatch)
        );
    }

    #[test]
    fn hashes_are_not_prepared_from_spent_outputs_that_are_not_one_for_each_input() {
        type Change = fn(&mut SpentOutputs);
        let changes: [Change; 4] = [
            |spent| spent.amounts.truncate(1),
            |spent| spent.script_pubkeys.truncate(1),
            |spent| spent.amounts.push(Zatoshis::const_from_u64(100)),
            |spent| *spent = SpentOutputs::default(),
        ];
        for (case, change) in changes.into_iter().enumerate() {
            let mut spent = SpentOutputs::read(&bundle());
            change(&mut spent);
            assert_eq!(
                refusal(&v7(), &spent),
                Some(SighashError::SpentOutputMismatch),
                "change {case}"
            );
        }
    }
}
