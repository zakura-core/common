//! The sighash variant 0 signature digest of [ZIP 248], and the variant 1 digest that
//! the post-quantum inputs of a transaction sign when they share one authorization.
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248

use alloc::vec::Vec;

use blake2b_simd::{Hash as Blake2bHash, Params, State};
use corez::io::Write;

use ::transparent::{
    address::Script,
    sighash::{SighashType, TransparentAuthorizingContext},
};
use zcash_protocol::{encoding::Array, value::Zatoshis};

use crate::{
    encoding::StateWrite,
    transaction::{
        Authorization, TransactionData, TxDigests,
        sighash::{SighashError, SignableInput},
        txid::to_hash_v7,
        v7::{
            BundleId, BundleVariant, PqSighashVariant, PqTxOut, ShieldedBundleType,
            ShieldedSignature, write_bundle_id,
        },
    },
};

/// `signature_digest` personalization.
const SIGHASH_V7_PERSONALIZATION: &[u8; 16] = b"ZcashSigHash_v7_";
/// S.3 `amounts_sig_digest`.
const AMOUNTS_PERSONALIZATION: &[u8; 16] = b"ZTxTrAmountsHash";
/// S.4 `scriptpubkeys_sig_digest`.
const SCRIPTS_PERSONALIZATION: &[u8; 16] = b"ZTxTrScriptsHash";
/// S.4b `pq_spent_outputs_digest`.
const PQ_SPENT_OUTPUTS_PERSONALIZATION: &[u8; 16] = b"ZTxPqSpentOutHsh";
/// `sighashVariant` of the variant ZIP 248 defines.
const SIGHASH_VARIANT_0: u8 = 0;
/// The tag that begins a post-quantum input's signature context. PQ and legacy inputs
/// sign in the same bundle, the transparent bundle (0, 0), so the tag keeps their
/// contexts apart: a legacy input's context begins with its previous output's txid.
const PQ_SIGNATURE_CONTEXT_TAG: &[u8; 16] = b"ZTxPqSigContext_";

fn hasher(personal: &[u8; 16]) -> StateWrite {
    StateWrite(Params::new().hash_length(32).personal(personal).to_state())
}

/// The prefix common to all variant 0 signatures in a transaction, S.1 through S.4b.
///
/// S.4b, `pq_spent_outputs_digest`, extends ZIP 248's variant 0 digest for the
/// post-quantum (PQ) inputs of the transparent bundle. It sits between S.4 and S.5, so
/// every variant 0 signature commits to it: legacy transparent, PQ, Sapling, Orchard and
/// Ironwood. Its definition is in [`SpentOutputs::pq_spent_outputs_digest`].
///
/// No part of the prefix depends on a hash type. Under `SIGHASH_ANYONECANPAY`, ZIP 244
/// hashes no coins into `amounts_sig_digest` and `scriptpubkeys_sig_digest` (its S.2c and
/// S.2d), but variant 0 admits only `SIGHASH_ALL`:
/// [`V7SignatureHashes::signature_hash`] refuses any other hash type for a legacy input,
/// PQ signatures use this mode implicitly, and a shielded
/// signature has none. So every variant 0 digest commits to the coins of every input,
/// through S.3, S.4 and S.4b.
///
/// Each variant 0 digest continues a copy of this hash state with the signature's
/// bundle and context, so the transaction-wide digests are computed once.
///
/// For a transaction whose PQ inputs share one authorization, it also holds the one
/// digest that all of their signatures sign; see [`SighashPrefix::shared_digest`].
#[derive(Clone, Debug)]
pub(crate) struct SighashPrefix {
    /// The variant 0 hash state after S.4b.
    state: State,
    /// The variant 1 digest, for a transaction whose PQ inputs share one authorization.
    shared: Option<Blake2bHash>,
}

/// The sighash variant that the PQ inputs of `tx` select; individual without PQ inputs.
pub(crate) fn pq_sighash_variant<A: Authorization>(tx: &TransactionData<A>) -> PqSighashVariant {
    tx.pq
        .as_ref()
        .map_or(PqSighashVariant::Individual, |parts| {
            parts.sighash_variant()
        })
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
    /// Computes the variant 0 prefix of a transaction whose PQ inputs select
    /// `pq_sighash_variant`, and, if that is [`PqSighashVariant::Shared`] and the
    /// transaction has no legacy transparent inputs, the variant 1 digest too. Legacy
    /// transparent and shielded signatures always use variant 0.
    ///
    /// The variant 1 digest leaves out the legacy inputs' coins, so a transaction with
    /// legacy inputs has none: its PQ inputs cannot share one authorization.
    pub(crate) fn new(
        pq_sighash_variant: PqSighashVariant,
        consensus_branch_id: super::TransactionBranch,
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
        // Every signer commits to the PQ coins spent, so a host cannot describe them to two
        // signers of one transaction in two different ways.
        let pq_spent_outputs = spent.pq_spent_outputs_digest();
        let mut prefix = hasher(SIGHASH_V7_PERSONALIZATION);
        prefix.write_all(&[SIGHASH_VARIANT_0]).unwrap();
        for part in [
            &txid,
            &spent.amounts_sig_digest(),
            &spent.scriptpubkeys_sig_digest(),
            &pq_spent_outputs,
        ] {
            prefix.write_all(part.as_bytes()).unwrap();
        }
        let digest32 = |hash: &Blake2bHash| -> [u8; 32] {
            hash.as_bytes().try_into().expect("a 32-byte digest")
        };
        // `spent` holds one amount per legacy input.
        let shared = (pq_sighash_variant == PqSighashVariant::Shared && spent.amounts.is_empty())
            .then(|| shared_digest_of(&digest32(&txid), &digest32(&pq_spent_outputs)));
        Ok(Self {
            state: prefix.0,
            shared,
        })
    }

    /// The variant 1 digest that every signature of a shared authorization of the PQ
    /// inputs signs, or `None` if the PQ inputs are authorized individually or the
    /// transaction has legacy transparent inputs.
    ///
    /// See [`shared_digest_of`] for the bytes it hashes.
    pub(crate) fn shared_digest(&self) -> Option<super::sighash::SignatureHash> {
        self.shared.map(super::sighash::SignatureHash)
    }

    /// Completes the digest of a signature in `bundle` with `signature_context` (S.5-S.7).
    pub(crate) fn digest(&self, bundle: BundleId, signature_context: &[u8]) -> Blake2bHash {
        let mut h = StateWrite(self.state.clone());
        write_bundle_id(&mut h, bundle).unwrap();
        h.write_all(signature_context).unwrap();
        h.finalize()
    }

    /// Completes the digest that the signatures of the post-quantum input at `index`
    /// sign, which spends `spent_output` through `prevout` with sequence number
    /// `sequence`. The digest is in the transparent bundle, and its context begins with
    /// the PQ signature context tag.
    ///
    /// The context holds no digest of the PQ coins, since the prefix commits to all of
    /// them through S.4b. It still holds the input's own coin, as a legacy input's
    /// context holds the amount and script public key that S.3 and S.4 also cover.
    ///
    /// The work is proportional to this one input, so a verifier that keeps the prefix
    /// checks every input of a transaction in linear time.
    pub(crate) fn pq_digest(
        &self,
        prevout: &::transparent::bundle::OutPoint,
        spent_output: &PqTxOut,
        sequence: u32,
        index: usize,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let mut context = Vec::new();
        context.write_all(PQ_SIGNATURE_CONTEXT_TAG).unwrap();
        prevout.write(&mut context).unwrap();
        spent_output.write(&mut context).unwrap();
        context.write_all(&sequence.to_le_bytes()).unwrap();
        context.write_all(&index_bytes(index)?).unwrap();
        Ok(super::sighash::SignatureHash(
            self.digest(BundleId::TRANSPARENT, &context),
        ))
    }
}

/// The variant 1 digest that every signature of a shared authorization of the PQ inputs
/// signs, given the transaction identifier digest `txid` (S.2) and the
/// `pq_spent_outputs_digest` of the spent PQ coins `pq_spent_outputs` (S.4b).
///
/// It is the BLAKE2b-256 hash, personalized with `ZcashSigHash_v7_`, of 67 bytes: S.1
/// `sighashVariant` = `01`, S.2, S.4b, then S.5 and S.6, the `compactSize` bundle type and
/// variant of the transparent bundle, `00 00`. S.3 and S.4, the digests of the legacy
/// inputs' amounts and scripts, contribute no bytes, since a shared spend has no legacy
/// inputs; nor does S.7, since S.2 and S.4b already identify every input and coin. No
/// empty-list hash, length or placeholder stands in for any of them. Variant 0 still
/// includes S.3 and S.4 when there are no legacy inputs.
pub(crate) fn shared_digest_of(txid: &[u8; 32], pq_spent_outputs: &[u8; 32]) -> Blake2bHash {
    let mut h = hasher(SIGHASH_V7_PERSONALIZATION);
    h.write_all(&[PqSighashVariant::Shared.variant_byte()])
        .unwrap();
    h.write_all(txid).unwrap();
    h.write_all(pq_spent_outputs).unwrap();
    write_bundle_id(&mut h, BundleId::TRANSPARENT).unwrap();
    h.finalize()
}

/// Computes the variant 0 signature digest of a signature in a v7 transaction.
///
/// Every signature commits to the transaction identifier, to the amounts and script
/// public keys of the coins all legacy transparent inputs spend, to the PQ coins all PQ
/// inputs spend, to the bundle that contains it, and to its position in that bundle.
///
/// This supplies no PQ coins, so it returns [`SighashError::SpentOutputMismatch`] for a
/// transaction with PQ inputs. Compute those digests with [`V7SignatureHashes::new`].
pub(crate) fn v7_signature_hash<
    TA: TransparentAuthorizingContext,
    A: Authorization<TransparentAuth = TA>,
>(
    tx: &TransactionData<A>,
    signable_input: &SignableInput<'_>,
    txid_parts: &TxDigests<Blake2bHash>,
) -> Result<super::sighash::SignatureHash, SighashError> {
    V7SignatureHashes::from_parts(tx, txid_parts, &[])?.signature_hash(signable_input)
}

/// Prepared signature hashes for one v7 transaction. Legacy transparent and shielded
/// signatures use variant 0. PQ inputs use variant 0 for individual authorization
/// or variant 1 for shared authorization.
///
/// The caller supplies the actual spent outputs in input order, through the transparent
/// authorizing context for legacy inputs and directly for PQ inputs.
pub struct V7SignatureHashes<'a, A: Authorization> {
    tx: &'a TransactionData<A>,
    spent: SpentOutputs,
    prefix: SighashPrefix,
}

impl<'a, A: Authorization> V7SignatureHashes<'a, A>
where
    A::TransparentAuth: TransparentAuthorizingContext,
{
    /// Computes the transaction ID and the three spent-output commitments (S.3, S.4 and
    /// S.4b) once.
    ///
    /// `pq_spent_outputs` are the PQ coins that the transaction's PQ inputs spend, one per
    /// PQ input in input order; empty for a transaction without PQ inputs. Every digest
    /// commits to them, the digests of legacy transparent and shielded signatures
    /// included.
    ///
    /// Returns [`SighashError::SignerVersionMismatch`] if the transaction is not v7, and
    /// [`SighashError::SpentOutputMismatch`] if the transparent authorizing context does
    /// not describe one spent output per legacy input or `pq_spent_outputs` does not have
    /// one coin per PQ input.
    pub fn new(
        tx: &'a TransactionData<A>,
        pq_spent_outputs: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        if tx.version() != super::TxVersion::V7 {
            return Err(SighashError::SignerVersionMismatch);
        }
        Self::from_parts(tx, &tx.digest(super::TxIdDigester), pq_spent_outputs)
    }

    fn from_parts(
        tx: &'a TransactionData<A>,
        txid_parts: &TxDigests<Blake2bHash>,
        pq_spent_outputs: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        let spent = SpentOutputs::of(tx, pq_spent_outputs)?;
        Self::with_spent_outputs(tx, txid_parts, spent)
    }
}

impl<'a, A: Authorization> V7SignatureHashes<'a, A> {
    /// Prepares the signature digests of `tx` from the outputs its legacy and PQ inputs
    /// spend, `spent`, which a verifier supplies from its set of unspent outputs instead
    /// of the transaction's authorization.
    pub(super) fn with_spent_outputs(
        tx: &'a TransactionData<A>,
        txid_parts: &TxDigests<Blake2bHash>,
        spent: SpentOutputs,
    ) -> Result<Self, SighashError> {
        let prefix = SighashPrefix::new(pq_sighash_variant(tx), tx.branch, txid_parts, &spent)?;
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
    /// For individual authorization, the variant 0 prefix commits to the transaction
    /// identifier (so to every PQ input and output), to the outputs the legacy
    /// transparent inputs spend, and to the PQ coins every PQ input spends (S.4b).
    /// The digest appends the transparent bundle's identifier (0, 0) and the input context:
    ///
    /// - the 16-byte tag `ZTxPqSigContext_`;
    /// - the input's previous output (36 bytes: 32-byte hash, 4-byte little-endian
    ///   index);
    /// - its spent coin's value (8-byte little-endian), format (1 byte), scheme (1 byte)
    ///   and commitment (32 bytes);
    /// - the input's sequence number (4-byte little-endian) and its position among the
    ///   PQ inputs (2-byte little-endian).
    ///
    /// The tag keeps this context apart from a legacy transparent input's, which begins
    /// with its previous output, so a signature for one cannot verify as the other. Only
    /// `SIGHASH_ALL` exists for PQ signatures, so the digest takes no hash type.
    ///
    /// The spent coin is the one at `index` among the PQ coins this was prepared with.
    ///
    /// If the transaction's PQ inputs share one authorization
    /// ([`PqSighashVariant::Shared`]), this is instead the one shared digest, the same for
    /// every `index`, which [`Self::shared_pq_signature_hash`] also returns; so a signer
    /// cannot sign the individual digest of an input of such a transaction by mistake.
    /// Only the first input carries signatures then.
    ///
    /// Returns [`SighashError::IndexOutOfRange`] if the transaction has no PQ input at
    /// `index`, and [`SighashError::NotSharedPqAuthorization`] if its PQ inputs select
    /// shared authorization but it also has legacy transparent inputs, so no shared
    /// digest exists.
    pub fn pq_signature_hash(
        &self,
        index: usize,
    ) -> Result<super::sighash::SignatureHash, SighashError> {
        let input = self
            .tx
            .pq
            .as_ref()
            .and_then(|parts| parts.inputs().get(index))
            .ok_or(SighashError::IndexOutOfRange)?;
        if pq_sighash_variant(self.tx) == PqSighashVariant::Shared {
            return self.shared_pq_signature_hash();
        }
        // Preparation checked that there is one PQ coin per PQ input.
        let coin = self
            .spent
            .pq
            .get(index)
            .ok_or(SighashError::SpentOutputMismatch)?;
        self.prefix
            .pq_digest(input.prevout(), coin, input.sequence(), index)
    }

    /// Computes the digest that every signature of a shared authorization of the
    /// transaction's PQ inputs signs (sighash variant 1).
    ///
    /// It continues none of the variant 0 digests: it is the BLAKE2b-256 hash,
    /// personalized with `ZcashSigHash_v7_`, of 67 bytes: the variant byte `01`, the
    /// transaction identifier digest, the digest of the PQ coins spent (S.4b), and the
    /// transparent bundle's type and variant, `00 00`. It names no input: the transaction
    /// identifier already commits to every input's outpoint and sequence number, and S.4b
    /// to every coin spent.
    ///
    /// Returns [`SighashError::NotSharedPqAuthorization`] if the transaction's PQ inputs
    /// are authorized individually, it has none, or it has legacy transparent inputs,
    /// whose coins the shared digest would leave unbound.
    pub fn shared_pq_signature_hash(&self) -> Result<super::sighash::SignatureHash, SighashError> {
        self.prefix
            .shared_digest()
            .ok_or(SighashError::NotSharedPqAuthorization)
    }
}

/// The outputs that a transaction's transparent inputs spend, in input order: the
/// amounts and script public keys of the coins its legacy inputs spend, and the PQ coins
/// its PQ inputs spend.
pub(crate) struct SpentOutputs {
    amounts: Vec<Zatoshis>,
    script_pubkeys: Vec<Script>,
    pq: Vec<PqTxOut>,
}

impl SpentOutputs {
    /// Reads the outputs that the legacy inputs spend from the transaction's authorizing
    /// context, and takes `pq` as the coins that its PQ inputs spend. The context must
    /// describe one output per legacy input, and `pq` hold one coin per PQ input.
    pub(crate) fn of<TA: TransparentAuthorizingContext, A: Authorization<TransparentAuth = TA>>(
        tx: &TransactionData<A>,
        pq: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        let pq_inputs = tx.pq.as_ref().map_or(0, |parts| parts.inputs().len());
        match &tx.transparent_bundle {
            Some(bundle) => {
                Self::from_context(bundle.vin.len(), &bundle.authorization, pq_inputs, pq)
            }
            None => Self::checked(Vec::new(), Vec::new(), 0, pq_inputs, pq),
        }
    }

    /// The amounts and script public keys that `context` gives for `count` legacy
    /// inputs, with `pq` as the coins of `pq_count` PQ inputs, or
    /// [`SighashError::SpentOutputMismatch`] if `context` does not give one amount and
    /// one script public key per legacy input or `pq` does not hold one coin per PQ
    /// input.
    pub(super) fn from_context(
        count: usize,
        context: &impl TransparentAuthorizingContext,
        pq_count: usize,
        pq: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        Self::checked(
            context.input_amounts(),
            context.input_scriptpubkeys(),
            count,
            pq_count,
            pq,
        )
    }

    fn checked(
        amounts: Vec<Zatoshis>,
        script_pubkeys: Vec<Script>,
        count: usize,
        pq_count: usize,
        pq: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        if amounts.len() != count || script_pubkeys.len() != count || pq.len() != pq_count {
            return Err(SighashError::SpentOutputMismatch);
        }
        Ok(Self {
            amounts,
            script_pubkeys,
            pq: pq.to_vec(),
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

    /// S.4b: the PQ coins spent by all PQ inputs.
    ///
    /// A BLAKE2b-256 hash, personalized with `ZTxPqSpentOutHsh`, of the concatenation, in
    /// the order of the PQ inputs (`pq_in_effecting`), of the 42-byte encoding of each
    /// PQ coin spent: its `value` (8-byte little-endian), `format` (1 byte), `scheme`
    /// (1 byte) and `commitment` (32 bytes), as in a PQ output. No count precedes them.
    /// A value is at most `MAX_MONEY`, so its signed and unsigned encodings agree.
    ///
    /// Without PQ inputs, including when the transparent bundle is absent, this is
    /// `BLAKE2b-256("ZTxPqSpentOutHsh", [])`.
    fn pq_spent_outputs_digest(&self) -> Blake2bHash {
        let mut h = hasher(PQ_SPENT_OUTPUTS_PERSONALIZATION);
        for coin in &self.pq {
            coin.write(&mut h).unwrap();
        }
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
