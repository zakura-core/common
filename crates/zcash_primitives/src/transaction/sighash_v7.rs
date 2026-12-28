//! Signature digests for v7 transactions.
//!
//! Legacy transparent and shielded signatures always use variant 0. PQ inputs
//! either sign individually with variant 0 or share one digest with variant 1.

use alloc::vec::Vec;

use blake2b_simd::{Hash as Blake2bHash, Params, State};
use corez::io::Write;

use ::transparent::{
    address::Script,
    bundle::TxOut,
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
/// The first byte of every legacy, shielded or individual PQ signature digest preimage.
const SIGHASH_VARIANT_0: u8 = super::v7::SIGHASH_INFO_V0[1];
/// The tag that begins a post-quantum input's signature context. PQ and legacy inputs
/// sign in the same bundle, the transparent bundle (0, 0), so the tag keeps their
/// contexts apart: a legacy input's context begins with its previous output's txid.
const PQ_SIGNATURE_CONTEXT_TAG: &[u8; 16] = b"ZTxPqSigContext_";

fn hasher(personal: &[u8; 16]) -> StateWrite {
    StateWrite(Params::new().hash_length(32).personal(personal).to_state())
}

/// Both variants bind the same transaction effects (S.2) and ordered PQ coins (S.4b).
/// Signers can derive both digests from these commitments. A shared verifier needs
/// only the variant 1 digest and can borrow the coins without keeping a copy.
pub(super) struct SighashCommitments {
    txid: Blake2bHash,
    pq_spent_outputs: Blake2bHash,
}

/// Variant 0 hash state through S.4b. Each signature adds its bundle and context
/// to a copy of this state. Shielded signatures use it even when PQ inputs share
/// one authorization.
#[derive(Clone, Debug)]
pub(super) struct SighashV0Prefix {
    state: State,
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

impl SighashCommitments {
    pub(super) fn new<A: Authorization>(
        tx: &TransactionData<A>,
        txid_parts: &TxDigests<Blake2bHash>,
        pq_coins: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        // Bundle mapping can replace an action bundle after construction.
        if tx.has_action_payloads() {
            return Err(SighashError::UnexpectedActionPayload);
        }
        let txid = to_hash_v7(tx.branch, txid_parts).ok_or(SighashError::MissingV7Digests)?;
        Ok(Self {
            txid,
            pq_spent_outputs: SpentOutputs::pq_spent_outputs_digest(pq_coins),
        })
    }

    /// Variant 0 includes both legacy list hashes, even for empty lists.
    pub(super) fn v0_prefix(&self, spent: &SpentOutputs) -> SighashV0Prefix {
        #[cfg(all(
            test,
            feature = "std",
            feature = "circuits",
            feature = "transparent-inputs"
        ))]
        PREFIXES_COMPUTED.with(|count| count.set(count.get() + 1));
        SighashV0Prefix::new(digest32(&self.txid), spent, &self.pq_spent_outputs)
    }

    /// Variant 1 omits both legacy list hashes and the per-input context.
    pub(super) fn shared_pq_digest(&self) -> super::sighash::SignatureHash {
        super::sighash::SignatureHash(shared_digest_of(
            digest32(&self.txid),
            digest32(&self.pq_spent_outputs),
        ))
    }
}

impl SighashV0Prefix {
    fn new(txid: &[u8; 32], spent: &SpentOutputs, pq_spent_outputs: &Blake2bHash) -> Self {
        let mut prefix = hasher(SIGHASH_V7_PERSONALIZATION);
        prefix.write_all(&[SIGHASH_VARIANT_0]).unwrap();
        prefix.write_all(txid).unwrap();
        for part in [
            &spent.amounts_sig_digest(),
            &spent.scriptpubkeys_sig_digest(),
            pq_spent_outputs,
        ] {
            prefix.write_all(part.as_bytes()).unwrap();
        }
        Self { state: prefix.0 }
    }

    /// Completes the digest of a signature in `bundle` with `signature_context` (S.5-S.7).
    pub(crate) fn digest(&self, bundle: BundleId, signature_context: &[u8]) -> Blake2bHash {
        let mut h = StateWrite(self.state.clone());
        write_bundle_id(&mut h, bundle).unwrap();
        h.write_all(signature_context).unwrap();
        h.finalize()
    }

    /// Completes the variant 0 digest for an individually authorized PQ input.
    /// The prefix commits to all spent PQ coins. The tagged context identifies
    /// this particular input and repeats its coin's value and locking conditions.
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

fn digest32(hash: &Blake2bHash) -> &[u8; 32] {
    hash.as_bytes().try_into().expect("a 32-byte digest")
}

/// Hashes the 67 bytes `01 || txid || pq_spent_outputs || 00 00` with
/// BLAKE2b-256 personalized with `ZcashSigHash_v7_`. The final two bytes
/// identify the transparent bundle (type 0, variant 0).
///
/// Shared spends have no legacy inputs, so this digest omits even the hashes
/// of the empty legacy amount and script lists that variant 0 includes.
/// All PQ inputs sign the same digest without a per-input context.
pub(crate) fn shared_digest_of(txid: &[u8; 32], pq_spent_outputs: &[u8; 32]) -> Blake2bHash {
    let mut h = hasher(SIGHASH_V7_PERSONALIZATION);
    h.write_all(&[PqSighashVariant::Shared.variant_byte()])
        .unwrap();
    h.write_all(txid).unwrap();
    h.write_all(pq_spent_outputs).unwrap();
    write_bundle_id(&mut h, BundleId::TRANSPARENT).unwrap();
    h.finalize()
}

/// Computes a legacy transparent or shielded signature digest for a v7
/// transaction without PQ inputs.
///
/// This helper supplies no spent PQ coins. For transactions with PQ inputs it
/// returns [`SighashError::SpentOutputMismatch`]. Use [`V7SignatureHashes::new`]
/// with the spent coins for those transactions.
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
    v0: SighashV0Prefix,
    shared_pq: Option<Blake2bHash>,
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
    /// Returns [`SighashError::UnexpectedActionPayload`] if an action carries a payload,
    /// [`SighashError::SignerVersionMismatch`] for earlier versions and recovery bundles other
    /// than those of a Bonsai payment, which can have transparent inputs, and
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
        if tx.has_joinsplit() && !tx.is_bonsai_payment() {
            return Err(SighashError::SignerVersionMismatch);
        }
        let commitments = SighashCommitments::new(tx, txid_parts, &spent.pq)?;
        let v0 = commitments.v0_prefix(&spent);
        // The shared digest cannot cover legacy coins. There is one amount per legacy input.
        let shared_pq = match pq_sighash_variant(tx) {
            PqSighashVariant::Shared if spent.amounts.is_empty() => {
                Some(commitments.shared_pq_digest().0)
            }
            PqSighashVariant::Shared | PqSighashVariant::Individual => None,
        };
        Ok(Self {
            tx,
            spent,
            v0,
            shared_pq,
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

    /// Computes the variant 0 digest for a legacy transparent or shielded signature.
    /// Use [`Self::pq_signature_hash`] for a PQ input.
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
            self.v0.digest(bundle, &context),
        ))
    }

    /// Returns the digest for the PQ input at `index`.
    ///
    /// For shared authorization, every valid index returns the same digest as
    /// [`Self::shared_pq_signature_hash`]. Only the first input carries signatures.
    ///
    /// For individual authorization, variant 0 commits to the transaction ID and
    /// all spent transparent coins. It then includes the transparent bundle ID
    /// `(0, 0)` and the following fields for the input at `index`.
    ///
    /// - the 16-byte tag `ZTxPqSigContext_`;
    /// - the input's previous output (36 bytes: 32-byte hash, 4-byte little-endian
    ///   index);
    /// - its spent coin's value (8-byte little-endian), format (1 byte), scheme (1 byte)
    ///   and commitment (32 bytes);
    /// - the input's sequence number (4-byte little-endian) and its position among the
    ///   PQ inputs (2-byte little-endian).
    ///
    /// The tag distinguishes a PQ input from a legacy input, whose context starts
    /// with its previous output. Both PQ signing variants use implicit `SIGHASH_ALL`.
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
        match pq_sighash_variant(self.tx) {
            PqSighashVariant::Shared => self.shared_pq_signature_hash(),
            PqSighashVariant::Individual => {
                let coin = self
                    .spent
                    .pq
                    .get(index)
                    .ok_or(SighashError::SpentOutputMismatch)?;
                self.v0
                    .pq_digest(input.prevout(), coin, input.sequence(), index)
            }
        }
    }

    /// Returns the variant 1 digest shared by all PQ inputs. It hashes the byte
    /// `01`, the transaction ID, the digest of all spent PQ coins in input order,
    /// and the transparent bundle ID `00 00`. The transaction ID already commits
    /// to every input's outpoint and sequence number.
    ///
    /// Returns [`SighashError::NotSharedPqAuthorization`] if there are no PQ inputs,
    /// they select individual authorization, or the transaction has legacy
    /// transparent inputs. Computing the digest does not check the remaining
    /// rules for shared authorization.
    pub fn shared_pq_signature_hash(&self) -> Result<super::sighash::SignatureHash, SighashError> {
        self.shared_pq
            .map(super::sighash::SignatureHash)
            .ok_or(SighashError::NotSharedPqAuthorization)
    }
}

/// The outputs that a transaction's transparent inputs spend, in input order: the
/// amounts and script public keys of the coins its legacy inputs spend, and the PQ coins
/// its PQ inputs spend.
#[derive(Clone, Debug, Default)]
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

    /// The coins that `count` legacy inputs and `pq_count` PQ inputs spend, as a verifier
    /// looks them up, or [`SighashError::SpentOutputMismatch`] if there is not one for each.
    pub(crate) fn from_previous(
        count: usize,
        transparent: &[TxOut],
        pq_count: usize,
        pq: &[PqTxOut],
    ) -> Result<Self, SighashError> {
        Self::checked(
            transparent.iter().map(TxOut::value).collect(),
            (transparent.iter())
                .map(|coin| coin.script_pubkey().clone())
                .collect(),
            count,
            pq_count,
            pq,
        )
    }

    /// The value of every coin.
    pub(crate) fn values(&self) -> impl Iterator<Item = Zatoshis> {
        (self.amounts.iter().copied()).chain(self.pq.iter().map(PqTxOut::value))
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
    fn pq_spent_outputs_digest(coins: &[PqTxOut]) -> Blake2bHash {
        let mut h = hasher(PQ_SPENT_OUTPUTS_PERSONALIZATION);
        for coin in coins {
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
        ShieldedBundleType::Sapling => tx.sapling_bundle().map(|b| b.shielded_spends().len()),
        ShieldedBundleType::Orchard => tx.orchard_bundle().map(|b| b.actions().len()),
        ShieldedBundleType::Ironwood => tx.ironwood_bundle().map(|b| b.actions().len()),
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

/// A standalone Ironwood JoinSplit has no transparent inputs. One proof authorizes
/// the whole bundle, so its context after the bundle identifier is empty.
#[cfg(feature = "recovery-verification")]
pub(super) fn ironwood_joinsplit_digest(txid: zcash_protocol::TxId) -> [u8; 32] {
    joinsplit_digest(
        super::v7::ironwood_joinsplit::IRONWOOD_JOINSPLIT,
        txid,
        &SpentOutputs::default(),
    )
}

/// What the proofs of the JoinSplits in `bundle` sign, in a transaction whose transparent
/// inputs spend `spent`.
#[cfg(feature = "recovery-verification")]
pub(super) fn joinsplit_digest(
    bundle: BundleId,
    txid: zcash_protocol::TxId,
    spent: &SpentOutputs,
) -> [u8; 32] {
    let prefix = SighashV0Prefix::new(
        txid.as_ref(),
        spent,
        &SpentOutputs::pq_spent_outputs_digest(&spent.pq),
    );
    *digest32(&prefix.digest(bundle, &[]))
}
