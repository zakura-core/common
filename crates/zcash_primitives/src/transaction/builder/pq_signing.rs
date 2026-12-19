//! Signing a transaction's post-quantum inputs outside the builder.
//!
//! By default, [`Builder::build`] signs each single-key post-quantum input with the key given to
//! [`Builder::add_transparent_pq_input`]. A hardware signer keeps its key, so the builder
//! also takes an input by its public key alone
//! ([`Builder::add_transparent_pq_input_external`]). [`Builder::build_for_pq_signing`]
//! then stops once every signature digest is fixed. It returns a [`PqUnsignedTransaction`]:
//! the transaction with every other part proven and signed, and one [`PqSigningRequest`]
//! for each post-quantum signature that the caller must supply. The caller signs each
//! request, applies the signatures with [`PqUnsignedTransaction::apply_pq_signatures`] and
//! calls [`PqUnsignedTransaction::finish`].
//!
//! One transaction may mix local and external signing keys. When the inputs share one
//! authorization, only the first post-quantum input needs a signature. The builder signs
//! if it holds that input's key. Otherwise it returns one request for the caller.
//!
//! A v7 transaction carries its post-quantum inputs in its transparent bundle, in a list
//! after the legacy inputs. This module numbers a post-quantum input by its index in that
//! list, as the post-quantum signature digest does, and never by its place among the legacy
//! inputs.
//!
//! [`Builder::build`]: super::Builder::build
//! [`Builder::add_transparent_pq_input`]: super::Builder::add_transparent_pq_input
//! [`Builder::add_transparent_pq_input_external`]: super::Builder::add_transparent_pq_input_external
//! [`Builder::build_for_pq_signing`]: super::Builder::build_for_pq_signing

pub mod encoding;

use alloc::vec::Vec;
use core::fmt;

use ::transparent::pq::ParameterSet;

#[cfg(feature = "circuits")]
use {
    super::BuildResult,
    crate::transaction::{Authorized, TransactionData, v7},
    ::sapling::builder::SaplingMetadata,
    ::transparent::bundle::OutPoint,
};

/// Identifies a [`PqSigningRequest`] within the `PqUnsignedTransaction` that issued it.
///
/// An identifier is transaction-local: it holds only the index, among the transaction's
/// post-quantum inputs, of the input that the request signs. The legacy transparent inputs
/// do not count. Two transactions with external inputs at the same index issue equal
/// identifiers. An identifier from another transaction therefore passes the identifier
/// check whenever this transaction has an external input at that index. The signature
/// check still refuses a signature over the other transaction's digest, as
/// [`PqSignatureError::Invalid`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PqSigningRequestId(u32);

impl PqSigningRequestId {
    /// The identifier of the request that signs the post-quantum input at `index` among
    /// the transaction's post-quantum inputs.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    pub(super) fn for_pq_input(index: usize) -> Self {
        Self(u32::try_from(index).expect("a v7 transaction has fewer than 2^32 PQ inputs"))
    }
}

impl fmt::Display for PqSigningRequestId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "post-quantum signing request {}", self.0)
    }
}

/// One post-quantum signature that a transaction needs.
///
/// The signer signs [`Self::digest`] under [`Self::signing_context`] with the key that
/// [`Self::public_key`] names, as `transparent::pq::verify` checks it under
/// [`Self::parameters`]. It returns the bare signature: exactly
/// [`ParameterSet::signature_bytes`] bytes, which the builder pushes into the input script.
/// A Bonsai signer must use the smallest qualifying counter at every layer. Wallets
/// check this before accepting a signature. Consensus accepts any qualifying counter.
///
/// Pass the digest and signing context separately to Bonsai. Bonsai frames them internally.
/// The request carries no recipients or fee, so a device that
/// shows the user what they approve needs the transaction from elsewhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqSigningRequest {
    id: PqSigningRequestId,
    parameters: ParameterSet,
    public_key: Vec<u8>,
    digest: [u8; 32],
}

impl PqSigningRequest {
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    pub(crate) fn new(
        pq_input: usize,
        parameters: ParameterSet,
        public_key: Vec<u8>,
        digest: [u8; 32],
    ) -> Self {
        Self {
            id: PqSigningRequestId::for_pq_input(pq_input),
            parameters,
            public_key,
            digest,
        }
    }

    /// The identifier that `PqUnsignedTransaction::apply_pq_signatures` takes with the
    /// signature.
    pub fn id(&self) -> PqSigningRequestId {
        self.id
    }

    /// The parameter set of the signature.
    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The encoded public key of the key that must sign.
    pub fn public_key(&self) -> &[u8] {
        &self.public_key
    }

    /// The index, among the transaction's post-quantum inputs, of the input that the
    /// signature authorizes.
    pub fn pq_input(&self) -> usize {
        usize::try_from(self.id.0).expect("the identifier was made from a usize index")
    }

    /// The post-quantum signature digest to sign.
    ///
    /// When each input signs alone (sighash variant 0), it is the v7 signature digest of
    /// the input in the transparent bundle. Its signature context begins with the tag
    /// `ZTxPqSigContext_`, which keeps it apart from a legacy input's digest, and ends with
    /// the input's index among the post-quantum inputs. It commits to the transaction
    /// identifier, to every coin the legacy and post-quantum inputs spend, and to the
    /// input's own outpoint, spent coin and sequence number.
    ///
    /// When the inputs share one authorization (variant 1), the only request is for the
    /// first input, and its digest is the shared digest: it commits to the transaction
    /// identifier and every spent coin, and to no input's position.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// The signing context: the six bytes `ZcashT`, the same for every request on every
    /// network. Pass it alongside the digest when calling Bonsai.
    ///
    /// The context binds nothing to the transaction; the digest does. For an input that
    /// signs alone (variant 0) it commits to the transaction, the input's position and
    /// every spent coin. For the first input of a shared authorization (variant 1) it is
    /// the shared digest, which commits to the transaction identifier and every spent
    /// coin (see [`Self::digest`]).
    pub fn signing_context(&self) -> &'static [u8] {
        ::transparent::pq::output::SIGNING_CONTEXT
    }

    /// Checks that `signature` is a bare signature for this request.
    #[cfg(any(feature = "circuits", feature = "pczt"))]
    pub(crate) fn check(&self, signature: &[u8]) -> Result<(), PqSignatureError> {
        let expected = self.parameters.signature_bytes();
        if signature.len() != expected {
            return Err(PqSignatureError::Length {
                id: self.id,
                expected,
                actual: signature.len(),
            });
        }
        // The canonicality check includes verification. Only repeat verification on
        // failure to distinguish a skipped counter from an invalid signature.
        let canonical = match self.parameters {
            ParameterSet::Bonsai => ::transparent::pq::bonsai::is_canonical(
                &self.public_key,
                &self.digest,
                self.signing_context(),
                signature,
            ),
        };
        if canonical {
            return Ok(());
        }
        ::transparent::pq::verify(
            self.parameters,
            &self.public_key,
            &self.digest,
            self.signing_context(),
            signature,
        )
        .map_err(|_| PqSignatureError::Invalid(self.id))?;
        Err(PqSignatureError::NonCanonical(self.id))
    }
}

/// A post-quantum signature that a `PqUnsignedTransaction` refused, or one it lacks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqSignatureError {
    /// No signature was applied for the request.
    Missing(PqSigningRequestId),
    /// The transaction has no request with this identifier that the caller must answer:
    /// it has no post-quantum input at that index, or the builder signs that input itself.
    ///
    /// Identifiers are transaction-local, so this does not detect every identifier from
    /// another transaction. See [`PqSigningRequestId`].
    UnknownRequest(PqSigningRequestId),
    /// The request already has a signature, or the same call supplied two.
    Duplicate(PqSigningRequestId),
    /// The signature is not the parameter set's signature length. A signature with a
    /// hash-type byte appended is one byte too long.
    Length {
        /// The request the signature was supplied for.
        id: PqSigningRequestId,
        /// The parameter set's signature length.
        expected: usize,
        /// The supplied signature's length.
        actual: usize,
    },
    /// The signature does not verify against the request's public key, digest and context.
    /// A signature made for another transaction's request fails here.
    Invalid(PqSigningRequestId),
    /// The signature verifies but skips a qualifying one-time signature counter.
    /// Reusing a one-time key with different counters exposes additional chain values.
    NonCanonical(PqSigningRequestId),
}

impl fmt::Display for PqSignatureError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing(id) => write!(f, "{id} has no signature"),
            Self::UnknownRequest(id) => write!(f, "{id} is not awaiting a signature"),
            Self::Duplicate(id) => write!(f, "{id} received a second signature"),
            Self::Length {
                id,
                expected,
                actual,
            } => write!(
                f,
                "the signature for {id} is {actual} bytes, but signatures under its parameter set are {expected} bytes"
            ),
            Self::Invalid(id) => write!(f, "the signature for {id} does not verify"),
            Self::NonCanonical(id) => {
                write!(f, "the signature for {id} skips a qualifying counter")
            }
        }
    }
}

impl core::error::Error for PqSignatureError {}

/// A post-quantum input waiting for its signature.
#[cfg(feature = "circuits")]
pub(super) struct PendingPqInput {
    pub(super) prevout: OutPoint,
    pub(super) sequence: u32,
    /// The script the spent output commits to, which the input reveals.
    pub(super) body: Vec<u8>,
    /// The signature the input needs, or `None` for an input after the first when the
    /// inputs share one authorization: such an input carries an empty script.
    pub(super) request: Option<PqSigningRequest>,
    /// Whether the caller, not the builder, signs the input. Only an input with a request
    /// can be external.
    pub(super) external: bool,
}

/// A built transaction that still needs the signatures of some post-quantum inputs.
///
/// `Builder::build_for_pq_signing` returns this once every signature digest is fixed.
/// Every other part of the transaction is already proven and signed.
/// [`Self::pq_signing_requests`] is empty if the builder signed a shared authorization.
#[cfg(feature = "circuits")]
pub struct PqUnsignedTransaction {
    /// The transaction with every bundle authorized, but without its post-quantum inputs
    /// and outputs. [`Self::finish`] adds them to the transparent bundle.
    transaction: TransactionData<Authorized>,
    inputs: Vec<PendingPqInput>,
    signatures: Vec<Option<Vec<u8>>>,
    outputs: Vec<v7::PqTxOut>,
    /// Whether the inputs share one authorization, which the finished PQ parts select.
    sighash_variant: v7::PqSighashVariant,
    requests: Vec<PqSigningRequest>,
    sapling_meta: SaplingMetadata,
    orchard_meta: ::orchard::builder::BundleMetadata,
    ironwood_meta: ::orchard::builder::BundleMetadata,
}

#[cfg(feature = "circuits")]
impl PqUnsignedTransaction {
    pub(super) fn new(
        transaction: TransactionData<Authorized>,
        inputs: Vec<PendingPqInput>,
        outputs: Vec<v7::PqTxOut>,
        sighash_variant: v7::PqSighashVariant,
        sapling_meta: SaplingMetadata,
        orchard_meta: ::orchard::builder::BundleMetadata,
        ironwood_meta: ::orchard::builder::BundleMetadata,
    ) -> Self {
        let requests = inputs
            .iter()
            .filter(|input| input.external)
            .filter_map(|input| input.request.clone())
            .collect();
        Self {
            transaction,
            signatures: alloc::vec![None; inputs.len()],
            inputs,
            outputs,
            sighash_variant,
            requests,
            sapling_meta,
            orchard_meta,
            ironwood_meta,
        }
    }

    /// Signs the builder's own input at `index` with `sign`.
    pub(super) fn sign_internally<E>(
        &mut self,
        index: usize,
        sign: impl FnOnce(&PqSigningRequest) -> Result<Vec<u8>, E>,
    ) -> Result<(), ()> {
        let input = &self.inputs[index];
        debug_assert!(!input.external);
        let request = input.request.as_ref().ok_or(())?;
        let signature = sign(request).map_err(|_| ())?;
        self.signatures[index] = Some(signature);
        Ok(())
    }

    /// Encodes [`Self::pq_signing_requests`] as a request batch, for a signer that does not
    /// link this crate. [`encoding`] specifies the layout.
    pub fn encode_signing_requests(&self) -> Vec<u8> {
        encoding::encode_signing_requests(&self.requests)
            .expect("a transaction's requests have distinct identifiers and fit a u32 count")
    }

    /// The signatures that the caller must supply, in input order.
    ///
    /// The list excludes the inputs whose keys the builder holds, and does not shrink as
    /// signatures are applied.
    pub fn pq_signing_requests(&self) -> &[PqSigningRequest] {
        &self.requests
    }

    /// Applies bare signatures, each for the request with the given identifier.
    ///
    /// The call applies either every signature or none. It refuses a signature for a
    /// request that is not in [`Self::pq_signing_requests`], a second signature for one
    /// request, a signature of the wrong length, or an invalid or noncanonical signature.
    /// Identifiers are transaction-local post-quantum input indices, so the signature
    /// check, not the identifier check, refuses a signature made for another transaction.
    /// The caller may apply signatures over several calls, and retry after a refusal.
    ///
    /// [`encoding::decode_signatures`] turns a signer's signature batch into this call's
    /// argument.
    pub fn apply_pq_signatures(
        &mut self,
        signatures: impl IntoIterator<Item = (PqSigningRequestId, Vec<u8>)>,
    ) -> Result<(), PqSignatureError> {
        let mut accepted: Vec<(usize, Vec<u8>)> = Vec::new();
        for (id, signature) in signatures {
            let index = usize::try_from(id.0)
                .ok()
                .filter(|&index| self.inputs.get(index).is_some_and(|input| input.external))
                .ok_or(PqSignatureError::UnknownRequest(id))?;
            if self.signatures[index].is_some() || accepted.iter().any(|(i, _)| *i == index) {
                return Err(PqSignatureError::Duplicate(id));
            }
            self.inputs[index]
                .request
                .as_ref()
                .expect("an external input has a request")
                .check(&signature)?;
            accepted.push((index, signature));
        }
        for (index, signature) in accepted {
            self.signatures[index] = Some(signature);
        }
        Ok(())
    }

    /// Writes each post-quantum input's script and returns the finished transaction.
    ///
    /// When the inputs share one authorization, the first input's script carries the
    /// signature and every later input's script is empty.
    ///
    /// Returns [`PqSignatureError::Missing`] for the first request without a signature. The
    /// transaction is consumed either way, so apply every signature before calling this.
    pub fn finish(self) -> Result<BuildResult, PqSignatureError> {
        let inputs = self
            .inputs
            .into_iter()
            .zip(self.signatures)
            .map(|(input, signature)| {
                let script_sig = match &input.request {
                    Some(request) => {
                        let signature = signature.ok_or(PqSignatureError::Missing(request.id))?;
                        crate::transaction::pq::single_key_script_sig(&signature, &input.body)
                    }
                    None => ::transparent::address::Script::default(),
                };
                Ok(v7::PqTxIn::from_parts(
                    input.prevout,
                    script_sig,
                    input.sequence,
                ))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut transaction = self.transaction;
        transaction.pq = (!inputs.is_empty() || !self.outputs.is_empty()).then(|| {
            v7::PqParts::from_parts(inputs, self.outputs).with_sighash_variant(self.sighash_variant)
        });
        // The unwrap() here is safe because the txid hashing of freeze() should be
        // infallible, and signing keeps the bundles whose v7 data already passed the
        // bundle-local rules in from_parts_v7, so freeze() accepts them again.
        Ok(BuildResult {
            transaction: transaction.freeze().unwrap(),
            sapling_meta: self.sapling_meta,
            orchard_meta: self.orchard_meta,
            ironwood_meta: self.ironwood_meta,
        })
    }
}
