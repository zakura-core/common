//! Ironwood JoinSplits for key switches and payments.
//!
//! A key switch moves old notes to addresses that commit to a Bonsai key.
//! It can include [Orchard spends](super::orchard_key_switch). A payment
//! spends Ironwood notes with their spending key or a Bonsai signature, checked inside its
//! proofs.
//! Both use the [PQ shielded reader](crate::transaction::Transaction::from_v7_envelope_with_pq_shielded).
//!
//! Reading checks structure only. Enable `pq-shielded-verification` to verify the
//! proofs, or `pq-shielded-transaction` to build a transaction too. A node must
//! separately check activation, both anchors, spent nullifiers and fee policy.
//!
//! The effects of the Ironwood bundle are its JoinSplits, a tag byte, the key commitment of
//! a key switch, and then the payload of every output. Those of the Orchard bundle, which
//! only a key switch has, are the closed pool's notes that it spends. Anchors are authorizing
//! data, so a wallet can pick them after its hardware wallet has approved the transaction.
//!
//! A payment can also have ZIP 248's transparent bundle, with the encoding, signatures and
//! rules it has in any v7 transaction. It holds legacy and post-quantum inputs and outputs.
//! A payment to a transparent address or a vault takes value from its JoinSplits, and one
//! that shields coins can leave every JoinSplit input unused. The JoinSplit proofs commit to
//! the coins that the transparent inputs spend, as every v7 signature does.

pub use super::orchard_key_switch::{OrchardKeySwitch, OrchardSpend};
pub use super::pq_shielded::transaction::{
    Authorization, Effects, JoinSplitKind, KeySwitchAuthorization, UnsignedTransparent,
};
use super::{
    IronwoodBundle,
    pq_shielded::encoding::{distinct, total},
};
use crate::transaction::TransactionData;
pub use JoinSplitKind as Kind;
use alloc::vec::Vec;
use core::fmt;
use corez::io;
use orchard::{
    Proof,
    bundle::opaque_payloads::OpaquePayload,
    note::{Nullifier, Rho},
    note_encryption::JoinSplitOutput,
};
use zcash_protocol::value::{ZatBalance, Zatoshis};

#[cfg(feature = "pq-shielded-transaction")]
mod build;
mod encoding;
#[cfg(feature = "pq-shielded-transaction")]
pub use build::EncryptedWitness;
#[cfg(feature = "pq-shielded-verification")]
mod verify;
#[cfg(feature = "pq-shielded-verification")]
/// Verifier import used by existing nodes.
pub use super::pq_shielded::Verifier as RecoveryVerifier;

/// Supported input and output counts for one Ironwood JoinSplit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JoinSplitShape {
    /// Ten legacy inputs and two new outputs.
    KeySwitch10x2,
    /// Two inputs and two outputs.
    Payment2x2,
    /// Five inputs and five outputs.
    Payment5x5,
}

impl JoinSplitShape {
    /// The input and output counts, including padding.
    pub const fn dimensions(self) -> (usize, usize) {
        match self {
            Self::KeySwitch10x2 => (10, 2),
            Self::Payment2x2 => (2, 2),
            Self::Payment5x5 => (5, 5),
        }
    }

    // Each supported shape currently has a distinct input count.
    fn from_inputs(inputs: usize) -> Option<Self> {
        [Self::KeySwitch10x2, Self::Payment2x2, Self::Payment5x5]
            .into_iter()
            .find(|shape| shape.dimensions().0 == inputs)
    }

    /// Identifies a supported pair of counts.
    pub fn from_dimensions(inputs: usize, outputs: usize) -> Option<Self> {
        Self::from_inputs(inputs).filter(|shape| shape.dimensions().1 == outputs)
    }
}

/// Why a transaction is malformed.
///
/// Match it with a wildcard arm. It has a variant that exists only with the
/// `pq-shielded-transaction` feature, which another crate in the same build can turn on.
#[derive(Debug)]
#[non_exhaustive]
pub enum Error {
    /// The transaction is not in the NU9 branch.
    Branch,
    /// A payload does not decode, or has bytes left over.
    Encoding(io::Error),
    /// An output could not be encrypted.
    #[cfg(feature = "pq-shielded-transaction")]
    Encryption(orchard::builder::BuildError),
    /// Unexpected maps or bundle identifiers.
    Bundles,
    /// No JoinSplit, or one of a size that this kind of transaction does not have.
    Size,
    /// A nullifier is repeated within its pool. This includes those of unused inputs.
    DuplicateNullifier,
    /// The value that leaves the pools is not the fee.
    Balance,
    /// Expiry exceeds the limit.
    Expiry,
    /// There is not exactly one nonempty proof for each statement.
    Proofs,
    /// There is not exactly one spent coin and one script for each transparent input.
    TransparentInputs,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Branch => f.write_str("the NU9 branch is required"),
            Error::Encoding(error) => write!(f, "invalid bundle payload: {error}"),
            #[cfg(feature = "pq-shielded-transaction")]
            Error::Encryption(error) => write!(f, "output encryption failed: {error}"),
            Error::Bundles => f.write_str("unexpected bundles"),
            Error::Size => f.write_str("unsupported JoinSplit size"),
            Error::DuplicateNullifier => f.write_str("repeated nullifier"),
            Error::Balance => f.write_str("the value balances do not pay the fee"),
            Error::Expiry => f.write_str("expiry height out of range"),
            Error::Proofs => f.write_str("missing or extra proofs"),
            Error::TransparentInputs => {
                f.write_str("missing or extra coins or scripts of transparent inputs")
            }
        }
    }
}

impl core::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(error: io::Error) -> Self {
        Error::Encoding(error)
    }
}

impl From<Error> for io::Error {
    fn from(error: Error) -> Self {
        match error {
            Error::Encoding(error) => error,
            error => io::Error::new(io::ErrorKind::InvalidData, error),
        }
    }
}

/// What a JoinSplit spends and makes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinSplit {
    /// The nullifier of each input, unused ones included.
    pub nullifiers: Vec<Nullifier>,
    /// The value of the inputs minus the value of the outputs. It is negative if the outputs
    /// take value from the Orchard pool.
    pub value_balance: ZatBalance,
    /// The encrypted outputs. Output `i` takes nullifier `i` as its `rho`.
    pub outputs: Vec<JoinSplitOutput>,
}

/// A JoinSplit and its ordered output payloads, kept together until bundle construction.
#[derive(Debug)]
pub struct EncryptedJoinSplit {
    joinsplit: JoinSplit,
    payloads: Vec<OpaquePayload>,
}

impl EncryptedJoinSplit {
    /// Collect externally encrypted outputs with one payload per output in the
    /// same order, including padding. Checks dimensions and count only. The
    /// caller must preserve the association created during encryption.
    pub fn new(joinsplit: JoinSplit, payloads: Vec<OpaquePayload>) -> Result<Self, Error> {
        if joinsplit.shape().is_none() || joinsplit.outputs.len() != payloads.len() {
            return Err(Error::Size);
        }
        Ok(Self {
            joinsplit,
            payloads,
        })
    }

    /// The public inputs and encrypted outputs of this JoinSplit.
    pub fn joinsplit(&self) -> &JoinSplit {
        &self.joinsplit
    }

    /// The payloads in output order.
    pub fn payloads(&self) -> &[OpaquePayload] {
        &self.payloads
    }
}

/// An Ironwood output with its note randomness and corresponding opaque payload.
/// The nullifier that supplies `rho` is local to this output's JoinSplit.
#[derive(Clone, Copy)]
pub struct OutputRef<'a> {
    /// The note commitment and ciphertexts.
    pub output: &'a JoinSplitOutput,
    /// The input nullifier at the same position, interpreted as note randomness.
    pub rho: Rho,
    /// The trailing payload at this output's position in the bundle.
    pub payload: &'a OpaquePayload,
}

/// The Ironwood bundle of a key switch or a Bonsai payment. Its proofs are unverified.
#[derive(Clone, Debug)]
pub struct IronwoodJoinSplits {
    joinsplits: Vec<JoinSplit>,
    commitment: Option<[u8; 64]>,
    payloads: Vec<OpaquePayload>,
    pub(in crate::transaction) balance: ZatBalance,
    anchor: [u8; 32],
    proofs: Vec<Proof>,
    authorization: Option<Vec<u8>>,
}

impl JoinSplit {
    /// The proof shape, or `None` for an unsupported pair of counts before construction.
    pub fn shape(&self) -> Option<JoinSplitShape> {
        JoinSplitShape::from_dimensions(self.nullifiers.len(), self.outputs.len())
    }
}
impl IronwoodJoinSplits {
    pub(super) fn heap_bytes(&self) -> usize {
        use super::pq_shielded::{proof_bytes, vec_bytes};
        // TransactionData boxes the Ironwood bundle.
        core::mem::size_of::<Self>()
            + vec_bytes(&self.joinsplits)
            + self
                .joinsplits
                .iter()
                .map(|js| vec_bytes(&js.nullifiers) + vec_bytes(&js.outputs))
                .sum::<usize>()
            + vec_bytes(&self.payloads)
            + self
                .payloads
                .iter()
                .map(OpaquePayload::heap_bytes)
                .sum::<usize>()
            + proof_bytes(&self.proofs)
            + self.authorization.as_ref().map_or(0, Vec::capacity)
    }

    pub(super) fn from_encrypted(
        encrypted: Vec<EncryptedJoinSplit>,
        commitment: Option<[u8; 64]>,
    ) -> Result<Self, Error> {
        let mut joinsplits = Vec::with_capacity(encrypted.len());
        let mut payloads = Vec::new();
        for item in encrypted {
            joinsplits.push(item.joinsplit);
            payloads.extend(item.payloads);
        }
        Self::new(joinsplits, commitment, payloads)
    }

    /// Checks the bundle's effects, for a key switch if it has a `commitment`.
    fn new(
        joinsplits: Vec<JoinSplit>,
        commitment: Option<[u8; 64]>,
        payloads: Vec<OpaquePayload>,
    ) -> Result<Self, Error> {
        let outputs: usize = joinsplits.iter().map(|js| js.outputs.len()).sum();
        if joinsplits.is_empty()
            || !joinsplits.iter().all(|js| {
                js.shape().is_some_and(|shape| {
                    (shape == JoinSplitShape::KeySwitch10x2) == commitment.is_some()
                })
            })
            || payloads.len() != outputs
        {
            return Err(Error::Size);
        }
        if !distinct(joinsplits.iter().flat_map(|js| &js.nullifiers)) {
            return Err(Error::DuplicateNullifier);
        }
        Ok(Self {
            balance: total(joinsplits.iter().map(|js| js.value_balance))?,
            joinsplits,
            commitment,
            payloads,
            anchor: [0; 32],
            proofs: Vec::new(),
            authorization: None,
        })
    }

    /// The JoinSplits, whose outputs enter the note commitment tree in this order.
    pub fn joinsplits(&self) -> &[JoinSplit] {
        &self.joinsplits
    }

    /// All spent nullifiers in wire order, including unused inputs.
    pub fn nullifiers(&self) -> impl Iterator<Item = &Nullifier> {
        self.joinsplits.iter().flat_map(|js| &js.nullifiers)
    }

    /// Every output in wire order, including padding. The input index restarts
    /// at each JoinSplit, while payloads are ordered across the whole bundle.
    pub fn outputs(&self) -> impl Iterator<Item = OutputRef<'_>> {
        // Construction checks each shape and the total payload count.
        self.joinsplits
            .iter()
            .flat_map(|js| js.outputs.iter().zip(&js.nullifiers))
            .zip(&self.payloads)
            .map(|((output, nf), payload)| OutputRef {
                output,
                rho: Rho::from_nf_old(*nf),
                payload,
            })
    }

    /// The payload of every output, in the same order.
    pub fn payloads(&self) -> &[OpaquePayload] {
        &self.payloads
    }

    /// The commitment to the wallet's keys that every proof of a key switch opens. A payment
    /// has none.
    pub fn commitment(&self) -> Option<&[u8; 64]> {
        self.commitment.as_ref()
    }

    /// The root of the Ironwood recovery tree that every JoinSplit spends from.
    pub fn anchor(&self) -> [u8; 32] {
        self.anchor
    }

    /// Attaches the proofs, if none is missing or empty.
    pub(super) fn authorize(
        &mut self,
        anchor: [u8; 32],
        proofs: Vec<Proof>,
        authorization: Option<Vec<u8>>,
    ) -> Result<(), Error> {
        if proofs.len() != self.joinsplits.len()
            || proofs.iter().any(|proof| proof.as_ref().is_empty())
            || authorization.is_some() != self.commitment.is_some()
            || authorization.as_ref().is_some_and(Vec::is_empty)
        {
            return Err(Error::Proofs);
        }
        self.anchor = anchor;
        self.proofs = proofs;
        self.authorization = authorization;
        Ok(())
    }
}
impl<A: crate::transaction::Authorization> TransactionData<A> {
    /// The JoinSplits of a key switch or a Bonsai payment. Verify them with
    /// `Transaction::verify_pq_shielded`.
    pub fn ironwood_joinsplits(&self) -> Option<&IronwoodJoinSplits> {
        match &self.ironwood_bundle {
            Some(IronwoodBundle::JoinSplit(bundle)) => Some(bundle),
            _ => None,
        }
    }

    /// Whether this is a payment, the only kind of transaction with JoinSplits that can also
    /// have a transparent bundle.
    pub(in crate::transaction) fn is_bonsai_payment(&self) -> bool {
        (self.ironwood_joinsplits()).is_some_and(|bundle| bundle.commitment.is_none())
    }
}
/// Regtest relay actions for the input count of each JoinSplit and the number
/// of Orchard spend proofs. Returns `None` for incompatible counts or overflow.
pub fn logical_actions(joinsplits: &[usize], orchard_spends: usize) -> Option<u32> {
    fee_inputs(joinsplits, orchard_spends)?.logical_actions()
}

/// Regtest quote for JoinSplits and Orchard spends alone. For a mixed payment,
/// use [UnsignedTransparent::payment_fee_inputs] to include the coins as well.
pub fn minimum_fee(joinsplits: &[usize], orchard_spends: usize) -> Option<Zatoshis> {
    fee_inputs(joinsplits, orchard_spends)?.minimum_fee()
}

fn fee_inputs(
    joinsplits: &[usize],
    orchard_spends: usize,
) -> Option<super::pq_shielded::FeeInputs> {
    super::pq_shielded::FeeInputs::from_shapes(
        joinsplits.iter().copied().map(JoinSplitShape::from_inputs),
        orchard_spends,
    )
}
