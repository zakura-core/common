//! Experimental wire format for the transactions of a wallet with a Bonsai key: the key
//! switch, which moves its old notes to addresses that commit to the key, and the payments
//! that the key then signs. Both are ordinary [`Transaction`]s with their own Ironwood and
//! Orchard bundles, which [`Transaction::from_v7_envelope_with_pq_shielded`] reads. No network
//! accepts them.
//!
//! Reading checks structure only. Enable `recovery-verification` to verify the
//! proofs, or `recovery-transaction` to build a transaction too. A node must
//! separately check activation, both anchors, spent nullifiers and fee policy.
//!
//! The effects of the Ironwood bundle are its JoinSplits, a tag byte, the key commitment of
//! a key switch, and then the payload of every output. Those of the Orchard bundle, which
//! only a key switch has, are the closed pool's notes that it spends. Anchors are authorizing
//! data, so a wallet can pick them after its hardware wallet has approved the transaction.

use alloc::{collections::BTreeSet, vec::Vec};
use core::fmt;

use blake2b_simd::Hash as Blake2bHash;
use corez::io::{self, Read, Write};
use orchard::{
    Proof,
    bundle::{
        commitments::{hash_ironwood_opaque_payload, hash_opaque_payload_hashes},
        opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
    },
    note::{ExtractedNoteCommitment, Nullifier, Rho},
    note_encryption::JoinSplitOutput,
};
use zcash_note_encryption::{COMPACT_NOTE_SIZE, EphemeralKeyBytes};
use zcash_protocol::{
    TxId,
    consensus::BranchId,
    encoding::{CompactSize, MAX_COMPACT_SIZE, Vector},
    value::{ZatBalance, Zatoshis},
};

use super::{
    BundleData, BundleId, BundleType, Envelope, Header, IronwoodBundle, MAX_V7_EXPIRY_HEIGHT,
    OrchardBundle, V7Fields, digest::hasher,
};
use crate::{
    encoding::StateWrite,
    transaction::{
        Authorized, Transaction, TransactionData, TxVersion,
        txid::{TxIdDigester, to_txid},
    },
};

#[cfg(feature = "recovery-transaction")]
mod build;
#[cfg(feature = "recovery-transaction")]
pub use build::EncryptedWitness;
#[cfg(feature = "recovery-verification")]
mod verify;
#[cfg(feature = "recovery-verification")]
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

/// How many notes one proof for old Orchard notes spends.
const ORCHARD_INPUTS: usize = 10;
/// The length of a memo.
const MEMO_SIZE: usize = 512;
/// The byte that marks a payment. No other values than this and [`KEY_SWITCH_TAG`] are valid,
/// and their bits do not have the meaning of the flags in ZIP 248's bundles.
const PAYMENT_TAG: u8 = 1;
/// The byte that marks a key switch.
const KEY_SWITCH_TAG: u8 = 3;

/// Why a transaction is malformed.
#[derive(Debug)]
pub enum Error {
    /// The transaction is not in the NU9 branch.
    Branch,
    /// A payload does not decode, or has bytes left over.
    Encoding(io::Error),
    /// An output could not be encrypted.
    #[cfg(feature = "recovery-transaction")]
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
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Branch => f.write_str("the NU9 branch is required"),
            Error::Encoding(error) => write!(f, "invalid bundle payload: {error}"),
            #[cfg(feature = "recovery-transaction")]
            Error::Encryption(error) => write!(f, "output encryption failed: {error}"),
            Error::Bundles => f.write_str("unexpected bundles"),
            Error::Size => f.write_str("unsupported JoinSplit size"),
            Error::DuplicateNullifier => f.write_str("repeated nullifier"),
            Error::Balance => f.write_str("the value balances do not pay the fee"),
            Error::Expiry => f.write_str("expiry height out of range"),
            Error::Proofs => f.write_str("missing or extra proofs"),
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

/// What a proof for notes of the closed Orchard pool spends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrchardSpend {
    /// The nullifier of each input, or the value that an unused input reveals in its place.
    pub nullifiers: [Nullifier; ORCHARD_INPUTS],
    /// The value that leaves the pool.
    pub value_balance: Zatoshis,
}

/// What a transaction does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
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

/// The Orchard bundle of a key switch that spends Orchard notes. Its proofs are unverified,
/// and authorize nothing without those of the [`IronwoodJoinSplits`].
#[derive(Clone, Debug)]
pub struct OrchardKeySwitch {
    spends: Vec<OrchardSpend>,
    pub(in crate::transaction) balance: ZatBalance,
    anchor: [u8; 32],
    proofs: Vec<Proof>,
}

/// BLAKE2b-256 of what `write` writes, under `personalization`.
fn hash(
    personalization: &[u8; 16],
    write: impl FnOnce(&mut StateWrite) -> io::Result<()>,
) -> Blake2bHash {
    let mut state = hasher(personalization);
    write(&mut state).expect("a hasher takes every write");
    state.finalize()
}

/// Reads `N` bytes.
fn array<const N: usize>(reader: &mut &[u8]) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    reader.read_exact(&mut bytes)?;
    Ok(bytes)
}

/// Reads a canonical nullifier.
fn read_nullifier(reader: &mut &[u8]) -> io::Result<Nullifier> {
    Option::from(Nullifier::from_bytes(&array(reader)?)).ok_or_else(|| invalid("nullifier"))
}

/// Reads a value balance within the money range.
fn read_balance(reader: &mut &[u8]) -> io::Result<ZatBalance> {
    ZatBalance::from_i64_le_bytes(array(reader)?).map_err(|_| invalid("value balance"))
}

/// The error for a field whose encoding stands for no value.
fn invalid(field: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, field)
}

/// Measure one envelope entry with its wire encoder, without copying proof bytes.
struct PayloadBudget(usize);

impl PayloadBudget {
    fn new() -> Self {
        Self(MAX_COMPACT_SIZE as usize)
    }
}

impl Write for PayloadBudget {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0 = self
            .0
            .checked_sub(bytes.len())
            .ok_or_else(|| invalid("bundle exceeds the v7 payload limit"))?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Reads `count` proofs.
fn read_proofs(reader: &mut &[u8], count: usize) -> io::Result<Vec<Proof>> {
    (0..count)
        .map(|_| Vector::read_bytes(&mut *reader).map(Proof::new))
        .collect()
}

/// Writes the authorizing data of either bundle.
fn write_proofs<'a>(
    mut writer: impl Write,
    anchor: &[u8; 32],
    proofs: impl IntoIterator<Item = &'a [u8]>,
) -> io::Result<()> {
    writer.write_all(anchor)?;
    for proof in proofs {
        CompactSize::write(&mut writer, proof.len())?;
        writer.write_all(proof)?;
    }
    Ok(())
}

/// The sum of `balances`, if it is an amount of money.
fn total(balances: impl Iterator<Item = ZatBalance>) -> Result<ZatBalance, Error> {
    // Bounded by the number of proofs times the money supply, far below an i128.
    let total: i128 = balances.map(|balance| i128::from(i64::from(balance))).sum();
    i64::try_from(total)
        .ok()
        .and_then(|total| ZatBalance::from_i64(total).ok())
        .ok_or(Error::Balance)
}

/// Whether no nullifier of `list` repeats.
fn distinct<'a>(list: impl IntoIterator<Item = &'a Nullifier>) -> bool {
    let mut seen = BTreeSet::new();
    list.into_iter()
        .all(|nullifier| seen.insert(nullifier.to_bytes()))
}

impl JoinSplit {
    /// Writes its number of inputs and outputs.
    fn write_size(&self, mut writer: impl Write) -> io::Result<()> {
        CompactSize::write(&mut writer, self.nullifiers.len())?;
        CompactSize::write(&mut writer, self.outputs.len())
    }

    /// The proof shape, or `None` for an unsupported pair of counts before construction.
    pub fn shape(&self) -> Option<JoinSplitShape> {
        JoinSplitShape::from_dimensions(self.nullifiers.len(), self.outputs.len())
    }

    /// Writes its encoding.
    fn write(&self, mut writer: impl Write) -> io::Result<()> {
        self.write_size(&mut writer)?;
        for nullifier in &self.nullifiers {
            writer.write_all(&nullifier.to_bytes())?;
        }
        writer.write_all(&self.value_balance.to_i64_le_bytes())?;
        for output in &self.outputs {
            writer.write_all(&output.cmx().to_bytes())?;
            writer.write_all(&output.ephemeral_key().0)?;
            writer.write_all(output.enc_ciphertext())?;
            writer.write_all(output.out_ciphertext())?;
        }
        Ok(())
    }

    /// Reads what [`Self::write`] writes, if it has a size that some transaction can have.
    fn read(reader: &mut &[u8]) -> io::Result<Self> {
        let inputs = CompactSize::read_t(&mut *reader)?;
        let outputs = CompactSize::read_t(&mut *reader)?;
        JoinSplitShape::from_dimensions(inputs, outputs).ok_or(Error::Size)?;
        Ok(Self {
            nullifiers: (0..inputs)
                .map(|_| read_nullifier(reader))
                .collect::<io::Result<_>>()?,
            value_balance: read_balance(reader)?,
            outputs: (0..outputs)
                .map(|_| {
                    let cmx = ExtractedNoteCommitment::from_bytes(&array(reader)?);
                    Ok(JoinSplitOutput::from_parts(
                        Option::from(cmx).ok_or_else(|| invalid("note commitment"))?,
                        EphemeralKeyBytes(array(reader)?),
                        array(reader)?,
                        array(reader)?,
                    ))
                })
                .collect::<io::Result<_>>()?,
        })
    }
}

impl OrchardSpend {
    /// Writes its encoding.
    fn write(&self, mut writer: impl Write) -> io::Result<()> {
        for nullifier in &self.nullifiers {
            writer.write_all(&nullifier.to_bytes())?;
        }
        writer.write_all(&self.value_balance.to_i64_le_bytes())
    }

    /// Reads what [`Self::write`] writes.
    fn read(reader: &mut &[u8]) -> io::Result<Self> {
        let nullifiers = (0..ORCHARD_INPUTS)
            .map(|_| read_nullifier(reader))
            .collect::<io::Result<Vec<_>>>()?;
        Ok(Self {
            nullifiers: (nullifiers.try_into()).expect("it has the length of the range"),
            value_balance: Zatoshis::try_from(read_balance(reader)?)
                .map_err(|_| invalid("Orchard value balance"))?,
        })
    }
}

impl IronwoodJoinSplits {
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
    fn authorize(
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

    /// Reads the bundle without its proofs.
    pub(super) fn read_effects(reader: &mut &[u8]) -> io::Result<Self> {
        let count: usize = CompactSize::read_t(&mut *reader)?;
        let joinsplits = (0..count)
            .map(|_| JoinSplit::read(reader))
            .collect::<io::Result<_>>()?;
        let commitment = match array(reader)? {
            [PAYMENT_TAG] => None,
            [KEY_SWITCH_TAG] => Some(array(reader)?),
            _ => return Err(invalid("tag")),
        };
        let (payloads, []) = core::mem::take(reader).as_chunks::<OPAQUE_PAYLOAD_LEN>() else {
            return Err(invalid("payloads"));
        };
        let payloads = (payloads.iter())
            .map(|payload| OpaquePayload::from_bytes(payload.to_vec()).expect("its exact length"))
            .collect();
        Ok(Self::new(joinsplits, commitment, payloads)?)
    }

    /// Writes what [`Self::read_effects`] reads.
    pub(super) fn write_effects(&self, mut writer: impl Write) -> io::Result<()> {
        CompactSize::write(&mut writer, self.joinsplits.len())?;
        for joinsplit in &self.joinsplits {
            joinsplit.write(&mut writer)?;
        }
        self.write_tag(&mut writer)?;
        for payload in &self.payloads {
            writer.write_all(payload.as_bytes())?;
        }
        Ok(())
    }

    /// Writes the tag byte, and the key commitment of a key switch.
    fn write_tag(&self, mut writer: impl Write) -> io::Result<()> {
        match &self.commitment {
            None => writer.write_all(&[PAYMENT_TAG]),
            Some(commitment) => {
                writer.write_all(&[KEY_SWITCH_TAG])?;
                writer.write_all(commitment)
            }
        }
    }

    /// Reads the proofs that these effects need.
    pub(super) fn read_auth(&mut self, reader: &mut &[u8]) -> io::Result<()> {
        let anchor = array(reader)?;
        let proofs = read_proofs(reader, self.joinsplits.len())?;
        let authorization = (self.commitment.is_some())
            .then(|| Vector::read_bytes(reader))
            .transpose()?;
        Ok(self.authorize(anchor, proofs, authorization)?)
    }

    /// Writes what [`Self::read_auth`] reads.
    pub(super) fn write_auth(&self, writer: impl Write) -> io::Result<()> {
        let proofs = self.proofs.iter().map(AsRef::as_ref);
        write_proofs(
            writer,
            &self.anchor,
            proofs.chain(self.authorization.as_deref()),
        )
    }

    /// The bundle's digest in the transaction identifier. Like that of ZIP 248's Ironwood
    /// bundle, it hashes what a light client scans, the memos and the rest apart. As in the
    /// draft ZIP for opaque payloads, it takes only the hash of each payload, which is all
    /// that a hardware wallet gets.
    pub fn effects_digest(&self) -> Blake2bHash {
        let (mut compact, mut memos, mut rest) = (
            hasher(b"ZTxIdIrnJSplCHsh"),
            hasher(b"ZTxIdIrnJSplMHsh"),
            hasher(b"ZTxIdIrnJSplNHsh"),
        );
        let mut write = || {
            for joinsplit in &self.joinsplits {
                for nullifier in &joinsplit.nullifiers {
                    compact.write_all(&nullifier.to_bytes())?;
                }
                joinsplit.write_size(&mut rest)?;
                rest.write_all(&joinsplit.value_balance.to_i64_le_bytes())?;
                for output in &joinsplit.outputs {
                    let (note, tail) = output.enc_ciphertext().split_at(COMPACT_NOTE_SIZE);
                    let (memo, tag) = tail.split_at(MEMO_SIZE);
                    compact.write_all(&output.cmx().to_bytes())?;
                    compact.write_all(&output.ephemeral_key().0)?;
                    compact.write_all(note)?;
                    memos.write_all(memo)?;
                    rest.write_all(tag)?;
                    rest.write_all(output.out_ciphertext())?;
                }
            }
            io::Result::Ok(())
        };
        write().expect("a hasher takes every write");
        let payloads: Vec<_> = (self.payloads.iter())
            .map(hash_ironwood_opaque_payload)
            .collect();
        let payloads = hash_opaque_payload_hashes(&payloads, payloads.len())
            .expect("every JoinSplit has an output");
        hash(b"ZTxIdIrnJSpl_Hsh", |writer| {
            writer.write_all(compact.finalize().as_bytes())?;
            writer.write_all(memos.finalize().as_bytes())?;
            writer.write_all(rest.finalize().as_bytes())?;
            self.write_tag(&mut *writer)?;
            writer.write_all(payloads.as_bytes())
        })
    }

    /// The bundle's digest in the commitment to authorizing data.
    pub fn auth_digest(&self) -> Blake2bHash {
        hash(b"ZTxAuthIrnJSpl_H", |writer| self.write_auth(writer))
    }
}

impl OrchardKeySwitch {
    /// Checks the bundle's effects.
    fn new(spends: Vec<OrchardSpend>) -> Result<Self, Error> {
        // The bundle is left out if there are none.
        if spends.is_empty() {
            return Err(Error::Bundles);
        }
        if !distinct(spends.iter().flat_map(|spend| &spend.nullifiers)) {
            return Err(Error::DuplicateNullifier);
        }
        Ok(Self {
            balance: total(spends.iter().map(|spend| spend.value_balance.into()))?,
            spends,
            anchor: [0; 32],
            proofs: Vec::new(),
        })
    }

    /// The Orchard notes that the key switch spends.
    pub fn spends(&self) -> &[OrchardSpend] {
        &self.spends
    }

    /// The final root of the Orchard recovery tree.
    pub fn anchor(&self) -> [u8; 32] {
        self.anchor
    }

    /// Attaches the proofs, if none is missing or empty.
    fn authorize(&mut self, anchor: [u8; 32], proofs: Vec<Proof>) -> Result<(), Error> {
        if proofs.len() != self.spends.len() || proofs.iter().any(|proof| proof.as_ref().is_empty())
        {
            return Err(Error::Proofs);
        }
        self.anchor = anchor;
        self.proofs = proofs;
        Ok(())
    }

    /// Reads the bundle without its proofs.
    pub(super) fn read_effects(reader: &mut &[u8]) -> io::Result<Self> {
        let spends = Vector::read(reader, |r| OrchardSpend::read(r))?;
        Ok(Self::new(spends)?)
    }

    /// Writes what [`Self::read_effects`] reads.
    pub(super) fn write_effects(&self, mut writer: impl Write) -> io::Result<()> {
        CompactSize::write(&mut writer, self.spends.len())?;
        self.write_spends(writer)
    }

    /// Writes the spends without their number.
    fn write_spends(&self, mut writer: impl Write) -> io::Result<()> {
        (self.spends.iter()).try_for_each(|spend| spend.write(&mut writer))
    }

    /// Reads the proofs that these effects need.
    pub(super) fn read_auth(&mut self, reader: &mut &[u8]) -> io::Result<()> {
        let anchor = array(reader)?;
        let proofs = read_proofs(reader, self.spends.len())?;
        Ok(self.authorize(anchor, proofs)?)
    }

    /// Writes what [`Self::read_auth`] reads.
    pub(super) fn write_auth(&self, writer: impl Write) -> io::Result<()> {
        write_proofs(writer, &self.anchor, self.proofs.iter().map(AsRef::as_ref))
    }

    /// The bundle's digest in the transaction identifier.
    pub fn effects_digest(&self) -> Blake2bHash {
        hash(b"ZTxIdOrchRecHash", |writer| self.write_spends(writer))
    }

    /// The bundle's digest in the commitment to authorizing data.
    pub fn auth_digest(&self) -> Blake2bHash {
        hash(b"ZTxAuthOrchRecHs", |writer| self.write_auth(writer))
    }
}

impl Effects {
    /// Checks the transaction effects and the size of each encoded bundle.
    /// Each JoinSplit contributes its payloads in output order.
    pub fn new(
        header: Header,
        fee: Zatoshis,
        kind: Kind,
        encrypted: Vec<EncryptedJoinSplit>,
    ) -> Result<Self, Error> {
        let mut joinsplits = Vec::with_capacity(encrypted.len());
        let mut payloads = Vec::new();
        for item in encrypted {
            joinsplits.push(item.joinsplit);
            payloads.extend(item.payloads);
        }
        let (commitment, orchard) = match kind {
            Kind::Payment => (None, Vec::new()),
            Kind::KeySwitch {
                commitment,
                orchard,
            } => (Some(commitment), orchard),
        };
        let joinsplits = IronwoodJoinSplits::new(joinsplits, commitment, payloads)?;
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
        if orchard.is_some() && joinsplits.commitment.is_none() {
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
pub(super) fn read(envelope: &Envelope) -> Result<Transaction, Error> {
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

impl<A: crate::transaction::Authorization> TransactionData<A> {
    /// The JoinSplits of a key switch or a Bonsai payment. Verify them with
    /// [`Transaction::verify_pq_shielded`].
    pub fn ironwood_joinsplits(&self) -> Option<&IronwoodJoinSplits> {
        match &self.ironwood_bundle {
            Some(IronwoodBundle::JoinSplit(bundle)) => Some(bundle),
            _ => None,
        }
    }

    /// The Orchard notes that a key switch spends, if any.
    pub fn orchard_key_switch(&self) -> Option<&OrchardKeySwitch> {
        match &self.orchard_bundle {
            Some(OrchardBundle::KeySwitch(bundle)) => Some(bundle),
            _ => None,
        }
    }
}

/// Regtest relay actions for the input count of each JoinSplit and the number
/// of Orchard spend proofs. Returns `None` for incompatible counts or overflow.
pub fn logical_actions(joinsplits: &[usize], orchard_spends: usize) -> Option<u32> {
    fee_inputs(joinsplits, orchard_spends)?.logical_actions()
}

/// Regtest relay fee to quote before selecting notes.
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
