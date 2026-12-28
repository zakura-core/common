//! Experimental wire format for the transactions of a wallet with a Bonsai key: the key
//! switch, which moves its old notes to addresses that commit to the key, and the payments
//! that the key then signs. Both are ordinary [`Transaction`]s with their own Ironwood and
//! Orchard bundles, which [`Transaction::from_v7_envelope_with_recovery`] reads. No network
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
//!
//! A payment can also have ZIP 248's transparent bundle, with the encoding, signatures and
//! rules it has in any v7 transaction. It holds legacy and post-quantum inputs and outputs.
//! A payment to a transparent address or a vault takes value from its JoinSplits, and one
//! that shields coins can leave every JoinSplit input unused. The JoinSplit proofs commit to
//! the coins that the transparent inputs spend, as every v7 signature does.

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
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::JoinSplitOutput,
};
use transparent::{
    address::Script,
    bundle::{self as legacy, TxIn, TxOut},
    sighash::TransparentAuthorizingContext,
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
    OrchardBundle, PqParts, PqTxOut, V7Fields, digest::hasher, transaction::transparent_bundle,
    transparent::Parts,
};
use crate::{
    encoding::StateWrite,
    transaction::{
        Authorized, Transaction, TransactionData, TxVersion,
        sighash::{SighashError, V7SignatureHashes},
        sighash_v7::SpentOutputs,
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
pub use super::recovery::RecoveryVerifier;

/// How many notes a key switch JoinSplit spends and makes.
const KEY_SWITCH_SIZE: (usize, usize) = (10, 2);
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
// The bundles inside have no proofs or scripts yet, so only `authorize` lets the data out.
#[derive(Clone, Debug)]
pub struct Effects {
    data: TransactionData<Authorized>,
    /// What the transparent inputs spend.
    spent: SpentOutputs,
}

/// The transparent bundle of a payment before its inputs are signed, with the coins that
/// they spend. The lock time is 0.
#[derive(Clone, Debug)]
pub struct UnsignedTransparent {
    /// Its inputs have empty scripts.
    parts: Parts,
    spent: SpentOutputs,
    /// The value of the coins it spends less that of its outputs.
    delta: ZatBalance,
}

impl UnsignedTransparent {
    /// Takes the legacy inputs and outputs, whose authorization has the coins that the inputs
    /// spend, and the post-quantum ones, whose inputs spend `pq_coins` in order.
    pub fn new<A: TransparentAuthorizingContext>(
        bundle: Option<legacy::Bundle<A>>,
        pq: Option<PqParts<A>>,
        pq_coins: &[PqTxOut],
    ) -> Result<Self, Error> {
        let pq_inputs = pq.as_ref().map_or(0, |pq| pq.inputs().len());
        let spent = match &bundle {
            Some(bundle) => SpentOutputs::from_context(
                bundle.vin.len(),
                &bundle.authorization,
                pq_inputs,
                pq_coins,
            ),
            None => SpentOutputs::from_previous(0, &[], pq_inputs, pq_coins),
        }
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

    /// Its number of inputs and outputs.
    fn size(&self) -> (usize, usize) {
        (self.nullifiers.len(), self.outputs.len())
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
        let size = (inputs, outputs);
        if !has_size(size, false) && !has_size(size, true) {
            return Err(Error::Size.into());
        }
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

/// Whether a key switch, or a payment if not `key_switch`, has JoinSplits of `size`.
fn has_size(size: (usize, usize), key_switch: bool) -> bool {
    if key_switch {
        size == KEY_SWITCH_SIZE
    } else {
        matches!(size, (2, 2) | (5, 5))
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
            || !(joinsplits.iter()).all(|js| has_size(js.size(), commitment.is_some()))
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
    /// Checks the effects of a transaction. `payloads` has one entry for each output, in the
    /// order of `joinsplits` and their outputs. Rejects effects too large for a v7 bundle.
    pub fn new(
        header: Header,
        fee: Zatoshis,
        kind: Kind,
        joinsplits: Vec<JoinSplit>,
        payloads: Vec<OpaquePayload>,
    ) -> Result<Self, Error> {
        Self::build(header, fee, kind, joinsplits, payloads, None)
    }

    /// Checks the effects of a payment with a transparent bundle, as [`Self::new`] does
    /// without one. Sign its inputs over [`Self::signature_hashes`].
    pub fn with_transparent(
        header: Header,
        fee: Zatoshis,
        joinsplits: Vec<JoinSplit>,
        payloads: Vec<OpaquePayload>,
        transparent: UnsignedTransparent,
    ) -> Result<Self, Error> {
        let transparent = Some(transparent);
        Self::build(
            header,
            fee,
            Kind::Payment,
            joinsplits,
            payloads,
            transparent,
        )
    }

    /// Checks the effects of either.
    fn build(
        header: Header,
        fee: Zatoshis,
        kind: Kind,
        joinsplits: Vec<JoinSplit>,
        payloads: Vec<OpaquePayload>,
        transparent: Option<UnsignedTransparent>,
    ) -> Result<Self, Error> {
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
    if orchard.is_some() && joinsplits.commitment.is_none() {
        return Err(Error::Bundles);
    }
    // A key switch moves only a wallet's old notes.
    if transparent.is_some() && joinsplits.commitment.is_some() {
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
pub(super) fn read(envelope: &Envelope) -> Result<Transaction, Error> {
    let (transparent, orchard, joinsplits) = split_bundles(envelope.effect_bundles())?;
    let (transparent_auth, orchard_auth, joinsplits_auth) = split_bundles(envelope.auth_bundles())?;
    let transparent = match (transparent, transparent_auth) {
        (None, None) => None,
        (Some(effects), auth) => {
            let (parts, lock_time) = transparent_bundle(effects, auth)?;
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

impl<A: crate::transaction::Authorization> TransactionData<A> {
    /// The JoinSplits of a key switch or a Bonsai payment. Verify them with
    /// [`Transaction::verify_recovery`].
    pub fn ironwood_joinsplits(&self) -> Option<&IronwoodJoinSplits> {
        match &self.ironwood_bundle {
            Some(IronwoodBundle::JoinSplit(bundle)) => Some(bundle),
            _ => None,
        }
    }

    /// Whether this is a payment that a Bonsai key signed, the only kind of transaction with
    /// JoinSplits that can also have a transparent bundle.
    pub(in crate::transaction) fn is_bonsai_payment(&self) -> bool {
        (self.ironwood_joinsplits()).is_some_and(|bundle| bundle.commitment.is_none())
    }

    /// The Orchard notes that a key switch spends, if any.
    pub fn orchard_key_switch(&self) -> Option<&OrchardKeySwitch> {
        match &self.orchard_bundle {
            Some(OrchardBundle::KeySwitch(bundle)) => Some(bundle),
            _ => None,
        }
    }
}

/// Regtest relay policy for ordinary payments and key switches: 500 bytes
/// of the transaction per action, rounded up from measured proofs. `joinsplits` has the
/// number of inputs of each JoinSplit, 10 in a key switch. A transparent bundle adds its own
/// ZIP 317 actions. Returns `None` for sizes that no transaction has together.
///
/// Six local runs gave proofs of 56 kB for a key switch's authorization, 81 kB for each of
/// its JoinSplits, 83 kB for each Orchard spend, and 71 and 78 kB for a 2x2 and a 5x5
/// payment. Recalibrate if the proof
/// or payload format changes.
pub fn logical_actions(joinsplits: &[usize], orchard_spends: usize) -> Option<u32> {
    let key_switch = joinsplits.first()? == &KEY_SWITCH_SIZE.0;
    if !key_switch && orchard_spends > 0 {
        return None;
    }
    let authorization = if key_switch { 120 } else { 0 };
    let orchard = u32::try_from(orchard_spends).ok()?.checked_mul(170)?;
    (joinsplits.iter())
        .map(|&inputs| {
            if key_switch {
                (inputs == KEY_SWITCH_SIZE.0).then_some(180)
            } else {
                match inputs {
                    2 => Some(160),
                    5 => Some(200),
                    _ => None,
                }
            }
        })
        .try_fold(orchard.checked_add(authorization)?, |total, actions| {
            total.checked_add(actions?)
        })
}

/// The minimum relay fee, to quote before selecting notes.
pub fn minimum_fee(joinsplits: &[usize], orchard_spends: usize) -> Option<Zatoshis> {
    let actions = logical_actions(joinsplits, orchard_spends)?;
    Zatoshis::from_u64(400 * u64::from(actions)).ok()
}
