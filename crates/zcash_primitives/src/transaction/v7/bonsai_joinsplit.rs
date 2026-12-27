//! Experimental wire format for the transactions of a wallet with a Bonsai key: the key
//! switch, which moves its old notes to addresses that commit to the key, and the payments
//! that the key then signs. This registers neither bundle and enables them on no network.
//!
//! Parsing checks structure only. Enable `ironwood-joinsplit-verification` to verify the
//! proofs, or `ironwood-joinsplit-transaction` to build a transaction too. A node must
//! separately check activation, both anchors, spent nullifiers and fee policy.
//!
//! The effects of the Ironwood bundle are its JoinSplits, a tag byte, the key commitment of
//! a key switch, and then the payload of every output. Those of the Orchard bundle, which
//! only a key switch has, are the closed pool's notes that it spends. Anchors are authorizing
//! data, so a wallet can pick them after its hardware wallet has approved the transaction.

use alloc::{collections::BTreeSet, vec, vec::Vec};
use core::{fmt, num::NonZeroI64};

use blake2b_simd::Params;
use corez::io::{self, Read};
use orchard::{
    bundle::{
        commitments::{hash_ironwood_opaque_payload, hash_opaque_payload_hashes},
        opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
    },
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::JoinSplitOutput,
};
use zcash_note_encryption::{COMPACT_NOTE_SIZE, EphemeralKeyBytes};
use zcash_protocol::{
    TxId,
    encoding::{CompactSize, Vector},
    value::{ZatBalance, Zatoshis},
};

use super::{
    BundleData, BundleId, BundleType, BundleVariant, Envelope, EnvelopeError, Header,
    MAX_V7_EXPIRY_HEIGHT, ValuePoolDelta, digest,
};

#[cfg(feature = "ironwood-joinsplit-transaction")]
mod build;
#[cfg(feature = "ironwood-joinsplit-verification")]
mod verify;

/// Provisional identifier of the JoinSplits, pending registration.
pub const BONSAI_JOINSPLIT: BundleId = BundleId::new(BundleType::IRONWOOD, BundleVariant::new(4));

/// Provisional identifier of a key switch's Orchard spends, pending registration.
pub const ORCHARD_KEY_SWITCH: BundleId = BundleId::new(BundleType::ORCHARD, BundleVariant::new(4));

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

/// Why every digest here fits in 32 bytes.
const DIGEST_SIZE: &str = "the hash length is 32 bytes";

/// Why a transaction is malformed.
#[derive(Debug)]
pub enum Error {
    /// The generic v7 rules failed.
    Envelope(EnvelopeError),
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
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Envelope(error) => write!(f, "{error}"),
            Error::Encoding(error) => write!(f, "invalid bundle payload: {error}"),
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

/// The effects of a transaction, which fix its identifier before anything is proved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Effects {
    header: Header,
    fee: Zatoshis,
    kind: Kind,
    joinsplits: Vec<JoinSplit>,
    payloads: Vec<OpaquePayload>,
}

/// The proofs of a transaction, and the anchors that they are for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Authorization {
    /// The root of the Ironwood recovery tree that every JoinSplit spends from.
    pub anchor: [u8; 32],
    /// The proof of each JoinSplit.
    pub proofs: Vec<Vec<u8>>,
    /// What only a key switch has.
    pub key_switch: Option<KeySwitchAuthorization>,
}

/// The rest of a key switch's proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeySwitchAuthorization {
    /// The proof that whoever holds the spending key approved the transaction.
    pub proof: Vec<u8>,
    /// The final root of the Orchard recovery tree and the proof of each Orchard spend, if
    /// it has any.
    pub orchard: Option<([u8; 32], Vec<Vec<u8>>)>,
}

/// A structurally valid transaction. Its proofs are still unverified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transaction {
    effects: Effects,
    authorization: Authorization,
}

/// BLAKE2b-256 of `parts` under `personalization`.
fn hash(personalization: &[u8; 16], parts: &[&[u8]]) -> [u8; 32] {
    let mut state = Params::new()
        .hash_length(32)
        .personal(personalization)
        .to_state();
    for part in parts {
        state.update(part);
    }
    (state.finalize().as_bytes().try_into()).expect(DIGEST_SIZE)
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

/// Appends the length of `list`.
fn put_len<T>(data: &mut Vec<u8>, list: &[T]) {
    CompactSize::write(data, list.len()).expect("a Vec takes every write");
}

/// Reads `count` proofs.
fn read_proofs(reader: &mut &[u8], count: usize) -> io::Result<Vec<Vec<u8>>> {
    (0..count)
        .map(|_| Vector::read_bytes(&mut *reader))
        .collect()
}

/// Whether no nullifier of `list` repeats.
fn distinct<'a>(list: impl IntoIterator<Item = &'a Nullifier>) -> bool {
    let mut seen = BTreeSet::new();
    list.into_iter()
        .all(|nullifier| seen.insert(nullifier.to_bytes()))
}

impl JoinSplit {
    /// Appends its number of inputs and outputs.
    fn put_size(&self, data: &mut Vec<u8>) {
        put_len(data, &self.nullifiers);
        put_len(data, &self.outputs);
    }

    /// Its number of inputs and outputs.
    fn size(&self) -> (usize, usize) {
        (self.nullifiers.len(), self.outputs.len())
    }

    /// Appends its encoding.
    fn put(&self, data: &mut Vec<u8>) {
        self.put_size(data);
        for nullifier in &self.nullifiers {
            data.extend(nullifier.to_bytes());
        }
        data.extend(self.value_balance.to_i64_le_bytes());
        for output in &self.outputs {
            data.extend(output.cmx().to_bytes());
            data.extend(output.ephemeral_key().0);
            data.extend(output.enc_ciphertext());
            data.extend(output.out_ciphertext());
        }
    }

    /// Reads what [`Self::put`] writes, if it has a size that some transaction can have.
    fn read(reader: &mut &[u8]) -> Result<Self, Error> {
        let inputs = CompactSize::read_t(&mut *reader)?;
        let outputs = CompactSize::read_t(&mut *reader)?;
        let size = (inputs, outputs);
        if !has_size(size, false) && !has_size(size, true) {
            return Err(Error::Size);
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
    /// Appends its encoding.
    fn put(&self, data: &mut Vec<u8>) {
        for nullifier in &self.nullifiers {
            data.extend(nullifier.to_bytes());
        }
        data.extend(self.value_balance.to_i64_le_bytes());
    }

    /// Reads what [`Self::put`] writes.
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

impl Effects {
    /// Checks the effects of a transaction. `payloads` has one entry for each output, in the
    /// order of `joinsplits` and their outputs.
    pub fn new(
        header: Header,
        fee: Zatoshis,
        kind: Kind,
        joinsplits: Vec<JoinSplit>,
        payloads: Vec<OpaquePayload>,
    ) -> Result<Self, Error> {
        let effects = Self {
            header,
            fee,
            kind,
            joinsplits,
            payloads,
        };
        if header.consensus_branch_id == 0 {
            return Err(Error::Envelope(EnvelopeError::ZeroConsensusBranchId));
        }
        if header.expiry_height > MAX_V7_EXPIRY_HEIGHT {
            return Err(Error::Expiry);
        }
        let key_switch = matches!(effects.kind, Kind::KeySwitch { .. });
        let outputs: usize = effects.joinsplits.iter().map(|js| js.outputs.len()).sum();
        if effects.joinsplits.is_empty()
            || !(effects.joinsplits.iter()).all(|js| has_size(js.size(), key_switch))
            || effects.payloads.len() != outputs
        {
            return Err(Error::Size);
        }
        if !distinct(effects.joinsplits.iter().flat_map(|js| &js.nullifiers))
            || !distinct(effects.orchard().iter().flat_map(|spend| &spend.nullifiers))
        {
            return Err(Error::DuplicateNullifier);
        }
        effects.value_pool_deltas()?;
        Ok(effects)
    }

    /// The common transaction fields.
    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The fee, which is all the value that leaves the two pools.
    pub fn fee(&self) -> Zatoshis {
        self.fee
    }

    /// What the transaction does.
    pub fn kind(&self) -> &Kind {
        &self.kind
    }

    /// The JoinSplits, whose outputs enter the note commitment tree in this order.
    pub fn joinsplits(&self) -> &[JoinSplit] {
        &self.joinsplits
    }

    /// The payload of every output, in the same order.
    pub fn payloads(&self) -> &[OpaquePayload] {
        &self.payloads
    }

    /// The Orchard notes that a key switch spends.
    pub fn orchard(&self) -> &[OrchardSpend] {
        match &self.kind {
            Kind::Payment => &[],
            Kind::KeySwitch { orchard, .. } => orchard,
        }
    }

    /// The nonzero value pool deltas, in encoding order. Fails if they do not sum to zero.
    fn value_pool_deltas(&self) -> Result<Vec<ValuePoolDelta>, Error> {
        // Bounded by the number of proofs times the money supply, far below an i128.
        let orchard: i128 = (self.orchard().iter())
            .map(|spend| i128::from(u64::from(spend.value_balance)))
            .sum();
        let ironwood: i128 = (self.joinsplits.iter())
            .map(|js| i128::from(i64::from(js.value_balance)))
            .sum();
        let fee = i128::from(u64::from(self.fee));
        if orchard + ironwood != fee {
            return Err(Error::Balance);
        }
        [
            (ORCHARD_KEY_SWITCH, orchard),
            (BONSAI_JOINSPLIT, ironwood),
            (BundleId::FEE, -fee),
        ]
        .into_iter()
        .filter_map(|(bundle, value)| {
            let value = i64::try_from(value)
                .ok()
                .and_then(|v| ZatBalance::from_i64(v).ok());
            match value.map(|value| NonZeroI64::new(value.into())) {
                None => Some(Err(Error::Balance)),
                Some(value) => value.map(|value| Ok(ValuePoolDelta { bundle, value })),
            }
        })
        .collect()
    }

    /// The tag byte, and the key commitment of a key switch.
    fn tag(&self) -> Vec<u8> {
        match &self.kind {
            Kind::Payment => vec![PAYMENT_TAG],
            Kind::KeySwitch { commitment, .. } => [&[KEY_SWITCH_TAG], &commitment[..]].concat(),
        }
    }

    /// The effecting payloads, in encoding order.
    fn bundles(&self) -> Vec<BundleData> {
        let mut bundles = Vec::new();
        if !self.orchard().is_empty() {
            let mut data = Vec::new();
            put_len(&mut data, self.orchard());
            self.orchard().iter().for_each(|spend| spend.put(&mut data));
            bundles.push(BundleData {
                bundle: ORCHARD_KEY_SWITCH,
                data,
            });
        }
        let mut data = Vec::new();
        put_len(&mut data, &self.joinsplits);
        self.joinsplits.iter().for_each(|js| js.put(&mut data));
        data.extend(self.tag());
        for payload in &self.payloads {
            data.extend(payload.as_bytes());
        }
        bundles.push(BundleData {
            bundle: BONSAI_JOINSPLIT,
            data,
        });
        bundles
    }

    /// The transaction identifier, which the proofs do not change.
    pub fn txid(&self) -> TxId {
        let deltas = self.value_pool_deltas().expect("checked effects");
        let orchard =
            (!self.orchard().is_empty()).then(|| (ORCHARD_KEY_SWITCH, self.orchard_digest()));
        let joinsplits = (BONSAI_JOINSPLIT, self.joinsplits_digest());
        let digest = digest::txid_digest(
            self.header.consensus_branch_id,
            digest::header_digest(&self.header),
            digest::value_pool_deltas_digest(&deltas),
            digest::effects_bundles_digest(orchard.into_iter().chain([joinsplits])),
        );
        TxId::from_bytes(digest.as_bytes().try_into().expect(DIGEST_SIZE))
    }

    /// The effects digest of the Orchard bundle.
    fn orchard_digest(&self) -> [u8; 32] {
        let mut spends = Vec::new();
        self.orchard()
            .iter()
            .for_each(|spend| spend.put(&mut spends));
        hash(b"ZTxIdOrchRecHash", &[&spends])
    }

    /// The effects digest of the JoinSplits. Like that of ZIP 248's Ironwood bundle, it
    /// hashes what a light client scans, the memos and the rest apart. As in the draft ZIP
    /// for opaque payloads, it takes only the hash of each payload, which is all that a
    /// hardware wallet gets.
    fn joinsplits_digest(&self) -> [u8; 32] {
        let (mut compact, mut memos, mut rest) = (Vec::new(), Vec::new(), Vec::new());
        for joinsplit in &self.joinsplits {
            for nullifier in &joinsplit.nullifiers {
                compact.extend(nullifier.to_bytes());
            }
            joinsplit.put_size(&mut rest);
            rest.extend(joinsplit.value_balance.to_i64_le_bytes());
            for output in &joinsplit.outputs {
                let (note, tail) = output.enc_ciphertext().split_at(COMPACT_NOTE_SIZE);
                let (memo, tag) = tail.split_at(MEMO_SIZE);
                compact.extend(output.cmx().to_bytes());
                compact.extend(output.ephemeral_key().0);
                compact.extend(note);
                memos.extend(memo);
                rest.extend(tag);
                rest.extend(output.out_ciphertext());
            }
        }
        let payloads: Vec<_> = (self.payloads.iter())
            .map(hash_ironwood_opaque_payload)
            .collect();
        let payloads = hash_opaque_payload_hashes(&payloads, payloads.len())
            .expect("every JoinSplit has an output");
        hash(
            b"ZTxIdIrnJSpl_Hsh",
            &[
                &hash(b"ZTxIdIrnJSplCHsh", &[&compact]),
                &hash(b"ZTxIdIrnJSplMHsh", &[&memos]),
                &hash(b"ZTxIdIrnJSplNHsh", &[&rest]),
                &self.tag(),
                payloads.as_bytes(),
            ],
        )
    }

    /// Attaches the proofs. This checks that none is missing, but verifies nothing.
    pub fn authorize(self, authorization: Authorization) -> Result<Transaction, Error> {
        let key_switch = authorization.key_switch.as_ref();
        let orchard = key_switch.and_then(|key_switch| key_switch.orchard.as_ref());
        let orchard_proofs = orchard.map_or(&[][..], |(_, proofs)| proofs);
        let mut proofs = (authorization.proofs.iter())
            .chain(orchard_proofs)
            .chain(key_switch.map(|key_switch| &key_switch.proof));
        if key_switch.is_some() != matches!(self.kind, Kind::KeySwitch { .. })
            || orchard.is_some() == self.orchard().is_empty()
            || authorization.proofs.len() != self.joinsplits.len()
            || orchard_proofs.len() != self.orchard().len()
            || proofs.any(|proof| proof.is_empty())
        {
            return Err(Error::Proofs);
        }
        Ok(Transaction {
            effects: self,
            authorization,
        })
    }

    /// Reads the effects of `envelope`.
    fn parse(envelope: &Envelope) -> Result<Self, Error> {
        let (orchard, joinsplits) = split_bundles(envelope.effect_bundles())?;
        let orchard = match orchard {
            None => vec![],
            Some(bundle) => {
                let spends =
                    bundle.decode(|reader| Vector::read(reader, |r| OrchardSpend::read(r)))?;
                // The bundle is left out if there are none.
                if spends.is_empty() {
                    return Err(Error::Bundles);
                }
                spends
            }
        };

        let mut reader = &joinsplits.data[..];
        let count: usize = CompactSize::read_t(&mut reader)?;
        let joinsplits = (0..count)
            .map(|_| JoinSplit::read(&mut reader))
            .collect::<Result<Vec<_>, _>>()?;
        let kind = match array(&mut reader)? {
            [PAYMENT_TAG] if orchard.is_empty() => Kind::Payment,
            [KEY_SWITCH_TAG] => Kind::KeySwitch {
                commitment: array(&mut reader)?,
                orchard,
            },
            _ => return Err(Error::Bundles),
        };
        let (payloads, []) = reader.as_chunks::<OPAQUE_PAYLOAD_LEN>() else {
            return Err(invalid("payloads").into());
        };
        let payloads = (payloads.iter())
            .map(|payload| OpaquePayload::from_bytes(payload.to_vec()).expect("its exact length"))
            .collect();

        let fee = envelope.value_pool_delta(BundleType::FEE);
        let fee = fee.checked_neg().map(Zatoshis::from_nonnegative_i64);
        let Some(Ok(fee)) = fee else {
            return Err(Error::Balance);
        };
        let effects = Self::new(*envelope.header(), fee, kind, joinsplits, payloads)?;
        if effects.value_pool_deltas()? != envelope.value_pool_deltas() {
            return Err(Error::Balance);
        }
        Ok(effects)
    }
}

/// The Orchard bundle, if any, and the JoinSplit bundle of a map that has no others.
fn split_bundles(map: &[BundleData]) -> Result<(Option<&BundleData>, &BundleData), Error> {
    let (orchard, joinsplits) = match map {
        [joinsplits] => (None, joinsplits),
        [orchard, joinsplits] => (Some(orchard), joinsplits),
        _ => return Err(Error::Bundles),
    };
    if orchard.is_some_and(|bundle| bundle.bundle != ORCHARD_KEY_SWITCH)
        || joinsplits.bundle != BONSAI_JOINSPLIT
    {
        return Err(Error::Bundles);
    }
    Ok((orchard, joinsplits))
}

impl Authorization {
    /// The authorizing payloads, in encoding order.
    fn bundles(&self) -> Vec<BundleData> {
        let key_switch = self.key_switch.as_ref();
        let orchard = key_switch.and_then(|key_switch| key_switch.orchard.as_ref());
        let key_switch_proof = key_switch.map(|key_switch| &key_switch.proof);
        let bundle = |bundle, anchor: &[u8; 32], proofs: &[&Vec<u8>]| {
            let mut data = anchor.to_vec();
            for proof in proofs {
                put_len(&mut data, proof);
                data.extend(*proof);
            }
            BundleData { bundle, data }
        };
        let joinsplits: Vec<_> = self.proofs.iter().chain(key_switch_proof).collect();
        orchard
            .map(|(anchor, proofs)| {
                bundle(
                    ORCHARD_KEY_SWITCH,
                    anchor,
                    &proofs.iter().collect::<Vec<_>>(),
                )
            })
            .into_iter()
            .chain([bundle(BONSAI_JOINSPLIT, &self.anchor, &joinsplits)])
            .collect()
    }
}

impl Transaction {
    /// Reads a transaction that has these bundles and no others.
    pub fn parse(envelope: &Envelope) -> Result<Self, Error> {
        let effects = Effects::parse(envelope)?;
        let (orchard, joinsplits) = split_bundles(envelope.auth_bundles())?;
        let orchard = orchard
            .map(|bundle| {
                bundle.decode(|reader| {
                    Ok((
                        array(reader)?,
                        read_proofs(reader, effects.orchard().len())?,
                    ))
                })
            })
            .transpose()?;
        let authorization = joinsplits.decode(|reader| {
            Ok(Authorization {
                anchor: array(reader)?,
                proofs: read_proofs(reader, effects.joinsplits.len())?,
                key_switch: match effects.kind {
                    Kind::Payment => None,
                    Kind::KeySwitch { .. } => Some(KeySwitchAuthorization {
                        proof: Vector::read_bytes(reader)?,
                        orchard,
                    }),
                },
            })
        })?;
        effects.authorize(authorization)
    }

    /// What the transaction does.
    pub fn effects(&self) -> &Effects {
        &self.effects
    }

    /// The proofs and their anchors.
    pub fn authorization(&self) -> &Authorization {
        &self.authorization
    }

    /// The envelope to serialize.
    ///
    /// # Panics
    ///
    /// Panics if a bundle is longer than the 32 MiB that the encoding allows, which is more
    /// than a block can hold.
    pub fn envelope(&self) -> Envelope {
        let deltas = self.effects.value_pool_deltas();
        Envelope::new(
            self.effects.header,
            deltas.expect("checked effects"),
            self.effects.bundles(),
            self.authorization.bundles(),
        )
        .expect("the bundles are in order, and each has its effects")
    }

    /// The commitment to the anchors and proofs.
    pub fn auth_digest(&self) -> [u8; 32] {
        let bundles = self.authorization.bundles().into_iter().map(|bundle| {
            let personalization = match bundle.bundle {
                ORCHARD_KEY_SWITCH => b"ZTxAuthOrchRecHs",
                _ => b"ZTxAuthIrnJSpl_H",
            };
            (bundle.bundle, hash(personalization, &[&bundle.data]))
        });
        let bundles = digest::auth_bundles_digest(bundles);
        digest::auth_digest(self.effects.header.consensus_branch_id, bundles)
            .as_bytes()
            .try_into()
            .expect(DIGEST_SIZE)
    }
}

/// Regtest relay policy, like [`super::ironwood_joinsplit::logical_actions`]: 500 bytes
/// of the transaction per action, rounded up from measured proofs. `joinsplits` has the
/// number of inputs of each JoinSplit, 10 in a key switch. Returns `None` for sizes that no
/// transaction has together.
///
/// Six local runs gave proofs of 56 kB for a key switch's authorization, 81 kB for each of
/// its JoinSplits, 83 kB for each Orchard spend, and 71 and 78 kB for a 2x2 and a 5x5
/// payment, whose weights are those of the spending key's payments. Recalibrate if the proof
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
                super::ironwood_joinsplit::logical_actions(inputs)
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
