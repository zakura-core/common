//! NU9 Ironwood JoinSplits. Parsing checks structure only.
//! Enable `recovery-verification` to verify proofs without wallet dependencies
//! (disable default features), or `recovery-transaction` to construct them too.
//! Nodes must separately enforce anchor eligibility, spent nullifiers and fee policy.
//!
//! Effects encode the number of pairs as one byte, a 32-byte recovery root,
//! then all pair records in proof order and a trailing array of fixed-size
//! payloads in that same order, including padding. Each input nullifier is also the rho of the
//! output at that index. The authorizing payload is the raw proof, bounded by
//! the envelope's CompactSize limit. The enclosing block limit also applies.
//!
//! The earlier prototype stored each payload inside its record, with the same
//! total length. Such bytes still pass the structural checks here, and decode
//! to the wrong nullifiers, commitments and payloads. Only proof verification
//! rejects them, so do not act on parsed fields before verifying the proof.

use alloc::{vec, vec::Vec};
use core::num::NonZeroI64;
use orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;
use zcash_protocol::{TxId, consensus::BranchId, value::Zatoshis};

use super::{
    BundleData, BundleId, BundleType, Envelope, EnvelopeError, Header, MAX_V7_EXPIRY_HEIGHT,
    ValuePoolDelta,
};

/// Sapling withdrawals into Ironwood. Orchard spends require a key switch.
pub mod closed;

/// Identifier of a spending-key JoinSplit.
pub const IRONWOOD_JOINSPLIT: BundleId = BundleId::IRONWOOD_JOINSPLIT;

/// One input and its associated encrypted output, including padding.
#[derive(Clone, PartialEq, Eq)]
pub struct Pair {
    /// Input nullifier.
    pub nullifier: [u8; 32],
    /// Extracted output commitment.
    pub cmx: [u8; 32],
    /// Ephemeral public key.
    pub epk: [u8; 32],
    /// Encrypted note.
    pub enc_ciphertext: [u8; 580],
    /// Encrypted outgoing plaintext.
    pub out_ciphertext: [u8; 80],
    /// Fixed-size opaque payload.
    pub payload: [u8; OPAQUE_PAYLOAD_LEN],
}

impl Pair {
    const LEN: usize = 32 * 3 + 580 + 80;
    fn encode_record(&self, data: &mut Vec<u8>) {
        data.extend_from_slice(&self.nullifier);
        data.extend_from_slice(&self.cmx);
        data.extend_from_slice(&self.epk);
        data.extend_from_slice(&self.enc_ciphertext);
        data.extend_from_slice(&self.out_ciphertext);
    }

    fn decode(mut data: &[u8], payload: &[u8; OPAQUE_PAYLOAD_LEN]) -> Result<Self, Error> {
        fn take<const N: usize>(data: &mut &[u8]) -> Result<[u8; N], Error> {
            let (field, rest) = data.split_first_chunk::<N>().ok_or(Error::Shape)?;
            *data = rest;
            Ok(*field)
        }
        Ok(Self {
            nullifier: take(&mut data)?,
            cmx: take(&mut data)?,
            epk: take(&mut data)?,
            enc_ciphertext: take(&mut data)?,
            out_ciphertext: take(&mut data)?,
            payload: *payload,
        })
    }
}

/// The count frames both arrays. Check it before slicing untrusted effects.
pub(super) struct Layout<'a> {
    pub(super) header: &'a [u8],
    pub(super) records: &'a [[u8; Pair::LEN]],
    pub(super) payloads: &'a [[u8; OPAQUE_PAYLOAD_LEN]],
}

impl<'a> Layout<'a> {
    pub(super) fn parse(data: &'a [u8]) -> Option<Self> {
        let n = usize::from(*data.first()?);
        if !matches!(n, 2 | 5) || data.len() != 33 + n * (Pair::LEN + OPAQUE_PAYLOAD_LEN) {
            return None;
        }
        let (header, body) = data.split_at(33);
        let (records, payloads) = body.split_at(n * Pair::LEN);
        Some(Self {
            header,
            records: records.as_chunks().0,
            payloads: payloads.as_chunks().0,
        })
    }

    fn pairs(self) -> impl ExactSizeIterator<Item = Pair> + 'a {
        self.records
            .iter()
            .zip(self.payloads)
            .map(|(record, payload)| {
                Pair::decode(record, payload).expect("fixed-width JoinSplit record")
            })
    }
}

/// Invalid recovery transaction structure.
#[derive(Debug)]
pub enum Error {
    /// The generic v7 rules failed.
    Envelope(EnvelopeError),
    /// The typed recovery format requires NU9.
    Branch,
    /// Unexpected maps or bundle identifiers.
    Bundles,
    /// Unsupported pair count or inconsistent lengths.
    Shape,
    /// Input nullifiers must be unique, including fillers.
    DuplicateInput,
    /// The pool balances and fee do not describe a valid payment or withdrawal.
    Balance,
    /// Expiry exceeds the non-coinbase limit.
    Expiry,
    /// The authorizing payload is empty.
    MissingProof,
}

fn check_branch(header: &Header) -> Result<(), Error> {
    if header.consensus_branch_id != u32::from(BranchId::Nu9) {
        return Err(Error::Branch);
    }
    Ok(())
}

/// Checked effects available before proving.
#[derive(Clone, PartialEq, Eq)]
pub struct Effects(Envelope);

fn ironwood_joinsplit_txid(envelope: &Envelope) -> TxId {
    envelope.txid(|_| None).expect("checked recovery effects")
}

impl Effects {
    /// Build NU9 effects. The fee is the only value leaving Ironwood. Zero deltas are omitted.
    pub fn new(
        header: Header,
        fee: Zatoshis,
        anchor: [u8; 32],
        pairs: &[Pair],
    ) -> Result<Self, Error> {
        check_branch(&header)?;
        if header.expiry_height > MAX_V7_EXPIRY_HEIGHT {
            return Err(Error::Expiry);
        }
        if !matches!(pairs.len(), 2 | 5) {
            return Err(Error::Shape);
        }
        let mut data = Vec::with_capacity(33 + pairs.len() * (Pair::LEN + OPAQUE_PAYLOAD_LEN));
        data.push(pairs.len() as u8);
        data.extend_from_slice(&anchor);
        for (i, pair) in pairs.iter().enumerate() {
            if pairs[..i].iter().any(|p| p.nullifier == pair.nullifier) {
                return Err(Error::DuplicateInput);
            }
            pair.encode_record(&mut data);
        }
        for pair in pairs {
            data.extend_from_slice(&pair.payload);
        }
        let deltas = match NonZeroI64::new(i64::from_le_bytes(fee.to_i64_le_bytes())) {
            None => vec![],
            Some(value) => vec![
                ValuePoolDelta {
                    bundle: IRONWOOD_JOINSPLIT,
                    value,
                },
                ValuePoolDelta {
                    bundle: BundleId::FEE,
                    value: -value,
                },
            ],
        };
        Envelope::new(
            header,
            deltas,
            vec![BundleData {
                bundle: IRONWOOD_JOINSPLIT,
                data,
            }],
            vec![],
        )
        .map(Self)
        .map_err(Error::Envelope)
    }

    /// Commits to the complete encrypted outputs independently of the proof.
    pub fn txid(&self) -> TxId {
        ironwood_joinsplit_txid(&self.0)
    }

    /// Attach the proof without changing the transaction identifier.
    pub fn with_proof(self, proof: Vec<u8>) -> Result<Transaction, Error> {
        if proof.is_empty() {
            return Err(Error::MissingProof);
        }
        let (header, deltas, effects, _) = self.0.into_parts();
        Envelope::new(
            header,
            deltas,
            effects,
            vec![BundleData {
                bundle: IRONWOOD_JOINSPLIT,
                data: proof,
            }],
        )
        .map(Transaction)
        .map_err(Error::Envelope)
    }
}

mod bundles;
pub(super) use bundles::valid_effect_length;
pub use bundles::{JoinSplit, RecoveryBundles, Withdrawal};

/// A structurally valid Ironwood JoinSplit envelope. The proof is still unverified.
pub struct Transaction(Envelope);

impl TryFrom<Transaction> for crate::transaction::Transaction {
    type Error = corez::io::Error;
    fn try_from(value: Transaction) -> Result<Self, Self::Error> {
        Self::from_v7_envelope_with_recovery(value.0)
    }
}

impl Transaction {
    /// Parses a standalone NU9 Ironwood JoinSplit transaction, rejecting any other bundles.
    pub fn parse(envelope: Envelope) -> Result<Self, Error> {
        if envelope.effect_bundles().len() != 1 {
            return Err(Error::Bundles);
        }
        RecoveryBundles::parse(&envelope)?;
        Ok(Self(envelope))
    }

    /// Canonical envelope for serialization.
    pub fn envelope(&self) -> &Envelope {
        &self.0
    }

    /// Pairs in commitment tree order.
    pub fn pairs(&self) -> impl ExactSizeIterator<Item = Pair> + '_ {
        let data = &self
            .0
            .effect_bundle(BundleType::IRONWOOD)
            .expect("validated Ironwood effect")
            .data;
        Layout::parse(data).expect("checked JoinSplit").pairs()
    }

    /// Recovery root claimed by this transaction.
    pub fn anchor(&self) -> [u8; 32] {
        self.0
            .effect_bundle(BundleType::IRONWOOD)
            .expect("validated Ironwood effect")
            .data[1..33]
            .try_into()
            .expect("checked anchor")
    }

    /// Proof bytes to verify against the decoded statement.
    pub fn proof(&self) -> &[u8] {
        &self
            .0
            .auth_bundle(BundleType::IRONWOOD)
            .expect("validated Ironwood proof")
            .data
    }

    /// Identifier of the transaction effects.
    pub fn txid(&self) -> TxId {
        ironwood_joinsplit_txid(&self.0)
    }

    /// Authorizing data commitment, including the proof.
    pub fn auth_digest(&self) -> [u8; 32] {
        self.0
            .auth_digest(|_| None)
            .expect("checked recovery proofs")
            .as_bytes()
            .try_into()
            .expect("32-byte digest")
    }
}

#[cfg(feature = "recovery-transaction")]
mod authorization;
#[cfg(feature = "recovery-verification")]
mod verification;
#[cfg(feature = "recovery-transaction")]
pub use authorization::ProvingError;
#[cfg(feature = "recovery-verification")]
pub use verification::RecoveryVerifier;

/// Regtest relay policy for the standalone variant with one 1,600-byte
/// payload per pair. The proof encoding varies with prover randomness. Quote
/// before proving and charge padding, payment and change at the same rate.
///
/// Ten local proof runs per shape produced roughly 74–75 and 94–96 kB
/// transactions. Round up to 80 and 100 kB at 500 bytes per action. These
/// are policy weights, not consensus size caps. Recalibrate if the proof or
/// payload format changes.
pub const fn logical_actions(pairs: usize) -> Option<u32> {
    match pairs {
        2 => Some(160),
        5 => Some(200),
        _ => None,
    }
}

/// Minimum relay fee quoted before selecting notes or generating a proof.
/// Other transaction formats continue to use their existing fee rules.
pub fn minimum_fee(pairs: usize) -> Option<Zatoshis> {
    logical_actions(pairs).map(|actions| Zatoshis::const_from_u64(400 * u64::from(actions)))
}

#[cfg(test)]
mod fees {
    use super::*;

    #[test]
    fn only_supported_shapes_have_a_quote() {
        for (pairs, fee) in [(2, 64_000), (5, 80_000)] {
            assert_eq!(minimum_fee(pairs), Some(Zatoshis::const_from_u64(fee)));
        }
        for pairs in [0, 1, 3, 4, 6, usize::MAX] {
            assert_eq!(minimum_fee(pairs), None);
        }
    }
}
