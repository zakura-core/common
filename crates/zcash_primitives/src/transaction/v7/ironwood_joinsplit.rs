//! Experimental wire format for one spending-key Ironwood JoinSplit. This does not register
//! the variant or enable it on any network. Parsing checks structure only.
//! Enable `ironwood-joinsplit-verification` to verify proofs without wallet dependencies
//! (disable default features), or `ironwood-joinsplit-transaction` to construct them too.
//! Nodes must separately enforce anchor eligibility, spent nullifiers and fee policy.
//!
//! Effects encode the number of pairs as one byte, a 32-byte recovery root,
//! then the pairs in proof order. Each input nullifier is also the rho of the
//! output at that index. The authorizing payload is the raw proof, bounded by
//! the envelope's CompactSize limit. The enclosing block limit also applies.

use alloc::{vec, vec::Vec};
use blake2b_simd::Params;
use core::{convert::Infallible, num::NonZeroI64};
use orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;
use zcash_protocol::{TxId, value::Zatoshis};

use super::{
    BundleData, BundleId, BundleType, BundleVariant, Envelope, EnvelopeError, Header,
    MAX_V7_EXPIRY_HEIGHT, ValuePoolDelta,
};

/// Closed Sapling and Orchard withdrawals. Parsing does not require proof features.
pub mod closed;

/// Provisional identifier, pending registration.
pub const IRONWOOD_JOINSPLIT: BundleId = BundleId::new(BundleType::IRONWOOD, BundleVariant::new(3));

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
    const LEN: usize = 32 * 3 + 580 + 80 + OPAQUE_PAYLOAD_LEN;
    fn encode(&self, data: &mut Vec<u8>) {
        data.extend_from_slice(&self.nullifier);
        data.extend_from_slice(&self.cmx);
        data.extend_from_slice(&self.epk);
        data.extend_from_slice(&self.enc_ciphertext);
        data.extend_from_slice(&self.out_ciphertext);
        data.extend_from_slice(&self.payload);
    }

    fn decode(mut data: &[u8]) -> Result<Self, Error> {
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
            payload: take(&mut data)?,
        })
    }
}

/// Structural failure in the candidate encoding.
#[derive(Debug)]
pub enum Error {
    /// The generic v7 rules failed.
    Envelope(EnvelopeError),
    /// Unexpected maps or bundle identifiers.
    Bundles,
    /// Unsupported pair count or inconsistent lengths.
    Shape,
    /// Input nullifiers must be unique, including fillers.
    DuplicateInput,
    /// The Ironwood withdrawal must exactly fund the fee.
    Balance,
    /// Expiry exceeds the non-coinbase limit.
    Expiry,
    /// The authorizing payload is empty.
    MissingProof,
}

/// Checked effects available before proving.
#[derive(Clone, PartialEq, Eq)]
pub struct Effects(Envelope);

fn digest(domain: &[u8; 16], bundle: &BundleData) -> Result<[u8; 32], Infallible> {
    Ok(Params::new()
        .hash_length(32)
        .personal(domain)
        .hash(&bundle.data)
        .as_bytes()
        .try_into()
        .expect("32-byte digest"))
}

fn ironwood_joinsplit_txid(envelope: &Envelope) -> TxId {
    envelope
        .txid_with_bundle_digests(|b| digest(b"ZTxIdIWRecovery_", b))
        .unwrap()
}

impl Effects {
    /// The fee is the only value leaving Ironwood. Zero deltas are omitted.
    pub fn new(
        header: Header,
        fee: Zatoshis,
        anchor: [u8; 32],
        pairs: &[Pair],
    ) -> Result<Self, Error> {
        if header.expiry_height > MAX_V7_EXPIRY_HEIGHT {
            return Err(Error::Expiry);
        }
        if !matches!(pairs.len(), 2 | 5) {
            return Err(Error::Shape);
        }
        let mut data = Vec::with_capacity(33 + pairs.len() * Pair::LEN);
        data.push(pairs.len() as u8);
        data.extend_from_slice(&anchor);
        for (i, pair) in pairs.iter().enumerate() {
            if pairs[..i].iter().any(|p| p.nullifier == pair.nullifier) {
                return Err(Error::DuplicateInput);
            }
            pair.encode(&mut data);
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

/// A structurally valid Ironwood JoinSplit envelope. The proof is still unverified.
pub struct Transaction(Envelope);

impl Transaction {
    /// Parses a standalone Ironwood JoinSplit transaction, rejecting any other bundles.
    pub fn parse(envelope: Envelope) -> Result<Self, Error> {
        let [effects] = envelope.effect_bundles() else {
            return Err(Error::Bundles);
        };
        let [auth] = envelope.auth_bundles() else {
            return Err(Error::Bundles);
        };
        if effects.bundle != IRONWOOD_JOINSPLIT || auth.bundle != IRONWOOD_JOINSPLIT {
            return Err(Error::Bundles);
        }
        if auth.data.is_empty() {
            return Err(Error::MissingProof);
        }
        if envelope.header().expiry_height > MAX_V7_EXPIRY_HEIGHT {
            return Err(Error::Expiry);
        }
        match envelope.value_pool_deltas() {
            [] => {}
            [a, b]
                if a.bundle == IRONWOOD_JOINSPLIT
                    && b.bundle == BundleId::FEE
                    && Zatoshis::from_nonnegative_i64(a.value.get()).is_ok()
                    && b.value.get() == -a.value.get() => {}
            _ => return Err(Error::Balance),
        }
        let Some(&n @ (2 | 5)) = effects.data.first() else {
            return Err(Error::Shape);
        };
        if effects.data.len() != 33 + usize::from(n) * Pair::LEN {
            return Err(Error::Shape);
        }
        let tx = Self(envelope);
        for (i, pair) in tx.records().enumerate() {
            if tx.records().take(i).any(|p| p[..32] == pair[..32]) {
                return Err(Error::DuplicateInput);
            }
        }
        Ok(tx)
    }

    /// Canonical envelope for serialization.
    pub fn envelope(&self) -> &Envelope {
        &self.0
    }

    fn records(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        self.0
            .effect_bundle(BundleType::IRONWOOD)
            .expect("validated Ironwood effect")
            .data[33..]
            .as_chunks::<{ Pair::LEN }>()
            .0
            .iter()
            .map(|pair| pair.as_slice())
    }

    /// Pairs in commitment tree order.
    pub fn pairs(&self) -> impl ExactSizeIterator<Item = Pair> + '_ {
        self.records()
            .map(|bytes| Pair::decode(bytes).expect("checked pair length"))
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
            .auth_digest_with_bundle_digests(|b| digest(b"ZAuthIWRecovery_", b))
            .unwrap()
            .as_bytes()
            .try_into()
            .expect("32-byte digest")
    }
}

#[cfg(feature = "ironwood-joinsplit-transaction")]
mod authorization;
#[cfg(feature = "ironwood-joinsplit-verification")]
mod verification;
#[cfg(feature = "ironwood-joinsplit-transaction")]
pub use authorization::ProvingError;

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
