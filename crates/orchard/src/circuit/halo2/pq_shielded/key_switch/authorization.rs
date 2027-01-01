#![doc = include_str!("authorization.md")]

use alloc::{string::String, vec, vec::Vec};
use core::fmt;

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::{
    DIGEST_WORDS,
    binary::{CapturedHash, CapturedHashes},
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
use hinoki::{
    BinaryCircuit, BinaryCircuitBuilder, HinokiKey, HinokiProof, InstanceShape, InstanceValue,
    OpeningProfile,
};

pub use super::hardware_wallet::{KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor};
use super::{
    hardware_wallet::{KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES},
    statement::{
        COMMITMENT_COLUMN, COMMITMENT_WORD_BYTES, INSTANCE_COLUMNS, KEY_DIGEST,
        KEY_SWITCH_AUTH_MESSAGE_BYTES, KeySwitchAuth, MESSAGE_COLUMN, MESSAGE_WORD_BYTES,
        MESSAGE_WORDS, TRANSCRIPT_DOMAIN, instance, instance_refs, preimage_bits, preimages,
    },
};
use crate::keys::{FullViewingKey, SpendingKey};

/// The byte length of the raw full viewing key encoding: `ak`, `nk` and
/// `rivk_ext`, one field encoding each.
const FVK_BYTES: usize = 3 * size_of::<<Fp as PrimeField>::Repr>();
/// The byte length of a `PRF^expand` domain separator.
const DOMAIN_BYTES: usize = size_of::<u8>();

/// The byte lengths of the BLAKE2b calls, in synthesis order: the key derivations
/// of `ask`, `nk` and `rivk_ext`, each `sk || domain`, and then the commitment.
const PREIMAGE_BYTES: [usize; 4] = [
    KEY_BYTES + DOMAIN_BYTES,
    KEY_BYTES + DOMAIN_BYTES,
    KEY_BYTES + DOMAIN_BYTES,
    KEY_BYTES + DOMAIN_BYTES + FVK_BYTES + KEY_COMMITMENT_EXTRA_BYTES,
];
/// Checks every three-operand word addition of the BLAKE2b compressions in the
/// Pallas relation rather than as bit adders. The JoinSplit caps them to leave
/// room for its proof masks. This statement's four hashes need no cap.
const WORD_ADDITIONS: usize = usize::MAX;
/// Rows of the witness grid. 2^14 rows of 64 columns take about half the field
/// products of 2^16 rows of 16, and the witness does not fit 2^12.
const ROW_LOG: u32 = 14;
/// The opening profile that the hardware wallet proves with: inverse rates 16 and
/// 128, a second fold of 3, Johnson slacks 2^-12 and 2^-10 and 13 bits of query
/// grinding. The security section of the module documentation compares it with
/// the JoinSplit's.
const PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:4-7~12-10",
    recursive_k: 3,
    query_grinding: 13,
    row_log: Some(ROW_LOG as usize),
    final_log: 0,
    fold_raise: 0,
};

/// An encoded key switch authorization proof.
#[derive(Clone, PartialEq, Eq)]
pub struct KeySwitchAuthProof(Vec<u8>);

impl fmt::Debug for KeySwitchAuthProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.alternate() {
            f.debug_tuple("KeySwitchAuthProof").field(&self.0).finish()
        } else {
            // By default, only show the proof length, as `orchard::Proof` does.
            f.debug_tuple("KeySwitchAuthProof")
                .field(&format_args!("{} bytes", self.0.len()))
                .finish()
        }
    }
}

impl KeySwitchAuthProof {
    /// Wraps an encoded proof. [`KeySwitchAuthKey::verify`] rejects one that does
    /// not decode.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// Returns the encoded proof.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// The compiled key switch authorization statement, shared by provers and verifiers.
///
/// Experimental: the commitment's domain byte and the transcript domain are
/// placeholders until assigned, and Hinoki's complete soundness and
/// zero-knowledge analyses are still open.
pub struct KeySwitchAuthKey {
    key: HinokiKey,
}

impl fmt::Debug for KeySwitchAuthKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchAuthKey").finish_non_exhaustive()
    }
}

impl KeySwitchAuthKey {
    /// Compiles the statement and checks it against the pinned key digest, so a
    /// prover and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        let key = compile(PROFILE)?;
        if key.key_digest() != KEY_DIGEST {
            return Err(
                "compiled key switch authorization key differs from the pinned digest".into(),
            );
        }
        Ok(Self { key })
    }

    /// Proves knowledge of `sk` such that its keys and `extra` open
    /// `KeyCommitment::derive(&FullViewingKey::from(sk), extra, trapdoor)`, signing
    /// `message`.
    pub fn prove(
        &self,
        sk: &SpendingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
    ) -> Result<KeySwitchAuthProof, String> {
        let fvk = FullViewingKey::from(sk);
        let commitment = KeyCommitment::derive(&fvk, extra, trapdoor);
        self.prove_with_preimages(
            &KeySwitchAuth::new(sk, extra, trapdoor),
            &preimages(sk, &fvk, extra, trapdoor),
            &instance(&commitment, message),
        )
        .map(|proof| KeySwitchAuthProof(proof.to_bytes()))
        .map_err(String::from)
    }

    /// Proves as [`Self::prove`] does, retrying up to `max_attempts` times when
    /// an attempt ends in a retryable [`hinoki::PublicAbort`].
    pub fn prove_with_retries(
        &self,
        sk: &SpendingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
        max_attempts: usize,
    ) -> Result<KeySwitchAuthProof, super::super::retry::ProveRetryError> {
        let fvk = FullViewingKey::from(sk);
        let commitment = KeyCommitment::derive(&fvk, extra, trapdoor);
        let circuit = KeySwitchAuth::new(sk, extra, trapdoor);
        let preimages = preimages(sk, &fvk, extra, trapdoor);
        let instance = instance(&commitment, message);
        super::super::retry::prove_with_retries(max_attempts, || {
            self.prove_with_preimages(&circuit, &preimages, &instance)
                .map(|proof| KeySwitchAuthProof(proof.to_bytes()))
        })
    }

    /// Returns whether `proof` shows knowledge of a spending key whose keys, with
    /// some `extra`, open `commitment`, and signs `message`.
    pub fn verify(
        &self,
        commitment: &KeyCommitment,
        message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
        proof: &KeySwitchAuthProof,
    ) -> bool {
        self.verify_bytes(commitment, message, proof.as_bytes())
    }

    /// [`Self::verify`] for a proof that the caller holds as bytes.
    pub(super) fn verify_bytes(
        &self,
        commitment: &KeyCommitment,
        message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
        proof: &[u8],
    ) -> bool {
        self.verify_instance(&instance(commitment, message), proof)
    }

    /// Proves with `preimages` as the binary trace's BLAKE2b inputs.
    fn prove_with_preimages(
        &self,
        circuit: &KeySwitchAuth,
        preimages: &[Vec<u8>],
        instance: &[Vec<Fp>],
    ) -> Result<HinokiProof, hinoki::ProveError> {
        self.key.prove_circuit_with_binary(
            circuit,
            &instance_refs(instance),
            &preimage_bits(preimages),
        )
    }

    /// Decodes `bytes` and verifies it against public columns, which need not have
    /// the statement's shape.
    fn verify_instance(&self, instance: &[Vec<Fp>], bytes: &[u8]) -> bool {
        let instance = instance_refs(instance);
        HinokiProof::from_bytes(&self.key, bytes)
            .is_some_and(|proof| self.key.verify(&instance, &proof))
    }
}

/// The public-input shape, independent of any witness.
fn instance_shape() -> InstanceShape {
    let mut columns = vec![Vec::new(); INSTANCE_COLUMNS];
    columns[COMMITMENT_COLUMN] =
        vec![
            InstanceValue::Unsigned((COMMITMENT_WORD_BYTES * u8::BITS as usize) as u8);
            DIGEST_WORDS
        ];
    columns[MESSAGE_COLUMN] =
        vec![
            InstanceValue::Unsigned((MESSAGE_WORD_BYTES * u8::BITS as usize) as u8);
            MESSAGE_WORDS
        ];
    InstanceShape::new(columns)
}

/// Finds the statement's BLAKE2b calls in its layout, without a witness, and
/// checks that their lengths are the statement's.
fn captured_hashes() -> Result<Vec<CapturedHash>, String> {
    let config = KeySwitchAuth::configure(&mut ConstraintSystem::default());
    let capture = config
        .hash
        .binary_capture()
        .ok_or("missing BLAKE2b capture")?;
    let hashes = CapturedHashes::from_circuit(ROW_LOG, &KeySwitchAuth::unknown(), capture)?;
    if hashes
        .iter()
        .map(CapturedHash::message_bytes)
        .ne(PREIMAGE_BYTES)
    {
        return Err("captured BLAKE2b calls differ from the statement".into());
    }
    Ok(hashes)
}

/// The binary trace that checks each of `hashes` on the bytes the field circuit
/// assigned to it.
fn binary_circuit(hashes: &[CapturedHash]) -> Result<BinaryCircuit, String> {
    let mut binary = BinaryCircuitBuilder::new()
        .with_constant_folding()
        .with_word_additions(0, WORD_ADDITIONS);
    for hash in hashes {
        hash.bind(&mut binary)?;
    }
    Ok(binary.build()?)
}

/// Compiles the statement under `profile`, without checking the pinned digest.
fn compile(profile: OpeningProfile<'_>) -> Result<HinokiKey, String> {
    let hashes = captured_hashes()?;
    // Compile the field circuit for these bindings while the binary circuit
    // is built.
    let bindings: Vec<_> = hashes.iter().flat_map(CapturedHash::bindings).collect();
    super::keygen_options().compile_with(
        ROW_LOG,
        &KeySwitchAuth::unknown(),
        TRANSCRIPT_DOMAIN,
        instance_shape(),
        &bindings,
        || binary_circuit(&hashes),
        profile,
    )
}

#[cfg(test)]
pub(super) mod tests;
