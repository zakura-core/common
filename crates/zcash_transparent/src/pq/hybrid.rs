//! The hybrid Bonsai + BIP 340 Schnorr scheme over secp256k1: a joined key and signature that
//! verify only if both halves do.
//!
//! A coin under this scheme stays safe while either half holds. Before a quantum computer
//! exists, a classical break of Bonsai, or a faulty Bonsai signer, still leaves the secp256k1
//! key guarding the coin. After one exists, the coin rests on Bonsai alone, exactly as a
//! Bonsai-only coin does.
//!
//! The public key is the Bonsai key then the 32-byte x-only secp256k1 key. The signature is the
//! Bonsai signature then the 64-byte BIP 340 signature. Both halves sign one message, the
//! context-framed digest Bonsai already signs, so neither verifies alone under any other
//! scheme: the context names this scheme, and a Bonsai-only output's context names its own.
//! The Schnorr half signs the `SHA-256` of that framed message, so a signer whose BIP 340
//! interface takes only 32-byte messages can produce it.

use alloc::vec::Vec;

use super::{Error, bonsai, context_message};
use crate::util::sha256;

/// Bytes in an x-only secp256k1 public key.
pub const SCHNORR_PUBLIC_KEY_BYTES: usize = 32;
/// Bytes in a BIP 340 signature.
pub const SCHNORR_SIGNATURE_BYTES: usize = 64;
/// Bytes in a composite public key: Bonsai's, then the x-only secp256k1 key.
pub const PUBLIC_KEY_BYTES: usize = bonsai::PUBLIC_KEY_BYTES + SCHNORR_PUBLIC_KEY_BYTES;
/// Bytes in a composite signature, excluding the signing-mode byte: Bonsai's, then BIP 340's.
pub const SIGNATURE_BYTES: usize = bonsai::SIGNATURE_BYTES + SCHNORR_SIGNATURE_BYTES;

/// The secp256k1 half of a composite public key, or `None` when it is not a valid BIP 340
/// x-only key.
fn schnorr_key(public_key: &[u8; PUBLIC_KEY_BYTES]) -> Option<secp256k1::XOnlyPublicKey> {
    let (_, schnorr_key) = public_key.split_at(bonsai::PUBLIC_KEY_BYTES);
    secp256k1::XOnlyPublicKey::from_byte_array(
        schnorr_key
            .try_into()
            .expect("split at the Bonsai key length"),
    )
    .ok()
}

/// Whether `public_key` is a composite key that a signature could verify under: the right
/// length, with a secp256k1 half that is a valid BIP 340 x-only key. Any 40 bytes are a
/// Bonsai key, so only the secp256k1 half can be malformed.
pub fn is_valid_public_key(public_key: &[u8]) -> bool {
    <&[u8; PUBLIC_KEY_BYTES]>::try_from(public_key)
        .is_ok_and(|public_key| schnorr_key(public_key).is_some())
}

/// The 32 bytes the Schnorr half signs, given the framed message the Bonsai half signs.
fn schnorr_message(framed: &[u8]) -> [u8; 32] {
    sha256::hash(framed)
}

/// A Bonsai signing key and a secp256k1 signing key, used together.
pub struct SigningKey {
    bonsai: bonsai::SigningKey,
    schnorr: secp256k1::Keypair,
}

impl SigningKey {
    /// Builds a composite key from Bonsai seeds and a secp256k1 secret, or `None` when the
    /// secret is not a valid scalar.
    ///
    /// The two halves must come from independent secrets, and neither may be shared with
    /// another key: the Bonsai half needs a public seed of its own (see
    /// [`bonsai::SigningKey::from_seed`]), and the secp256k1 secret must not be a legacy
    /// transparent key.
    pub fn from_parts(
        mode: bonsai::KeyMode,
        bonsai_seed: &[u8; bonsai::SEED_BYTES],
        secp256k1_secret: [u8; 32],
    ) -> Option<Self> {
        let mut secret = secp256k1::SecretKey::from_secret_bytes(secp256k1_secret).ok()?;
        let schnorr = secp256k1::Keypair::from_secret_key(&secret);
        secret.non_secure_erase();
        Some(Self {
            bonsai: bonsai::SigningKey::from_seed(mode, bonsai_seed),
            schnorr,
        })
    }

    /// Returns the composite public key.
    pub fn public_key(&self) -> [u8; PUBLIC_KEY_BYTES] {
        let mut key = [0; PUBLIC_KEY_BYTES];
        let (bonsai_key, schnorr_key) = key.split_at_mut(bonsai::PUBLIC_KEY_BYTES);
        bonsai_key.copy_from_slice(&self.bonsai.public_key());
        schnorr_key.copy_from_slice(&self.schnorr.x_only_public_key().0.to_byte_array());
        key
    }

    /// Signs `message` under `context` with both keys, deterministically, as test vectors
    /// need. A device signer should use [`Self::sign_with_aux_rand`] instead. The Bonsai half
    /// follows [`bonsai::SigningKey::sign`], including its signature limit.
    pub fn sign(&self, message: &[u8], context: &[u8]) -> Result<Vec<u8>, Error> {
        self.sign_with(message, context, None)
    }

    /// Signs as [`Self::sign`] does, but passes `aux_rand` to BIP 340, which recommends fresh
    /// random bytes for each signature to protect the secp256k1 key against fault and
    /// side-channel attacks. The Bonsai half is deterministic either way.
    pub fn sign_with_aux_rand(
        &self,
        message: &[u8],
        context: &[u8],
        aux_rand: &[u8; 32],
    ) -> Result<Vec<u8>, Error> {
        self.sign_with(message, context, Some(aux_rand))
    }

    /// Signs both halves, with BIP 340 auxiliary randomness when `aux_rand` is given.
    fn sign_with(
        &self,
        message: &[u8],
        context: &[u8],
        aux_rand: Option<&[u8; 32]>,
    ) -> Result<Vec<u8>, Error> {
        let schnorr_message = schnorr_message(&context_message(message, context)?);
        let mut signature = self.bonsai.sign(message, context)?;
        let schnorr = match aux_rand {
            Some(aux_rand) => {
                secp256k1::schnorr::sign_with_aux_rand(&schnorr_message, &self.schnorr, aux_rand)
            }
            None => secp256k1::schnorr::sign_no_aux_rand(&schnorr_message, &self.schnorr),
        };
        signature.extend_from_slice(&schnorr.to_byte_array());
        Ok(signature)
    }
}

/// Erases the secp256k1 secret, as the Bonsai key erases its own on drop.
impl Drop for SigningKey {
    fn drop(&mut self) {
        self.schnorr.non_secure_erase();
    }
}

/// Verifies a composite signature: both halves, on the same framed message. Either failing,
/// or a key or signature of the wrong length, fails the whole.
///
/// The cheap Schnorr half is checked first, so junk is rejected before any hashing. The
/// result does not depend on the order.
pub fn verify(
    public_key: &[u8],
    message: &[u8],
    context: &[u8],
    signature: &[u8],
) -> Result<(), Error> {
    let (Ok(public_key), Ok(signature)) = (
        <&[u8; PUBLIC_KEY_BYTES]>::try_from(public_key),
        <&[u8; SIGNATURE_BYTES]>::try_from(signature),
    ) else {
        return Err(Error);
    };
    let (bonsai_key, _) = public_key.split_at(bonsai::PUBLIC_KEY_BYTES);
    let (bonsai_signature, schnorr_signature) = signature.split_at(bonsai::SIGNATURE_BYTES);
    let framed = context_message(message, context)?;
    let schnorr_key = schnorr_key(public_key).ok_or(Error)?;
    let schnorr_signature = secp256k1::schnorr::Signature::from_byte_array(
        schnorr_signature
            .try_into()
            .expect("split at the Bonsai signature length"),
    );
    secp256k1::schnorr::verify(&schnorr_signature, &schnorr_message(&framed), &schnorr_key)
        .map_err(|_| Error)?;
    bonsai::verify(bonsai_key, message, context, bonsai_signature)
}

#[cfg(test)]
mod tests;
