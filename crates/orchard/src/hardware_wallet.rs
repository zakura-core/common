//! The parts of the hardware wallet key switch that need no prover: the key
//! commitment and its trapdoor. A hardware wallet commits to its keys with these
//! alone. The statement that opens the commitment is
//! `circuit::KeySwitchAuthKey`, behind the `recovery-circuit` feature.

use alloc::vec::Vec;
use core::fmt;
use rand::CryptoRng;

#[cfg(feature = "recovery-circuit")]
pub(crate) mod key_switch;

use crate::{keys::FullViewingKey, note::PRF_EXPAND_PERSONALIZATION};

/// The byte length of an Orchard spending key.
pub(crate) const KEY_BYTES: usize = 32;
/// The `PRF^expand` domain `D` of the key commitment. Not yet assigned in the
/// specification: no `PRF^expand` input of § 4.1.2 or a ZIP starts with it.
pub(crate) const COMMITMENT_DOMAIN: u8 = 0xfe;
/// The byte length of the data committed beside the keys, which fits a Bonsai v2
/// public key.
pub(crate) const KEY_COMMITMENT_EXTRA_BYTES: usize = 36;
/// The byte length of a key commitment: the whole `PRF^expand` output.
pub(crate) const KEY_COMMITMENT_BYTES: usize = blake2b_simd::OUTBYTES;

/// The commitment `C` to a wallet's keys and to `extra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyCommitment([u8; KEY_COMMITMENT_BYTES]);

/// The `extra` bytes that a [`KeyCommitment`] binds beside the keys. What they
/// carry belongs to the spend design, for example the public key that authorizes
/// later spends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyCommitmentExtra([u8; KEY_COMMITMENT_EXTRA_BYTES]);

impl KeyCommitmentExtra {
    /// Wraps the bytes to commit to.
    pub fn from_bytes(bytes: [u8; KEY_COMMITMENT_EXTRA_BYTES]) -> Self {
        Self(bytes)
    }

    /// Returns the committed bytes.
    pub fn to_bytes(&self) -> [u8; KEY_COMMITMENT_EXTRA_BYTES] {
        self.0
    }
}

impl KeyCommitment {
    /// Commits to the keys of `fvk` and to `extra` under `trapdoor`.
    ///
    /// A key switch authorization proof can open the result only if `fvk` comes from a spending
    /// key with `use_qsk = false`, since the statement derives `rivk_ext` from `sk`.
    pub fn derive(
        fvk: &FullViewingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
    ) -> Self {
        let digest = blake2b_simd::Params::new()
            .personal(PRF_EXPAND_PERSONALIZATION)
            .hash(&commitment_preimage(fvk, extra, trapdoor));
        Self(*digest.as_array())
    }

    /// Parses a commitment from its encoding. Every byte string is one.
    pub fn from_bytes(bytes: [u8; KEY_COMMITMENT_BYTES]) -> Self {
        Self(bytes)
    }

    /// Returns the encoding of the commitment.
    pub fn to_bytes(&self) -> [u8; KEY_COMMITMENT_BYTES] {
        self.0
    }
}

/// The randomness `r` of a [`KeyCommitment`]. A wallet picks a fresh one for
/// each commitment it publishes, since it is all that hides the keys.
#[derive(Clone)]
pub struct KeyCommitmentTrapdoor([u8; KEY_BYTES]);

impl fmt::Debug for KeyCommitmentTrapdoor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: the trapdoor hides the committed keys.
        f.debug_struct("KeyCommitmentTrapdoor")
            .finish_non_exhaustive()
    }
}

impl KeyCommitmentTrapdoor {
    /// Samples a uniformly random trapdoor.
    pub fn random(rng: &mut impl CryptoRng) -> Self {
        let mut bytes = [0; KEY_BYTES];
        rng.fill_bytes(&mut bytes);
        Self(bytes)
    }

    /// Parses a trapdoor from its encoding. Every byte string is one.
    pub fn from_bytes(bytes: [u8; KEY_BYTES]) -> Self {
        Self(bytes)
    }

    /// Returns the encoding of the trapdoor.
    pub fn to_bytes(&self) -> [u8; KEY_BYTES] {
        self.0
    }
}

/// The input of `PRF^expand` that gives the commitment: `r || D || fvk || extra`.
pub(crate) fn commitment_preimage(
    fvk: &FullViewingKey,
    extra: &KeyCommitmentExtra,
    trapdoor: &KeyCommitmentTrapdoor,
) -> Vec<u8> {
    [
        trapdoor.0.as_slice(),
        &[COMMITMENT_DOMAIN],
        &fvk.to_bytes(),
        &extra.0,
    ]
    .concat()
}
