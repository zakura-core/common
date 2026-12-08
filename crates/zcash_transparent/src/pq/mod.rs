//! Standalone Bonsai (ZPQ-B2SB-160) primitives, backed by the `zpq-blake2-160` reference crate.
//!
//! Bonsai is a SPHINCS+-style hash-based signature with 160-bit hash values, proposed in the
//! draft ZIP "Post-Quantum Transparent Signature Scheme". The exact byte layout this crate
//! verifies is the pinned `zpq-blake2-160` specification,
//! <https://github.com/valargroup/bonsai/blob/ee1a5e4cdfe1bf5ea086030b26a60e6fb11d2c7f/docs/spec.md>.
//! Bonsai takes no signing context of its own, so this module binds one by signing the
//! context's length as one byte, the context, then the message.
//! The message and context are supplied by the caller; no transaction digest, wallet
//! derivation, authorization encoding, or address format is defined by these primitives.
//! [`output`] defines the spend-side view of a PQ output, the parameter set its scheme selects
//! and its commitment, and verifies spends of the script it commits to.
//!
//! Verification authenticates the message only relative to the supplied public key.
//! The caller must authenticate that key and choose the message and context that bind
//! the signature to its intended use. Contexts may contain at most 255 bytes.

pub mod output;
mod script;
pub mod single_key;

use zcash_address::unified::PqScheme;

/// A malformed encoding, overlong context, or invalid signature.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Error;

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("post-quantum signature error")
    }
}

impl core::error::Error for Error {}

/// The scheme number of Bonsai within format 0 of a PQ output.
pub const PQ_SCHEME_BONSAI: u8 = 1;

/// Explicit signature scheme selection. Script arguments never select this value;
/// an authenticated output's scheme does, through [`ParameterSet::from_scheme`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterSet {
    /// Bonsai (ZPQ-B2SB-160). The only parameter set defined so far; a further one arrives as
    /// a new variant with a scheme number of its own.
    Bonsai,
}

impl ParameterSet {
    /// The scheme number, within format 0, that selects this parameter set.
    ///
    /// Within format 0, schemes and parameter sets are one to one, so a parameter set stands
    /// for its (format, scheme) pair, and [`output::signing_context`] is keyed on it. A later
    /// format that reused a parameter set would end that: the format would then have to be
    /// carried in [`output::PqOutput`] and the signing context keyed on both.
    pub const fn scheme(self) -> u8 {
        match self {
            Self::Bonsai => PQ_SCHEME_BONSAI,
        }
    }
    /// The parameter set a format-0 scheme selects, if any scheme does.
    ///
    /// This direction stays correct however the table grows; only [`Self::scheme`] relies
    /// on the mapping being one to one.
    pub const fn from_scheme(scheme: u8) -> Option<Self> {
        match scheme {
            PQ_SCHEME_BONSAI => Some(Self::Bonsai),
            _ => None,
        }
    }
    /// Exact public-key encoding length.
    pub const fn public_key_bytes(self) -> usize {
        match self {
            Self::Bonsai => bonsai::PUBLIC_KEY_BYTES,
        }
    }
    /// Exact signature length, excluding the transaction hash type byte.
    pub const fn signature_bytes(self) -> usize {
        match self {
            Self::Bonsai => bonsai::SIGNATURE_BYTES,
        }
    }
    /// The signature checks a spending input may run under this parameter set: one per
    /// signature's worth of its input script, and at most
    /// [`MAX_INPUT_CHECKS`](zcash_script::pq::MAX_INPUT_CHECKS).
    ///
    /// `input_bytes` is the length of the input script, body included, without its length
    /// prefix.
    pub const fn check_budget(self, input_bytes: usize) -> zcash_script::pq::CheckBudget {
        let Some(signature_bytes) = core::num::NonZeroUsize::new(self.signature_bytes()) else {
            unreachable!()
        };
        zcash_script::pq::CheckBudget::new(input_bytes, signature_bytes)
    }
    /// The Unified Address receiver scheme that names this parameter set.
    ///
    /// `zcash_address` keeps its own enumeration of receiver schemes. This and
    /// [`Self::from_address_scheme`] are the whole join between the two. Both are exhaustive
    /// matches, so a variant added to either enumeration doesn't compile until it is mapped.
    pub const fn address_scheme(self) -> PqScheme {
        match self {
            Self::Bonsai => PqScheme::Bonsai,
        }
    }
    /// The parameter set a Unified Address receiver's scheme names, if this crate defines
    /// one.
    ///
    /// A receiver may name a scheme no rules define yet: an address decoder accepts it, and
    /// an output paying it would be invalid in the transaction that creates it. Returning
    /// `None` here lets a sender refuse that payment before building it.
    pub const fn from_address_scheme(scheme: PqScheme) -> Option<Self> {
        match scheme {
            PqScheme::Bonsai => Some(Self::Bonsai),
            PqScheme::Unknown(_) => None,
        }
    }
}

/// The message a signature under `context` actually signs: the context's length as one
/// byte, the context, then `message`.
///
/// Bonsai signs exact bytes and has no context input, so this is how the context binds. The
/// length prefix keeps any two (context, message) pairs apart.
fn context_message(message: &[u8], context: &[u8]) -> Result<alloc::vec::Vec<u8>, Error> {
    let length = u8::try_from(context.len()).map_err(|_| Error)?;
    let mut bytes = alloc::vec::Vec::with_capacity(1 + context.len() + message.len());
    bytes.push(length);
    bytes.extend_from_slice(context);
    bytes.extend_from_slice(message);
    Ok(bytes)
}

/// Bonsai (ZPQ-B2SB-160) with exact typed seeds and public keys.
pub mod bonsai {
    use super::{Error, context_message};
    use alloc::vec::Vec;

    pub use zpq_blake2_160::{PUBLIC_KEY_BYTES, SIGNATURE_BYTES};

    /// The key mode a Zcash wallet records for a Bonsai key. Each mode selects one Bonsai
    /// pruning size: how much of the hypertree the signer builds, and so its setup time and
    /// signing budget.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum KeyMode {
        /// For hardware wallets and phones: Bonsai pruning size 9, a 512-leaf slice of the
        /// top tree. At most 2^21 signatures.
        Regular,
        /// For signers that make many signatures: Bonsai pruning size 16, every tree in full.
        /// At most 2^28 signatures.
        HighVolume,
    }

    impl KeyMode {
        /// The Bonsai pruning size key generation uses for this mode.
        pub fn pruning_size(self) -> zpq_blake2_160::PruningSize {
            match self {
                Self::Regular => zpq_blake2_160::PruningSize::REGULAR,
                Self::HighVolume => zpq_blake2_160::PruningSize::HIGH_VOLUME,
            }
        }
    }

    /// Bytes in each seed, and in each half of a public key.
    const N: usize = zpq_blake2_160::params::N;
    /// A 40-byte secret followed by a 20-byte public seed.
    pub const SEED_BYTES: usize = 3 * N;

    /// Reusable private signing key, with no debug formatting or secret export.
    /// Stored secrets are zeroized by the dependency on drop.
    pub struct SigningKey(zpq_blake2_160::SigningKey);

    impl SigningKey {
        /// Constructs a `mode` key from the secret and public seed. Callers supply secure
        /// entropy or derivation, and remain responsible for clearing their seed copy. The
        /// last 20 bytes, the public seed, must be fresh for each key: random, or derived from
        /// a wallet secret on a path no other key uses. Keys that share a public seed share
        /// their hash functions, which gives an attacker more targets at once.
        ///
        /// The same seeds give a different public key in each mode, so a wallet must keep the
        /// mode with the seed to restore the key. The two keys share the public seed, the
        /// first half of each public key, so revealing both links them; a wallet that issues
        /// keys in both modes should give each its own seeds. A regular key builds a 512-leaf
        /// slice of the top tree; a high-volume key builds all of it.
        pub fn from_seed(mode: KeyMode, seed: &[u8; SEED_BYTES]) -> Self {
            let (secret, public_seed) = seed.split_at(2 * N);
            Self(zpq_blake2_160::SigningKey::from_seed(
                mode.pruning_size(),
                secret.try_into().expect("the first 2 * N bytes"),
                public_seed.try_into().expect("the remaining N bytes"),
            ))
        }
        /// Returns the canonical encoded public key.
        pub fn public_key(&self) -> [u8; PUBLIC_KEY_BYTES] {
            self.0.public_key()
        }
        /// Deterministic signing with a context of at most 255 bytes. The message is used as
        /// supplied, without an additional application hash.
        ///
        /// A key must make at most 2^21 signatures in regular mode or 2^28 in high-volume mode,
        /// counted across every copy and restore of the seed. Security falls quickly past
        /// that. This key keeps no count, so the caller enforces the limit.
        pub fn sign(&self, message: &[u8], context: &[u8]) -> Result<Vec<u8>, Error> {
            let message = context_message(message, context)?;
            Ok(self.0.sign(&message).to_vec())
        }
    }

    /// Verifies the exact key and signature encodings. The caller authenticates the key and
    /// binds the message and context.
    pub fn verify(
        public_key: &[u8],
        message: &[u8],
        context: &[u8],
        signature: &[u8],
    ) -> Result<(), Error> {
        if public_key.len() != PUBLIC_KEY_BYTES || signature.len() != SIGNATURE_BYTES {
            return Err(Error);
        }
        let message = context_message(message, context)?;
        if zpq_blake2_160::verify(public_key, &message, signature) {
            Ok(())
        } else {
            Err(Error)
        }
    }
}

// The evaluator's per-argument bound is the largest argument a defined scheme needs: one
// signature and its hash type byte. `zcash_script` cannot see the parameter sets, so the
// two are tied here. A parameter set added later with a larger signature must raise the
// bound and this check with it, or every spend under it is refused as an oversized push.
const _: () = assert!(zcash_script::pq::MAX_ARGUMENT_BYTES == bonsai::SIGNATURE_BYTES + 1);

/// Verifies using an explicitly selected parameter set; there is no cross-set fallback.
pub fn verify(
    parameters: ParameterSet,
    public_key: &[u8],
    message: &[u8],
    context: &[u8],
    signature: &[u8],
) -> Result<(), Error> {
    match parameters {
        ParameterSet::Bonsai => bonsai::verify(public_key, message, context, signature),
    }
}

#[cfg(test)]
mod tests;
