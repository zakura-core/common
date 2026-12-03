//! Standalone Bonsai (ZPQ-SHA2-160) primitives, backed by the `zpq-sha2-160` reference crate.
//!
//! Bonsai is a SPHINCS+-style hash-based signature with 160-bit hash values, proposed in the
//! draft ZIP "Post-Quantum Transparent Signature Scheme". The exact byte layout this crate
//! verifies is the pinned `zpq-sha2-160` specification,
//! <https://github.com/valargroup/bonsai/blob/b8e24e25e22a3353007d755ca36e3f3e7f217eb6/docs/spec.md>.
//! Bonsai takes no signing context of its own, so this module binds one by signing the
//! context's length as one byte, the context, then the message.
//! The message and context are supplied by the caller; no transaction digest, wallet
//! derivation, authorization encoding, or address format is defined by these primitives. The
//! separate [`script`] module provides a library-only script harness, and [`output`] defines a
//! PQ output carrying a format and a signature scheme, and authenticates the script it commits
//! to.
//!
//! Verification authenticates the message only relative to the supplied public key.
//! The caller must authenticate that key and choose the message and context that bind
//! the signature to its intended use. Contexts may contain at most 255 bytes.

pub mod output;
pub mod script;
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

/// One below `OP_1`, so that adding a scheme in 1..=16 gives the opcode that denotes it.
const SCHEME_OPCODE_BASE: u8 = 0x50;
/// `OP_1`, the opcode for the lowest scheme number the namespace can express.
const SCHEME_OPCODE_FIRST: u8 = SCHEME_OPCODE_BASE + 1;
/// `OP_16`, the opcode for the highest scheme number the namespace can express.
const SCHEME_OPCODE_LAST: u8 = SCHEME_OPCODE_BASE + 16;

/// Explicit signature scheme selection. Script arguments never select this value;
/// an authenticated output's scheme does, through [`ParameterSet::from_scheme`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterSet {
    /// Bonsai (ZPQ-SHA2-160). The only parameter set defined so far; a further one arrives as
    /// a new variant with a scheme number of its own.
    Bonsai,
}

impl ParameterSet {
    /// The scheme number, within format 0, that selects this parameter set.
    ///
    /// Inside format 0 schemes and parameter sets are one to one, so a parameter set
    /// stands in for a scheme wherever that is convenient: [`output::output_script`] writes
    /// the opcode for the scheme this returns, through [`Self::scheme_opcode`], and
    /// [`output::signing_context`] is keyed on the parameter set rather than on the two
    /// header bytes. A second format ends that, which is the point of having two layers:
    /// the format exists so the commitment can change while the signature schemes stay, so
    /// a later format reusing a parameter set leaves this function with no single answer.
    /// It would need both header bytes carried in [`output::PqOutput`] and the signing
    /// context keyed on both, so that two formats sharing a scheme still get distinct
    /// contexts.
    pub const fn scheme(self) -> u8 {
        match self {
            Self::Bonsai => 1,
        }
    }
    /// The parameter set a format-0 scheme selects, if any scheme does.
    ///
    /// This direction stays correct however the table grows; only [`Self::scheme`] relies
    /// on the mapping being one to one.
    pub const fn from_scheme(scheme: u8) -> Option<Self> {
        match scheme {
            1 => Some(Self::Bonsai),
            _ => None,
        }
    }
    /// The opcode an output writes to carry this scheme.
    ///
    /// An output spells its scheme as the small-integer opcode for that number, so the
    /// scheme costs one byte and the output stays a well-formed script. `OP_1` through
    /// `OP_16` are the only single bytes that denote 1 through 16 without consuming what
    /// follows them, which is what caps each format at sixteen schemes.
    pub const fn scheme_opcode(self) -> u8 {
        SCHEME_OPCODE_BASE + self.scheme()
    }
    /// The scheme number an output's opcode names, for `OP_1` through `OP_16` alone.
    ///
    /// This is the namespace's scheme range, not the set of schemes any parameter set
    /// claims: it answers for all sixteen, so a scheme no parameter set defines is still
    /// recognized as being in the namespace and can be restricted rather than left to the
    /// legacy rules. [`Self::from_scheme`] is what then decides whether it is defined.
    pub const fn scheme_from_opcode(opcode: u8) -> Option<u8> {
        match opcode {
            SCHEME_OPCODE_FIRST..=SCHEME_OPCODE_LAST => Some(opcode - SCHEME_OPCODE_BASE),
            _ => None,
        }
    }
    /// Exact public-key encoding length.
    pub const fn public_key_bytes(self) -> usize {
        match self {
            Self::Bonsai => bonsai::PUBLIC_KEY_BYTES,
        }
    }
    /// Exact signature length, excluding the transaction signing-mode byte.
    pub const fn signature_bytes(self) -> usize {
        match self {
            Self::Bonsai => bonsai::SIGNATURE_BYTES,
        }
    }
    /// The signature checks a spending input of `input_bytes` may run under this
    /// parameter set: one signature's worth of the input for each.
    ///
    /// `input_bytes` is the whole serialized input, revealed script included.
    pub const fn check_budget(self, input_bytes: usize) -> zcash_script::pq::CheckBudget {
        let Some(signature_bytes) = core::num::NonZeroUsize::new(self.signature_bytes()) else {
            unreachable!()
        };
        zcash_script::pq::CheckBudget::new(input_bytes, signature_bytes)
    }

    /// The unified-address receiver scheme that names this parameter set.
    ///
    /// The address layer carries its own enumeration, because address encodings live in a crate
    /// that knows nothing about signatures. These two functions are the whole join between
    /// them, and the tests check that it is total in both directions, so neither enumeration can
    /// grow a member the other cannot name.
    pub const fn address_scheme(self) -> PqScheme {
        match self {
            Self::Bonsai => PqScheme::Bonsai,
        }
    }

    /// The parameter set a unified-address receiver scheme names.
    pub const fn from_address_scheme(scheme: PqScheme) -> Self {
        match scheme {
            PqScheme::Bonsai => Self::Bonsai,
        }
    }
}

/// The message a signature under `context` actually signs: the context's length as one
/// byte, the context, then `message`.
///
/// Bonsai signs exact bytes and has no context input, so this is how the context binds. It
/// follows the layout FIPS 205 gives Pure SLH-DSA, without that format's leading domain byte,
/// and the length prefix keeps any two (context, message) pairs apart.
fn context_message(message: &[u8], context: &[u8]) -> Result<alloc::vec::Vec<u8>, Error> {
    let length = u8::try_from(context.len()).map_err(|_| Error)?;
    let mut bytes = alloc::vec::Vec::with_capacity(1 + context.len() + message.len());
    bytes.push(length);
    bytes.extend_from_slice(context);
    bytes.extend_from_slice(message);
    Ok(bytes)
}

/// Bonsai (ZPQ-SHA2-160) with exact typed seeds and public keys.
pub mod bonsai {
    use super::{Error, context_message};
    use alloc::vec::Vec;

    pub use zpq_sha2_160::{KeyMode, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};

    /// Bytes in each seed, and in each half of a public key.
    const N: usize = zpq_sha2_160::params::N;
    /// Three concatenated seeds: the two secret inputs, then the public seed.
    pub const SEED_BYTES: usize = 3 * N;

    /// Reusable private signing key, with no debug formatting or secret export.
    /// Stored secrets are zeroized by the dependency on drop.
    pub struct SigningKey(zpq_sha2_160::SigningKey);

    impl SigningKey {
        /// Constructs a `mode` key from three concatenated seeds. Callers supply secure
        /// entropy or derivation, and remain responsible for clearing their seed copy. The
        /// last 20 bytes, the public seed, must be fresh for each key: random, or derived from
        /// a wallet secret on a path no other key uses. Keys that share a public seed share
        /// their hash functions, which gives an attacker more targets at once.
        ///
        /// The same seeds give a different public key in each mode, so a wallet must keep the
        /// mode with the seed to restore the key. The two keys share the public seed, the
        /// first half of each public key, so revealing both links them; a wallet that issues
        /// keys in both modes should give each its own seeds. A regular key builds a 512-leaf
        /// slice of the top tree; a custody key builds all of it.
        pub fn from_seed(mode: KeyMode, seed: &[u8; SEED_BYTES]) -> Self {
            let part = |index: usize| -> [u8; N] {
                seed[index * N..(index + 1) * N]
                    .try_into()
                    .expect("the seed holds three parts of N bytes")
            };
            Self(zpq_sha2_160::SigningKey::from_seeds(
                mode,
                part(0),
                part(1),
                part(2),
            ))
        }
        /// Returns the canonical encoded public key.
        pub fn public_key(&self) -> [u8; PUBLIC_KEY_BYTES] {
            self.0.public_key()
        }
        /// Deterministic signing with a context of at most 255 bytes. The message is used as
        /// supplied, without an additional application hash.
        ///
        /// A key must make at most 2^21 signatures in regular mode or 2^28 in custody mode,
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
        if zpq_sha2_160::verify(public_key, &message, signature) {
            Ok(())
        } else {
            Err(Error)
        }
    }
}

// The evaluator's per-argument bound is the largest argument a defined scheme needs: one
// signature and its signing-mode byte. `zcash_script` cannot see the parameter sets, so the
// two are tied here. A parameter set added later with a larger signature must raise the
// bound and this check with it, or every spend under it is refused as an oversized push.
const _: () = assert!(zcash_script::pq::MAX_PUSH_BYTES == bonsai::SIGNATURE_BYTES + 1);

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
