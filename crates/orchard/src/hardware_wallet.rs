//! The parts of the hardware wallet key switch that need no prover: the key
//! commitment and its trapdoor. A hardware wallet commits to its keys with these
//! alone. The statement that opens the commitment is
//! `circuit::KeySwitchAuthKey`, behind the `recovery-circuit` feature.
//!
//! With the `key-switch-device` feature, [`device`] proves key switch authorization on
//! the device itself, without `std`.

use alloc::vec::Vec;
use core::fmt;

#[cfg(feature = "key-switch-device")]
pub mod device;
mod join_split;
#[cfg(any(feature = "recovery-circuit", feature = "key-switch-device"))]
pub(crate) mod key_switch;

pub use join_split::{
    JOINSPLIT_SIZES, JoinSplitPublic, JoinSplitWitness, PaymentAuthorization, TreePath,
};

use crate::{
    keys::{FullViewingKey, SpendingKey},
    note::PRF_EXPAND_PERSONALIZATION,
};

/// The byte length of an Orchard spending key.
pub(crate) const KEY_BYTES: usize = 32;
/// The `PRF^expand` domain `D` of the key commitment. Not yet assigned in the
/// specification: no `PRF^expand` input of § 4.1.2 or a ZIP starts with it.
pub(crate) const COMMITMENT_DOMAIN: u8 = 0xfe;
/// The `PRF^expand` domain that derives `r` from `sk`, in
/// [`KeyCommitmentTrapdoor::from_spending_key`]. Not yet assigned either.
const TRAPDOOR_DOMAIN: u8 = 0xfd;
/// The byte length of the data committed beside the keys.
pub(crate) const KEY_COMMITMENT_EXTRA_BYTES: usize = 32;
/// The byte length of a key commitment: the whole `PRF^expand` output.
pub(crate) const KEY_COMMITMENT_BYTES: usize = blake2b_simd::OUTBYTES;
/// The leading bytes of the `PRF^expand_sk` calls in [`DeviceSecrets::derive`]. No
/// other `PRF^expand` call starts with them, and they are not assigned either.
const BONSAI_SECRET_DOMAIN: u8 = 0xf0;
/// See [`BONSAI_SECRET_DOMAIN`].
const BONSAI_PUBLIC_SEED_DOMAIN: u8 = 0xf1;
/// The byte length of the secret that a Bonsai key is built from.
pub const BONSAI_SECRET_BYTES: usize = 36;
/// The byte length of a Bonsai key's public seed: one W375 node.
pub const BONSAI_PUBLIC_SEED_BYTES: usize = NODE / u8::BITS as usize;

/// The personalization of the BLAKE2b-512 digest whose first 32 bytes are a
/// Bonsai key's digest.
pub(crate) const BONSAI_KEY_ID_PERSONALIZATION: &[u8; 16] = b"ZcashBonsaiKeyID";
/// Bits of a W375 node: an 18-byte public seed, root, chain value or path sibling.
pub(crate) const NODE: usize = 8 * 18;
/// FORS openings, each a secret and a path of this height.
pub(crate) const FORS_TREES: usize = 18;
/// See [`FORS_TREES`].
pub(crate) const FORS_HEIGHT: usize = 10;
/// Hypertree layer heights, bottom first.
pub(crate) const HEIGHTS: [usize; 2] = [9, 11];
/// The height of the whole hypertree.
pub(crate) const TOTAL_HEIGHT: usize = HEIGHTS[0] + HEIGHTS[1];
/// One base-2 chain per bit of a node.
pub(crate) const CHAINS: usize = NODE;
/// Bits of the counter in front of each one-time signature.
pub(crate) const COUNTER: usize = 32;
/// Bonsai public key bytes: the public seed and the root.
pub(crate) const PUBLIC_KEY_BYTES: usize = 2 * NODE / 8;
/// Bonsai signature bytes: the randomizer, FORS, then a one-time signature and a path
/// for each layer.
pub(crate) const SIGNATURE_BYTES: usize = (NODE
    + FORS_TREES * (1 + FORS_HEIGHT) * NODE
    + HEIGHTS.len() * (COUNTER + CHAINS * NODE)
    + TOTAL_HEIGHT * NODE)
    / 8;
/// The signing context of a hardware wallet payment. Not assigned yet.
pub(crate) const CONTEXT: &[u8] = b"Zcash Ironwood HW spend";

/// The commitment `C` to a wallet's keys and to `extra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyCommitment([u8; KEY_COMMITMENT_BYTES]);

/// The `extra` bytes that a [`KeyCommitment`] binds beside the keys. What they
/// carry belongs to the spend design, for example the digest of a key that
/// authorizes later spends.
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

/// The trapdoor `r` of a [`KeyCommitment`], which is all that hides the keys. A
/// wallet derives it with [`Self::from_spending_key`].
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
    /// Derives the wallet's trapdoor from `sk`: the first 32 bytes of
    /// `PRF^expand_sk([0xFD])`.
    ///
    /// Opening the commitment again needs `r`, so it comes from `sk` rather than
    /// a random source: a wallet restored from its seed recovers it, and a device
    /// can hand it to the phone it pairs with. It stays as secret as `sk`.
    pub fn from_spending_key(sk: &SpendingKey) -> Self {
        let digest = blake2b_simd::Params::new()
            .personal(PRF_EXPAND_PERSONALIZATION)
            .hash(&[sk.to_bytes().as_slice(), &[TRAPDOOR_DOMAIN]].concat());
        let mut bytes = [0; KEY_BYTES];
        bytes.copy_from_slice(&digest.as_bytes()[..KEY_BYTES]);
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

/// The secrets a hardware wallet derives from an account's spending key for the key
/// switch. Each is the start of `PRF^expand_sk` under its own leading byte, and `r`
/// is [`KeyCommitmentTrapdoor::from_spending_key`]. So a device restored from the
/// same seed derives the same Bonsai key and commitment, and viewing keys alone
/// give neither.
pub struct DeviceSecrets {
    /// The secret that the Bonsai key is built from.
    pub bonsai_secret: [u8; BONSAI_SECRET_BYTES],
    /// The Bonsai key's public seed.
    pub bonsai_public_seed: [u8; BONSAI_PUBLIC_SEED_BYTES],
    /// The trapdoor `r` of the key commitment.
    pub trapdoor: KeyCommitmentTrapdoor,
}

impl fmt::Debug for DeviceSecrets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted, like the trapdoor.
        f.debug_struct("DeviceSecrets").finish_non_exhaustive()
    }
}

impl DeviceSecrets {
    /// Derives the secrets of the account whose spending key is `sk`.
    pub fn derive(sk: &SpendingKey) -> Self {
        let expand = |domain: u8| {
            *blake2b_simd::Params::new()
                .personal(PRF_EXPAND_PERSONALIZATION)
                .to_state()
                .update(sk.to_bytes())
                .update(&[domain])
                .finalize()
                .as_array()
        };
        let prefix = "a prefix of a BLAKE2b-512 digest";
        Self {
            bonsai_secret: expand(BONSAI_SECRET_DOMAIN)[..BONSAI_SECRET_BYTES]
                .try_into()
                .expect(prefix),
            bonsai_public_seed: expand(BONSAI_PUBLIC_SEED_DOMAIN)[..BONSAI_PUBLIC_SEED_BYTES]
                .try_into()
                .expect(prefix),
            trapdoor: KeyCommitmentTrapdoor::from_spending_key(sk),
        }
    }
}

/// A Bonsai signature format that a hardware wallet signs with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BonsaiProfile {
    /// The signer crate and version whose signatures these sizes describe.
    pub name: &'static str,
    /// The length of a public key.
    pub public_key_bytes: usize,
    /// The length of a signature.
    pub signature_bytes: usize,
    /// The context that a payment signature is made under.
    pub context: &'static [u8],
}

/// The v2 profile of `zpq-blake2-160` (W375).
pub const BONSAI_V2: BonsaiProfile = BonsaiProfile {
    name: "zpq-blake2-160 v2 (W375)",
    public_key_bytes: PUBLIC_KEY_BYTES,
    signature_bytes: SIGNATURE_BYTES,
    context: CONTEXT,
};

impl BonsaiProfile {
    /// The digest `k` of a Bonsai public key, which a key commitment binds as its
    /// `extra` bytes: the first half of BLAKE2b-512 under `ZcashBonsaiKeyID`.
    pub fn key_digest(&self, public_key: &[u8]) -> KeyCommitmentExtra {
        let digest = blake2b_simd::Params::new()
            .personal(BONSAI_KEY_ID_PERSONALIZATION)
            .hash(public_key);
        KeyCommitmentExtra::from_bytes(
            digest.as_bytes()[..KEY_COMMITMENT_EXTRA_BYTES]
                .try_into()
                .expect("a prefix of a BLAKE2b-512 digest"),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_vectors::keys::test_vectors;

    /// `PRF^expand_sk([0xF0])[..36]` and `PRF^expand_sk([0xF1])[..18]` for the first
    /// [`keys`](crate::test_vectors::keys) vector's `sk`, computed with Python's
    /// `hashlib`:
    ///
    /// ```python
    /// expand = lambda d: hashlib.blake2b(sk + bytes([d]), digest_size=64,
    ///     person=b"Zcash_ExpandSeed").digest()
    /// secret, seed = expand(0xF0)[:36], expand(0xF1)[:18]
    /// ```
    const BONSAI_SECRET: [u8; BONSAI_SECRET_BYTES] = [
        0x06, 0x9d, 0xbe, 0x5e, 0x4d, 0xe1, 0x54, 0xb7, 0x58, 0x51, 0x7f, 0x53, 0x7a, 0x01, 0x75,
        0x4d, 0xfc, 0x76, 0x82, 0xae, 0x3b, 0x2d, 0x6c, 0x2d, 0x3c, 0xda, 0x4e, 0x4d, 0x7e, 0xdc,
        0xe9, 0x6d, 0x96, 0xa0, 0xeb, 0xe9,
    ];
    /// See [`BONSAI_SECRET`].
    const BONSAI_PUBLIC_SEED: [u8; BONSAI_PUBLIC_SEED_BYTES] = [
        0xe4, 0x60, 0x42, 0x4e, 0x83, 0x41, 0xd2, 0xf4, 0x42, 0x2b, 0xea, 0xb1, 0x34, 0x71, 0xe5,
        0x0c, 0x75, 0x89,
    ];

    #[test]
    fn device_secrets_match_independent_vectors() {
        let sk = SpendingKey::from_bytes(test_vectors()[0].sk).unwrap();
        let secrets = DeviceSecrets::derive(&sk);
        assert_eq!(secrets.bonsai_secret, BONSAI_SECRET);
        assert_eq!(secrets.bonsai_public_seed, BONSAI_PUBLIC_SEED);
        assert_eq!(
            secrets.trapdoor.to_bytes(),
            KeyCommitmentTrapdoor::from_spending_key(&sk).to_bytes()
        );
    }

    /// A W375 public key and its digest, computed with Python's `hashlib`:
    ///
    /// ```python
    /// public_key = hashlib.blake2b(
    ///     b"orchard hardware wallet vector bonsai public key", digest_size=36).digest()
    /// digest = hashlib.blake2b(public_key, digest_size=64,
    ///     person=b"ZcashBonsaiKeyID").digest()[:32]
    /// ```
    const BONSAI_PUBLIC_KEY: [u8; PUBLIC_KEY_BYTES] = [
        0x65, 0xa6, 0x52, 0x70, 0xc1, 0xe4, 0x0a, 0xc4, 0xaa, 0xd8, 0x72, 0x2a, 0xc2, 0x38, 0x23,
        0x5c, 0xc3, 0x43, 0x9d, 0xb1, 0x8f, 0x56, 0xf2, 0x96, 0x66, 0x59, 0xa8, 0x6e, 0xd9, 0x4b,
        0x4a, 0x7c, 0x21, 0x1b, 0x39, 0xfc,
    ];
    /// See [`BONSAI_PUBLIC_KEY`].
    const BONSAI_KEY_DIGEST: [u8; KEY_COMMITMENT_EXTRA_BYTES] = [
        0x12, 0x44, 0x11, 0x04, 0x39, 0x39, 0x4a, 0x20, 0x49, 0x09, 0x07, 0x5a, 0x80, 0x7b, 0xc9,
        0xbb, 0xdc, 0x3d, 0xce, 0xe3, 0x1e, 0x94, 0x43, 0xe2, 0x8a, 0xff, 0x75, 0x35, 0x34, 0x91,
        0x91, 0xe7,
    ];

    #[test]
    fn bonsai_key_digest_matches_an_independent_vector() {
        let digest = BONSAI_V2.key_digest(&BONSAI_PUBLIC_KEY);
        assert_eq!(digest.to_bytes(), BONSAI_KEY_DIGEST);
    }
}
