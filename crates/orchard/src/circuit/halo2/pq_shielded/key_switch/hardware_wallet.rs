//! The parts of the hardware wallet key switch that need no prover: the key
//! commitment and its trapdoor, and the notes of a JoinSplit. A hardware wallet commits
//! to its keys and checks what it approves with these alone. The statement that opens
//! the commitment is `circuit::KeySwitchAuthKey`, behind the `recovery-circuit` feature.
//!
//! With the `key-switch-device` feature, `device` proves key switch authorization on
//! the device itself, without `std`.

use alloc::vec::Vec;
use core::{fmt, ops::Range};

use zeroize::Zeroize;

#[cfg(feature = "key-switch-device")]
pub mod device;
mod join_split;
mod orchard_recovery;

pub use join_split::JoinSplitNotes;
#[cfg(feature = "pq-shielded-proofs")]
pub(crate) use join_split::{InputError, JoinSplitInputs};
pub use orchard_recovery::OrchardRecoveryNotes;

#[allow(unused_imports)]
use crate::backend::prelude::*;
use crate::{
    keys::{FullViewingKey, SpendingKey},
    note::{Nullifier, PRF_EXPAND_PERSONALIZATION},
    spec::to_scalar,
};

/// The inputs of each JoinSplit in a key switch. A wallet with fewer notes fills the rest
/// with zero-value ones, so every key switch JoinSplit has one size.
pub const KEY_SWITCH_INPUTS: usize = 10;
/// The outputs of each JoinSplit in a key switch.
pub const KEY_SWITCH_OUTPUTS: usize = 2;
/// The inputs of each OrchardRecovery proof in a key switch. A wallet with fewer old Orchard
/// notes fills the rest with zero-value ones, and one with none makes no such proof.
pub const KEY_SWITCH_ORCHARD_INPUTS: usize = 10;
/// The byte length of an Orchard spending key.
pub(crate) const KEY_BYTES: usize = 32;
/// The `PRF^expand` domain `D` of the key commitment. Not yet assigned in the
/// specification: no `PRF^expand` input of § 4.1.2 or a ZIP starts with it.
pub(crate) const COMMITMENT_DOMAIN: u8 = 0xfe;
/// The `PRF^expand` domain that derives `s` from `sk`, in
/// [`TrapdoorSecret::from_spending_key`]. Not yet assigned either.
const TRAPDOOR_SECRET_DOMAIN: u8 = 0xfd;
/// The `PRF^expand` domain that derives `r` from `s`, in [`TrapdoorSecret::trapdoor`].
/// Not yet assigned either.
const TRAPDOOR_DOMAIN: u8 = 0xfc;
/// The byte length of the data committed beside the keys. A key switch puts a nullifier
/// there, in [`KeyCommitmentExtra::for_key_switch`].
pub(crate) const KEY_COMMITMENT_EXTRA_BYTES: usize = 36;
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

/// Bits of a W375 node: an 18-byte public seed, root, chain value or path sibling.
const NODE: usize = 8 * 18;
/// FORS openings, each a secret and a path of this height.
pub(crate) const FORS_TREES: usize = 17;
/// See [`FORS_TREES`].
pub(crate) const FORS_HEIGHT: usize = 10;
/// Hypertree layer heights, bottom first.
pub(crate) const HEIGHTS: [usize; 2] = [9, 12];
/// The height of the whole hypertree.
const TOTAL_HEIGHT: usize = HEIGHTS[0] + HEIGHTS[1];
/// One base-2 chain per bit of a node.
const CHAINS: usize = NODE;
/// Bits of the counter in front of each one-time signature.
const COUNTER: usize = 32;
/// Bonsai public key bytes: the public seed and the root.
pub(crate) const PUBLIC_KEY_BYTES: usize = 2 * NODE / 8;
/// Bonsai signature bytes: the randomizer, FORS, then a one-time signature and a path
/// for each layer.
pub(crate) const SIGNATURE_BYTES: usize = (NODE
    + FORS_TREES * (1 + FORS_HEIGHT) * NODE
    + HEIGHTS.len() * (COUNTER + CHAINS * NODE)
    + TOTAL_HEIGHT * NODE)
    / 8;
/// The signing context of a payment. Not assigned yet.
pub(crate) const CONTEXT: &[u8] = b"Zcash Ironwood spend";
/// The byte length of [`payment_message`].
pub const PAYMENT_MESSAGE_BYTES: usize = 32 + 2 * size_of::<u16>();
/// The BLAKE2b personalization that derives `qk` from a Bonsai Lite public key, in
/// [`bonsai_qk`]. Not assigned yet.
pub(crate) const BONSAI_QK_PERSONALIZATION: &[u8; 16] = b"ZcashBonsaiLt_qk";
/// The `PRF^expand` domain that derives `rivk_ext` from the `qk` of a Bonsai key.
///
/// ZIP 2005 hashes its own `qk`, from `qsk`, the same way under `0x0d`. With another byte,
/// one `rivk_ext` from both kinds of `qk` is a collision in `PRF^expand` reduced to a
/// scalar, even if the two are equal. Not assigned yet.
pub(crate) const QK_RIVK_DOMAIN: u8 = 0x0e;
/// The `PRF^expand` domain that derives the `rivk` of a one-time key. Not assigned yet.
pub(crate) const ONE_TIME_RIVK_DOMAIN: u8 = 0x85;
/// The byte length of a [`OneTimeKeyId`]: a purpose byte, then a little-endian 64-bit index.
pub(crate) const ONE_TIME_SUFFIX_BYTES: usize = 1 + size_of::<u64>();

/// What a one-time key is for. The key's derivation hashes the discriminant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OneTimePurpose {
    /// The refund of a swap.
    Refund = 0,
    /// An incoming payment.
    Receive = 1,
}

/// Names a one-time key of an account. See [`one_time_viewing_key`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OneTimeKeyId(pub(crate) [u8; ONE_TIME_SUFFIX_BYTES]);

impl OneTimeKeyId {
    /// The key at `index` among those for `purpose`.
    pub fn new(purpose: OneTimePurpose, index: u64) -> Self {
        let mut bytes = [purpose as u8; ONE_TIME_SUFFIX_BYTES];
        bytes[1..].copy_from_slice(&index.to_le_bytes());
        Self(bytes)
    }
}

/// The commitment `C` to a wallet's keys and to `extra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyCommitment([u8; KEY_COMMITMENT_BYTES]);

/// The `extra` bytes that a [`KeyCommitment`] binds beside the keys. No proof reads
/// them. They make each key switch's commitment differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyCommitmentExtra([u8; KEY_COMMITMENT_EXTRA_BYTES]);

impl KeyCommitmentExtra {
    /// The `extra` of the key switch whose first nullifier is `first`: its bytes, then
    /// zeros. `first` is the nullifier of input 0 of the transaction's first JoinSplit.
    ///
    /// The chain accepts a nullifier once, so no two key switches on it share an `extra`,
    /// a trapdoor or a commitment, and nobody can link a wallet's key switches by them. A
    /// hardware wallet must pass the nullifier that it computes from the notes.
    pub fn for_key_switch(first: &Nullifier) -> Self {
        let mut extra = [0; KEY_COMMITMENT_EXTRA_BYTES];
        extra[..KEY_BYTES].copy_from_slice(&first.to_bytes());
        Self(extra)
    }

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
/// wallet derives it with [`TrapdoorSecret::trapdoor`].
#[derive(Clone)]
pub struct KeyCommitmentTrapdoor([u8; KEY_BYTES]);

/// Overwrites `r`.
impl Drop for KeyCommitmentTrapdoor {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for KeyCommitmentTrapdoor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: the trapdoor hides the committed keys.
        f.debug_struct("KeyCommitmentTrapdoor")
            .finish_non_exhaustive()
    }
}

impl KeyCommitmentTrapdoor {
    /// Parses a trapdoor from its encoding. Every byte string is one.
    pub fn from_bytes(bytes: [u8; KEY_BYTES]) -> Self {
        Self(bytes)
    }

    /// Returns the encoding of the trapdoor.
    pub fn to_bytes(&self) -> [u8; KEY_BYTES] {
        self.0
    }
}

/// The secret `s` that a wallet derives each [`KeyCommitmentTrapdoor`] from.
///
/// Opening a commitment again needs its `r`, so `r` comes from `s` and `s` from `sk`,
/// rather than from a random source: a wallet restored from its seed recovers both,
/// and a device hands `s` to the phone it pairs with, so both derive each `r` without
/// sending it. Each `extra`, and so each key switch, gets its own `r`. `s`
/// authorizes nothing, but with the viewing keys and an `extra` it shows which
/// commitment is the wallet's, so keep it as private as those keys.
#[derive(Clone)]
pub struct TrapdoorSecret([u8; KEY_BYTES]);

/// Overwrites `s`.
impl Drop for TrapdoorSecret {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for TrapdoorSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: the secret gives every trapdoor.
        f.debug_struct("TrapdoorSecret").finish_non_exhaustive()
    }
}

impl TrapdoorSecret {
    /// Derives the wallet's secret from `sk`: the first 32 bytes of
    /// `PRF^expand_sk([0xFD])`.
    pub fn from_spending_key(sk: &SpendingKey) -> Self {
        Self(prf_expand(sk.to_bytes(), &[&[TRAPDOOR_SECRET_DOMAIN]]))
    }

    /// Derives the trapdoor of the commitment to `extra`: the first 32 bytes of
    /// `PRF^expand_s([0xFC] || extra)`.
    pub fn trapdoor(&self, extra: &KeyCommitmentExtra) -> KeyCommitmentTrapdoor {
        KeyCommitmentTrapdoor(prf_expand(&self.0, &[&[TRAPDOOR_DOMAIN], &extra.0]))
    }

    /// Parses a secret from its encoding. Every byte string is one.
    pub fn from_bytes(bytes: [u8; KEY_BYTES]) -> Self {
        Self(bytes)
    }

    /// Returns the encoding of the secret.
    pub fn to_bytes(&self) -> [u8; KEY_BYTES] {
        self.0
    }
}

/// The first `N` bytes of `PRF^expand_key(t)`, where `t` is `t_parts` concatenated.
fn prf_expand<const N: usize>(key: &[u8; KEY_BYTES], t_parts: &[&[u8]]) -> [u8; N] {
    let mut state = blake2b_simd::Params::new()
        .personal(PRF_EXPAND_PERSONALIZATION)
        .to_state();
    state.update(key);
    for part in t_parts {
        state.update(part);
    }
    state.finalize().as_bytes()[..N]
        .try_into()
        .expect("N is at most the 64 bytes of PRF^expand")
}

/// The viewing key of the addresses that commit to the Bonsai key `public_key`, for the
/// wallet of `fvk`. Spending their notes takes a signature from that key.
///
/// It keeps `ak` and `nk`, and derives `rivk_ext` from them and `qk`, a hash of
/// `public_key`. That is `H^rivk_ext_qk(ak, nk)` of ZIP 2005 with another first byte.
/// Whoever holds `fvk` can derive it for any key, so a hardware wallet must derive it from
/// its own key to recognize an address as its own.
///
/// Returns `None` if an incoming viewing key would be zero, which is as unlikely as for
/// any other viewing key.
pub fn bonsai_viewing_key(
    fvk: &FullViewingKey,
    public_key: &[u8; PUBLIC_KEY_BYTES],
) -> Option<FullViewingKey> {
    let mut keys = fvk.to_bytes();
    let (ak_nk, rivk) = keys.split_at_mut(2 * KEY_BYTES);
    let digest = prf_expand(&bonsai_qk(public_key), &[&[QK_RIVK_DOMAIN], ak_nk]);
    rivk.copy_from_slice(&to_scalar(digest).to_repr());
    FullViewingKey::from_bytes(&keys)
}

/// The viewing key of the one-time address that `id` names, for the account of `fvk`.
///
/// It keeps `ak` and `nk`, and hashes `rivk_ext` as the internal key does, with another
/// domain and `id` at the end. The one-time address is an external address of the result.
///
/// Returns `None` if an incoming viewing key would be zero, as [`bonsai_viewing_key`] does.
pub fn one_time_viewing_key(fvk: &FullViewingKey, id: OneTimeKeyId) -> Option<FullViewingKey> {
    let mut keys = fvk.to_bytes();
    let (ak_nk, rivk) = keys.split_last_chunk_mut().expect("three 32-byte keys");
    *rivk = to_scalar(prf_expand(rivk, &[&[ONE_TIME_RIVK_DOMAIN], ak_nk, &id.0])).to_repr();
    FullViewingKey::from_bytes(&keys)
}

/// The message that a Bonsai key signs for a payment, under the context of [`BONSAI_V2`]:
/// the transaction's `SigHash`, and then the start and the end of `inputs` in little-endian
/// order.
///
/// `inputs` are positions among the inputs of all the transaction's Ironwood JoinSplits, in
/// order. The signature authorizes those inputs and no others. A signer that has checked
/// every JoinSplit can sign the whole range. One that shares the transaction with another
/// wallet must sign only the inputs of the JoinSplits that it checked.
pub fn payment_message(sighash: &[u8; 32], inputs: &Range<u16>) -> [u8; PAYMENT_MESSAGE_BYTES] {
    let mut message = [0; PAYMENT_MESSAGE_BYTES];
    let (digest, range) = message.split_at_mut(sighash.len());
    digest.copy_from_slice(sighash);
    let (start, end) = range.split_at_mut(size_of::<u16>());
    start.copy_from_slice(&inputs.start.to_le_bytes());
    end.copy_from_slice(&inputs.end.to_le_bytes());
    message
}

/// The quantum intermediate key `qk` for a Bonsai key: the first 32 bytes of its hash
/// under [`BONSAI_QK_PERSONALIZATION`].
pub(crate) fn bonsai_qk(public_key: &[u8; PUBLIC_KEY_BYTES]) -> [u8; KEY_BYTES] {
    let digest = blake2b_simd::Params::new()
        .personal(BONSAI_QK_PERSONALIZATION)
        .hash(public_key);
    *digest.as_bytes().first_chunk().expect("64 bytes")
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
/// switch. Each is the start of `PRF^expand_sk` under its own leading byte, and `s`
/// is [`TrapdoorSecret::from_spending_key`]. So a device restored from the same seed
/// derives the same Bonsai key and commitment, and viewing keys alone give neither.
pub struct DeviceSecrets {
    /// The secret that the Bonsai key is built from.
    pub bonsai_secret: [u8; BONSAI_SECRET_BYTES],
    /// The Bonsai key's public seed.
    pub bonsai_public_seed: [u8; BONSAI_PUBLIC_SEED_BYTES],
    /// The secret that each key switch's trapdoor comes from. The device shares it with
    /// the phone it pairs with.
    pub trapdoor_secret: TrapdoorSecret,
}

/// Overwrites the Bonsai secret. The trapdoor secret overwrites itself, and the
/// public seed is public.
impl Drop for DeviceSecrets {
    fn drop(&mut self) {
        self.bonsai_secret.zeroize();
    }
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
        Self {
            bonsai_secret: prf_expand(sk.to_bytes(), &[&[BONSAI_SECRET_DOMAIN]]),
            bonsai_public_seed: prf_expand(sk.to_bytes(), &[&[BONSAI_PUBLIC_SEED_DOMAIN]]),
            trapdoor_secret: TrapdoorSecret::from_spending_key(sk),
        }
    }
}

/// A Bonsai signature format that a wallet signs with.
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

/// Bonsai Lite with 17 FORS trees and an 8,954-byte signature.
pub const BONSAI_V2: BonsaiProfile = BonsaiProfile {
    name: "zpq-blake2-144 (Bonsai Lite)",
    public_key_bytes: PUBLIC_KEY_BYTES,
    signature_bytes: SIGNATURE_BYTES,
    context: CONTEXT,
};

/// Generators for property testing.
#[cfg(any(test, feature = "test-dependencies"))]
#[cfg_attr(docsrs, doc(cfg(feature = "test-dependencies")))]
pub mod testing {
    use proptest::prelude::*;

    use super::{ONE_TIME_SUFFIX_BYTES, OneTimeKeyId};

    prop_compose! {
        /// Any bytes, since the circuits also take a purpose that [`OneTimePurpose`] lacks.
        ///
        /// [`OneTimePurpose`]: super::OneTimePurpose
        pub fn arb_one_time_key_id()(
            bytes in any::<[u8; ONE_TIME_SUFFIX_BYTES]>()
        ) -> OneTimeKeyId {
            OneTimeKeyId(bytes)
        }
    }
}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::StdRng};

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

    /// The `rivk_ext` of the first [`keys`](crate::test_vectors::keys) vector's `ak` and
    /// `nk`, for a Bonsai key with the bytes `0..36`:
    ///
    /// ```python
    /// qk = hashlib.blake2b(pk, digest_size=64, person=b"ZcashBonsaiLt_qk").digest()[:32]
    /// wide = hashlib.blake2b(qk + b"\x0e" + ak + nk, digest_size=64,
    ///     person=b"Zcash_ExpandSeed").digest()
    /// rivk_ext = int.from_bytes(wide, "little") % r_P
    /// ```
    const BONSAI_RIVK: [u8; KEY_BYTES] = [
        0xff, 0x01, 0xdd, 0x62, 0x15, 0xb6, 0xba, 0x6d, 0x9f, 0xba, 0xb7, 0x96, 0xe9, 0x13, 0x2e,
        0x07, 0x0a, 0xdf, 0xa9, 0xf7, 0x83, 0x95, 0xa5, 0xb9, 0x5e, 0xc0, 0xf1, 0x28, 0xe8, 0x38,
        0x59, 0x30,
    ];

    #[test]
    fn bonsai_viewing_key_matches_an_independent_vector() {
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes(test_vectors()[0].sk).unwrap());
        let public_key = core::array::from_fn(|index| index as u8);
        let changed = bonsai_viewing_key(&fvk, &public_key).unwrap().to_bytes();
        assert_eq!(changed[..64], fvk.to_bytes()[..64]);
        assert_eq!(changed[64..], BONSAI_RIVK);
    }

    /// The vectors of the wallet library that hands out these addresses, for the first
    /// [`keys`](crate::test_vectors::keys) vector.
    #[test]
    fn one_time_viewing_key_matches_the_wallet_library() {
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes(test_vectors()[0].sk).unwrap());
        let check = |purpose, index, rivk: &str| {
            let id = OneTimeKeyId::new(purpose, index);
            let key = one_time_viewing_key(&fvk, id).unwrap().to_bytes();
            assert_eq!(key[..64], fvk.to_bytes()[..64]);
            assert_eq!(hex::encode(&key[64..]), rivk);
        };
        check(
            OneTimePurpose::Refund,
            0,
            "c62d1d453d308975c1d53ab90e2a42f903c9876d1e483ca2f658962b4598b51a",
        );
        check(
            OneTimePurpose::Refund,
            1,
            "b6090a2d7127881a1c28d8d510febf7b5a71165c5df522fc0fe26577ba5f8b2a",
        );
        check(
            OneTimePurpose::Refund,
            u64::MAX,
            "f174448c90c42c4a2fe76d4f9fd295788785baff9d8ef4c9f6b857de7f149538",
        );
        check(
            OneTimePurpose::Receive,
            0,
            "10e384d13e762fb4d3c1053309eb9c646346fd4e74d47a440866fee16dba6516",
        );
        check(
            OneTimePurpose::Receive,
            1,
            "2643cde3b73a021d31078bbd15b31ee9b2a1292a0093566ea482eafd2ed18c3a",
        );
        check(
            OneTimePurpose::Receive,
            u64::MAX,
            "79ba5df3624911169a4abb49d39eeeac86be805b3a38296ce6af20c40e2a9b00",
        );
    }

    /// A device that signs without this crate has to lay out the same bytes.
    #[test]
    fn payment_message_is_the_digest_then_the_range() {
        let message = payment_message(&[7; 32], &(0x0102..0x0304));
        assert_eq!(message[..32], [7; 32]);
        assert_eq!(message[32..], [0x02, 0x01, 0x04, 0x03]);
    }

    /// The phone and the device derive the same commitment for a key switch, and another
    /// first nullifier gives one with nothing in common.
    #[test]
    fn each_key_switch_has_its_own_commitment() {
        let sk = SpendingKey::from_bytes(test_vectors()[0].sk).unwrap();
        let fvk = FullViewingKey::from(&sk);
        let device = TrapdoorSecret::from_spending_key(&sk);
        let phone = TrapdoorSecret::from_bytes(device.to_bytes());
        let mut rng = StdRng::seed_from_u64(1);
        let [first, second] = [(); 2].map(|()| Nullifier::dummy(&mut rng));
        let commitment = |secret: &TrapdoorSecret, nullifier| {
            let extra = KeyCommitmentExtra::for_key_switch(nullifier);
            let trapdoor = secret.trapdoor(&extra);
            (
                trapdoor.to_bytes(),
                KeyCommitment::derive(&fvk, &extra, &trapdoor),
            )
        };
        assert_eq!(commitment(&device, &first), commitment(&phone, &first));
        let [(r, c), (other_r, other_c)] = [&first, &second].map(|nf| commitment(&device, nf));
        assert_ne!(r, other_r);
        assert_ne!(c, other_c);
    }

    #[test]
    fn device_secrets_match_independent_vectors() {
        let sk = SpendingKey::from_bytes(test_vectors()[0].sk).unwrap();
        let secrets = DeviceSecrets::derive(&sk);
        assert_eq!(secrets.bonsai_secret, BONSAI_SECRET);
        assert_eq!(secrets.bonsai_public_seed, BONSAI_PUBLIC_SEED);
        assert_eq!(
            secrets.trapdoor_secret.to_bytes(),
            TrapdoorSecret::from_spending_key(&sk).to_bytes()
        );
    }
}
