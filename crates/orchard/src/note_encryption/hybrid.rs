//! Hybrid note encryption for Ironwood bundles of the v7 opaque payload variant.
//!
//! Each hybrid output derives its note encryption key `K` and outgoing cipher key `ock'`
//! from the classical Pallas ECDH shared secret, a caller-supplied 32-byte
//! [`HybridContribution`] (for ML-KEM-1024, the 32-byte KEM shared secret), the action's
//! fixed 1,600-byte opaque payload leaf hash (`ZTxIdIrnPaylLeaf`, computed by
//! [`opaque_payload_leaf_hash`]), and a domain-separation [`HybridContext`]:
//!
//! ```text
//! entry_hash   = BLAKE2b-256("ZTxIdIrnPaylLeaf", payload[1600])
//! context_hash = BLAKE2b-256("ZcashIwDlvHybCtx", context)
//! K            = BLAKE2b-256("ZcashIwDlvHybKDF", native_key || epk || contribution || cmx || entry_hash || context_hash)
//! ock'         = BLAKE2b-256("ZcashIwDlvHybOck", ock || entry_hash || context_hash)
//! ```
//!
//! Only the `ZTxIdIrnPaylLeaf`-bound `ock'` derivation is defined here; there is no
//! `enc_tag`-bound variant. Senders who prune raw payload bytes while retaining the
//! 32-byte `ZTxIdIrnPaylLeaf` digest can still recover outputs via
//! [`try_hybrid_output_recovery_with_leaf_hash`].

#[allow(unused_imports)]
use crate::backend::prelude::*;
use alloc::vec::Vec;
use core::fmt;

use blake2b_simd::Params;
use chacha20::ChaCha20;
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, aead::AeadInOut};
use cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
use subtle::ConstantTimeEq;
use zcash_note_encryption::{
    COMPACT_NOTE_SIZE, Domain, ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, NOTE_PLAINTEXT_SIZE,
    NotePlaintextBytes, OUT_CIPHERTEXT_SIZE, OUT_PLAINTEXT_SIZE, OutPlaintextBytes,
};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use super::{CompactAction, IronwoodDomain};
use crate::{
    Address, Note,
    action::Action,
    bundle::{commitments::opaque_payload_leaf_hash, opaque_payloads::OPAQUE_PAYLOAD_LEN},
    keys::{EphemeralSecretKey, OutgoingViewingKey, PreparedIncomingViewingKey, SharedSecret},
    note::ExtractedNoteCommitment,
    value::ValueCommitment,
};

/// The personalization of the hash of a [`HybridContext`].
pub const CONTEXT_HASH_PERSONALIZATION: &[u8; 16] = b"ZcashIwDlvHybCtx";
/// The personalization of the hybrid note key `K`.
pub const NOTE_KEY_PERSONALIZATION: &[u8; 16] = b"ZcashIwDlvHybKDF";
/// The personalization of the hybrid outgoing cipher key `ock'`.
pub const OCK_PERSONALIZATION: &[u8; 16] = b"ZcashIwDlvHybOck";
/// BLAKE2b-512 personalization for deriving the 64-byte ML-KEM-1024 seed `d || z`.
pub const PERSONAL_KEM_SEED: &[u8; 16] = b"ZakuraIwHybKemSd";
/// BLAKE2b-256 personalization for deriving the 32-byte `ovk_hybrid`.
pub const PERSONAL_OVK_HYBRID: &[u8; 16] = b"ZakuraIwHybOvk__";
/// Default domain-separation context string for hybrid ML-KEM-1024 note delivery.
pub const HYBRID_CONTEXT: &[u8] = b"ironwood-hybrid-mlkem1024-v1";
/// ZIP 32 registered subtree context string for hybrid ML-KEM-1024 spending keys.
pub const HYBRID_KEY_CONTEXT: &[u8] = b"Zakura Ironwood hybrid ML-KEM-1024 note delivery";
/// Placeholder ZIP number for `RegKD` derivation (`65535`).
pub const HYBRID_ZIP_NUMBER: u16 = 65_535;
/// ML-KEM-1024 module rank (`k = 4`).
pub const MLKEM1024_K: usize = 4;
/// Number of 12-bit polynomial coefficients in an ML-KEM-1024 encapsulation key (`256 * k = 1,024`).
pub const MLKEM1024_POLY_COEFFS: usize = 256 * MLKEM1024_K;
/// ML-KEM prime modulus `q = 3,329`.
pub const MLKEM1024_MODULUS_Q: u16 = 3_329;
/// Byte length of the encoded polynomial vector prefix in an ML-KEM-1024 encapsulation key (`384 * k = 1,536`).
pub const MLKEM1024_EK_POLY_BYTES: usize = 384 * MLKEM1024_K;
/// Encoded ML-KEM-1024 encapsulation key length in bytes (`1,536 + 32 = 1,568`).
pub const MLKEM1024_EK_LEN: usize = MLKEM1024_EK_POLY_BYTES + 32;
/// Encoded ML-KEM-1024 ciphertext length in bytes (`1,568`).
pub const MLKEM1024_CT_LEN: usize = 1_568;
/// ML-KEM-1024 shared secret length in bytes (`32`).
pub const MLKEM1024_SS_LEN: usize = 32;
/// ML-KEM-1024 deterministic key generation seed length `d || z` (`64`).
pub const MLKEM1024_SEED_LEN: usize = 64;
/// Trailing auxiliary bytes in a fixed 1,600-byte hybrid payload (`kem_ct(1,568) || aux(32)`).
pub const HYBRID_AUX_LEN: usize = 32;
/// Total fixed payload length in bytes (`1,568 + 32 = 1,600`).
pub const HYBRID_PAYLOAD_LEN: usize = MLKEM1024_CT_LEN + HYBRID_AUX_LEN;
/// Raw Ironwood payment address byte length (`d || pk_d`).
pub const ADDRESS_LEN: usize = 43;
/// Leading tag byte for an ECDH-only raw receiver (`0x00 || addr(43)`).
pub const ECDH_ONLY_RECEIVER_TAG: u8 = 0x00;
/// Leading tag byte for a hybrid ML-KEM-1024 raw receiver (`0x01 || addr(43) || ek(1,568)`).
pub const HYBRID_RECEIVER_TAG: u8 = 0x01;
/// Total raw length of an ECDH-only receiver (`44`).
pub const ECDH_ONLY_RECEIVER_LEN: usize = 1 + ADDRESS_LEN;
/// Total raw length of a hybrid ML-KEM-1024 receiver (`1,612`).
pub const HYBRID_RECEIVER_LEN: usize = 1 + ADDRESS_LEN + MLKEM1024_EK_LEN;
/// Byte length of a raw Ironwood full viewing key (`ak || nk || rivk`).
pub const FULL_VIEWING_KEY_LEN: usize = 96;
/// Byte length of a raw hybrid viewing key (`fvk(96) || d(32) || z(32) || ovk_hybrid(32)`).
pub const HYBRID_VIEWING_KEY_LEN: usize = FULL_VIEWING_KEY_LEN + MLKEM1024_SEED_LEN + HASH_SIZE;

const _: () = assert!(HYBRID_PAYLOAD_LEN == OPAQUE_PAYLOAD_LEN);
const _: () = assert!(HYBRID_VIEWING_KEY_LEN == 192);
const _: () = assert!(MLKEM1024_POLY_COEFFS == 1_024);
const _: () = assert!(MLKEM1024_EK_LEN == 1_568);
const _: () = assert!(MLKEM1024_CT_LEN == 1_568);
const _: () = assert!(ECDH_ONLY_RECEIVER_LEN == 44);
const _: () = assert!(HYBRID_RECEIVER_LEN == 1_612);
/// The size of each hash the derivation uses and makes.
const HASH_SIZE: usize = 32;
/// The size of a symmetric key: a note key, a native or hybrid outgoing cipher key.
const KEY_SIZE: usize = 32;
/// The size of the encoded transmission key that starts an outgoing plaintext.
const PK_D_SIZE: usize = OUT_PLAINTEXT_SIZE - KEY_SIZE;
/// The size of the authentication tag that ends each ciphertext.
const TAG_SIZE: usize = ENC_CIPHERTEXT_SIZE - NOTE_PLAINTEXT_SIZE;
/// The nonce of every note encryption: each key encrypts one plaintext.
const NONCE: [u8; 12] = [0; 12];
const _: () = assert!(OUT_CIPHERTEXT_SIZE - OUT_PLAINTEXT_SIZE == TAG_SIZE);

/// The size of a [`HybridContribution`].
pub const HYBRID_CONTRIBUTION_SIZE: usize = 32;

/// The longest [`HybridContext`], in bytes. A context is a short public label, such as
/// a protocol name and version, not a payload; the bound keeps it one.
pub const MAX_HYBRID_CONTEXT_LEN: usize = 255;

/// A delivery scheme's 32-byte secret, bound into an output's hybrid note key.
///
/// The recipient must learn it (typically by decapsulating the action's opaque payload)
/// to decrypt the note. Anyone who learns it and the recipient's incoming viewing key
/// can decrypt the note, so it must come from a secret only the sender and recipient
/// share. It is cleared from memory when dropped, and its bytes are never printed.
pub struct HybridContribution([u8; HYBRID_CONTRIBUTION_SIZE]);

impl HybridContribution {
    /// Wraps a scheme's secret.
    pub fn from_bytes(bytes: [u8; HYBRID_CONTRIBUTION_SIZE]) -> Self {
        Self(bytes)
    }
}

impl fmt::Debug for HybridContribution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HybridContribution(..)")
    }
}

impl Drop for HybridContribution {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl ZeroizeOnDrop for HybridContribution {}

/// Public bytes a delivery scheme binds into an output's hybrid keys, such as the name
/// and version of the scheme, so that keys derived for one scheme never decrypt under
/// another. At most [`MAX_HYBRID_CONTEXT_LEN`] bytes long; it may be empty.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HybridContext(Vec<u8>);

impl HybridContext {
    /// Returns the context `bytes`, or an error if they are longer than
    /// [`MAX_HYBRID_CONTEXT_LEN`].
    pub fn new(bytes: Vec<u8>) -> Result<Self, HybridContextTooLong> {
        if bytes.len() > MAX_HYBRID_CONTEXT_LEN {
            return Err(HybridContextTooLong { len: bytes.len() });
        }
        Ok(Self(bytes))
    }

    /// Returns the context's bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// A [`HybridContext`] longer than [`MAX_HYBRID_CONTEXT_LEN`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HybridContextTooLong {
    /// The length of the refused context.
    pub len: usize,
}

impl fmt::Display for HybridContextTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a hybrid context of {} bytes is longer than the {MAX_HYBRID_CONTEXT_LEN} allowed",
            self.len
        )
    }
}

impl core::error::Error for HybridContextTooLong {}

/// Error returned when an ML-KEM-1024 encapsulation key fails FIPS 203 byte validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvalidEncapsulationKey {
    /// Supplied slice did not have exact length [`MLKEM1024_EK_LEN`] (`1,568`).
    InvalidLength {
        /// Actual byte length supplied.
        found: usize,
    },
    /// A packed 12-bit polynomial coefficient was not strictly less than `q = 3,329`.
    CoeffOutOfRange {
        /// Coefficient index in `0..1024`.
        index: usize,
        /// Unpacked 12-bit coefficient value (`>= 3,329`).
        value: u16,
    },
    /// The ML-KEM backend rejected an encapsulation key that passed coefficient bounds checks.
    BackendRejected,
}

impl fmt::Display for InvalidEncapsulationKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidLength { found } => {
                write!(
                    f,
                    "expected {MLKEM1024_EK_LEN}-byte ML-KEM-1024 ek, got {found}"
                )
            }
            Self::CoeffOutOfRange { index, value } => {
                write!(
                    f,
                    "ML-KEM-1024 ek coefficient {index} ({value}) is not < {MLKEM1024_MODULUS_Q}"
                )
            }
            Self::BackendRejected => {
                f.write_str("ML-KEM-1024 backend rejected the encapsulation key")
            }
        }
    }
}

impl core::error::Error for InvalidEncapsulationKey {}

/// Validates a serialized ML-KEM-1024 encapsulation key (`1,568` bytes, all `1,024`
/// packed 12-bit coefficients strictly `< 3,329`).
pub fn validate_mlkem1024_ek(
    ek: &[u8],
) -> Result<&[u8; MLKEM1024_EK_LEN], InvalidEncapsulationKey> {
    let ek_arr: &[u8; MLKEM1024_EK_LEN] = ek
        .try_into()
        .map_err(|_| InvalidEncapsulationKey::InvalidLength { found: ek.len() })?;
    let mut coeff_idx = 0usize;
    for chunk in ek_arr[..MLKEM1024_EK_POLY_BYTES].as_chunks::<3>().0 {
        let c0 = u16::from(chunk[0]) | (u16::from(chunk[1] & 0x0f) << 8);
        if c0 >= MLKEM1024_MODULUS_Q {
            return Err(InvalidEncapsulationKey::CoeffOutOfRange {
                index: coeff_idx,
                value: c0,
            });
        }
        let c1 = (u16::from(chunk[1]) >> 4) | (u16::from(chunk[2]) << 4);
        if c1 >= MLKEM1024_MODULUS_Q {
            return Err(InvalidEncapsulationKey::CoeffOutOfRange {
                index: coeff_idx + 1,
                value: c1,
            });
        }
        coeff_idx += 2;
    }
    debug_assert_eq!(coeff_idx, MLKEM1024_POLY_COEFFS);
    Ok(ek_arr)
}

/// Zeroizing fixed-size secret byte wrapper whose [`fmt::Debug`] output is redacted.
#[derive(Clone, PartialEq, Eq)]
pub struct RedactedSecretBytes<const N: usize>(Zeroizing<[u8; N]>);

impl<const N: usize> RedactedSecretBytes<N> {
    /// Wraps secret bytes in a zeroizing, Debug-redacted container.
    pub fn new(bytes: [u8; N]) -> Self {
        Self(Zeroizing::new(bytes))
    }
}

impl<const N: usize> core::ops::Deref for RedactedSecretBytes<N> {
    type Target = [u8; N];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> AsRef<[u8; N]> for RedactedSecretBytes<N> {
    fn as_ref(&self) -> &[u8; N] {
        &self.0
    }
}

impl<const N: usize> AsRef<[u8]> for RedactedSecretBytes<N> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<const N: usize> ZeroizeOnDrop for RedactedSecretBytes<N> {}

impl<const N: usize> fmt::Debug for RedactedSecretBytes<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("RedactedSecretBytes").field(&"..").finish()
    }
}

/// Derives `d || z = BLAKE2b-512("ZakuraIwHybKemSd", sk_hybrid)` for ML-KEM-1024 key generation.
pub fn derive_kem_seed(sk_hybrid: &[u8; 32]) -> RedactedSecretBytes<MLKEM1024_SEED_LEN> {
    let digest = Params::new()
        .hash_length(MLKEM1024_SEED_LEN)
        .personal(PERSONAL_KEM_SEED)
        .hash(sk_hybrid);
    let mut out = Zeroizing::new([0u8; MLKEM1024_SEED_LEN]);
    out.copy_from_slice(digest.as_bytes());
    RedactedSecretBytes(out)
}

/// Derives `ovk_hybrid = BLAKE2b-256("ZakuraIwHybOvk__", sk_hybrid)`.
pub fn derive_ovk_hybrid(sk_hybrid: &[u8; 32]) -> RedactedSecretBytes<KEY_SIZE> {
    let digest = Params::new()
        .hash_length(KEY_SIZE)
        .personal(PERSONAL_OVK_HYBRID)
        .hash(sk_hybrid);
    let mut out = Zeroizing::new([0u8; KEY_SIZE]);
    out.copy_from_slice(digest.as_bytes());
    RedactedSecretBytes(out)
}

/// Error returned when decoding a tagged raw Ironwood receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiverDecodeError {
    /// Input was empty (missing tag byte).
    Empty,
    /// Leading tag byte was neither `0x00` nor `0x01`.
    UnknownTag(u8),
    /// Byte length did not match the exact length required by the tag byte.
    InvalidLength {
        /// Leading tag byte.
        tag: u8,
        /// Exact required byte length for `tag`.
        expected: usize,
        /// Actual byte length supplied.
        found: usize,
    },
    /// Embedded 43-byte raw Ironwood payment address failed to decode.
    InvalidAddress,
    /// Embedded 1,568-byte ML-KEM-1024 encapsulation key failed FIPS 203 validation.
    InvalidEncapsulationKey(InvalidEncapsulationKey),
}

impl fmt::Display for ReceiverDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("raw receiver encoding is empty"),
            Self::UnknownTag(tag) => write!(f, "unknown receiver tag byte 0x{tag:02x}"),
            Self::InvalidLength {
                tag,
                expected,
                found,
            } => write!(
                f,
                "invalid length for receiver tag 0x{tag:02x}: expected {expected} bytes, got {found}"
            ),
            Self::InvalidAddress => f.write_str("embedded 43-byte Ironwood address is invalid"),
            Self::InvalidEncapsulationKey(err) => write!(f, "{err}"),
        }
    }
}

impl core::error::Error for ReceiverDecodeError {}

/// Decoded tagged raw Ironwood receiver (`0x00 || addr(43)` or `0x01 || addr(43) || ek(1,568)`).
#[allow(clippy::large_enum_variant)] // Keeps `DecodedReceiver` `Copy` and allocation-free in `no_std`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedReceiver {
    /// Classical ECDH-only receiver (`44 B`).
    EcdhOnly {
        /// Raw 43-byte Ironwood payment address.
        address: Address,
    },
    /// Hybrid ML-KEM-1024 receiver (`1,612 B`).
    Hybrid {
        /// Raw 43-byte Ironwood payment address.
        address: Address,
        /// Validated 1,568-byte ML-KEM-1024 encapsulation key.
        ek_bytes: [u8; MLKEM1024_EK_LEN],
    },
}

/// Encodes an ECDH-only raw receiver (`0x00 || addr(43)`).
pub fn encode_ecdh_only_receiver(address: &Address) -> [u8; ECDH_ONLY_RECEIVER_LEN] {
    let mut out = [0u8; ECDH_ONLY_RECEIVER_LEN];
    out[0] = ECDH_ONLY_RECEIVER_TAG;
    out[1..].copy_from_slice(&address.to_raw_address_bytes());
    out
}

/// Encodes a hybrid ML-KEM-1024 raw receiver (`0x01 || addr(43) || ek(1,568)`), validating `ek`.
pub fn encode_hybrid_receiver(
    address: &Address,
    ek_bytes: &[u8; MLKEM1024_EK_LEN],
) -> Result<[u8; HYBRID_RECEIVER_LEN], InvalidEncapsulationKey> {
    let valid_ek = validate_mlkem1024_ek(ek_bytes)?;
    let mut out = [0u8; HYBRID_RECEIVER_LEN];
    out[0] = HYBRID_RECEIVER_TAG;
    out[1..1 + ADDRESS_LEN].copy_from_slice(&address.to_raw_address_bytes());
    out[1 + ADDRESS_LEN..].copy_from_slice(valid_ek);
    Ok(out)
}

/// Decodes a tagged raw Ironwood receiver. Reads the tag byte first and enforces the exact
/// length for that tag so truncated hybrid receivers are never downgraded to ECDH-only.
pub fn decode_receiver(bytes: &[u8]) -> Result<DecodedReceiver, ReceiverDecodeError> {
    let (&tag, rest) = bytes.split_first().ok_or(ReceiverDecodeError::Empty)?;
    match tag {
        ECDH_ONLY_RECEIVER_TAG => {
            if bytes.len() != ECDH_ONLY_RECEIVER_LEN {
                return Err(ReceiverDecodeError::InvalidLength {
                    tag,
                    expected: ECDH_ONLY_RECEIVER_LEN,
                    found: bytes.len(),
                });
            }
            let addr_bytes: [u8; ADDRESS_LEN] = rest.try_into().expect("length checked");
            let address = Option::from(Address::from_raw_address_bytes(&addr_bytes))
                .ok_or(ReceiverDecodeError::InvalidAddress)?;
            Ok(DecodedReceiver::EcdhOnly { address })
        }
        HYBRID_RECEIVER_TAG => {
            if bytes.len() != HYBRID_RECEIVER_LEN {
                return Err(ReceiverDecodeError::InvalidLength {
                    tag,
                    expected: HYBRID_RECEIVER_LEN,
                    found: bytes.len(),
                });
            }
            let addr_bytes: [u8; ADDRESS_LEN] =
                rest[..ADDRESS_LEN].try_into().expect("length checked");
            let address = Option::from(Address::from_raw_address_bytes(&addr_bytes))
                .ok_or(ReceiverDecodeError::InvalidAddress)?;
            let ek_bytes = *validate_mlkem1024_ek(&rest[ADDRESS_LEN..])
                .map_err(ReceiverDecodeError::InvalidEncapsulationKey)?;
            Ok(DecodedReceiver::Hybrid { address, ek_bytes })
        }
        other => Err(ReceiverDecodeError::UnknownTag(other)),
    }
}

/// Packs an ML-KEM-1024 ciphertext (`1,568 B`) and trailing auxiliary bytes (`32 B`)
/// into a fixed `1,600 B` opaque payload.
pub fn pack_hybrid_payload(
    kem_ct: &[u8; MLKEM1024_CT_LEN],
    aux: &[u8; HYBRID_AUX_LEN],
) -> [u8; HYBRID_PAYLOAD_LEN] {
    let mut out = [0u8; HYBRID_PAYLOAD_LEN];
    out[..MLKEM1024_CT_LEN].copy_from_slice(kem_ct);
    out[MLKEM1024_CT_LEN..].copy_from_slice(aux);
    out
}

/// Splits a fixed `1,600 B` opaque payload into `(kem_ct[1,568], aux[32])`.
pub fn split_hybrid_payload(
    payload: &[u8; HYBRID_PAYLOAD_LEN],
) -> (&[u8; MLKEM1024_CT_LEN], &[u8; HYBRID_AUX_LEN]) {
    let (ct, aux) = payload.split_at(MLKEM1024_CT_LEN);
    (
        ct.try_into().expect("prefix is 1,568 bytes"),
        aux.try_into().expect("suffix is 32 bytes"),
    )
}

/// Raw hybrid viewing key (`fvk(96) || d(32) || z(32) || ovk_hybrid(32)`, 192 bytes).
///
/// Components are not cryptographically bound to each other on import; parsing checks only
/// exact length and canonical Orchard full viewing key validity (including both IVKs).
#[derive(Clone)]
pub struct HybridViewingKey {
    fvk: crate::keys::FullViewingKey,
    kem_seed: [u8; MLKEM1024_SEED_LEN],
    ovk_hybrid: OutgoingViewingKey,
}

impl fmt::Debug for HybridViewingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HybridViewingKey(..)")
    }
}

impl Drop for HybridViewingKey {
    fn drop(&mut self) {
        self.kem_seed.zeroize();
    }
}

impl ZeroizeOnDrop for HybridViewingKey {}

impl HybridViewingKey {
    /// Derives a hybrid viewing key from a hybrid spending key (`use_qsk = false`).
    pub fn from_hybrid_spending_key(sk_hybrid: &crate::keys::SpendingKey) -> Self {
        let sk_bytes = Zeroizing::new(*sk_hybrid.to_bytes());
        let kem_seed = derive_kem_seed(&sk_bytes);
        let ovk_bytes = derive_ovk_hybrid(&sk_bytes);
        Self {
            fvk: crate::keys::FullViewingKey::from(sk_hybrid),
            kem_seed: *kem_seed,
            ovk_hybrid: OutgoingViewingKey::from(*ovk_bytes),
        }
    }

    /// Returns the hybrid full viewing key.
    pub fn fvk(&self) -> &crate::keys::FullViewingKey {
        &self.fvk
    }

    /// Returns the 64-byte ML-KEM-1024 deterministic key generation seed (`d || z`).
    pub fn kem_seed(&self) -> &[u8; MLKEM1024_SEED_LEN] {
        &self.kem_seed
    }

    /// Returns the hybrid outgoing viewing key.
    pub fn ovk_hybrid(&self) -> &OutgoingViewingKey {
        &self.ovk_hybrid
    }

    /// Serializes to the 192-byte raw encoding `ak || nk || rivk || d || z || ovk_hybrid`.
    pub fn to_bytes(&self) -> Zeroizing<[u8; HYBRID_VIEWING_KEY_LEN]> {
        let mut out = Zeroizing::new([0u8; HYBRID_VIEWING_KEY_LEN]);
        out[..FULL_VIEWING_KEY_LEN].copy_from_slice(&self.fvk.to_bytes());
        out[FULL_VIEWING_KEY_LEN..FULL_VIEWING_KEY_LEN + MLKEM1024_SEED_LEN]
            .copy_from_slice(&self.kem_seed);
        out[FULL_VIEWING_KEY_LEN + MLKEM1024_SEED_LEN..].copy_from_slice(self.ovk_hybrid.as_ref());
        out
    }

    /// Parses a 192-byte raw hybrid viewing key, validating canonical Orchard FVK encoding
    /// and both derived incoming viewing keys. Does not bind components to one another.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != HYBRID_VIEWING_KEY_LEN {
            return None;
        }
        let fvk_bytes: &[u8; FULL_VIEWING_KEY_LEN] = bytes[..FULL_VIEWING_KEY_LEN]
            .try_into()
            .expect("length checked");
        let fvk = crate::keys::FullViewingKey::from_bytes(fvk_bytes)?;
        let mut kem_seed = [0u8; MLKEM1024_SEED_LEN];
        kem_seed.copy_from_slice(
            &bytes[FULL_VIEWING_KEY_LEN..FULL_VIEWING_KEY_LEN + MLKEM1024_SEED_LEN],
        );
        let mut ovk_bytes = [0u8; HASH_SIZE];
        ovk_bytes.copy_from_slice(&bytes[FULL_VIEWING_KEY_LEN + MLKEM1024_SEED_LEN..]);
        Some(Self {
            fvk,
            kem_seed,
            ovk_hybrid: OutgoingViewingKey::from(ovk_bytes),
        })
    }
}

/// Stateless credit/refusal policy classification for a decrypted output sent to a hybrid receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HybridReceiptDisposition {
    /// Opened with the hybrid note key `K`; credit to spendable balance.
    CreditedHybrid,
    /// Opened with native ECDH in a coinbase transaction; exempt from refusal and credited.
    CreditedCoinbase,
    /// Opened with native ECDH in a non-coinbase transaction; refuse and surface for sweep.
    RefusedEcdhOnly,
}

/// Classifies a decrypted output under stateless ECDH-only refusal:
/// hybrid outputs and coinbase outputs are credited; non-coinbase ECDH-only outputs are refused.
pub fn classify_hybrid_receipt(
    is_coinbase: bool,
    kind: DecryptionKind,
) -> HybridReceiptDisposition {
    match kind {
        DecryptionKind::Hybrid => HybridReceiptDisposition::CreditedHybrid,
        DecryptionKind::EcdhOnly if is_coinbase => HybridReceiptDisposition::CreditedCoinbase,
        DecryptionKind::EcdhOnly => HybridReceiptDisposition::RefusedEcdhOnly,
    }
}

/// Error returned when deriving a hybrid spending key fails.
#[cfg(feature = "wallet")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HybridKeyDerivationError {
    /// A coin type or account index was not a valid hardened ZIP 32 index (`< 2^31`).
    InvalidIndex {
        /// Name of the invalid index parameter.
        field: &'static str,
        /// Supplied index value.
        value: u32,
    },
    /// Underlying ZIP 32 registered subtree derivation failed.
    Zip32(zip32::registered::DerivationError),
    /// Derived 32-byte key material did not represent a valid Ironwood spending key.
    InvalidSpendingKey,
}

#[cfg(feature = "wallet")]
impl fmt::Display for HybridKeyDerivationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidIndex { field, value } => {
                write!(f, "hybrid derivation {field} index {value} must be < 2^31")
            }
            Self::Zip32(err) => write!(f, "{err}"),
            Self::InvalidSpendingKey => {
                f.write_str("derived hybrid key bytes are not a valid SpendingKey")
            }
        }
    }
}

#[cfg(feature = "wallet")]
impl core::error::Error for HybridKeyDerivationError {}

#[cfg(feature = "wallet")]
impl From<zip32::registered::DerivationError> for HybridKeyDerivationError {
    fn from(err: zip32::registered::DerivationError) -> Self {
        Self::Zip32(err)
    }
}

/// Derives the hybrid spending key bytes `sk_hybrid` via ZIP 32
/// `RegKD("Zakura Ironwood hybrid ML-KEM-1024 note delivery", seed, 65535) / coin_type' / account'`.
#[cfg(feature = "wallet")]
pub fn derive_hybrid_spending_key(
    seed: &[u8],
    coin_type: u32,
    account: u32,
) -> Result<crate::keys::SpendingKey, HybridKeyDerivationError> {
    use zip32::{
        ChildIndex,
        registered::{PathElement, SecretKey},
    };
    if coin_type >= (1u32 << 31) {
        return Err(HybridKeyDerivationError::InvalidIndex {
            field: "coin_type",
            value: coin_type,
        });
    }
    if account >= (1u32 << 31) {
        return Err(HybridKeyDerivationError::InvalidIndex {
            field: "account",
            value: account,
        });
    }
    let subpath = [
        PathElement::new(ChildIndex::hardened(coin_type), &[]),
        PathElement::new(ChildIndex::hardened(account), &[]),
    ];
    let xsk = SecretKey::from_subpath(HYBRID_KEY_CONTEXT, seed, HYBRID_ZIP_NUMBER, &subpath)?;
    let bytes = Zeroizing::new(*xsk.data());
    Option::from(crate::keys::SpendingKey::from_bytes(*bytes))
        .ok_or(HybridKeyDerivationError::InvalidSpendingKey)
}

/// Returns the canonical [`HybridContext`] for `ironwood-hybrid-mlkem1024-v1`.
pub fn default_hybrid_context() -> HybridContext {
    HybridContext::new(HYBRID_CONTEXT.to_vec()).expect("HYBRID_CONTEXT is 28 bytes (<= 255)")
}

/// Which key derivation opened an action's ciphertext during single-ECDH scanning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecryptionKind {
    /// Opened with the hybrid note key `K` bound to the opaque payload and contribution.
    Hybrid,
    /// Opened with the classical native ECDH note key after hybrid decryption missed.
    EcdhOnly,
}

/// Bound opaque payload, shared-secret contribution, and scheme context for one hybrid
/// output. Passing these together prevents positional payload mismatches across action shuffling.
#[derive(Debug)]
pub struct HybridOutputPayload {
    payload: crate::bundle::opaque_payloads::OpaquePayload,
    contribution: HybridContribution,
    context: HybridContext,
}

impl HybridOutputPayload {
    /// Binds a fixed 1,600-byte opaque payload to its `HybridContribution` and `HybridContext`.
    pub fn new(
        payload: crate::bundle::opaque_payloads::OpaquePayload,
        contribution: HybridContribution,
        context: HybridContext,
    ) -> Self {
        Self {
            payload,
            contribution,
            context,
        }
    }

    /// Returns the bound opaque payload.
    pub fn payload(&self) -> &crate::bundle::opaque_payloads::OpaquePayload {
        &self.payload
    }

    /// Returns the bound shared-secret contribution.
    pub fn contribution(&self) -> &HybridContribution {
        &self.contribution
    }

    /// Returns the bound hybrid context.
    pub fn context(&self) -> &HybridContext {
        &self.context
    }

    /// Decomposes this value into `(payload, contribution, context)`.
    pub fn into_parts(
        self,
    ) -> (
        crate::bundle::opaque_payloads::OpaquePayload,
        HybridContribution,
        HybridContext,
    ) {
        (self.payload, self.contribution, self.context)
    }

    /// Validates `ek_bytes`, encapsulates with `rng`, packs `kem_ct || aux`, and binds the
    /// resulting payload, shared secret, and default `ironwood-hybrid-mlkem1024-v1` context.
    #[cfg(feature = "mlkem1024")]
    pub fn encapsulate_mlkem1024<R: rand::Rng + rand::CryptoRng + ?Sized>(
        ek_bytes: &[u8; MLKEM1024_EK_LEN],
        aux: &[u8; HYBRID_AUX_LEN],
        rng: &mut R,
    ) -> Result<Self, InvalidEncapsulationKey> {
        let (ct, contribution) = encapsulate_mlkem1024(ek_bytes, rng)?;
        let payload = crate::bundle::opaque_payloads::OpaquePayload::from_bytes(
            pack_hybrid_payload(&ct, aux).to_vec(),
        )
        .expect("pack_hybrid_payload always produces 1,600 bytes");
        Ok(Self::new(payload, contribution, default_hybrid_context()))
    }
}

/// Per-output hybrid encryption parameters carried by the bundle builder.
#[cfg(feature = "prover")]
#[derive(Debug)]
pub(crate) struct HybridOutputEncryption {
    pub(crate) payload: crate::bundle::opaque_payloads::OpaquePayload,
    pub(crate) contribution: HybridContribution,
    pub(crate) context: HybridContext,
}

/// A 32-byte symmetric key, cleared from memory when dropped.
pub(crate) struct Key([u8; KEY_SIZE]);

impl Key {
    #[cfg(test)]
    pub(crate) fn as_bytes(&self) -> &[u8; KEY_SIZE] {
        &self.0
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl ZeroizeOnDrop for Key {}

/// The public inputs that bind both hybrid keys of an output to its opaque payload leaf
/// hash (`ZTxIdIrnPaylLeaf`) and scheme context.
pub(crate) struct Binding {
    entry_hash: [u8; HASH_SIZE],
    context_hash: [u8; HASH_SIZE],
}

impl Binding {
    pub(crate) fn new(payload: &[u8], context: &HybridContext) -> Self {
        let leaf_hash: [u8; HASH_SIZE] = opaque_payload_leaf_hash(payload)
            .as_bytes()
            .try_into()
            .expect("the leaf hash is 32 bytes");
        Self::from_leaf_hash(&leaf_hash, context)
    }

    pub(crate) fn from_leaf_hash(leaf_hash: &[u8; HASH_SIZE], context: &HybridContext) -> Self {
        Self {
            entry_hash: *leaf_hash,
            context_hash: hash(CONTEXT_HASH_PERSONALIZATION, &[context.as_bytes()]),
        }
    }
}

fn hash(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; HASH_SIZE] {
    let mut state = Params::new()
        .hash_length(HASH_SIZE)
        .personal(personal)
        .to_state();
    for part in parts {
        state.update(part);
    }
    state
        .finalize()
        .as_bytes()
        .try_into()
        .expect("the hash length is 32 bytes")
}

/// `KDF(sharedSecret, epk)`, the native note key.
fn native_key(shared_secret: SharedSecret, ephemeral_key: &EphemeralKeyBytes) -> Key {
    Key(
        IronwoodDomain::kdf(shared_secret, ephemeral_key).as_bytes()[..KEY_SIZE]
            .try_into()
            .expect("the Orchard KDF output is at least 32 bytes"),
    )
}

/// The native note key of the output that published `ephemeral_key`, as the holder of
/// `ivk` derives it, or `None` if the ephemeral key does not parse.
pub(crate) fn recipient_native_key(
    ivk: &PreparedIncomingViewingKey,
    ephemeral_key: &EphemeralKeyBytes,
) -> Option<Key> {
    let epk = IronwoodDomain::prepare_epk(IronwoodDomain::epk(ephemeral_key)?);
    Some(native_key(
        IronwoodDomain::ka_agree_dec(ivk, &epk),
        ephemeral_key,
    ))
}

/// The native outgoing cipher key `ock` of an output, as the holder of `ovk` derives it.
pub(crate) fn native_ock(
    ovk: &OutgoingViewingKey,
    cv_net: &ValueCommitment,
    cmx: &ExtractedNoteCommitment,
    ephemeral_key: &EphemeralKeyBytes,
) -> Key {
    Key(IronwoodDomain::derive_ock(ovk, cv_net, &cmx.to_bytes(), ephemeral_key).0)
}

/// The hybrid note key `K` of an output.
pub(crate) fn note_key(
    native_key: &Key,
    ephemeral_key: &EphemeralKeyBytes,
    contribution: &HybridContribution,
    cmx: &ExtractedNoteCommitment,
    binding: &Binding,
) -> Key {
    Key(hash(
        NOTE_KEY_PERSONALIZATION,
        &[
            &native_key.0,
            ephemeral_key.as_ref(),
            &contribution.0,
            &cmx.to_bytes(),
            &binding.entry_hash,
            &binding.context_hash,
        ],
    ))
}

/// The hybrid outgoing cipher key `ock'` of an output, bound to `ZTxIdIrnPaylLeaf`.
pub(crate) fn ock(ock: &Key, binding: &Binding) -> Key {
    Key(hash(
        OCK_PERSONALIZATION,
        &[&ock.0, &binding.entry_hash, &binding.context_hash],
    ))
}

/// Encrypts `plaintext` under `key` into `ciphertext`, which is `TAG_SIZE` bytes longer,
/// with the AEAD and nonce of normal note encryption.
fn seal(key: &Key, plaintext: &[u8], ciphertext: &mut [u8]) {
    debug_assert_eq!(ciphertext.len(), plaintext.len() + TAG_SIZE);
    let (body, tag) = ciphertext.split_at_mut(plaintext.len());
    body.copy_from_slice(plaintext);
    tag.copy_from_slice(
        &ChaCha20Poly1305::new_from_slice(&key.0)
            .expect("note encryption keys are 32 bytes")
            .encrypt_inout_detached((&NONCE).into(), &[], body.into())
            .expect("a note ciphertext is far below the AEAD's length limit"),
    );
}

/// Decrypts `ciphertext` under `key` into `plaintext`, which is `TAG_SIZE` bytes
/// shorter, or returns `None` if authentication fails.
fn open(key: &Key, ciphertext: &[u8], plaintext: &mut [u8]) -> Option<()> {
    debug_assert_eq!(ciphertext.len(), plaintext.len() + TAG_SIZE);
    let (body, tag) = ciphertext.split_at(plaintext.len());
    plaintext.copy_from_slice(body);
    ChaCha20Poly1305::new_from_slice(&key.0)
        .expect("note encryption keys are 32 bytes")
        .decrypt_inout_detached(
            (&NONCE).into(),
            &[],
            plaintext.into(),
            tag.try_into().expect("ciphertexts end with a 16-byte tag"),
        )
        .ok()
}

/// Decrypts a 52-byte compact note ciphertext under `key` (ChaCha20 starting at block 1,
/// skipping block 0 used for Poly1305 keying).
fn open_compact(
    key: &Key,
    compact_ciphertext: &[u8; COMPACT_NOTE_SIZE],
) -> [u8; COMPACT_NOTE_SIZE] {
    let mut plaintext = *compact_ciphertext;
    let mut keystream = ChaCha20::new_from_slices(&key.0, &NONCE)
        .expect("note encryption keys are 32 bytes and nonces are 12 bytes");
    keystream.seek(64);
    keystream.apply_keystream(&mut plaintext);
    plaintext
}

/// Encrypts `note` and `memo`, whose ephemeral secret key is `esk`, for an output that
/// publishes `ephemeral_key` and `cmx`, under its hybrid note key. Returns
/// `encCiphertext` and the key, which [`encrypt_outgoing`] needs.
pub(crate) fn encrypt_note(
    note: &Note,
    memo: &[u8; 512],
    esk: &EphemeralSecretKey,
    ephemeral_key: &EphemeralKeyBytes,
    cmx: &ExtractedNoteCommitment,
    contribution: &HybridContribution,
    binding: &Binding,
) -> ([u8; ENC_CIPHERTEXT_SIZE], Key) {
    let native = native_key(
        IronwoodDomain::ka_agree_enc(esk, &IronwoodDomain::get_pk_d(note)),
        ephemeral_key,
    );
    let key = note_key(&native, ephemeral_key, contribution, cmx, binding);
    let mut enc_ciphertext = [0; ENC_CIPHERTEXT_SIZE];
    seal(
        &key,
        &IronwoodDomain::note_plaintext_bytes(note, memo).0,
        &mut enc_ciphertext,
    );
    (enc_ciphertext, key)
}

/// Encrypts `pk_d ‖ key` for `recipient` under the hybrid outgoing cipher key of the
/// output that `ovk` sends, with value commitment `cv_net`, note commitment `cmx` and
/// ephemeral key `ephemeral_key`. Returns `outCiphertext`.
pub(crate) fn encrypt_outgoing(
    ovk: &OutgoingViewingKey,
    cv_net: &ValueCommitment,
    cmx: &ExtractedNoteCommitment,
    ephemeral_key: &EphemeralKeyBytes,
    recipient: &Address,
    key: &Key,
    binding: &Binding,
) -> [u8; OUT_CIPHERTEXT_SIZE] {
    let hybrid_ock = ock(&native_ock(ovk, cv_net, cmx, ephemeral_key), binding);
    let mut plaintext = [0; OUT_PLAINTEXT_SIZE];
    plaintext[..PK_D_SIZE].copy_from_slice(&recipient.pk_d().to_bytes());
    plaintext[PK_D_SIZE..].copy_from_slice(&key.0);
    let mut out_ciphertext = [0; OUT_CIPHERTEXT_SIZE];
    seal(&hybrid_ock, &plaintext, &mut out_ciphertext);
    plaintext.zeroize();
    out_ciphertext
}

/// Decrypts `action`'s `encCiphertext` under `key`.
fn open_note<T>(key: &Key, action: &Action<T>) -> Option<NotePlaintextBytes> {
    let mut plaintext = NotePlaintextBytes([0; NOTE_PLAINTEXT_SIZE]);
    open(
        key,
        &action.encrypted_note().enc_ciphertext,
        &mut plaintext.0,
    )?;
    Some(plaintext)
}

/// Checks that `note` matches `ephemeral_key` and `cmx_bytes`, mirroring
/// `zcash_note_encryption`'s note validity check.
fn is_valid_note(note: &Note, ephemeral_key: &EphemeralKeyBytes, cmx_bytes: &[u8; 32]) -> bool {
    if &<[u8; 32]>::from(&IronwoodDomain::cmstar(note)) != cmx_bytes {
        return false;
    }
    match IronwoodDomain::derive_esk(note) {
        Some(derived_esk) => {
            IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(note, &derived_esk))
                .ct_eq(ephemeral_key)
                .into()
        }
        None => true,
    }
}

fn try_open_full_with_key<T>(
    key: &Key,
    ivk: &PreparedIncomingViewingKey,
    action: &Action<T>,
    ephemeral_key: &EphemeralKeyBytes,
) -> Option<(Note, Address, [u8; 512])> {
    let plaintext = open_note(key, action)?;
    let domain = IronwoodDomain::for_action(action);
    let (note, to) = domain.parse_note_plaintext_without_memo_ivk(ivk, &plaintext.0)?;
    if !is_valid_note(&note, ephemeral_key, &action.cmx().to_bytes()) {
        return None;
    }
    let memo = domain.extract_memo(&plaintext);
    Some((note, to, memo))
}

fn try_open_compact_with_key(
    key: &Key,
    ivk: &PreparedIncomingViewingKey,
    action: &CompactAction,
    ephemeral_key: &EphemeralKeyBytes,
) -> Option<(Note, Address)> {
    let plaintext = open_compact(key, &action.enc_ciphertext);
    let domain = IronwoodDomain::for_compact_action(action);
    let (note, to) = domain.parse_note_plaintext_without_memo_ivk(ivk, &plaintext)?;
    if !is_valid_note(&note, ephemeral_key, &action.cmx.to_bytes()) {
        return None;
    }
    Some((note, to))
}

/// Trial-decrypts `action`'s Ironwood note under its hybrid note key, as the holder of
/// `ivk` derives it from the action's opaque `payload`, the scheme's `contribution`, and
/// `context`.
///
/// After decryption the checks of normal trial decryption apply: the note must be
/// addressed to `ivk`, and must re-derive the action's note commitment and ephemeral
/// key. Returns the note, its recipient and its memo, or `None` if any input differs
/// from the sender's or a check fails.
///
/// This KEM-agnostic helper accepts an arbitrary `payload` slice; callers must enforce the
/// scheme's required payload length (see `try_mlkem1024_note_decryption` for fixed 1,600 B).
pub fn try_hybrid_note_decryption<T>(
    ivk: &PreparedIncomingViewingKey,
    action: &Action<T>,
    payload: &[u8],
    contribution: &HybridContribution,
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let ephemeral_key = EphemeralKeyBytes(action.encrypted_note().epk_bytes);
    let native = recipient_native_key(ivk, &ephemeral_key)?;
    let key = note_key(
        &native,
        &ephemeral_key,
        contribution,
        action.cmx(),
        &Binding::new(payload, context),
    );
    try_open_full_with_key(&key, ivk, action, &ephemeral_key)
}

/// Trial-decrypts a 148-byte [`CompactAction`] under its hybrid note key, using only the
/// compact action's 52-byte ciphertext prefix, `payload`, `contribution`, and `context`.
///
/// As with classical compact trial decryption, no Poly1305 tag is available in the
/// compact view; validity is confirmed by parsing the v3 note plaintext and checking that
/// it re-derives `cmx` and `ephemeral_key`.
///
/// This KEM-agnostic helper accepts an arbitrary `payload` slice; callers must enforce the
/// scheme's required payload length (see `try_compact_mlkem1024_note_decryption` for fixed
/// 1,600 B).
pub fn try_compact_hybrid_note_decryption(
    ivk: &PreparedIncomingViewingKey,
    action: &CompactAction,
    payload: &[u8],
    contribution: &HybridContribution,
    context: &HybridContext,
) -> Option<(Note, Address)> {
    let ephemeral_key = &action.ephemeral_key;
    let native = recipient_native_key(ivk, ephemeral_key)?;
    let key = note_key(
        &native,
        ephemeral_key,
        contribution,
        &action.cmx,
        &Binding::new(payload, context),
    );
    try_open_compact_with_key(&key, ivk, action, ephemeral_key)
}

/// Scans a full `action` with a single Pallas ECDH agreement: computes
/// `native_key = KDF(ECDH(ivk, epk), epk)` once, tries hybrid decryption under `K` first,
/// and falls back to classical decryption under `native_key` on a miss.
///
/// Returns the note, recipient, memo, and which key opened the ciphertext.
pub fn try_hybrid_or_ecdh_note_decryption<T>(
    ivk: &PreparedIncomingViewingKey,
    action: &Action<T>,
    payload: &[u8],
    contribution: &HybridContribution,
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512], DecryptionKind)> {
    let ephemeral_key = EphemeralKeyBytes(action.encrypted_note().epk_bytes);
    let native = recipient_native_key(ivk, &ephemeral_key)?;
    let key = note_key(
        &native,
        &ephemeral_key,
        contribution,
        action.cmx(),
        &Binding::new(payload, context),
    );
    if let Some((note, to, memo)) = try_open_full_with_key(&key, ivk, action, &ephemeral_key) {
        return Some((note, to, memo, DecryptionKind::Hybrid));
    }
    try_open_full_with_key(&native, ivk, action, &ephemeral_key)
        .map(|(note, to, memo)| (note, to, memo, DecryptionKind::EcdhOnly))
}

/// Scans a 148-byte [`CompactAction`] with a single Pallas ECDH agreement: computes
/// `native_key = KDF(ECDH(ivk, epk), epk)` once, tries compact hybrid decryption under
/// `K` first, and falls back to classical compact decryption under `native_key` on a
/// miss.
///
/// Returns the note, recipient, and which key opened the ciphertext.
pub fn try_compact_hybrid_or_ecdh_note_decryption(
    ivk: &PreparedIncomingViewingKey,
    action: &CompactAction,
    payload: &[u8],
    contribution: &HybridContribution,
    context: &HybridContext,
) -> Option<(Note, Address, DecryptionKind)> {
    let ephemeral_key = &action.ephemeral_key;
    let native = recipient_native_key(ivk, ephemeral_key)?;
    let key = note_key(
        &native,
        ephemeral_key,
        contribution,
        &action.cmx,
        &Binding::new(payload, context),
    );
    if let Some((note, to)) = try_open_compact_with_key(&key, ivk, action, ephemeral_key) {
        return Some((note, to, DecryptionKind::Hybrid));
    }
    try_open_compact_with_key(&native, ivk, action, ephemeral_key)
        .map(|(note, to)| (note, to, DecryptionKind::EcdhOnly))
}

/// Recovers `action`'s Ironwood note, sent with the outgoing viewing key `ovk`, from its
/// hybrid `outCiphertext`, given the action's opaque `payload` and the scheme's
/// `context`.
///
/// The sender needs no [`HybridContribution`]: the outgoing plaintext holds the hybrid
/// note key `K`. Internally computes `ZTxIdIrnPaylLeaf(payload)` via
/// [`opaque_payload_leaf_hash`] and delegates to
/// [`try_hybrid_output_recovery_with_leaf_hash`].
///
/// This KEM-agnostic helper accepts an arbitrary `payload` slice; callers must enforce the
/// scheme's required payload length (see `try_mlkem1024_output_recovery` for fixed 1,600 B).
pub fn try_hybrid_output_recovery<T>(
    ovk: &OutgoingViewingKey,
    action: &Action<T>,
    payload: &[u8],
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let leaf_hash: [u8; HASH_SIZE] = opaque_payload_leaf_hash(payload)
        .as_bytes()
        .try_into()
        .expect("the leaf hash is 32 bytes");
    try_hybrid_output_recovery_with_leaf_hash(ovk, action, &leaf_hash, context)
}

/// Recovers `action`'s Ironwood note, sent with the outgoing viewing key `ovk`, from its
/// hybrid `outCiphertext`, given the action's 32-byte `ZTxIdIrnPaylLeaf` `leaf_hash` and
/// the scheme's `context`.
///
/// This enables sender recovery even when the raw opaque payload bytes have been pruned
/// and only the per-action `ZTxIdIrnPaylLeaf` digest is retained.
pub fn try_hybrid_output_recovery_with_leaf_hash<T>(
    ovk: &OutgoingViewingKey,
    action: &Action<T>,
    leaf_hash: &[u8; 32],
    context: &HybridContext,
) -> Option<(Note, Address, [u8; 512])> {
    let ephemeral_key = EphemeralKeyBytes(action.encrypted_note().epk_bytes);
    let hybrid_ock = ock(
        &native_ock(ovk, action.cv_net(), action.cmx(), &ephemeral_key),
        &Binding::from_leaf_hash(leaf_hash, context),
    );
    let mut out_plaintext = OutPlaintextBytes([0; OUT_PLAINTEXT_SIZE]);
    let opened = open(
        &hybrid_ock,
        &action.encrypted_note().out_ciphertext,
        &mut out_plaintext.0,
    );
    let pk_d = opened.and_then(|()| IronwoodDomain::extract_pk_d(&out_plaintext));
    let key = Key(out_plaintext.0[PK_D_SIZE..]
        .try_into()
        .expect("an outgoing plaintext ends with a note key"));
    out_plaintext.0.zeroize();
    let pk_d = pk_d?;
    let plaintext = open_note(&key, action)?;

    let domain = IronwoodDomain::for_action(action);
    let (note, to) = domain.parse_note_plaintext_without_memo_ovk(&pk_d, &plaintext)?;
    let memo = domain.extract_memo(&plaintext);
    if !is_valid_note(&note, &ephemeral_key, &action.cmx().to_bytes()) {
        return None;
    }
    Some((note, to, memo))
}

#[cfg(feature = "mlkem1024")]
mod mlkem1024_helpers {
    use super::{
        HYBRID_AUX_LEN, HYBRID_PAYLOAD_LEN, HybridContribution, InvalidEncapsulationKey,
        MLKEM1024_CT_LEN, MLKEM1024_EK_LEN, MLKEM1024_SEED_LEN, MLKEM1024_SS_LEN, derive_kem_seed,
        pack_hybrid_payload, split_hybrid_payload, validate_mlkem1024_ek,
    };
    use core::fmt;
    use libcrux_ml_kem::{ENCAPS_SEED_SIZE, KEY_GENERATION_SEED_SIZE, mlkem1024 as kem};
    use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

    const _: () = assert!(KEY_GENERATION_SEED_SIZE == MLKEM1024_SEED_LEN);
    const _: () = assert!(ENCAPS_SEED_SIZE == MLKEM1024_SS_LEN);

    /// Formally verified `no_std` ML-KEM-1024 keypair backed by `libcrux-ml-kem`.
    ///
    /// The decapsulation key is cleared from memory on drop and never printed by [`fmt::Debug`].
    pub struct MlKem1024KeyPair {
        private: kem::MlKem1024PrivateKey,
        public: kem::MlKem1024PublicKey,
    }

    impl fmt::Debug for MlKem1024KeyPair {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("MlKem1024KeyPair(..)")
        }
    }

    impl Drop for MlKem1024KeyPair {
        fn drop(&mut self) {
            self.private[0..].zeroize();
        }
    }

    impl ZeroizeOnDrop for MlKem1024KeyPair {}

    impl MlKem1024KeyPair {
        /// Deterministically generates an ML-KEM-1024 keypair from a 64-byte FIPS 203 `d || z` seed.
        pub fn from_seed(seed: &[u8; MLKEM1024_SEED_LEN]) -> Self {
            let (private, public) = kem::generate_key_pair(*seed).into_parts();
            Self { private, public }
        }

        /// Derives the account ML-KEM-1024 keypair from a 32-byte hybrid spending key via
        /// [`derive_kem_seed`].
        pub fn from_hybrid_spending_key(sk_hybrid: &[u8; 32]) -> Self {
            let seed = derive_kem_seed(sk_hybrid);
            Self::from_seed(&seed)
        }

        /// Returns the 1,568-byte encoded FIPS 203 encapsulation key.
        pub fn ek_bytes(&self) -> &[u8; MLKEM1024_EK_LEN] {
            self.public.as_slice()
        }

        /// Decapsulates a 1,568-byte ML-KEM-1024 ciphertext into a [`HybridContribution`].
        pub fn decapsulate(&self, ct: &[u8; MLKEM1024_CT_LEN]) -> HybridContribution {
            let ciphertext =
                kem::MlKem1024Ciphertext::try_from(ct.as_slice()).expect("length is 1,568 bytes");
            let ss = Zeroizing::new(kem::decapsulate(&self.private, &ciphertext));
            HybridContribution::from_bytes(*ss)
        }

        /// Decapsulates the 1,568-byte ciphertext prefix of a fixed 1,600-byte hybrid payload.
        pub fn decapsulate_payload(
            &self,
            payload: &[u8; HYBRID_PAYLOAD_LEN],
        ) -> HybridContribution {
            let (ct, _) = split_hybrid_payload(payload);
            self.decapsulate(ct)
        }
    }

    /// Validates `ek_bytes` per FIPS 203 and encapsulates using caller-supplied 32-byte coins.
    pub fn encapsulate_mlkem1024_with_coins(
        ek_bytes: &[u8; MLKEM1024_EK_LEN],
        coins: [u8; 32],
    ) -> Result<([u8; MLKEM1024_CT_LEN], HybridContribution), InvalidEncapsulationKey> {
        let valid_ek = validate_mlkem1024_ek(ek_bytes)?;
        let public = kem::MlKem1024PublicKey::try_from(valid_ek.as_slice())
            .expect("validated ML-KEM-1024 ek length is 1,568 bytes");
        if !kem::validate_public_key(&public) {
            return Err(InvalidEncapsulationKey::BackendRejected);
        }
        let coins = Zeroizing::new(coins);
        let (ct, ss) = kem::encapsulate(&public, *coins);
        let ss = Zeroizing::new(ss);
        Ok((*ct.as_slice(), HybridContribution::from_bytes(*ss)))
    }

    /// Validates `ek_bytes` per FIPS 203 and encapsulates using randomness from `rng`.
    pub fn encapsulate_mlkem1024<R: rand::Rng + rand::CryptoRng + ?Sized>(
        ek_bytes: &[u8; MLKEM1024_EK_LEN],
        rng: &mut R,
    ) -> Result<([u8; MLKEM1024_CT_LEN], HybridContribution), InvalidEncapsulationKey> {
        let mut coins = Zeroizing::new([0u8; 32]);
        rng.fill_bytes(&mut *coins);
        encapsulate_mlkem1024_with_coins(ek_bytes, *coins)
    }

    /// Generates a fresh 1,600-byte throwaway ML-KEM-1024 payload (`ct[1,568] || aux[32]`)
    /// for classical or padding actions using a cryptographically secure RNG.
    ///
    /// The ephemeral private key and shared secret are cleared from memory before returning.
    pub fn throwaway_mlkem1024_payload<R: rand::Rng + rand::CryptoRng + ?Sized>(
        rng: &mut R,
    ) -> [u8; HYBRID_PAYLOAD_LEN] {
        let mut seed = Zeroizing::new([0u8; MLKEM1024_SEED_LEN]);
        let mut coins = Zeroizing::new([0u8; 32]);
        let mut aux = [0u8; HYBRID_AUX_LEN];
        rng.fill_bytes(&mut *seed);
        rng.fill_bytes(&mut *coins);
        rng.fill_bytes(&mut aux);
        let kp = MlKem1024KeyPair::from_seed(&seed);
        let (ct, _ss) = encapsulate_mlkem1024_with_coins(kp.ek_bytes(), *coins)
            .expect("generated ML-KEM-1024 ek is valid");
        pack_hybrid_payload(&ct, &aux)
    }

    /// Returns a [`crate::builder::opaque_payloads::FillerPayload::Generator`] producing fresh
    /// genuine ML-KEM-1024 throwaway payloads using the caller-provided cryptographic RNG.
    ///
    /// Note: callers MUST pass a CSPRNG into [`crate::builder::Builder::build`].
    #[cfg(feature = "prover")]
    pub fn throwaway_mlkem1024_filler() -> crate::builder::opaque_payloads::FillerPayload {
        crate::builder::opaque_payloads::FillerPayload::Generator(alloc::sync::Arc::new(
            |rng: &mut dyn rand::Rng| {
                let mut seed = Zeroizing::new([0u8; MLKEM1024_SEED_LEN]);
                let mut coins = Zeroizing::new([0u8; 32]);
                let mut aux = [0u8; HYBRID_AUX_LEN];
                rng.fill_bytes(&mut *seed);
                rng.fill_bytes(&mut *coins);
                rng.fill_bytes(&mut aux);
                let kp = MlKem1024KeyPair::from_seed(&seed);
                let (ct, _ss) = encapsulate_mlkem1024_with_coins(kp.ek_bytes(), *coins)
                    .expect("generated ML-KEM-1024 ek is valid");
                crate::bundle::opaque_payloads::OpaquePayload::from_bytes(
                    pack_hybrid_payload(&ct, &aux).to_vec(),
                )
                .expect("throwaway ML-KEM-1024 payload is always 1,600 bytes")
            },
        ))
    }
    /// Fixed 1,600-byte ML-KEM-1024 wrapper around [`super::try_hybrid_note_decryption`].
    /// Returns `None` if `payload.len() != 1,600`.
    pub fn try_mlkem1024_note_decryption<T>(
        ivk: &crate::keys::PreparedIncomingViewingKey,
        action: &crate::action::Action<T>,
        payload: &[u8],
        contribution: &HybridContribution,
        context: &super::HybridContext,
    ) -> Option<(crate::Note, crate::Address, [u8; 512])> {
        if payload.len() != HYBRID_PAYLOAD_LEN {
            return None;
        }
        super::try_hybrid_note_decryption(ivk, action, payload, contribution, context)
    }

    /// Fixed 1,600-byte ML-KEM-1024 wrapper around
    /// [`super::try_compact_hybrid_note_decryption`]. Returns `None` if `payload.len() != 1,600`.
    pub fn try_compact_mlkem1024_note_decryption(
        ivk: &crate::keys::PreparedIncomingViewingKey,
        action: &crate::note_encryption::CompactAction,
        payload: &[u8],
        contribution: &HybridContribution,
        context: &super::HybridContext,
    ) -> Option<(crate::Note, crate::Address)> {
        if payload.len() != HYBRID_PAYLOAD_LEN {
            return None;
        }
        super::try_compact_hybrid_note_decryption(ivk, action, payload, contribution, context)
    }

    /// Fixed 1,600-byte ML-KEM-1024 wrapper around [`super::try_hybrid_output_recovery`].
    /// Returns `None` if `payload.len() != 1,600`.
    pub fn try_mlkem1024_output_recovery<T>(
        ovk: &crate::keys::OutgoingViewingKey,
        action: &crate::action::Action<T>,
        payload: &[u8],
        context: &super::HybridContext,
    ) -> Option<(crate::Note, crate::Address, [u8; 512])> {
        if payload.len() != HYBRID_PAYLOAD_LEN {
            return None;
        }
        super::try_hybrid_output_recovery(ovk, action, payload, context)
    }
}

#[cfg(all(feature = "mlkem1024", feature = "prover"))]
pub use mlkem1024_helpers::throwaway_mlkem1024_filler;
#[cfg(feature = "mlkem1024")]
pub use mlkem1024_helpers::{
    MlKem1024KeyPair, encapsulate_mlkem1024, encapsulate_mlkem1024_with_coins,
    throwaway_mlkem1024_payload, try_compact_mlkem1024_note_decryption,
    try_mlkem1024_note_decryption, try_mlkem1024_output_recovery,
};

#[cfg(test)]
mod tests {
    #[allow(unused_imports)]
    use crate::backend::prelude::*;
    use alloc::{vec, vec::Vec};

    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{
        Domain, ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, OUT_CIPHERTEXT_SIZE,
        try_compact_note_decryption, try_note_decryption, try_output_recovery_with_ovk,
    };

    use super::{
        Binding, DecryptionKind, HYBRID_CONTRIBUTION_SIZE, HybridContext, HybridContextTooLong,
        HybridContribution, KEY_SIZE, Key, MAX_HYBRID_CONTEXT_LEN, encrypt_note, encrypt_outgoing,
        note_key, ock, try_compact_hybrid_note_decryption,
        try_compact_hybrid_or_ecdh_note_decryption, try_hybrid_note_decryption,
        try_hybrid_or_ecdh_note_decryption, try_hybrid_output_recovery,
        try_hybrid_output_recovery_with_leaf_hash,
    };
    use crate::{
        Address, Note,
        action::Action,
        bundle::commitments::opaque_payload_leaf_hash,
        keys::{
            Diversifier, FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope,
            SpendingKey,
        },
        note::{ExtractedNoteCommitment, NoteVersion, Nullifier, Rho, TransmittedNoteCiphertext},
        note_encryption::{CompactAction, IronwoodDomain, IronwoodNoteEncryption},
        primitives::redpallas,
        value::{NoteValue, ValueCommitTrapdoor, ValueCommitment, ValueSum},
    };

    const KAT_NATIVE_KEY: [u8; KEY_SIZE] = [0x01; KEY_SIZE];
    const KAT_EPHEMERAL_KEY: [u8; 32] = [0x02; 32];
    const KAT_CONTRIBUTION: [u8; HYBRID_CONTRIBUTION_SIZE] = [0x03; HYBRID_CONTRIBUTION_SIZE];
    const KAT_CMX: [u8; 32] = [0x04; 32];
    const KAT_ENTRY: [u8; 3] = [0x05; 3];
    const KAT_CONTEXT: [u8; 2] = [0x06; 2];
    const KAT_OCK: [u8; KEY_SIZE] = [0x07; KEY_SIZE];
    /// `H("ZTxIdIrnPaylLeaf", KAT_ENTRY)`.
    const KAT_ENTRY_HASH: &str = "8441c36025a51e164bfed372d960a1907fa74df442be528e7389d6ab38a10bb6";
    /// `H("ZcashIwDlvHybCtx", KAT_CONTEXT)`.
    const KAT_CONTEXT_HASH: &str =
        "18fc7ebf4068117970f42b8dc62d09697e30b4a1d9f1b591730f66117e760a77";
    /// `H("ZcashIwDlvHybCtx", "")`.
    const EMPTY_CONTEXT_HASH: &str =
        "59f35fdc8c34b508180659ab8df34b9f68b8e0ea63284f0a1b8cc6651f6ccb35";
    /// The hybrid note key `K` of the known-answer inputs.
    const KAT_NOTE_KEY: &str = "e94803f835003591f5087a2dd61c6e2abae806c6cb7450921ed81e6aa72b6b20";
    /// The hybrid outgoing cipher key `ock'` of the known-answer inputs.
    const KAT_HYBRID_OCK: &str = "96a188b70e4283d82625d961211a85a60233a78a96368cb3fd0688846a5f908e";

    const VALUE: u64 = 5;
    const CONTRIBUTION: [u8; HYBRID_CONTRIBUTION_SIZE] = [0x33; HYBRID_CONTRIBUTION_SIZE];
    const ENTRY_LEN: usize = super::HYBRID_PAYLOAD_LEN;
    const ENTRY_FILL: u8 = 0x44;
    const CONTEXT: &[u8] = super::HYBRID_CONTEXT;
    const MEMO: [u8; 512] = [0x55; 512];

    fn kat_binding() -> Binding {
        Binding::new(
            &KAT_ENTRY,
            &HybridContext::new(KAT_CONTEXT.to_vec()).unwrap(),
        )
    }

    #[test]
    fn hybrid_keys_match_known_answers() {
        let binding = kat_binding();
        assert_eq!(hex::encode(binding.entry_hash), KAT_ENTRY_HASH);
        assert_eq!(hex::encode(binding.context_hash), KAT_CONTEXT_HASH);
        assert_eq!(
            hex::encode(Binding::new(&KAT_ENTRY, &HybridContext::default()).context_hash),
            EMPTY_CONTEXT_HASH
        );

        let key = note_key(
            &Key(KAT_NATIVE_KEY),
            &EphemeralKeyBytes(KAT_EPHEMERAL_KEY),
            &HybridContribution::from_bytes(KAT_CONTRIBUTION),
            &ExtractedNoteCommitment::from_bytes(&KAT_CMX).unwrap(),
            &binding,
        );
        assert_eq!(hex::encode(key.as_bytes()), KAT_NOTE_KEY);
        assert_eq!(
            hex::encode(ock(&Key(KAT_OCK), &binding).as_bytes()),
            KAT_HYBRID_OCK
        );
    }

    #[test]
    fn contexts_are_bounded() {
        let at_bound = vec![0; MAX_HYBRID_CONTEXT_LEN];
        assert_eq!(
            HybridContext::new(at_bound.clone()).unwrap().as_bytes(),
            &at_bound[..]
        );
        assert_eq!(
            HybridContext::new(vec![0; MAX_HYBRID_CONTEXT_LEN + 1]),
            Err(HybridContextTooLong {
                len: MAX_HYBRID_CONTEXT_LEN + 1
            })
        );
    }

    #[test]
    fn secrets_are_cleared_and_not_printed() {
        fn assert_cleanup<T: zeroize::ZeroizeOnDrop>() {}
        assert_cleanup::<HybridContribution>();
        assert_cleanup::<Key>();
        assert_eq!(
            alloc::format!("{:?}", HybridContribution::from_bytes(CONTRIBUTION)),
            "HybridContribution(..)"
        );
    }

    struct Party {
        ivk: PreparedIncomingViewingKey,
        ovk: OutgoingViewingKey,
        address: Address,
    }

    fn party(seed: u8) -> Party {
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes([seed; 32]).unwrap());
        Party {
            ivk: PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External)),
            ovk: fvk.to_ovk(Scope::External),
            address: fvk.address(Diversifier::from_bytes(Default::default()), Scope::External),
        }
    }

    fn payload(fill: u8) -> Vec<u8> {
        vec![fill; ENTRY_LEN]
    }

    fn context() -> HybridContext {
        HybridContext::new(CONTEXT.to_vec()).unwrap()
    }

    fn contribution() -> HybridContribution {
        HybridContribution::from_bytes(CONTRIBUTION)
    }

    fn binding() -> Binding {
        Binding::new(&payload(ENTRY_FILL), &context())
    }

    struct Sent {
        nf_old: Nullifier,
        note: Note,
        ephemeral_key: EphemeralKeyBytes,
        cmx: ExtractedNoteCommitment,
        cv_net: ValueCommitment,
    }

    fn send(to: &Address, seed: u8) -> Sent {
        let mut rng = StdRng::from_seed([seed; 32]);
        let nf_old = Nullifier::dummy(&mut rng);
        let note = Note::new(
            *to,
            NoteValue::from_raw(VALUE),
            Rho::from_nf_old(nf_old),
            NoteVersion::V3,
            &mut rng,
        );
        let esk = IronwoodDomain::derive_esk(&note).unwrap();
        Sent {
            nf_old,
            note,
            ephemeral_key: IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(
                &note, &esk,
            )),
            cmx: ExtractedNoteCommitment::from(note.commitment()),
            cv_net: ValueCommitment::derive(
                ValueSum::from_raw(i64::try_from(VALUE).unwrap()),
                ValueCommitTrapdoor::zero(),
            ),
        }
    }

    fn action(
        sent: &Sent,
        ephemeral_key: &EphemeralKeyBytes,
        cmx: ExtractedNoteCommitment,
        enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
        out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
    ) -> Action<()> {
        Action::from_parts(
            sent.nf_old,
            redpallas::VerificationKey::dummy(),
            cmx,
            TransmittedNoteCiphertext {
                epk_bytes: ephemeral_key.0,
                enc_ciphertext,
                out_ciphertext,
            },
            sent.cv_net.clone(),
            (),
        )
        .unwrap()
    }

    fn hybrid_action(sent: &Sent, from: Option<&Party>, binding: &Binding) -> Action<()> {
        let esk = IronwoodDomain::derive_esk(&sent.note).unwrap();
        let (enc_ciphertext, key) = encrypt_note(
            &sent.note,
            &MEMO,
            &esk,
            &sent.ephemeral_key,
            &sent.cmx,
            &contribution(),
            binding,
        );
        let out_ciphertext = match from {
            Some(from) => encrypt_outgoing(
                &from.ovk,
                &sent.cv_net,
                &sent.cmx,
                &sent.ephemeral_key,
                &sent.note.recipient(),
                &key,
                binding,
            ),
            None => [0x99; OUT_CIPHERTEXT_SIZE],
        };
        action(
            sent,
            &sent.ephemeral_key,
            sent.cmx,
            enc_ciphertext,
            out_ciphertext,
        )
    }

    fn ecdh_action(sent: &Sent, from: &Party, seed: u8) -> Action<()> {
        let mut rng = StdRng::from_seed([seed; 32]);
        let encryptor = IronwoodNoteEncryption::new(Some(from.ovk.clone()), sent.note, MEMO);
        let encrypted_note = TransmittedNoteCiphertext {
            epk_bytes: IronwoodDomain::epk_bytes(encryptor.epk()).0,
            enc_ciphertext: encryptor.encrypt_note_plaintext(),
            out_ciphertext: encryptor.encrypt_outgoing_plaintext(&sent.cv_net, &sent.cmx, &mut rng),
        };
        Action::from_parts(
            sent.nf_old,
            redpallas::VerificationKey::dummy(),
            sent.cmx,
            encrypted_note,
            sent.cv_net.clone(),
            (),
        )
        .unwrap()
    }

    #[test]
    fn hybrid_notes_open_only_with_the_senders_inputs() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, 1);
        let action = hybrid_action(&sent, Some(&from), &binding());
        let payload = payload(ENTRY_FILL);
        let leaf_hash: [u8; 32] = opaque_payload_leaf_hash(&payload)
            .as_bytes()
            .try_into()
            .unwrap();

        assert_eq!(
            try_hybrid_note_decryption(&to.ivk, &action, &payload, &contribution(), &context()),
            Some((sent.note, to.address, MEMO))
        );
        assert_eq!(
            try_hybrid_output_recovery(&from.ovk, &action, &payload, &context()),
            Some((sent.note, to.address, MEMO))
        );
        assert_eq!(
            try_hybrid_output_recovery_with_leaf_hash(&from.ovk, &action, &leaf_hash, &context()),
            Some((sent.note, to.address, MEMO))
        );

        // Wrong contribution.
        let mut other = CONTRIBUTION;
        other[0] ^= 1;
        assert!(
            try_hybrid_note_decryption(
                &to.ivk,
                &action,
                &payload,
                &HybridContribution::from_bytes(other),
                &context()
            )
            .is_none()
        );

        // Wrong context.
        let other_ctx = HybridContext::new(b"other-context".to_vec()).unwrap();
        assert!(
            try_hybrid_note_decryption(&to.ivk, &action, &payload, &contribution(), &other_ctx)
                .is_none()
        );
        assert!(try_hybrid_output_recovery(&from.ovk, &action, &payload, &other_ctx).is_none());
        assert!(
            try_hybrid_output_recovery_with_leaf_hash(&from.ovk, &action, &leaf_hash, &other_ctx)
                .is_none()
        );

        // Modified payload or leaf hash.
        let mut modified = payload.clone();
        modified[0] ^= 1;
        assert!(
            try_hybrid_note_decryption(&to.ivk, &action, &modified, &contribution(), &context())
                .is_none()
        );
        assert!(try_hybrid_output_recovery(&from.ovk, &action, &modified, &context()).is_none());
        let mut bad_leaf = leaf_hash;
        bad_leaf[0] ^= 1;
        assert!(
            try_hybrid_output_recovery_with_leaf_hash(&from.ovk, &action, &bad_leaf, &context())
                .is_none()
        );

        // Classical decryption and recovery fail on hybrid actions.
        let domain = IronwoodDomain::for_action(&action);
        assert!(try_note_decryption(&domain, &to.ivk, &action).is_none());
        assert!(
            try_output_recovery_with_ovk(
                &domain,
                &from.ovk,
                &action,
                action.cv_net(),
                &action.encrypted_note().out_ciphertext
            )
            .is_none()
        );
    }

    #[test]
    fn compact_hybrid_decryption_works_and_rejects_mismatches() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, 4);
        let full = hybrid_action(&sent, Some(&from), &binding());
        let compact = CompactAction::from(&full);
        let payload = payload(ENTRY_FILL);

        assert_eq!(
            try_compact_hybrid_note_decryption(
                &to.ivk,
                &compact,
                &payload,
                &contribution(),
                &context()
            ),
            Some((sent.note, to.address))
        );

        // Wrong recipient, contribution, payload, or context all return None.
        let other_party = party(3);
        assert!(
            try_compact_hybrid_note_decryption(
                &other_party.ivk,
                &compact,
                &payload,
                &contribution(),
                &context()
            )
            .is_none()
        );
        let mut other_ss = CONTRIBUTION;
        other_ss[31] ^= 1;
        assert!(
            try_compact_hybrid_note_decryption(
                &to.ivk,
                &compact,
                &payload,
                &HybridContribution::from_bytes(other_ss),
                &context()
            )
            .is_none()
        );
        let mut other_payload = payload.clone();
        other_payload[ENTRY_LEN - 1] ^= 1;
        assert!(
            try_compact_hybrid_note_decryption(
                &to.ivk,
                &compact,
                &other_payload,
                &contribution(),
                &context()
            )
            .is_none()
        );
        assert!(
            try_compact_hybrid_note_decryption(
                &to.ivk,
                &compact,
                &payload,
                &contribution(),
                &HybridContext::default()
            )
            .is_none()
        );

        // Tampered compact ciphertext byte fails note validity.
        let mut tampered_ct = compact.enc_ciphertext;
        tampered_ct[12] ^= 1;
        let tampered = CompactAction::from_parts(
            compact.nullifier(),
            compact.cmx(),
            compact.ephemeral_key.clone(),
            tampered_ct,
        );
        assert!(
            try_compact_hybrid_note_decryption(
                &to.ivk,
                &tampered,
                &payload,
                &contribution(),
                &context()
            )
            .is_none()
        );

        // Classical compact decrypt returns None on hybrid action.
        assert!(
            try_compact_note_decryption(
                &IronwoodDomain::for_compact_action(&compact),
                &to.ivk,
                &compact
            )
            .is_none()
        );
    }

    #[test]
    fn single_ecdh_reuse_matches_naive_dual_call() {
        let (to, from, stranger) = (party(1), party(2), party(3));
        let sent_hybrid = send(&to.address, 10);
        let hybrid_act = hybrid_action(&sent_hybrid, Some(&from), &binding());
        let sent_ecdh = send(&to.address, 11);
        let ecdh_act = ecdh_action(&sent_ecdh, &from, 12);
        let sent_miss = send(&stranger.address, 13);
        let miss_act = hybrid_action(&sent_miss, Some(&from), &binding());
        let payload = payload(ENTRY_FILL);

        for (label, act, expected_kind) in [
            ("hybrid", &hybrid_act, Some(DecryptionKind::Hybrid)),
            ("ecdh", &ecdh_act, Some(DecryptionKind::EcdhOnly)),
            ("miss", &miss_act, None),
        ] {
            let naive_full =
                try_hybrid_note_decryption(&to.ivk, act, &payload, &contribution(), &context())
                    .map(|(n, a, m)| (n, a, m, DecryptionKind::Hybrid))
                    .or_else(|| {
                        try_note_decryption(&IronwoodDomain::for_action(act), &to.ivk, act)
                            .map(|(n, a, m)| (n, a, m, DecryptionKind::EcdhOnly))
                    });
            let reused_full = try_hybrid_or_ecdh_note_decryption(
                &to.ivk,
                act,
                &payload,
                &contribution(),
                &context(),
            );
            assert_eq!(reused_full, naive_full, "full mismatch on {label}");
            assert_eq!(
                reused_full.as_ref().map(|(_, _, _, k)| *k),
                expected_kind,
                "full kind mismatch on {label}"
            );

            let compact = CompactAction::from(act);
            let naive_compact = try_compact_hybrid_note_decryption(
                &to.ivk,
                &compact,
                &payload,
                &contribution(),
                &context(),
            )
            .map(|(n, a)| (n, a, DecryptionKind::Hybrid))
            .or_else(|| {
                try_compact_note_decryption(
                    &IronwoodDomain::for_compact_action(&compact),
                    &to.ivk,
                    &compact,
                )
                .map(|(n, a)| (n, a, DecryptionKind::EcdhOnly))
            });
            let reused_compact = try_compact_hybrid_or_ecdh_note_decryption(
                &to.ivk,
                &compact,
                &payload,
                &contribution(),
                &context(),
            );
            assert_eq!(reused_compact, naive_compact, "compact mismatch on {label}");
            assert_eq!(
                reused_compact.as_ref().map(|(_, _, k)| *k),
                expected_kind,
                "compact kind mismatch on {label}"
            );
        }

        // An undecodable epk (allowed in CompactAction::from_parts) returns None cleanly.
        let invalid_epk_compact = CompactAction::from_parts(
            sent_hybrid.nf_old,
            sent_hybrid.cmx,
            EphemeralKeyBytes([0u8; 32]),
            [0u8; 52],
        );
        assert!(
            try_compact_hybrid_note_decryption(
                &to.ivk,
                &invalid_epk_compact,
                &payload,
                &contribution(),
                &context(),
            )
            .is_none()
        );
        assert!(
            try_compact_hybrid_or_ecdh_note_decryption(
                &to.ivk,
                &invalid_epk_compact,
                &payload,
                &contribution(),
                &context(),
            )
            .is_none()
        );
    }

    #[test]
    fn tampered_ciphertexts_fail_recovery_and_decrypt() {
        let (to, from) = (party(1), party(2));
        let sent = send(&to.address, 20);
        let valid = hybrid_action(&sent, Some(&from), &binding());
        let note = valid.encrypted_note();
        let payload = payload(ENTRY_FILL);
        let leaf_hash: [u8; 32] = opaque_payload_leaf_hash(&payload)
            .as_bytes()
            .try_into()
            .unwrap();

        for position in [0, ENC_CIPHERTEXT_SIZE - 1] {
            let mut enc_ciphertext = note.enc_ciphertext;
            enc_ciphertext[position] ^= 1;
            let tampered = action(
                &sent,
                &sent.ephemeral_key,
                sent.cmx,
                enc_ciphertext,
                note.out_ciphertext,
            );
            assert!(
                try_hybrid_note_decryption(
                    &to.ivk,
                    &tampered,
                    &payload,
                    &contribution(),
                    &context()
                )
                .is_none()
            );
            assert!(
                try_hybrid_output_recovery(&from.ovk, &tampered, &payload, &context()).is_none()
            );
            assert!(
                try_hybrid_output_recovery_with_leaf_hash(
                    &from.ovk,
                    &tampered,
                    &leaf_hash,
                    &context()
                )
                .is_none()
            );
        }
        for position in [0, OUT_CIPHERTEXT_SIZE - 1] {
            let mut out_ciphertext = note.out_ciphertext;
            out_ciphertext[position] ^= 1;
            let tampered = action(
                &sent,
                &sent.ephemeral_key,
                sent.cmx,
                note.enc_ciphertext,
                out_ciphertext,
            );
            assert!(
                try_hybrid_output_recovery(&from.ovk, &tampered, &payload, &context()).is_none()
            );
            assert!(
                try_hybrid_output_recovery_with_leaf_hash(
                    &from.ovk,
                    &tampered,
                    &leaf_hash,
                    &context()
                )
                .is_none()
            );
        }
    }

    #[test]
    fn mlkem1024_ek_validation_receiver_codec_and_payload_framing() {
        use super::{
            ADDRESS_LEN, DecodedReceiver, ECDH_ONLY_RECEIVER_LEN, HYBRID_AUX_LEN,
            HYBRID_PAYLOAD_LEN, HYBRID_RECEIVER_LEN, InvalidEncapsulationKey, MLKEM1024_CT_LEN,
            MLKEM1024_EK_LEN, MLKEM1024_EK_POLY_BYTES, MLKEM1024_MODULUS_Q, ReceiverDecodeError,
            classify_hybrid_receipt, decode_receiver, derive_kem_seed, derive_ovk_hybrid,
            encode_ecdh_only_receiver, encode_hybrid_receiver, pack_hybrid_payload,
            split_hybrid_payload, validate_mlkem1024_ek,
        };
        use libcrux_ml_kem::mlkem1024 as kem;

        let to = party(7);
        let sk_hybrid = [0x42u8; 32];
        let kem_seed = derive_kem_seed(&sk_hybrid);
        let ovk_hybrid = derive_ovk_hybrid(&sk_hybrid);
        assert_ne!(&kem_seed[..32], &ovk_hybrid[..]);

        let (dk, ek) = kem::generate_key_pair(*kem_seed).into_parts();
        let ek_bytes: [u8; MLKEM1024_EK_LEN] = *ek.as_slice();
        assert!(validate_mlkem1024_ek(&ek_bytes).is_ok());
        assert!(kem::validate_public_key(&ek));

        // Wrong lengths rejected (including ML-KEM-768 1,184 B).
        assert_eq!(
            validate_mlkem1024_ek(&ek_bytes[..1_184]),
            Err(InvalidEncapsulationKey::InvalidLength { found: 1_184 })
        );
        assert_eq!(
            validate_mlkem1024_ek(&ek_bytes[..MLKEM1024_EK_LEN - 1]),
            Err(InvalidEncapsulationKey::InvalidLength {
                found: MLKEM1024_EK_LEN - 1
            })
        );

        // Coefficient boundary: q - 1 (3,328) accepted, q (3,329) rejected.
        let mut at_max = [0u8; MLKEM1024_EK_LEN];
        let max_c = MLKEM1024_MODULUS_Q - 1;
        at_max[0] = (max_c & 0xff) as u8;
        at_max[1] = ((max_c >> 8) & 0x0f) as u8;
        assert!(validate_mlkem1024_ek(&at_max).is_ok());
        assert!(kem::validate_public_key(
            &kem::MlKem1024PublicKey::try_from(at_max.as_slice()).unwrap()
        ));
        let mut at_q = at_max;
        at_q[0] = (MLKEM1024_MODULUS_Q & 0xff) as u8;
        at_q[1] = ((MLKEM1024_MODULUS_Q >> 8) & 0x0f) as u8;
        assert_eq!(
            validate_mlkem1024_ek(&at_q),
            Err(InvalidEncapsulationKey::CoeffOutOfRange {
                index: 0,
                value: MLKEM1024_MODULUS_Q
            })
        );
        assert!(!kem::validate_public_key(
            &kem::MlKem1024PublicKey::try_from(at_q.as_slice()).unwrap()
        ));
        // Check last coefficient (index 1,023) at the end of the polynomial prefix.
        let mut last_bad = [0u8; MLKEM1024_EK_LEN];
        last_bad[MLKEM1024_EK_POLY_BYTES - 2] = ((MLKEM1024_MODULUS_Q & 0x0f) << 4) as u8;
        last_bad[MLKEM1024_EK_POLY_BYTES - 1] = (MLKEM1024_MODULUS_Q >> 4) as u8;
        assert_eq!(
            validate_mlkem1024_ek(&last_bad),
            Err(InvalidEncapsulationKey::CoeffOutOfRange {
                index: 1_023,
                value: MLKEM1024_MODULUS_Q
            })
        );
        assert!(!kem::validate_public_key(
            &kem::MlKem1024PublicKey::try_from(last_bad.as_slice()).unwrap()
        ));

        // Raw receiver round-trip and no-downgrade enforcement.
        let ecdh_raw = encode_ecdh_only_receiver(&to.address);
        assert_eq!(ecdh_raw.len(), ECDH_ONLY_RECEIVER_LEN);
        assert_eq!(
            decode_receiver(&ecdh_raw),
            Ok(DecodedReceiver::EcdhOnly {
                address: to.address
            })
        );
        let hybrid_raw = encode_hybrid_receiver(&to.address, &ek_bytes).unwrap();
        assert_eq!(hybrid_raw.len(), HYBRID_RECEIVER_LEN);
        assert_eq!(
            decode_receiver(&hybrid_raw),
            Ok(DecodedReceiver::Hybrid {
                address: to.address,
                ek_bytes
            })
        );
        // Truncated hybrid encoding MUST NOT downgrade to ECDH-only.
        assert_eq!(
            decode_receiver(&hybrid_raw[..1 + ADDRESS_LEN]),
            Err(ReceiverDecodeError::InvalidLength {
                tag: super::HYBRID_RECEIVER_TAG,
                expected: HYBRID_RECEIVER_LEN,
                found: ECDH_ONLY_RECEIVER_LEN,
            })
        );

        // Real ML-KEM-1024 encapsulation -> fixed 1,600 B payload -> leaf hash binds all bytes.
        let (ct, ss_enc) = kem::encapsulate(&ek, [0x77u8; 32]);
        let ct_bytes: [u8; MLKEM1024_CT_LEN] = *ct.as_slice();
        let aux = [0xa5u8; HYBRID_AUX_LEN];
        let wire_payload = pack_hybrid_payload(&ct_bytes, &aux);
        assert_eq!(wire_payload.len(), HYBRID_PAYLOAD_LEN);
        assert_eq!(split_hybrid_payload(&wire_payload), (&ct_bytes, &aux));
        let ss_dec = kem::decapsulate(&dk, &ct);
        assert_eq!(ss_enc, ss_dec);

        let ss_arr: [u8; 32] = ss_dec;
        let ovk_hyb = OutgoingViewingKey::from(*ovk_hybrid);
        let binding = Binding::new(&wire_payload, &super::default_hybrid_context());
        let sent = send(&to.address, 55);
        let esk = IronwoodDomain::derive_esk(&sent.note).unwrap();
        let (enc_ct, key) = encrypt_note(
            &sent.note,
            &MEMO,
            &esk,
            &sent.ephemeral_key,
            &sent.cmx,
            &HybridContribution::from_bytes(ss_arr),
            &binding,
        );
        let out_ct = encrypt_outgoing(
            &ovk_hyb,
            &sent.cv_net,
            &sent.cmx,
            &sent.ephemeral_key,
            &to.address,
            &key,
            &binding,
        );
        let act = action(&sent, &sent.ephemeral_key, sent.cmx, enc_ct, out_ct);
        let ctx = super::default_hybrid_context();
        let (dec_note, dec_addr, dec_memo, kind) = try_hybrid_or_ecdh_note_decryption(
            &to.ivk,
            &act,
            &wire_payload,
            &HybridContribution::from_bytes(ss_arr),
            &ctx,
        )
        .unwrap();
        assert_eq!(dec_note, sent.note);
        assert_eq!(dec_addr, to.address);
        assert_eq!(dec_memo, MEMO);
        assert_eq!(kind, DecryptionKind::Hybrid);
        assert_eq!(
            classify_hybrid_receipt(false, kind),
            super::HybridReceiptDisposition::CreditedHybrid
        );
        assert_eq!(
            classify_hybrid_receipt(false, DecryptionKind::EcdhOnly),
            super::HybridReceiptDisposition::RefusedEcdhOnly
        );
        assert_eq!(
            classify_hybrid_receipt(true, DecryptionKind::EcdhOnly),
            super::HybridReceiptDisposition::CreditedCoinbase
        );

        // ovk_hybrid recovery succeeds with full 1,600 B and pruned leaf hash.
        assert_eq!(
            try_hybrid_output_recovery(&ovk_hyb, &act, &wire_payload, &ctx),
            Some((sent.note, to.address, MEMO))
        );
        let leaf_hash: [u8; 32] = opaque_payload_leaf_hash(&wire_payload)
            .as_bytes()
            .try_into()
            .unwrap();
        assert_eq!(
            try_hybrid_output_recovery_with_leaf_hash(&ovk_hyb, &act, &leaf_hash, &ctx),
            Some((sent.note, to.address, MEMO))
        );

        // Flipping byte 0 or byte 1,599 (trailing aux) breaks both decrypt and recovery.
        for pos in [0, HYBRID_PAYLOAD_LEN - 1] {
            let mut mutated = wire_payload;
            mutated[pos] ^= 0x01;
            assert!(
                try_hybrid_note_decryption(
                    &to.ivk,
                    &act,
                    &mutated,
                    &HybridContribution::from_bytes(ss_arr),
                    &ctx,
                )
                .is_none()
            );
            assert!(try_hybrid_output_recovery(&ovk_hyb, &act, &mutated, &ctx).is_none());
        }

        // ZIP 32 RegKD derivation matches spec context and ZIP number 65535.
        #[cfg(feature = "wallet")]
        {
            let seed = [0x13u8; 32];
            let sk0 = super::derive_hybrid_spending_key(&seed, 133, 0).unwrap();
            let sk1 = super::derive_hybrid_spending_key(&seed, 133, 1).unwrap();
            assert_ne!(sk0.to_bytes(), sk1.to_bytes());
            assert_eq!(
                super::derive_hybrid_spending_key(&seed, 1u32 << 31, 0).unwrap_err(),
                super::HybridKeyDerivationError::InvalidIndex {
                    field: "coin_type",
                    value: 1u32 << 31,
                }
            );
            assert_eq!(
                super::derive_hybrid_spending_key(&seed, 133, 1u32 << 31).unwrap_err(),
                super::HybridKeyDerivationError::InvalidIndex {
                    field: "account",
                    value: 1u32 << 31,
                }
            );
        }
    }

    #[cfg(feature = "mlkem1024")]
    #[test]
    fn libcrux_mlkem1024_helpers_and_fips203_vector() {
        use super::{
            HYBRID_PAYLOAD_LEN, MlKem1024KeyPair, encapsulate_mlkem1024,
            encapsulate_mlkem1024_with_coins, pack_hybrid_payload, throwaway_mlkem1024_payload,
        };
        use rand::SeedableRng;

        fn assert_cleanup<T: zeroize::ZeroizeOnDrop>() {}
        assert_cleanup::<MlKem1024KeyPair>();

        let kp = MlKem1024KeyPair::from_hybrid_spending_key(&[0x42u8; 32]);
        assert_eq!(alloc::format!("{kp:?}"), "MlKem1024KeyPair(..)");

        let coins = [0x33u8; 32];
        let (ct_det, ss_enc) = encapsulate_mlkem1024_with_coins(kp.ek_bytes(), coins).unwrap();
        let ss_dec = kp.decapsulate(&ct_det);
        assert_eq!(ss_enc.0, ss_dec.0);
        let payload = pack_hybrid_payload(&ct_det, &[0xa5u8; super::HYBRID_AUX_LEN]);
        assert_eq!(kp.decapsulate_payload(&payload).0, ss_enc.0);

        let mut rng = rand_chacha::ChaCha20Rng::from_seed([0x07u8; 32]);
        let (ct_rng, ss_rng) = encapsulate_mlkem1024(kp.ek_bytes(), &mut rng).unwrap();
        assert_eq!(kp.decapsulate(&ct_rng).0, ss_rng.0);

        let filler_a = throwaway_mlkem1024_payload(&mut rng);
        let filler_b = throwaway_mlkem1024_payload(&mut rng);
        assert_eq!(filler_a.len(), HYBRID_PAYLOAD_LEN);
        assert_ne!(filler_a, filler_b);

        // Reject out-of-range polynomial coefficient before calling libcrux.
        let mut bad_ek = *kp.ek_bytes();
        bad_ek[0] = (super::MLKEM1024_MODULUS_Q & 0xff) as u8;
        bad_ek[1] = ((super::MLKEM1024_MODULUS_Q >> 8) & 0x0f) as u8;
        assert!(encapsulate_mlkem1024_with_coins(&bad_ek, coins).is_err());

        // Deterministic FIPS 203 parity against the draft ZIP vector:
        // seed = [0x01; 32], coin_type = 1, account = 0.
        #[cfg(feature = "wallet")]
        {
            let sk = super::derive_hybrid_spending_key(&[0x01u8; 32], 1, 0).unwrap();
            let vec_kp = MlKem1024KeyPair::from_hybrid_spending_key(sk.to_bytes());
            let ek_digest = blake2b_simd::Params::new()
                .hash_length(32)
                .hash(vec_kp.ek_bytes());
            assert_eq!(
                hex::encode(ek_digest.as_bytes()),
                "1f877ecf24d9d9ffee232294a09bed6940dff448e6e9f2b67ba0fc3e5734be1e"
            );
        }
    }

    #[test]
    fn secret_types_redact_debug_output() {
        let sk_bytes = [
            0x7e, 0x74, 0x69, 0xfd, 0x91, 0x27, 0x94, 0xc3, 0xf0, 0x0b, 0x02, 0xdb, 0x2d, 0xad,
            0x2a, 0x6c, 0x67, 0xd1, 0x1c, 0x40, 0xe6, 0xe0, 0xba, 0x58, 0xc4, 0x84, 0x97, 0x73,
            0x0b, 0xe6, 0x31, 0x1b,
        ];
        let sk = crate::keys::SpendingKey::from_bytes(sk_bytes).unwrap();
        let kem_seed = super::derive_kem_seed(&sk_bytes);
        let ovk_bytes = super::derive_ovk_hybrid(&sk_bytes);
        let ovk = crate::keys::OutgoingViewingKey::from(*ovk_bytes);
        let contrib = super::HybridContribution::from_bytes([0xab; 32]);

        let assert_no_leak = |dbg: &str, secret: &[u8]| {
            for win in secret.windows(4) {
                let hex_lower = hex::encode(win);
                let hex_upper = hex_lower.to_ascii_uppercase();
                let dec = format!("{}, {}, {}, {}", win[0], win[1], win[2], win[3]);
                assert!(
                    !dbg.contains(&hex_lower),
                    "Debug leaked hex window {hex_lower}: {dbg}"
                );
                assert!(
                    !dbg.contains(&hex_upper),
                    "Debug leaked HEX window {hex_upper}: {dbg}"
                );
                assert!(!dbg.contains(&dec), "Debug leaked dec window {dec}: {dbg}");
            }
        };

        assert_no_leak(&format!("{sk:?}"), &sk_bytes);
        assert_no_leak(&format!("{kem_seed:?}"), kem_seed.as_ref());
        assert_no_leak(&format!("{ovk_bytes:?}"), ovk_bytes.as_ref());
        assert_no_leak(&format!("{ovk:?}"), ovk_bytes.as_ref());
        assert_no_leak(&format!("{contrib:?}"), &contrib.0);
        #[cfg(feature = "mlkem1024")]
        {
            let kp = super::MlKem1024KeyPair::from_hybrid_spending_key(&sk_bytes);
            assert_no_leak(&format!("{kp:?}"), kem_seed.as_ref());
        }
        let hvk = super::HybridViewingKey::from_hybrid_spending_key(&sk);
        assert_no_leak(&format!("{hvk:?}"), hvk.kem_seed());
        assert_no_leak(&format!("{hvk:?}"), hvk.ovk_hybrid().as_ref());
    }

    #[test]
    fn hybrid_viewing_key_round_trips_and_validates() {
        let sk_bytes = [
            0x7e, 0x74, 0x69, 0xfd, 0x91, 0x27, 0x94, 0xc3, 0xf0, 0x0b, 0x02, 0xdb, 0x2d, 0xad,
            0x2a, 0x6c, 0x67, 0xd1, 0x1c, 0x40, 0xe6, 0xe0, 0xba, 0x58, 0xc4, 0x84, 0x97, 0x73,
            0x0b, 0xe6, 0x31, 0x1b,
        ];
        let sk = crate::keys::SpendingKey::from_bytes(sk_bytes).unwrap();
        let hvk = super::HybridViewingKey::from_hybrid_spending_key(&sk);
        let raw = hvk.to_bytes();
        assert_eq!(raw.len(), super::HYBRID_VIEWING_KEY_LEN);
        let parsed = super::HybridViewingKey::from_bytes(raw.as_ref()).unwrap();
        assert_eq!(parsed.fvk().to_bytes(), hvk.fvk().to_bytes());
        assert_eq!(parsed.kem_seed(), hvk.kem_seed());
        assert_eq!(parsed.ovk_hybrid().as_ref(), hvk.ovk_hybrid().as_ref());

        assert!(super::HybridViewingKey::from_bytes(&raw[..191]).is_none());
        let mut bad = *raw;
        bad[..96].fill(0xff);
        assert!(super::HybridViewingKey::from_bytes(&bad).is_none());
    }

    #[cfg(feature = "mlkem1024")]
    #[test]
    fn mlkem1024_wrappers_reject_wrong_payload_length() {
        let to = party(0x11);
        let from = party(0x22);
        let sent = send(&to.address, 0x33);
        let action = hybrid_action(&sent, Some(&from), &binding());
        let compact = super::CompactAction::from_parts(
            *action.nullifier(),
            *action.cmx(),
            super::EphemeralKeyBytes(action.encrypted_note().epk_bytes),
            action.encrypted_note().enc_ciphertext[..52]
                .try_into()
                .unwrap(),
        );
        let short = alloc::vec![0u8; super::HYBRID_PAYLOAD_LEN - 1];
        let long = alloc::vec![0u8; super::HYBRID_PAYLOAD_LEN + 1];
        for bad in [short.as_slice(), long.as_slice()] {
            assert!(
                super::try_mlkem1024_note_decryption(
                    &to.ivk,
                    &action,
                    bad,
                    &contribution(),
                    &context()
                )
                .is_none()
            );
            assert!(
                super::try_compact_mlkem1024_note_decryption(
                    &to.ivk,
                    &compact,
                    bad,
                    &contribution(),
                    &context()
                )
                .is_none()
            );
            assert!(
                super::try_mlkem1024_output_recovery(&from.ovk, &action, bad, &context()).is_none()
            );
        }
    }
}
