//! Opt-in ZIP 316 codec for hybrid Ironwood delivery from the hybrid-kem feature.
//!
//! Readers without the feature keep this item opaque. A reader with it reads the item as
//! a hybrid receiver only when it is the sole item of a Revision 2 address or incoming
//! viewing key. Beside other items it stays opaque, as ZIP 316 requires of an unknown
//! item, so both kinds of reader accept the same strings and use the same other items.
//! A hybrid sender accepts only a single receiver, so there is no fallback to ordinary
//! delivery. Callers must validate the Ironwood address and ML-KEM key before using the
//! receiver.

use super::{Address, Container, Encoding, R2AddressPrefix, Receiver, Revision, Uitem};
use alloc::{boxed::Box, string::String, vec};
use zcash_protocol::consensus::NetworkType;

/// Provisional receiver typecode, unsuitable for permanent addresses.
pub const TYPECODE: u32 = 0x05;
/// The only supported scheme carries the complete ML-KEM-1024 public key.
pub const INLINE_ML_KEM_1024: u8 = 0x00;
/// Inline incoming key: scheme, external Orchard IVK and external hybrid root.
pub const IVK_LEN: usize = 1 + 64 + 32;
/// Offset of the scheme byte after the raw Ironwood address.
pub const SCHEME_OFFSET: usize = 43;
/// Discovery preferences follow the scheme identifier.
pub const FLAGS_OFFSET: usize = SCHEME_OFFSET + 1;
/// Request a payment discovery tag. All remaining bits are reserved.
pub const PIR_DISCOVERY: u8 = 1;
/// Offset of the scheme-specific data.
pub const DATA_OFFSET: usize = FLAGS_OFFSET + 1;
/// Receiver length for the inline scheme.
pub const RECEIVER_LEN: usize = DATA_OFFSET + 1568;

/// Delivery scheme within the PQHybridIronwood receiver family.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HybridScheme {
    /// The full ML-KEM-1024 encapsulation key follows the scheme byte.
    InlineMlKem1024,
    /// The data after this byte is opaque and cannot be used for payment.
    Unknown(u8),
}

impl HybridScheme {
    /// Interpret a wire identifier without assigning meaning to new schemes.
    pub const fn from_byte(byte: u8) -> Self {
        match byte {
            INLINE_ML_KEM_1024 => Self::InlineMlKem1024,
            other => Self::Unknown(other),
        }
    }

    /// The original scheme byte.
    pub const fn byte(self) -> u8 {
        match self {
            Self::InlineMlKem1024 => INLINE_ML_KEM_1024,
            Self::Unknown(byte) => byte,
        }
    }
}

/// A structurally valid receiver. Key validation belongs to the wallet.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PQHybridIronwood(Box<[u8]>);

impl PQHybridIronwood {
    /// Require the shared Ironwood address, scheme and flags. Only known
    /// schemes impose a length on the remaining data.
    pub fn from_bytes(raw: &[u8]) -> Result<Self, super::ParseError> {
        match raw.get(..DATA_OFFSET).map(|header| header[SCHEME_OFFSET]) {
            None => Err(super::ParseError::InvalidEncoding(
                "Missing PQHybridIronwood scheme or flags".into(),
            )),
            Some(INLINE_ML_KEM_1024) if raw.len() != RECEIVER_LEN => {
                Err(super::ParseError::InvalidEncoding(
                    "Invalid inline ML-KEM-1024 receiver length".into(),
                ))
            }
            _ => Ok(Self(raw.into())),
        }
    }

    /// The full receiver, including any unrecognized scheme data.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// How to interpret the data after the Ironwood address.
    pub fn scheme(&self) -> HybridScheme {
        HybridScheme::from_byte(self.0[SCHEME_OFFSET])
    }

    /// Expose inline bytes only for the supported scheme, even if another
    /// scheme happens to have the same length.
    pub fn inline_bytes(&self) -> Option<&[u8; RECEIVER_LEN]> {
        if self.0[FLAGS_OFFSET] & !PIR_DISCOVERY != 0 {
            return None;
        }
        match self.scheme() {
            HybridScheme::InlineMlKem1024 => self.as_bytes().try_into().ok(),
            HybridScheme::Unknown(_) => None,
        }
    }
}

impl From<[u8; RECEIVER_LEN]> for PQHybridIronwood {
    fn from(raw: [u8; RECEIVER_LEN]) -> Self {
        Self(Box::new(raw))
    }
}

/// Assemble an inline receiver without validating the two public keys.
pub fn inline(ironwood: &[u8; SCHEME_OFFSET], ek: &[u8; 1568]) -> [u8; RECEIVER_LEN] {
    let mut raw = [0; RECEIVER_LEN];
    raw[..SCHEME_OFFSET].copy_from_slice(ironwood);
    raw[SCHEME_OFFSET] = INLINE_ML_KEM_1024;
    raw[DATA_OFFSET..].copy_from_slice(ek);
    raw
}

/// Encode a hybrid-only Revision 2 UA.
pub fn encode(network: NetworkType, receiver: &[u8]) -> Result<String, super::ParseError> {
    let item = Receiver::PQHybridIronwood(PQHybridIronwood::from_bytes(receiver)?);
    Address::try_from_items(Revision::R2, vec![Uitem::Data(item)]).map(|ua| ua.encode(&network))
}

/// Extract one hybrid receiver for the requested network. Reject other
/// revisions, prefixes, metadata and companion receivers.
pub fn decode(network: NetworkType, text: &str) -> Option<PQHybridIronwood> {
    let (actual, revision, address) = Address::decode(text).ok()?;
    if actual != network
        || revision != Revision::R2
        || address.r2_prefix() != Some(R2AddressPrefix::ShieldedOnly)
    {
        return None;
    }
    match address.items_as_parsed() {
        [Uitem::Data(Receiver::PQHybridIronwood(data))] => Some(data.clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zcash_protocol::consensus::NetworkType::{Main, Regtest, Test};

    #[test]
    fn all_networks_round_trip_without_a_fallback() {
        let raw = inline(&[7; 43], &[9; 1568]);
        assert_eq!(raw.len(), 1613);
        assert_eq!(&raw[42..46], &[7, 0, 0, 9]);
        for (network, prefix) in [(Main, "zu1"), (Test, "zutest1"), (Regtest, "zuregtest1")] {
            let text = encode(network, &raw).unwrap();
            assert!(text.starts_with(prefix));
            assert_eq!(decode(network, &text), Some(raw.into()));
            let (_, _, ua) = Address::decode(&text).unwrap();
            assert!(matches!(
                ua.items_as_parsed(),
                [Uitem::Data(Receiver::PQHybridIronwood(_))]
            ));
            assert_eq!(decode(network, &text.to_uppercase()), Some(raw.into()));
        }
        assert_eq!(decode(Test, &encode(Main, &raw).unwrap()), None);
        assert_eq!(decode(Regtest, &encode(Test, &raw).unwrap()), None);
    }

    #[test]
    fn unknown_schemes_round_trip_but_cannot_receive() {
        for (scheme, len) in [(1, DATA_OFFSET), (2, DATA_OFFSET + 32), (255, RECEIVER_LEN)] {
            let mut raw = vec![7; len];
            raw[SCHEME_OFFSET] = scheme;
            let text = encode(Test, &raw).unwrap();
            let receiver = decode(Test, &text).unwrap();
            assert_eq!(receiver.scheme(), HybridScheme::Unknown(scheme));
            assert_eq!(receiver.scheme().byte(), scheme);
            assert_eq!(receiver.as_bytes(), raw.as_slice());
            assert!(receiver.inline_bytes().is_none());
            let (_, _, ua) = Address::decode(&text).unwrap();
            assert!(!ua.has_receiver_of_type(zcash_protocol::PoolType::IRONWOOD));
            assert!(!ua.can_receive_memo());
            assert_eq!(ua.encode(&Test), text);
        }
    }

    #[test]
    fn beside_other_items_the_typecode_stays_opaque() {
        use crate::unified::MetadataItem;
        use zcash_protocol::PoolType;
        let orchard = Uitem::Data(Receiver::Orchard([0; 43]));
        // A short item, a malformed inline receiver and a well-formed one.
        for len in [32, RECEIVER_LEN - 1, RECEIVER_LEN] {
            let opaque = Uitem::Data(Receiver::Unknown {
                typecode: TYPECODE,
                data: vec![0; len],
            });
            for (revision, items) in [
                (Revision::R0, vec![orchard.clone(), opaque.clone()]),
                (Revision::R2, vec![orchard.clone(), opaque.clone()]),
                (
                    Revision::R2,
                    vec![
                        opaque.clone(),
                        Uitem::Metadata(MetadataItem::ExpiryHeight(100)),
                    ],
                ),
            ] {
                let ua = Address::try_from_items(revision, items.clone()).unwrap();
                let text = ua.encode(&Test);
                let (_, _, decoded) = Address::decode(&text).unwrap();
                assert_eq!(decoded.items_as_parsed(), items.as_slice());
                assert_eq!(decoded.encode(&Test), text);
                assert_eq!(
                    decoded.has_receiver_of_type(PoolType::ORCHARD),
                    items.contains(&orchard)
                );
                assert!(!decoded.has_receiver_of_type(PoolType::IRONWOOD));
                assert_eq!(decode(Test, &text), None);
            }
        }
    }

    #[test]
    fn reject_other_typecodes_lengths_prefixes_and_typed_companions() {
        assert!(encode(Test, &[0; SCHEME_OFFSET]).is_err());
        let item = |typecode, len| {
            Uitem::Data(Receiver::Unknown {
                typecode,
                data: vec![0; len],
            })
        };
        let hybrid = item(TYPECODE, RECEIVER_LEN);
        let other = Address::from_decoded_r2_items(
            R2AddressPrefix::ShieldedOnly,
            vec![item(TYPECODE + 1, RECEIVER_LEN)],
        )
        .unwrap();
        assert_eq!(decode(Test, &other.encode(&Test)), None);
        for items in [
            vec![item(TYPECODE, RECEIVER_LEN - 1)],
            vec![item(TYPECODE, RECEIVER_LEN + 1)],
            // A receiver that a caller built as hybrid cannot have a companion.
            vec![
                Uitem::Data(Receiver::Orchard([0; 43])),
                Uitem::Data(Receiver::PQHybridIronwood([0; RECEIVER_LEN].into())),
            ],
        ] {
            assert!(Address::try_from_items(Revision::R2, items).is_err());
        }
        assert!(Address::try_from_items(Revision::R0, vec![hybrid.clone()]).is_err());
        assert!(
            Address::from_decoded_r2_items(R2AddressPrefix::TransparentIncluding, vec![hybrid])
                .is_err()
        );
    }
}
