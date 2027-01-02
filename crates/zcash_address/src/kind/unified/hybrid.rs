//! Opt-in ZIP 316 codec for hybrid Ironwood delivery from the hybrid-kem feature.
//!
//! Readers without the feature keep this item opaque. A reader with it reads the item as
//! a hybrid receiver only when it is the sole item of a Revision 2 address or incoming
//! viewing key. Beside other items it stays opaque, as ZIP 316 requires of an unknown
//! item, so both kinds of reader accept the same strings and use the same other items.
//! A hybrid sender accepts only a single receiver, so there is no fallback to ordinary
//! delivery. Callers must validate the Ironwood address and ML-KEM key before using the
//! receiver.
//!
//! The prefix of the address says whether the sender must add a discovery tag. A shielded-only
//! address (`zu`) asks for none, so the sender fills that space with random bytes. A PIR
//! discovery address (`zd`) asks for one. A reader without the feature rejects the second
//! prefix, so it cannot leave out the tag by mistake.
//!
//! Both kinds hold the same receiver, and its scheme byte means the same in both. The encoding of
//! a PIR discovery address has one more byte after the scheme: flags that can change how the
//! sender makes the tag. No flag is defined, so the byte is zero. A reader rejects an address with
//! a flag that it does not know. The flags are not part of [`PQHybridIronwood`].

use super::{Address, Container, Encoding, R2AddressPrefix, Receiver, Uitem};
use alloc::{boxed::Box, string::String, vec, vec::Vec};
use zcash_protocol::consensus::NetworkType;

/// Provisional receiver typecode, unsuitable for permanent addresses.
pub const TYPECODE: u32 = 0x05;
/// The only supported scheme carries the complete ML-KEM-1024 public key.
pub const INLINE_ML_KEM_1024: u8 = 0x00;
/// Inline incoming key: scheme, external Orchard IVK and external hybrid root.
pub const IVK_LEN: usize = 1 + 64 + 32;
/// Offset of the scheme byte after the raw Ironwood address.
pub const SCHEME_OFFSET: usize = 43;
/// Offset of the scheme-specific data.
pub const DATA_OFFSET: usize = SCHEME_OFFSET + 1;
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
    /// Require the shared Ironwood address and scheme. Only known schemes impose
    /// a length on the remaining data.
    pub fn from_bytes(raw: &[u8]) -> Result<Self, super::ParseError> {
        match raw.get(..DATA_OFFSET).map(|header| header[SCHEME_OFFSET]) {
            None => Err(super::ParseError::InvalidEncoding(
                "Missing PQHybridIronwood scheme".into(),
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
        match self.scheme() {
            HybridScheme::InlineMlKem1024 => self.as_bytes().try_into().ok(),
            HybridScheme::Unknown(_) => None,
        }
    }
}

/// The flags of a PIR discovery address. A future version can assign them.
const DISCOVERY_FLAGS: u8 = 0;

/// Remove the flags from the item of a PIR discovery address, which leaves the same bytes as in a
/// shielded-only address. Reject flags that this version does not know.
pub(super) fn take_discovery_flags(mut item: Vec<u8>) -> Result<Vec<u8>, super::ParseError> {
    let problem = match item.get(DATA_OFFSET) {
        Some(&DISCOVERY_FLAGS) => {
            item.remove(DATA_OFFSET);
            return Ok(item);
        }
        Some(_) => "Unknown flags in a PIR discovery address",
        None => "Missing flags in a PIR discovery address",
    };
    Err(super::ParseError::InvalidEncoding(problem.into()))
}

/// The item that a PIR discovery address has for this receiver.
pub(super) fn with_discovery_flags(receiver: &PQHybridIronwood) -> Vec<u8> {
    let mut item = receiver.as_bytes().to_vec();
    item.insert(DATA_OFFSET, DISCOVERY_FLAGS);
    item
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

/// Encode a hybrid-only Revision 2 UA. With `pir_discovery`, its prefix asks the sender for a
/// discovery tag. Pass the receiver without the flags of a PIR discovery address in both cases.
pub fn encode(
    network: NetworkType,
    receiver: &[u8],
    pir_discovery: bool,
) -> Result<String, super::ParseError> {
    let item = Receiver::PQHybridIronwood(PQHybridIronwood::from_bytes(receiver)?);
    let prefix = if pir_discovery {
        R2AddressPrefix::PirDiscovery
    } else {
        R2AddressPrefix::ShieldedOnly
    };
    Address::from_decoded_r2_items(prefix, vec![Uitem::Data(item)]).map(|ua| ua.encode(&network))
}

/// Extract one hybrid receiver for the requested network, and whether its address asks for a
/// discovery tag. Reject other revisions, prefixes, metadata and companion receivers.
pub fn decode(network: NetworkType, text: &str) -> Option<(PQHybridIronwood, bool)> {
    let (actual, _, address) = Address::decode(text).ok()?;
    if actual != network {
        return None;
    }
    let pir_discovery = match address.r2_prefix()? {
        R2AddressPrefix::ShieldedOnly => false,
        R2AddressPrefix::PirDiscovery => true,
        R2AddressPrefix::TransparentIncluding => return None,
    };
    match address.items_as_parsed() {
        [Uitem::Data(Receiver::PQHybridIronwood(data))] => Some((data.clone(), pir_discovery)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::Revision;
    use zcash_protocol::{
        PoolType,
        consensus::NetworkType::{Main, Regtest, Test},
    };

    #[test]
    fn all_networks_round_trip_without_a_fallback() {
        let raw = inline(&[7; 43], &[9; 1568]);
        assert_eq!(raw.len(), 1612);
        assert_eq!(&raw[42..45], &[7, 0, 9]);
        for (network, prefix, pir) in [
            (Main, "zu1", false),
            (Test, "zutest1", false),
            (Regtest, "zuregtest1", false),
            (Main, "zd1", true),
            (Test, "zdtest1", true),
            (Regtest, "zdregtest1", true),
        ] {
            let text = encode(network, &raw, pir).unwrap();
            assert!(text.starts_with(prefix));
            assert_eq!(decode(network, &text), Some((raw.into(), pir)));
            let (_, _, ua) = Address::decode(&text).unwrap();
            assert!(matches!(
                ua.items_as_parsed(),
                [Uitem::Data(Receiver::PQHybridIronwood(_))]
            ));
            assert!(ua.has_receiver_of_type(PoolType::IRONWOOD));
            assert!(!ua.has_receiver_of_type(PoolType::TRANSPARENT));
            assert!(ua.can_receive_memo());
            assert_eq!(ua.encode(&network), text);
            assert_eq!(
                decode(network, &text.to_uppercase()),
                Some((raw.into(), pir))
            );
            for other in [Main, Test, Regtest] {
                assert_eq!(decode(other, &text).is_some(), other == network);
            }
        }
    }

    #[test]
    fn a_discovery_address_keeps_its_prefix_only_when_the_caller_passes_it_on() {
        let text = encode(Main, &inline(&[7; 43], &[9; 1568]), true).unwrap();
        let (_, _, ua) = Address::decode(&text).unwrap();
        assert_eq!(ua.r2_prefix(), Some(R2AddressPrefix::PirDiscovery));
        let items = ua.items_as_parsed().to_vec();
        let kept = Address::from_decoded_r2_items(R2AddressPrefix::PirDiscovery, items.clone());
        assert_eq!(kept.as_ref(), Ok(&ua));
        let plain = Address::try_from_items(Revision::R2, items).unwrap();
        assert_eq!(plain.r2_prefix(), Some(R2AddressPrefix::ShieldedOnly));
        assert_ne!(plain, ua);
    }

    #[test]
    fn a_discovery_address_holds_one_hybrid_receiver_and_nothing_else() {
        use crate::unified::{MetadataItem, PqReceiver};
        let unknown = |typecode, data| Uitem::Data(Receiver::Unknown { typecode, data });
        let hybrid = || unknown(TYPECODE, inline(&[7; 43], &[9; 1568]).to_vec());
        for items in [
            vec![Uitem::Data(Receiver::Orchard([1; 43]))],
            vec![Uitem::Data(Receiver::Sapling([1; 43]))],
            vec![Uitem::Data(Receiver::P2pkh([1; 20]))],
            vec![Uitem::Data(Receiver::P2sh([1; 20]))],
            vec![Uitem::Data(Receiver::PqTransparent(
                PqReceiver::from_bytes([1; 33]),
            ))],
            vec![unknown(TYPECODE + 1, vec![1; 43])],
            vec![Uitem::Data(Receiver::Orchard([1; 43])), hybrid()],
            vec![Uitem::Data(Receiver::P2pkh([1; 20])), hybrid()],
            vec![hybrid(), Uitem::Metadata(MetadataItem::ExpiryHeight(100))],
            vec![
                hybrid(),
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode: 0xC0,
                    data: vec![1; 4],
                }),
            ],
        ] {
            // Another prefix holds these items, so only the discovery prefix refuses them.
            let mut ua = Address::try_from_items(Revision::R2, items.clone()).unwrap();
            assert!(Address::from_decoded_r2_items(R2AddressPrefix::PirDiscovery, items).is_err());
            // Write the same items behind the discovery prefix, as a broken encoder could.
            ua.r2_prefix = Some(R2AddressPrefix::PirDiscovery);
            for network in [Main, Test, Regtest] {
                let text = ua.encode(&network);
                assert!(text.starts_with("zd"));
                assert!(matches!(
                    Address::decode(&text),
                    Err(crate::unified::ParseError::InvalidEncoding(_))
                ));
            }
        }
    }

    /// The text of a PIR discovery address with exactly this item.
    fn discovery_text(item: &[u8]) -> String {
        let mut raw = vec![u8::try_from(TYPECODE).unwrap()];
        zcash_protocol::encoding::CompactSize::write(&mut raw, item.len()).unwrap();
        raw.extend(item);
        let hrp = "zdtest";
        raw.extend(hrp.as_bytes());
        // The prefix fills 16 bytes, with zeroes at the end.
        raw.resize(raw.len() + 16 - hrp.len(), 0);
        bech32::encode::<crate::unified::Bech32mZip316>(
            bech32::Hrp::parse_unchecked(hrp),
            &crate::unified::f4jumble::f4jumble(&raw).unwrap(),
        )
        .unwrap()
    }

    #[test]
    fn only_a_discovery_address_has_flags_and_unknown_ones_reject_it() {
        let inline = inline(&[7; 43], &[9; 1568]);
        let mut unknown = [7; DATA_OFFSET + 32];
        unknown[SCHEME_OFFSET] = 1;
        for receiver in [&inline[..], &unknown[..]] {
            let (head, data) = receiver.split_at(DATA_OFFSET);
            let text = encode(Test, receiver, true).unwrap();
            assert_eq!(text, discovery_text(&[head, &[0], data].concat()));
            let (read, asked) = decode(Test, &text).unwrap();
            assert_eq!((read.as_bytes(), asked), (receiver, true));
            for bit in 0..8 {
                let text = discovery_text(&[head, &[1 << bit], data].concat());
                assert!(Address::decode(&text).is_err());
            }
            // The scheme is the last byte, so there are no flags.
            assert!(Address::decode(&discovery_text(head)).is_err());
        }
        // The layout of Common 8.0.0-alpha.13, which had no flags, also if the key starts with
        // a zero.
        assert!(Address::decode(&discovery_text(&inline)).is_err());
        let zeroes = super::inline(&[7; 43], &[0; 1568]);
        assert!(Address::decode(&discovery_text(&zeroes)).is_err());
    }

    #[test]
    fn flags_cannot_make_an_address_too_long_to_encode() {
        // The longest receiver that fits without flags. Its length takes five bytes.
        let max = *crate::unified::f4jumble::VALID_LENGTH.end() - 16 - 6;
        let mut raw = vec![1; max];
        assert!(encode(Test, &raw, false).is_ok());
        assert!(encode(Test, &raw, true).is_err());
        raw.pop();
        let text = encode(Test, &raw, true).unwrap();
        assert_eq!(decode(Test, &text).unwrap().0.as_bytes(), raw);
    }

    #[test]
    fn unknown_schemes_round_trip_but_cannot_receive() {
        for (scheme, len, pir) in [
            (1, DATA_OFFSET, false),
            (2, DATA_OFFSET + 32, true),
            (255, RECEIVER_LEN, false),
            (255, RECEIVER_LEN, true),
        ] {
            let mut raw = vec![7; len];
            raw[SCHEME_OFFSET] = scheme;
            let text = encode(Test, &raw, pir).unwrap();
            let (receiver, asked) = decode(Test, &text).unwrap();
            assert_eq!(asked, pir);
            assert_eq!(receiver.scheme(), HybridScheme::Unknown(scheme));
            assert_eq!(receiver.scheme().byte(), scheme);
            assert_eq!(receiver.as_bytes(), raw.as_slice());
            assert!(receiver.inline_bytes().is_none());
            let (_, _, ua) = Address::decode(&text).unwrap();
            assert!(!ua.has_receiver_of_type(PoolType::IRONWOOD));
            assert!(!ua.can_receive_memo());
            assert_eq!(ua.encode(&Test), text);
        }
    }

    #[test]
    fn beside_other_items_the_typecode_stays_opaque() {
        use crate::unified::MetadataItem;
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
        for pir in [false, true] {
            assert!(encode(Test, &[0; SCHEME_OFFSET], pir).is_err());
            // The length of an earlier layout, with a byte of flags before the key.
            assert!(encode(Test, &[0; RECEIVER_LEN + 1], pir).is_err());
        }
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
