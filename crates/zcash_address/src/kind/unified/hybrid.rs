//! Opt-in ZIP 316 codec for hybrid Ironwood delivery from the hybrid-kem feature.
//!
//! Readers without the feature keep this item opaque. A hybrid sender accepts only a
//! single receiver, so there is no fallback to ordinary delivery. Callers must
//! validate the Ironwood address and ML-KEM key before using the receiver.

use super::{Address, Container, Encoding, R2AddressPrefix, Receiver, Revision, Uitem};
use alloc::{string::String, vec};
use zcash_protocol::consensus::NetworkType;

/// Provisional receiver typecode, unsuitable for permanent addresses.
pub const TYPECODE: u32 = 0x05;
/// The only supported scheme carries the complete ML-KEM-1024 public key.
pub const INLINE_ML_KEM_1024: u8 = 0x00;
/// Offset of the scheme byte after the raw Ironwood address.
pub const SCHEME_OFFSET: usize = 43;
/// Offset of the scheme-specific data.
pub const DATA_OFFSET: usize = SCHEME_OFFSET + 1;
/// Receiver length for the inline scheme.
pub const RECEIVER_LEN: usize = DATA_OFFSET + 1568;

/// Assemble an inline receiver without validating the two public keys.
pub fn inline(ironwood: &[u8; SCHEME_OFFSET], ek: &[u8; 1568]) -> [u8; RECEIVER_LEN] {
    let mut raw = [0; RECEIVER_LEN];
    raw[..SCHEME_OFFSET].copy_from_slice(ironwood);
    raw[SCHEME_OFFSET] = INLINE_ML_KEM_1024;
    raw[DATA_OFFSET..].copy_from_slice(ek);
    raw
}

/// Encode a hybrid-only Revision 2 UA.
pub fn encode(
    network: NetworkType,
    receiver: &[u8; RECEIVER_LEN],
) -> Result<String, super::ParseError> {
    let item = Receiver::HybridIronwood(alloc::boxed::Box::new(*receiver));
    Address::try_from_items(Revision::R2, vec![Uitem::Data(item)]).map(|ua| ua.encode(&network))
}

/// Extract one hybrid receiver for the requested network. Reject other
/// revisions, prefixes, metadata and companion receivers.
pub fn decode(network: NetworkType, text: &str) -> Option<[u8; RECEIVER_LEN]> {
    let (actual, revision, address) = Address::decode(text).ok()?;
    if actual != network
        || revision != Revision::R2
        || address.r2_prefix() != Some(R2AddressPrefix::ShieldedOnly)
    {
        return None;
    }
    match address.items_as_parsed() {
        [Uitem::Data(Receiver::HybridIronwood(data))] => Some(**data),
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
        assert_eq!(raw.len(), 1612);
        assert_eq!(&raw[42..45], &[7, 0, 9]);
        for (network, prefix) in [(Main, "zu1"), (Test, "zutest1"), (Regtest, "zuregtest1")] {
            let text = encode(network, &raw).unwrap();
            assert!(text.starts_with(prefix));
            assert_eq!(decode(network, &text), Some(raw));
            let (_, _, ua) = Address::decode(&text).unwrap();
            assert!(matches!(
                ua.items_as_parsed(),
                [Uitem::Data(Receiver::HybridIronwood(_))]
            ));
            assert_eq!(decode(network, &text.to_uppercase()), Some(raw));
        }
        assert_eq!(decode(Test, &encode(Main, &raw).unwrap()), None);
        assert_eq!(decode(Regtest, &encode(Test, &raw).unwrap()), None);
    }

    #[test]
    fn reject_other_typecodes_lengths_prefixes_and_companions() {
        let mut unsupported = inline(&[0; 43], &[0; 1568]);
        for scheme in [1, 2, 255] {
            unsupported[SCHEME_OFFSET] = scheme;
            assert!(encode(Test, &unsupported).is_err());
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
            vec![Uitem::Data(Receiver::Orchard([0; 43])), hybrid.clone()],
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
