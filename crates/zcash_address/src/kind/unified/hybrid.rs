//! Opt-in ZIP 316 experiment A for hybrid Ironwood delivery on test networks.
//!
//! Ordinary UA readers keep this item opaque. A hybrid sender accepts only a
//! single receiver, so there is no fallback to ordinary delivery. Callers must
//! validate the Ironwood address and ML-KEM key before using the receiver.

use super::{Address, Container, Encoding, R2AddressPrefix, Receiver, Revision, Uitem};
use alloc::{string::String, vec};
use zcash_protocol::consensus::NetworkType;

/// Experimental assignment, unsuitable for permanent addresses.
pub const TYPECODE: u32 = 0xfffa;
/// An Ironwood receiver followed by an ML-KEM-1024 encapsulation key.
pub const RECEIVER_LEN: usize = 43 + 1568;

/// Encode a hybrid-only Revision 2 UA. Mainnet is excluded from this experiment.
pub fn encode(network: NetworkType, receiver: &[u8; RECEIVER_LEN]) -> Option<String> {
    if network == NetworkType::Main {
        return None;
    }
    let item = Receiver::Unknown {
        typecode: TYPECODE,
        data: receiver.to_vec(),
    };
    // The generic encoder cannot infer that an opaque receiver is shielded.
    Address::from_decoded_r2_items(R2AddressPrefix::ShieldedOnly, vec![Uitem::Data(item)])
        .ok()
        .map(|address| address.encode(&network))
}

/// Extract one hybrid receiver for the requested test network. Reject other
/// revisions, prefixes, metadata and companion receivers.
pub fn decode(network: NetworkType, text: &str) -> Option<[u8; RECEIVER_LEN]> {
    if network == NetworkType::Main {
        return None;
    }
    let (actual, revision, address) = Address::decode(text).ok()?;
    if actual != network
        || revision != Revision::R2
        || address.r2_prefix() != Some(R2AddressPrefix::ShieldedOnly)
    {
        return None;
    }
    match address.items_as_parsed() {
        [
            Uitem::Data(Receiver::Unknown {
                typecode: TYPECODE,
                data,
            }),
        ] => data.as_slice().try_into().ok(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zcash_protocol::consensus::NetworkType::{Main, Regtest, Test};

    #[test]
    fn test_networks_round_trip_without_a_fallback() {
        let raw = [7; RECEIVER_LEN];
        for (network, prefix) in [(Test, "zutest1"), (Regtest, "zuregtest1")] {
            let text = encode(network, &raw).unwrap();
            assert!(text.starts_with(prefix));
            assert_eq!(decode(network, &text), Some(raw));
            let (_, _, ua) = Address::decode(&text).unwrap();
            assert!(matches!(
                ua.items_as_parsed(),
                [Uitem::Data(Receiver::Unknown {
                    typecode: 0xfffa,
                    ..
                })]
            ));
            assert_eq!(decode(Main, &ua.encode(&Main)), None);
        }
        assert_eq!(encode(Main, &raw), None);
        assert_eq!(decode(Regtest, &encode(Test, &raw).unwrap()), None);
    }

    #[test]
    fn reject_other_experiments_lengths_prefixes_and_companions() {
        let item = |typecode, len| {
            Uitem::Data(Receiver::Unknown {
                typecode,
                data: vec![0; len],
            })
        };
        let hybrid = item(TYPECODE, RECEIVER_LEN);
        for items in [
            vec![item(TYPECODE + 1, RECEIVER_LEN)],
            vec![item(TYPECODE, RECEIVER_LEN - 1)],
            vec![item(TYPECODE, RECEIVER_LEN + 1)],
            vec![Uitem::Data(Receiver::Orchard([0; 43])), hybrid.clone()],
        ] {
            let ua = Address::from_decoded_r2_items(R2AddressPrefix::ShieldedOnly, items).unwrap();
            assert_eq!(decode(Test, &ua.encode(&Test)), None);
        }
        for revision in [Revision::R0, Revision::R2] {
            let ua = Address::try_from_items(revision, vec![hybrid.clone()]).unwrap();
            assert_eq!(decode(Test, &ua.encode(&Test)), None);
        }
    }
}
