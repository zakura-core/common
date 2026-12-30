//! Lookup strings: [ZIP 316] Revision 2 `tu` addresses that name one post-quantum key.
//!
//! A wallet names a post-quantum transparent key to an indexer by encoding the key's
//! receiver alone in a transparent-including (`tu`) Unified Address. [`parse`] accepts
//! exactly those strings and returns the receiver together with the canonical string,
//! which a server uses in its replies.
//!
//! The rule is stricter than Unified Address validity, so that one string names one
//! key:
//!
//! - The address is a Revision 2 `tu` address for the expected network.
//! - Its only data item is one post-quantum receiver. An unknown receiver beside it
//!   still counts as a second item.
//! - Address Expiry items are parsed and ignored: an expired address can still hold
//!   coins. Every other MUST-understand metadata item makes the address invalid, as
//!   ZIP 316 requires, and unknown SHOULD-understand metadata items are ignored.
//!
//! Like the general decoder for Revision 2 strings, [`parse`] follows [BIP 350]: it
//! accepts an all-uppercase string, and it rejects non-zero padding bits.
//!
//! The post-quantum typecode is provisional, so lookup strings change when the ZIP
//! process assigns it.
//!
//! [ZIP 316]: https://zips.z.cash/zip-0316
//! [BIP 350]: https://github.com/bitcoin/bips/blob/master/bip-0350.mediawiki

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

#[cfg(feature = "std")]
use std::error::Error;

use bech32::primitives::decode::{
    CharError, CheckedHrpstring, CheckedHrpstringError, UncheckedHrpstringError,
};
use zcash_protocol::consensus::NetworkType;

use super::{
    Address, Bech32mZip316, Container, Encoding, MetadataItem, ParseError, PqReceiver, PqScheme,
    Receiver, Revision, Uitem, private::SealedContainer,
};

/// The longest lookup string that [`parse`] decodes, in bytes.
///
/// A PQ-only lookup string is 91 characters on Mainnet and 98 on Regtest, and the two
/// Address Expiry items add 26. ZIP 316 allows Unified Addresses of several MiB, and
/// F4Jumble runs over the whole string, so a server refuses longer strings before it
/// decodes them.
pub const MAX_LENGTH: usize = 256;

/// The shared lookup vectors as JSON, for tests here and in dependent crates.
///
/// An independent encoder, `scripts/generate_pq_ua_lookup_vectors.py`, wrote them from the
/// specifications rather than from this crate. `pq_ua_lookup_vectors.README.md`, beside the
/// file, describes each field and the cases that start from a Bonsai public key.
#[cfg(any(test, feature = "test-dependencies"))]
pub const TEST_VECTORS_JSON: &str = include_str!("pq_ua_lookup_vectors.json");

/// A post-quantum transparent key named by a lookup string.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqLookup {
    receiver: PqReceiver,
    canonical: String,
}

impl PqLookup {
    /// The post-quantum receiver the string names.
    pub fn receiver(&self) -> PqReceiver {
        self.receiver
    }

    /// The receiver's signature scheme, which may be one this crate does not define.
    pub fn scheme(&self) -> PqScheme {
        self.receiver.scheme()
    }

    /// The receiver's commitment: the value the post-quantum output stores on chain.
    pub fn commitment(&self) -> &[u8; 32] {
        self.receiver.commitment()
    }

    /// The canonical lookup string for the key: lowercase, without metadata items, for
    /// the network that [`parse`] was given.
    ///
    /// Every spelling of one key has the same canonical string, so a server that
    /// deduplicates a request by key names the key by this string in its reply.
    pub fn canonical(&self) -> &str {
        &self.canonical
    }

    /// Consumes this lookup and returns its canonical string.
    pub fn into_canonical(self) -> String {
        self.canonical
    }
}

/// Encodes the canonical lookup string for a post-quantum receiver.
pub fn encode(network: NetworkType, receiver: PqReceiver) -> String {
    Address::try_from_items(
        Revision::R2,
        vec![Uitem::Data(Receiver::PqTransparent(receiver))],
    )
    .expect("a single post-quantum receiver is a valid Revision 2 address")
    .encode(&network)
}

/// Errors that [`parse`] returns.
#[derive(Debug, PartialEq, Eq)]
pub enum PqLookupError {
    /// The string is longer than [`MAX_LENGTH`]. It holds the string's length in bytes.
    TooLong(usize),
    /// The string mixes upper- and lowercase characters.
    MixedCase,
    /// The Bech32m padding bits are non-zero, or there are more than four of them.
    InvalidPadding,
    /// The string is not a valid Unified Address.
    InvalidAddress(ParseError),
    /// The address is for a different network.
    WrongNetwork {
        /// The network the caller expected.
        expected: NetworkType,
        /// The network the address is for.
        found: NetworkType,
    },
    /// The address is a Revision 0 address, not a Revision 2 `tu` address.
    NotRevision2,
    /// The address has a data item other than one post-quantum receiver: a second
    /// receiver of any type, or a receiver of another type in its place.
    NotSinglePqReceiver,
}

impl fmt::Display for PqLookupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PqLookupError::TooLong(len) => write!(
                f,
                "lookup string is {len} bytes, longer than the maximum of {MAX_LENGTH}"
            ),
            PqLookupError::MixedCase => write!(f, "lookup string mixes upper- and lowercase"),
            PqLookupError::InvalidPadding => {
                write!(f, "lookup string has invalid Bech32m padding bits")
            }
            PqLookupError::InvalidAddress(e) => write!(f, "invalid Unified Address: {e}"),
            PqLookupError::WrongNetwork { expected, found } => write!(
                f,
                "lookup string is for network {found:?}, expected {expected:?}"
            ),
            PqLookupError::NotRevision2 => {
                write!(f, "lookup string is not a ZIP 316 Revision 2 address")
            }
            PqLookupError::NotSinglePqReceiver => write!(
                f,
                "lookup string must hold exactly one post-quantum receiver and no other receiver"
            ),
        }
    }
}

#[cfg(feature = "std")]
impl Error for PqLookupError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            PqLookupError::InvalidAddress(e) => Some(e),
            _ => None,
        }
    }
}

/// Parses a lookup string for `network`.
///
/// The string must not have leading or trailing whitespace. See the
/// [module documentation](self) for the rule.
pub fn parse(s: &str, network: NetworkType) -> Result<PqLookup, PqLookupError> {
    if s.len() > MAX_LENGTH {
        return Err(PqLookupError::TooLong(s.len()));
    }

    // `Encoding::decode` applies the same BIP 350 case and padding rules to a Revision 2
    // string. This copy reports each failure as a lookup error.
    let checked = CheckedHrpstring::new::<Bech32mZip316>(s).map_err(|e| match e {
        CheckedHrpstringError::Parse(UncheckedHrpstringError::Char(CharError::MixedCase)) => {
            PqLookupError::MixedCase
        }
        _ => PqLookupError::InvalidAddress(ParseError::NotUnified),
    })?;
    let hrp = checked.hrp().to_lowercase();
    let (found, revision) = Address::hrp_network(&hrp)
        .ok_or_else(|| PqLookupError::InvalidAddress(ParseError::UnknownPrefix(hrp.clone())))?;
    if found != network {
        return Err(PqLookupError::WrongNetwork {
            expected: network,
            found,
        });
    }
    if revision != Revision::R2 {
        return Err(PqLookupError::NotRevision2);
    }
    checked
        .validate_segwit_padding()
        .map_err(|_| PqLookupError::InvalidPadding)?;
    let address = Address::parse_internal(&hrp, checked.byte_iter().collect::<Vec<_>>(), revision)
        .map_err(PqLookupError::InvalidAddress)?;

    // The decoder has enforced every structural rule: item order and uniqueness, the
    // receiver lengths, the Address Expiry encodings and the MUST-understand rule. A
    // Revision 2 address that holds a post-quantum receiver is a `tu` address, because
    // the decoder refuses a transparent receiver under `zu`.
    let mut pq = None;
    let mut data_items = 0;
    let mut has_metadata = false;
    for item in address.items_as_parsed() {
        match item {
            Uitem::Data(receiver) => {
                data_items += 1;
                if let Receiver::PqTransparent(receiver) = receiver {
                    pq = Some(*receiver);
                }
            }
            Uitem::Metadata(
                MetadataItem::ExpiryHeight(_)
                | MetadataItem::ExpiryTime(_)
                | MetadataItem::Unknown { .. },
            ) => has_metadata = true,
        }
    }
    let receiver = match (data_items, pq) {
        (1, Some(pq)) => pq,
        _ => return Err(PqLookupError::NotSinglePqReceiver),
    };

    // With zero padding bits and canonical CompactSize items, a metadata-free string is
    // the only encoding of its receiver, so its lowercase form is already canonical.
    let canonical = if has_metadata {
        encode(network, receiver)
    } else {
        s.to_ascii_lowercase()
    };

    Ok(PqLookup {
        receiver,
        canonical,
    })
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use serde_json::Value;
    use zcash_protocol::consensus::NetworkType;

    use super::{MAX_LENGTH, PqLookupError, TEST_VECTORS_JSON, encode, parse};
    use crate::unified::{Address, Encoding, ParseError, PqReceiver, PqScheme};

    fn network(name: &str) -> NetworkType {
        match name {
            "main" => NetworkType::Main,
            "test" => NetworkType::Test,
            "regtest" => NetworkType::Regtest,
            _ => panic!("unknown network {name}"),
        }
    }

    fn vectors() -> Value {
        serde_json::from_str(TEST_VECTORS_JSON).expect("the vector file is valid JSON")
    }

    #[test]
    fn max_length_matches_the_vectors() {
        assert_eq!(vectors()["max_lookup_length"], MAX_LENGTH);
    }

    #[test]
    fn lookup_matches_the_shared_vectors() {
        let vectors = vectors();
        let cases = vectors["cases"].as_array().expect("cases is an array");
        assert!(!cases.is_empty());
        for case in cases {
            let name = case["name"].as_str().unwrap();
            let net = network(case["network"].as_str().unwrap());
            let address = case["address"].as_str().unwrap();
            let eligible = case["lookup_eligible"].as_bool().unwrap();

            let result = parse(address, net);
            assert_eq!(
                result.is_ok(),
                eligible,
                "{name} ({net:?}): lookup_eligible is {eligible}, parse gave {result:?}"
            );
            if let Ok(lookup) = result {
                assert_eq!(
                    lookup.canonical(),
                    case["canonical"].as_str().unwrap(),
                    "{name}"
                );
                // The typecode fixes format 0; the receiver's data names the scheme.
                assert_eq!(case["format"].as_u64().unwrap(), 0, "{name}");
                assert_eq!(
                    lookup.scheme().byte(),
                    case["scheme"].as_u64().unwrap() as u8,
                    "{name}"
                );
                assert_eq!(
                    hex::encode(lookup.commitment()),
                    case["commitment_hex"].as_str().unwrap(),
                    "{name}"
                );
                // The canonical string is its own canonical form.
                assert_eq!(
                    parse(lookup.canonical(), net).unwrap().canonical(),
                    lookup.canonical()
                );
            }
        }
    }

    #[test]
    fn general_decoder_matches_ua_valid() {
        let vectors = vectors();
        for case in vectors["cases"].as_array().unwrap() {
            let name = case["name"].as_str().unwrap();
            let net = network(case["network"].as_str().unwrap());
            let address = case["address"].as_str().unwrap();
            // This fixture uses 0x05 as an opaque companion. Hybrid readers
            // require that receiver to stand alone and have its full length.
            #[cfg(feature = "hybrid-kem")]
            if name.ends_with("_and_unknown_receiver") || name == "unknown_receiver_only" {
                assert!(Address::decode(address).is_err());
                continue;
            }
            let valid = matches!(Address::decode(address), Ok((found, _, _)) if found == net);
            assert_eq!(
                valid,
                case["ua_valid"].as_bool().unwrap(),
                "{name} ({net:?}): general decoder disagrees with ua_valid"
            );
        }
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(32))]

        /// The general decoder and [`parse`] agree on every spelling of a lookup string:
        /// canonical, all uppercase, mixed case, non-zero padding bits and an extra
        /// padding group. When both accept, they name the same receiver.
        #[test]
        fn the_general_decoder_agrees_with_parse_on_spelling(
            scheme in proptest::prelude::any::<u8>(),
            commitment in proptest::prelude::any::<[u8; 32]>(),
            net in proptest::sample::select(alloc::vec![
                NetworkType::Main,
                NetworkType::Test,
                NetworkType::Regtest,
            ]),
        ) {
            use bech32::Fe32;
            use proptest::prop_assert_eq;

            use crate::kind::unified::{Container, Receiver, tests::respell};

            let canonical = encode(net, PqReceiver::new(PqScheme::from_byte(scheme), commitment));
            let mut mixed = canonical.to_ascii_uppercase();
            mixed.replace_range(..1, &canonical[..1]);
            let spellings = [
                canonical.clone(),
                canonical.to_ascii_uppercase(),
                mixed,
                respell(&canonical, |fes| {
                    let last = fes.pop().unwrap();
                    fes.push(Fe32::try_from(last.to_u8() | 1).unwrap());
                }),
                respell(&canonical, |fes| fes.push(Fe32::Q)),
            ];
            for (i, s) in spellings.iter().enumerate() {
                let lookup = parse(s, net);
                let general = Address::decode(s);
                // Only the first two spellings are valid.
                prop_assert_eq!(lookup.is_ok(), i < 2, "{}: {:?}", s, lookup);
                prop_assert_eq!(general.is_ok(), i < 2, "{}: {:?}", s, general);
                if let (Ok(lookup), Ok((found, _, address))) = (lookup, general) {
                    prop_assert_eq!(found, net);
                    prop_assert_eq!(
                        address.items(),
                        alloc::vec![Receiver::PqTransparent(lookup.receiver())]
                    );
                    prop_assert_eq!(lookup.canonical(), canonical.as_str());
                }
            }
        }
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(64))]

        /// A lookup string that carries metadata items a consumer ignores (an expiry
        /// height, an expiry time, unknown SHOULD-understand metadata) names the same key
        /// as the string without them: its canonical string is the metadata-free encoding,
        /// and that string is its own canonical string.
        #[test]
        fn metadata_does_not_change_the_canonical_string(
            scheme in proptest::prelude::any::<u8>(),
            commitment in proptest::prelude::any::<[u8; 32]>(),
            net in proptest::sample::select(alloc::vec![
                NetworkType::Main,
                NetworkType::Test,
                NetworkType::Regtest,
            ]),
            expiry_height in proptest::option::of(proptest::prelude::any::<u32>()),
            expiry_time in proptest::option::of(proptest::prelude::any::<u64>()),
            unknown in proptest::option::of((
                0xC0u32..0xE0,
                proptest::collection::vec(proptest::prelude::any::<u8>(), 0..=8),
            )),
            uppercase in proptest::prelude::any::<bool>(),
        ) {
            use proptest::prop_assert_eq;

            use crate::kind::unified::{
                Container, MetadataItem, Receiver, Revision, Uitem,
            };

            let receiver = PqReceiver::new(PqScheme::from_byte(scheme), commitment);
            let canonical = encode(net, receiver);
            let mut items = alloc::vec![Uitem::Data(Receiver::PqTransparent(receiver))];
            items.extend(expiry_height.map(|h| Uitem::Metadata(MetadataItem::ExpiryHeight(h))));
            items.extend(expiry_time.map(|t| Uitem::Metadata(MetadataItem::ExpiryTime(t))));
            items.extend(unknown.map(|(typecode, data)| {
                Uitem::Metadata(MetadataItem::Unknown { typecode, data })
            }));
            let address = Address::try_from_items(Revision::R2, items).unwrap();
            let mut s = address.encode(&net);
            if uppercase {
                s = s.to_ascii_uppercase();
            }

            let lookup = parse(&s, net).unwrap();
            prop_assert_eq!(lookup.receiver(), receiver);
            prop_assert_eq!(lookup.canonical(), canonical.as_str());
            let reparsed = parse(&canonical, net).unwrap();
            prop_assert_eq!(reparsed.canonical(), canonical.as_str());
            // The canonical string holds the receiver alone.
            let (_, _, decoded) = Address::decode(&canonical).unwrap();
            let alone = [Uitem::Data(Receiver::PqTransparent(receiver))];
            prop_assert_eq!(decoded.items_as_parsed(), &alone[..]);
        }
    }

    #[test]
    fn probe_strings_encode_the_zero_commitment() {
        let vectors = vectors();
        for (name, net) in [
            ("main", NetworkType::Main),
            ("test", NetworkType::Test),
            ("regtest", NetworkType::Regtest),
        ] {
            assert_eq!(
                encode(net, PqReceiver::new(PqScheme::Bonsai, [0; 32])),
                vectors["probe"][name].as_str().unwrap()
            );
        }
    }

    #[test]
    fn errors_name_the_rule() {
        let canonical = encode(
            NetworkType::Main,
            PqReceiver::new(PqScheme::Bonsai, [7; 32]),
        );
        assert_eq!(
            parse(&"a".repeat(MAX_LENGTH + 1), NetworkType::Main),
            Err(PqLookupError::TooLong(MAX_LENGTH + 1))
        );
        let mut mixed = canonical.clone();
        mixed.replace_range(0..1, "T");
        assert_eq!(
            parse(&mixed, NetworkType::Main),
            Err(PqLookupError::MixedCase)
        );
        assert_eq!(
            parse(&canonical, NetworkType::Test),
            Err(PqLookupError::WrongNetwork {
                expected: NetworkType::Test,
                found: NetworkType::Main,
            })
        );
        assert!(parse(&canonical.to_ascii_uppercase(), NetworkType::Main).is_ok());
        assert!(!PqLookupError::NotSinglePqReceiver.to_string().is_empty());
        // Strings that are not Unified Addresses say so, rather than naming a Bech32m rule.
        assert_eq!(
            parse("t1Hsc1LR8yKnbbe3twRp88p6vFfC5t7DLbs", NetworkType::Main),
            Err(PqLookupError::InvalidAddress(ParseError::NotUnified))
        );
        assert_eq!(
            parse(
                "tpq1qpyqsjygeyy5nzw2pf9g4jctfw9ucrzv3nxs6nvdec8yark0pa8clsffmksu",
                NetworkType::Main
            ),
            Err(PqLookupError::InvalidAddress(ParseError::UnknownPrefix(
                "tpq".into()
            )))
        );
    }
}
