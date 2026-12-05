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
//! [`parse`] also enforces two points of Bech32m that the general decoder does not: it
//! accepts an all-uppercase string, and it rejects non-zero padding bits ([BIP 350]).
//!
//! The post-quantum typecode is provisional, so lookup strings change when the ZIP
//! process assigns it.
//!
//! [ZIP 316]: https://zips.z.cash/zip-0316
//! [BIP 350]: https://github.com/bitcoin/bips/blob/master/bip-0350.mediawiki

use alloc::string::String;
use alloc::vec;
use core::fmt;

#[cfg(feature = "std")]
use std::error::Error;

use bech32::primitives::decode::CheckedHrpstring;
use zcash_protocol::consensus::NetworkType;

use super::{
    Address, Bech32mZip316, Container, Encoding, MetadataItem, ParseError, PqScheme, Receiver,
    Revision, Uitem,
};

/// The longest lookup string that [`parse`] decodes, in characters.
///
/// A PQ-only lookup string is 89 characters on Mainnet and 96 on Regtest, and the two
/// Address Expiry items add 24. ZIP 316 allows Unified Addresses of several MiB, and
/// F4Jumble runs over the whole string, so a server refuses longer strings before it
/// decodes them.
pub const MAX_LENGTH: usize = 256;

/// A post-quantum transparent key named by a lookup string.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqLookup {
    scheme: PqScheme,
    commitment: [u8; 32],
    canonical: String,
}

impl PqLookup {
    /// The receiver's signature scheme.
    pub fn scheme(&self) -> PqScheme {
        self.scheme
    }

    /// The receiver's commitment: the value the post-quantum output stores on chain.
    pub fn commitment(&self) -> &[u8; 32] {
        &self.commitment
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
pub fn encode(network: NetworkType, scheme: PqScheme, commitment: [u8; 32]) -> String {
    Address::try_from_items(
        Revision::R2,
        vec![Uitem::Data(Receiver::PqTransparent { scheme, commitment })],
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

    let has_upper = s.bytes().any(|b| b.is_ascii_uppercase());
    let has_lower = s.bytes().any(|b| b.is_ascii_lowercase());
    if has_upper && has_lower {
        return Err(PqLookupError::MixedCase);
    }
    let lower = s.to_ascii_lowercase();

    // The general decoder discards the padding bits; BIP 350 requires them to be zero.
    // A string that fails to parse here fails in the decoder below with its own error.
    if let Ok(checked) = CheckedHrpstring::new::<Bech32mZip316>(&lower) {
        checked
            .validate_segwit_padding()
            .map_err(|_| PqLookupError::InvalidPadding)?;
    }

    let (found, revision, address) =
        Address::decode(&lower).map_err(PqLookupError::InvalidAddress)?;
    if found != network {
        return Err(PqLookupError::WrongNetwork {
            expected: network,
            found,
        });
    }
    if revision != Revision::R2 {
        return Err(PqLookupError::NotRevision2);
    }

    // The decoder has enforced every structural rule: item order and uniqueness, the
    // receiver lengths, the Address Expiry encodings and the MUST-understand rule. A
    // Revision 2 address that holds a post-quantum receiver is a `tu` address, because
    // the decoder refuses a transparent receiver under `zu`.
    let mut pq = None;
    let mut data_items = 0;
    for item in address.items_as_parsed() {
        match item {
            Uitem::Data(receiver) => {
                data_items += 1;
                if let Receiver::PqTransparent { scheme, commitment } = receiver {
                    pq = Some((*scheme, *commitment));
                }
            }
            Uitem::Metadata(
                MetadataItem::ExpiryHeight(_)
                | MetadataItem::ExpiryTime(_)
                | MetadataItem::Unknown { .. },
            ) => {}
        }
    }
    let (scheme, commitment) = match (data_items, pq) {
        (1, Some(pq)) => pq,
        _ => return Err(PqLookupError::NotSinglePqReceiver),
    };

    Ok(PqLookup {
        scheme,
        commitment,
        canonical: encode(network, scheme, commitment),
    })
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use serde_json::Value;
    use zcash_protocol::consensus::NetworkType;

    use super::{MAX_LENGTH, PqLookupError, encode, parse};
    use crate::unified::{Address, Encoding, PqScheme};

    /// The shared lookup vectors. `scripts/generate_pq_ua_lookup_vectors.py` writes them
    /// from the specifications rather than from this crate; Zakura, lightwalletd and
    /// ztreamer test against the same file.
    const VECTORS: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../scripts/pq_ua_lookup_vectors.json"
    ));

    /// Cases where the general decoder departs from Bech32m as BIP 350 states it, so its
    /// verdict differs from `ua_valid`. [`parse`] follows BIP 350 for both.
    const GENERAL_DECODER_DIVERGENCES: &[&str] = &["pq_only_uppercase", "nonzero_padding_bits"];

    fn network(name: &str) -> NetworkType {
        match name {
            "main" => NetworkType::Main,
            "test" => NetworkType::Test,
            "regtest" => NetworkType::Regtest,
            _ => panic!("unknown network {name}"),
        }
    }

    fn vectors() -> Value {
        serde_json::from_str(VECTORS).expect("the vector file is valid JSON")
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
                assert_eq!(
                    lookup.scheme().format(),
                    case["format"].as_u64().unwrap() as u8
                );
                assert_eq!(
                    lookup.scheme().scheme(),
                    case["scheme"].as_u64().unwrap() as u8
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
            if GENERAL_DECODER_DIVERGENCES.contains(&name) {
                continue;
            }
            let net = network(case["network"].as_str().unwrap());
            let address = case["address"].as_str().unwrap();
            let valid = matches!(Address::decode(address), Ok((found, _, _)) if found == net);
            assert_eq!(
                valid,
                case["ua_valid"].as_bool().unwrap(),
                "{name} ({net:?}): general decoder disagrees with ua_valid"
            );
        }
    }

    #[test]
    fn the_divergences_are_still_divergences() {
        // If the general decoder comes to follow BIP 350, drop these from the list.
        let vectors = vectors();
        for case in vectors["cases"].as_array().unwrap() {
            let name = case["name"].as_str().unwrap();
            if !GENERAL_DECODER_DIVERGENCES.contains(&name) {
                continue;
            }
            let address = case["address"].as_str().unwrap();
            assert_ne!(
                Address::decode(address).is_ok(),
                case["ua_valid"].as_bool().unwrap(),
                "{name}"
            );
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
                encode(net, PqScheme::Bonsai, [0; 32]),
                vectors["probe"][name].as_str().unwrap()
            );
        }
    }

    #[test]
    fn errors_name_the_rule() {
        let canonical = encode(NetworkType::Main, PqScheme::Bonsai, [7; 32]);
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
    }
}
