use alloc::string::String;
use alloc::vec::Vec;
use core::convert::TryInto;
use core::fmt;
use core::str::FromStr;

#[cfg(feature = "std")]
use std::error::Error;

use bech32::{Bech32, Bech32m, Checksum, Hrp, primitives::decode::CheckedHrpstring};
use zcash_protocol::consensus::{NetworkConstants, NetworkType};
use zcash_protocol::constants::{mainnet, regtest, testnet};

use crate::kind::unified::Encoding;
use crate::{AddressKind, ZcashAddress, kind::*};

/// An error while attempting to parse a string as a Zcash address.
#[derive(Debug, PartialEq, Eq)]
pub enum ParseError {
    /// The string is an invalid encoding.
    InvalidEncoding,
    /// The string is not a Zcash address.
    NotZcash,
    /// Errors specific to unified addresses.
    Unified(unified::ParseError),
}

impl From<unified::ParseError> for ParseError {
    fn from(e: unified::ParseError) -> Self {
        match e {
            unified::ParseError::InvalidEncoding(_) => Self::InvalidEncoding,
            unified::ParseError::UnknownPrefix(_) => Self::NotZcash,
            _ => Self::Unified(e),
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseError::InvalidEncoding => write!(f, "Invalid encoding"),
            ParseError::NotZcash => write!(f, "Not a Zcash address"),
            ParseError::Unified(e) => e.fmt(f),
        }
    }
}

#[cfg(feature = "std")]
impl Error for ParseError {}

impl FromStr for ZcashAddress {
    type Err = ParseError;

    /// Attempts to parse the given string as a Zcash address.
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        // Remove leading and trailing whitespace, to handle copy-paste errors.
        let s = s.trim();

        // Try decoding as a unified address
        match unified::Address::decode(s) {
            Ok((net, data)) => {
                return Ok(ZcashAddress {
                    net,
                    kind: AddressKind::Unified(data),
                });
            }
            Err(unified::ParseError::NotUnified | unified::ParseError::UnknownPrefix(_)) => {
                // allow decoding to fall through to Sapling/TEX/Transparent
            }
            Err(e) => {
                return Err(ParseError::from(e));
            }
        }

        // Try decoding as a Sapling address (Bech32)
        if let Ok(parsed) = CheckedHrpstring::new::<Bech32>(s) {
            // If we reached this point, the encoding is found to be valid Bech32.
            let net = match parsed.hrp().as_str() {
                mainnet::HRP_SAPLING_PAYMENT_ADDRESS => NetworkType::Main,
                testnet::HRP_SAPLING_PAYMENT_ADDRESS => NetworkType::Test,
                regtest::HRP_SAPLING_PAYMENT_ADDRESS => NetworkType::Regtest,
                // We will not define new Bech32 address encodings.
                _ => {
                    return Err(ParseError::NotZcash);
                }
            };

            let data = parsed.byte_iter().collect::<Vec<_>>();

            return data
                .try_into()
                .map(AddressKind::Sapling)
                .map_err(|_| ParseError::InvalidEncoding)
                .map(|kind| ZcashAddress { net, kind });
        }

        // Try decoding as a TEX or standalone PQ transparent address (Bech32m)
        if let Ok(parsed) = CheckedHrpstring::new::<Bech32m>(s) {
            // If we reached this point, the encoding is found to be valid Bech32m.
            if let Some(net) = pq_transparent::network(&parsed.hrp()) {
                return pq_transparent::decode(s, &parsed)
                    .map(|(scheme, commitment)| ZcashAddress {
                        net,
                        kind: AddressKind::PqTransparent { scheme, commitment },
                    })
                    .ok_or(ParseError::InvalidEncoding);
            }

            let net = match parsed.hrp().as_str() {
                mainnet::HRP_TEX_ADDRESS => NetworkType::Main,
                testnet::HRP_TEX_ADDRESS => NetworkType::Test,
                regtest::HRP_TEX_ADDRESS => NetworkType::Regtest,
                // Not recognized as a Zcash address type
                _ => {
                    return Err(ParseError::NotZcash);
                }
            };

            let data = parsed.byte_iter().collect::<Vec<_>>();

            return data
                .try_into()
                .map(AddressKind::Tex)
                .map_err(|_| ParseError::InvalidEncoding)
                .map(|kind| ZcashAddress { net, kind });
        }

        // The rest use Base58Check.
        if let Ok(decoded) = bs58::decode(s).with_check(None).into_vec()
            && decoded.len() >= 2
        {
            let (prefix, net) = match decoded[..2].try_into().unwrap() {
                prefix @ (mainnet::B58_PUBKEY_ADDRESS_PREFIX
                | mainnet::B58_SCRIPT_ADDRESS_PREFIX
                | mainnet::B58_SPROUT_ADDRESS_PREFIX) => (prefix, NetworkType::Main),
                prefix @ (testnet::B58_PUBKEY_ADDRESS_PREFIX
                | testnet::B58_SCRIPT_ADDRESS_PREFIX
                | testnet::B58_SPROUT_ADDRESS_PREFIX) => (prefix, NetworkType::Test),
                // We will not define new Base58Check address encodings.
                _ => return Err(ParseError::NotZcash),
            };

            return match prefix {
                mainnet::B58_SPROUT_ADDRESS_PREFIX | testnet::B58_SPROUT_ADDRESS_PREFIX => {
                    decoded[2..].try_into().map(AddressKind::Sprout)
                }
                mainnet::B58_PUBKEY_ADDRESS_PREFIX | testnet::B58_PUBKEY_ADDRESS_PREFIX => {
                    decoded[2..].try_into().map(AddressKind::P2pkh)
                }
                mainnet::B58_SCRIPT_ADDRESS_PREFIX | testnet::B58_SCRIPT_ADDRESS_PREFIX => {
                    decoded[2..].try_into().map(AddressKind::P2sh)
                }
                _ => unreachable!(),
            }
            .map_err(|_| ParseError::InvalidEncoding)
            .map(|kind| ZcashAddress { kind, net });
        };

        // If it's not valid Bech32, Bech32m, or Base58Check, it's not a Zcash address.
        Err(ParseError::NotZcash)
    }
}

fn encode_bech32<Ck: Checksum>(hrp: &str, data: &[u8]) -> String {
    bech32::encode::<Ck>(Hrp::parse_unchecked(hrp), data).expect("encoding is short enough")
}

fn encode_b58(prefix: [u8; 2], data: &[u8]) -> String {
    let mut bytes = Vec::with_capacity(2 + data.len());
    bytes.extend_from_slice(&prefix);
    bytes.extend_from_slice(data);
    bs58::encode(bytes).with_check().into_string()
}

impl fmt::Display for ZcashAddress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let encoded = match &self.kind {
            AddressKind::Sprout(data) => encode_b58(self.net.b58_sprout_address_prefix(), data),
            AddressKind::Sapling(data) => {
                encode_bech32::<Bech32>(self.net.hrp_sapling_payment_address(), data)
            }
            AddressKind::Unified(addr) => addr.encode(&self.net),
            AddressKind::P2pkh(data) => encode_b58(self.net.b58_pubkey_address_prefix(), data),
            AddressKind::P2sh(data) => encode_b58(self.net.b58_script_address_prefix(), data),
            AddressKind::Tex(data) => encode_bech32::<Bech32m>(self.net.hrp_tex_address(), data),
            AddressKind::PqTransparent { scheme, commitment } => {
                pq_transparent::encode(self.net.hrp_pq_transparent_address(), *scheme, commitment)
            }
        };
        write!(f, "{encoded}")
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use assert_matches::assert_matches;

    use super::*;
    use crate::kind::unified;
    use zcash_protocol::consensus::NetworkType;

    fn encoding(encoded: &str, decoded: ZcashAddress) {
        assert_eq!(decoded.to_string(), encoded);
        assert_eq!(encoded.parse(), Ok(decoded));
    }

    #[test]
    fn sprout() {
        encoding(
            "zc8E5gYid86n4bo2Usdq1cpr7PpfoJGzttwBHEEgGhGkLUg7SPPVFNB2AkRFXZ7usfphup5426dt1buMmY3fkYeRrQGLa8y",
            ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::Sprout([0; 64]),
            },
        );
        encoding(
            "ztJ1EWLKcGwF2S4NA17pAJVdco8Sdkz4AQPxt1cLTEfNuyNswJJc2BbBqYrsRZsp31xbVZwhF7c7a2L9jsF3p3ZwRWpqqyS",
            ZcashAddress {
                net: NetworkType::Test,
                kind: AddressKind::Sprout([0; 64]),
            },
        );
    }

    #[test]
    fn sapling() {
        encoding(
            "zs1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqpq6d8g",
            ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::Sapling([0; 43]),
            },
        );
        encoding(
            "ztestsapling1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqfhgwqu",
            ZcashAddress {
                net: NetworkType::Test,
                kind: AddressKind::Sapling([0; 43]),
            },
        );
        encoding(
            "zregtestsapling1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqknpr3m",
            ZcashAddress {
                net: NetworkType::Regtest,
                kind: AddressKind::Sapling([0; 43]),
            },
        );
    }

    #[test]
    fn unified() {
        encoding(
            "u1qpatys4zruk99pg59gcscrt7y6akvl9vrhcfyhm9yxvxz7h87q6n8cgrzzpe9zru68uq39uhmlpp5uefxu0su5uqyqfe5zp3tycn0ecl",
            ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::Unified(unified::Address(vec![
                    unified::address::Receiver::Sapling([0; 43]),
                ])),
            },
        );
        encoding(
            "utest10c5kutapazdnf8ztl3pu43nkfsjx89fy3uuff8tsmxm6s86j37pe7uz94z5jhkl49pqe8yz75rlsaygexk6jpaxwx0esjr8wm5ut7d5s",
            ZcashAddress {
                net: NetworkType::Test,
                kind: AddressKind::Unified(unified::Address(vec![
                    unified::address::Receiver::Sapling([0; 43]),
                ])),
            },
        );
        encoding(
            "uregtest15xk7vj4grjkay6mnfl93dhsflc2yeunhxwdh38rul0rq3dfhzzxgm5szjuvtqdha4t4p2q02ks0jgzrhjkrav70z9xlvq0plpcjkd5z3",
            ZcashAddress {
                net: NetworkType::Regtest,
                kind: AddressKind::Unified(unified::Address(vec![
                    unified::address::Receiver::Sapling([0; 43]),
                ])),
            },
        );

        let badencoded = "uinvalid1ck5navqwcng43gvsxwrxsplc22p7uzlcag6qfa0zh09e87efq6rq8wsnv25umqjjravw70rl994n5ueuhza2fghge5gl7zrl2qp6cwmp";
        assert_eq!(
            badencoded.parse::<ZcashAddress>(),
            Err(ParseError::NotZcash)
        );
    }

    #[test]
    fn transparent() {
        encoding(
            "t1Hsc1LR8yKnbbe3twRp88p6vFfC5t7DLbs",
            ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::P2pkh([0; 20]),
            },
        );
        encoding(
            "tm9iMLAuYMzJ6jtFLcA7rzUmfreGuKvr7Ma",
            ZcashAddress {
                net: NetworkType::Test,
                kind: AddressKind::P2pkh([0; 20]),
            },
        );
        encoding(
            "t3JZcvsuaXE6ygokL4XUiZSTrQBUoPYFnXJ",
            ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::P2sh([0; 20]),
            },
        );
        encoding(
            "t26YoyZ1iPgiMEWL4zGUm74eVWfhyDMXzY2",
            ZcashAddress {
                net: NetworkType::Test,
                kind: AddressKind::P2sh([0; 20]),
            },
        );
    }

    #[test]
    fn tex() {
        let p2pkh_str = "t1VmmGiyjVNeCjxDZzg7vZmd99WyzVby9yC";
        let tex_str = "tex1s2rt77ggv6q989lr49rkgzmh5slsksa9khdgte";

        // Transcode P2PKH to TEX
        let p2pkh_zaddr: ZcashAddress = p2pkh_str.parse().unwrap();
        assert_matches!(p2pkh_zaddr.net, NetworkType::Main);
        if let AddressKind::P2pkh(zaddr_data) = p2pkh_zaddr.kind {
            let tex_zaddr = ZcashAddress {
                net: p2pkh_zaddr.net,
                kind: AddressKind::Tex(zaddr_data),
            };

            assert_eq!(tex_zaddr.to_string(), tex_str);
        } else {
            panic!("Decoded address should have been a P2PKH address.");
        }

        // Transcode TEX to P2PKH
        let tex_zaddr: ZcashAddress = tex_str.parse().unwrap();
        assert_matches!(tex_zaddr.net, NetworkType::Main);
        if let AddressKind::Tex(zaddr_data) = tex_zaddr.kind {
            let p2pkh_zaddr = ZcashAddress {
                net: tex_zaddr.net,
                kind: AddressKind::P2pkh(zaddr_data),
            };

            assert_eq!(p2pkh_zaddr.to_string(), p2pkh_str);
        } else {
            panic!("Decoded address should have been a TEX address.");
        }
    }

    #[test]
    fn tex_testnet() {
        let p2pkh_str = "tm9ofD7kHR7AF8MsJomEzLqGcrLCBkD9gDj";
        let tex_str = "textest1qyqszqgpqyqszqgpqyqszqgpqyqszqgpfcjgfy";

        // Transcode P2PKH to TEX
        let p2pkh_zaddr: ZcashAddress = p2pkh_str.parse().unwrap();
        assert_matches!(p2pkh_zaddr.net, NetworkType::Test);
        if let AddressKind::P2pkh(zaddr_data) = p2pkh_zaddr.kind {
            let tex_zaddr = ZcashAddress {
                net: p2pkh_zaddr.net,
                kind: AddressKind::Tex(zaddr_data),
            };

            assert_eq!(tex_zaddr.to_string(), tex_str);
        } else {
            panic!("Decoded address should have been a P2PKH address.");
        }

        // Transcode TEX to P2PKH
        let tex_zaddr: ZcashAddress = tex_str.parse().unwrap();
        assert_matches!(tex_zaddr.net, NetworkType::Test);
        if let AddressKind::Tex(zaddr_data) = tex_zaddr.kind {
            let p2pkh_zaddr = ZcashAddress {
                net: tex_zaddr.net,
                kind: AddressKind::P2pkh(zaddr_data),
            };

            assert_eq!(p2pkh_zaddr.to_string(), p2pkh_str);
        } else {
            panic!("Decoded address should have been a TEX address.");
        }
    }

    #[test]
    fn whitespace() {
        assert_eq!(
            " t1Hsc1LR8yKnbbe3twRp88p6vFfC5t7DLbs".parse(),
            Ok(ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::P2pkh([0; 20])
            }),
        );
        assert_eq!(
            "t1Hsc1LR8yKnbbe3twRp88p6vFfC5t7DLbs ".parse(),
            Ok(ZcashAddress {
                net: NetworkType::Main,
                kind: AddressKind::P2pkh([0; 20])
            }),
        );
        assert_eq!(
            "something t1Hsc1LR8yKnbbe3twRp88p6vFfC5t7DLbs".parse::<ZcashAddress>(),
            Err(ParseError::NotZcash),
        );
    }

    /// The commitment in the shared standalone PQ transparent address vectors.
    const PQ_COMMITMENT: [u8; 32] = {
        let mut commitment = [0; 32];
        let mut i = 0;
        while i < 32 {
            commitment[i] = 0x20 + i as u8;
            i += 1;
        }
        commitment
    };

    /// The shared vectors that Zakura, lightwalletd and ztreamer also pin.
    const PQ_VECTORS: [(NetworkType, &str); 3] = [
        (
            NetworkType::Main,
            "tpq1qpyqsjygeyy5nzw2pf9g4jctfw9ucrzv3nxs6nvdec8yark0pa8clsffmksu",
        ),
        (
            NetworkType::Test,
            "tpqtest1qpyqsjygeyy5nzw2pf9g4jctfw9ucrzv3nxs6nvdec8yark0pa8clssdm66m",
        ),
        (
            NetworkType::Regtest,
            "tpqregtest1qpyqsjygeyy5nzw2pf9g4jctfw9ucrzv3nxs6nvdec8yark0pa8clspp39ym",
        ),
    ];

    fn pq_address(net: NetworkType, commitment: [u8; 32]) -> ZcashAddress {
        ZcashAddress {
            net,
            kind: AddressKind::PqTransparent {
                scheme: unified::PqScheme::Bonsai,
                commitment,
            },
        }
    }

    /// Encodes raw 5-bit `words` under `hrp` with the checksum `Ck`.
    fn bech32_words<Ck: Checksum>(hrp: &str, words: &[u8]) -> String {
        use bech32::{Fe32, Fe32IterExt};

        words
            .iter()
            .map(|word| Fe32::try_from(*word).unwrap())
            .with_checksum::<Ck>(&Hrp::parse_unchecked(hrp))
            .chars()
            .collect()
    }

    /// The data words of the shared vector: format 0, scheme 1, then the commitment.
    fn pq_vector_words() -> Vec<u8> {
        use bech32::ByteIterExt;

        [0, 1]
            .into_iter()
            .chain(
                PQ_COMMITMENT
                    .into_iter()
                    .bytes_to_fes()
                    .map(|fe| fe.to_u8()),
            )
            .collect()
    }

    #[test]
    fn pq_transparent() {
        for (net, encoded) in PQ_VECTORS {
            encoding(encoded, pq_address(net, PQ_COMMITMENT));
            assert_eq!(encoded.split_once('1').unwrap().1.len(), 60);
            assert_eq!(
                bech32_words::<Bech32m>(net.hrp_pq_transparent_address(), &pq_vector_words()),
                encoded
            );
        }
    }

    #[test]
    fn pq_transparent_case() {
        for (net, encoded) in PQ_VECTORS {
            // An all-uppercase address parses, and encodes back in lowercase.
            let upper = encoded.to_uppercase();
            let parsed: ZcashAddress = upper.parse().unwrap();
            assert_eq!(parsed, pq_address(net, PQ_COMMITMENT));
            assert_eq!(parsed.to_string(), encoded);

            // A mixed-case address does not.
            let mixed = format!("{}{}", &upper[..1], &encoded[1..]);
            assert!(mixed.parse::<ZcashAddress>().is_err());
        }
    }

    #[test]
    fn pq_transparent_rejects_malformed() {
        let words = pq_vector_words();

        // The layout before format and scheme became raw words: both packed as bytes.
        assert!(
            "tpq1qqqjqgfzyvjz2f389q5j52ev95hz7vp3xgengdfkxuurjw3m8s7nu0c56lcwg"
                .parse::<ZcashAddress>()
                .is_err()
        );

        // A plain Bech32 checksum.
        assert_eq!(
            bech32_words::<Bech32>("tpq", &words).parse::<ZcashAddress>(),
            Err(ParseError::NotZcash),
        );

        // A Bech32m string whose human-readable part is not a PQ transparent address's.
        assert_eq!(
            bech32_words::<Bech32m>("tpqfoo", &words).parse::<ZcashAddress>(),
            Err(ParseError::NotZcash),
        );

        // Too few and too many data words. The longest string is also past the 90-character
        // limit.
        for len in [words.len() - 1, words.len() + 1, 90] {
            let resized: Vec<u8> = words.iter().copied().cycle().take(len).collect();
            assert_eq!(
                bech32_words::<Bech32m>("tpq", &resized).parse::<ZcashAddress>(),
                Err(ParseError::InvalidEncoding),
                "{len} data words",
            );
        }

        // A non-zero padding bit.
        let mut padded = words.clone();
        *padded.last_mut().unwrap() |= 1;
        assert_eq!(
            bech32_words::<Bech32m>("tpq", &padded).parse::<ZcashAddress>(),
            Err(ParseError::InvalidEncoding),
        );

        // Format and scheme pairs that name no scheme.
        for (format, scheme) in [(0, 0), (0, 2), (1, 1), (31, 31)] {
            let mut header = words.clone();
            header[..2].copy_from_slice(&[format, scheme]);
            assert_eq!(
                bech32_words::<Bech32m>("tpq", &header).parse::<ZcashAddress>(),
                Err(ParseError::InvalidEncoding),
                "format {format}, scheme {scheme}",
            );
        }
    }

    #[test]
    fn pq_transparent_receives_transparent_only() {
        use zcash_protocol::PoolType;

        let addr = pq_address(NetworkType::Main, PQ_COMMITMENT);
        assert!(addr.can_receive_as(PoolType::TRANSPARENT));
        assert!(!addr.can_receive_as(PoolType::SAPLING));
        assert!(!addr.can_receive_as(PoolType::ORCHARD));
        assert!(!addr.can_receive_memo());
        assert!(addr.is_transparent_only());
    }

    #[test]
    fn pq_transparent_network() {
        use crate::{ConversionError, TryFromAddress};

        #[derive(Debug, PartialEq)]
        struct Pq(unified::PqScheme, [u8; 32]);

        impl TryFromAddress for Pq {
            type Error = ();

            fn try_from_pq_transparent(
                _net: NetworkType,
                scheme: unified::PqScheme,
                commitment: [u8; 32],
            ) -> Result<Self, ConversionError<Self::Error>> {
                Ok(Pq(scheme, commitment))
            }
        }

        let expected = Pq(unified::PqScheme::Bonsai, PQ_COMMITMENT);
        for (net, _) in PQ_VECTORS {
            let addr = pq_address(net, PQ_COMMITMENT);
            assert_eq!(addr.clone().convert::<Pq>().unwrap(), expected);
            assert_eq!(addr.convert_if_network::<Pq>(net).unwrap(), expected);
        }

        // Testnet and Regtest have distinct human-readable parts, so unlike the Base58Check
        // transparent addresses, a Testnet address is not a Regtest one.
        assert_matches!(
            pq_address(NetworkType::Test, PQ_COMMITMENT)
                .convert_if_network::<Pq>(NetworkType::Regtest),
            Err(ConversionError::IncorrectNetwork { .. })
        );

        // A converter sees the same scheme and commitment.
        struct PqConverter;
        impl crate::Converter<Pq> for PqConverter {
            type Error = ();

            fn convert_pq_transparent(
                &self,
                net: NetworkType,
                scheme: unified::PqScheme,
                commitment: [u8; 32],
            ) -> Result<Pq, ConversionError<Self::Error>> {
                Pq::try_from_pq_transparent(net, scheme, commitment)
            }
        }
        assert_eq!(
            pq_address(NetworkType::Main, PQ_COMMITMENT)
                .convert_with(PqConverter)
                .unwrap(),
            expected
        );

        // A type that does not convert PQ transparent addresses reports them as unsupported.
        #[derive(Debug)]
        struct NoPq;
        impl TryFromAddress for NoPq {
            type Error = ();
        }
        assert_matches!(
            pq_address(NetworkType::Main, PQ_COMMITMENT).convert::<NoPq>(),
            Err(ConversionError::Unsupported(_))
        );
    }

    #[test]
    fn pq_transparent_from_unified_receiver() {
        use crate::{ToAddress, unified::Container};

        // The `orchard_and_pq_bonsai` vector from `unified::pq_test_vectors`.
        let ua: ZcashAddress = "u16ashwgec6whvt45fhmwnwq8jazvjd8d3253wz0e4p8kd7f62fat5uam27c7f4quth6nqhwpdpyvckxayavv8yt9cffp7vv728py9efv254m0erlvu79rmx35dl9vx6fsdptf45afxvxlx834uwrjuwgg37nl0z"
            .parse()
            .unwrap();
        let AddressKind::Unified(ref unified) = ua.kind else {
            panic!("the vector is a unified address");
        };
        let receiver = unified
            .items()
            .into_iter()
            .find(|r| matches!(r, unified::Receiver::PqTransparent { .. }))
            .unwrap();
        let unified::Receiver::PqTransparent { scheme, commitment } = receiver else {
            unreachable!()
        };

        // The receiver's scheme and commitment make the standalone address.
        let standalone = ZcashAddress::from_pq_transparent(ua.net, scheme, commitment);
        assert!(standalone.matches_receiver(&receiver));
        assert!(ua.matches_receiver(&receiver));

        // The standalone address round-trips through its string.
        assert_eq!(standalone.to_string().parse(), Ok(standalone.clone()));

        // It does not match a receiver with another commitment, or a legacy one.
        let mut other = commitment;
        other[0] ^= 1;
        assert!(
            !standalone.matches_receiver(&unified::Receiver::PqTransparent {
                scheme,
                commitment: other,
            })
        );
        assert!(!standalone.matches_receiver(&unified::Receiver::P2pkh([0; 20])));
    }

    #[test]
    fn pq_scheme_header() {
        let scheme = unified::PqScheme::Bonsai;
        assert_eq!((scheme.format(), scheme.scheme()), (0, 1));
        assert_eq!(
            unified::PqScheme::from_header(scheme.format(), scheme.scheme()),
            Some(scheme)
        );
    }
}
