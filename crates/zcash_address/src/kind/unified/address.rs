use alloc::vec::Vec;
use core::convert::TryInto;

use zcash_protocol::PoolType;

use super::{DataTypecode, ParseError, PqScheme, Uitem, private::SealedItem};
use crate::{constants, unified::Revision};

/// The set of known Receivers for Unified Addresses.
///
/// Defined in [ZIP 316](https://zips.z.cash/zip-0316).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Receiver {
    Orchard([u8; 43]),
    Sapling([u8; 43]),
    P2pkh([u8; 20]),
    P2sh([u8; 20]),
    /// A post-quantum transparent receiver: the commitment that the output paying it carries.
    ///
    /// A sender writes the scheme's literal format and scheme bytes (`00 01` for Bonsai,
    /// `00 02` for hybrid Bonsai + Schnorr) followed by the 32-byte commitment unchanged into
    /// the serialized post-quantum output
    /// (`value[8, little-endian] | format | scheme | commitment[32]`). What the commitment
    /// covers is a spending script that stays off chain until the spend, so nothing here says
    /// what it commits to.
    PqTransparent {
        /// The signature scheme that may spend the output, which also fixes the commitment's
        /// length.
        scheme: PqScheme,
        /// The commitment the output carries.
        commitment: [u8; 32],
    },
    Unknown {
        typecode: u32,
        data: Vec<u8>,
    },
}

impl SealedItem for Receiver {
    fn parse(typecode: DataTypecode, addr: &[u8]) -> Result<Self, ParseError> {
        match typecode {
            DataTypecode::P2pkh => addr.try_into().map(Receiver::P2pkh),
            DataTypecode::P2sh => addr.try_into().map(Receiver::P2sh),
            DataTypecode::Sapling => addr.try_into().map(Receiver::Sapling),
            DataTypecode::Orchard => addr.try_into().map(Receiver::Orchard),
            // The array conversion is the length check: a commitment of any other length is
            // not a receiver for this scheme.
            DataTypecode::PqTransparent(scheme) => addr
                .try_into()
                .map(|commitment| Receiver::PqTransparent { scheme, commitment }),
            // Preserve unknown typecodes for forward compatibility.
            DataTypecode::Unknown(tc) => Ok(Receiver::Unknown {
                typecode: tc,
                data: addr.to_vec(),
            }),
        }
        .map_err(|e| {
            ParseError::InvalidEncoding(format!(
                "Invalid address for typecode {}: {e}",
                u32::from(typecode)
            ))
        })
    }

    fn typecode(&self) -> DataTypecode {
        match self {
            Receiver::P2pkh(_) => DataTypecode::P2pkh,
            Receiver::P2sh(_) => DataTypecode::P2sh,
            Receiver::Sapling(_) => DataTypecode::Sapling,
            Receiver::Orchard(_) => DataTypecode::Orchard,
            Receiver::PqTransparent { scheme, .. } => DataTypecode::PqTransparent(*scheme),
            Receiver::Unknown { typecode, .. } => DataTypecode::Unknown(*typecode),
        }
    }

    fn data(&self) -> &[u8] {
        match self {
            Receiver::P2pkh(data) => data,
            Receiver::P2sh(data) => data,
            Receiver::Sapling(data) => data,
            Receiver::Orchard(data) => data,
            Receiver::PqTransparent { commitment, .. } => commitment,
            Receiver::Unknown { data, .. } => data,
        }
    }
}

/// A Unified Address.
///
/// # Examples
///
/// ```
/// # use core::convert::Infallible;
/// # use zcash_protocol::consensus::NetworkType;
/// use zcash_address::{
///     unified::{self, Container, Encoding},
///     ConversionError, TryFromAddress, ZcashAddress,
/// };
///
/// # #[cfg(not(feature = "std"))]
/// # fn main() {}
/// # #[cfg(feature = "std")]
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// # let address_from_user = || "u1pg2aaph7jp8rpf6yhsza25722sg5fcn3vaca6ze27hqjw7jvvhhuxkpcg0ge9xh6drsgdkda8qjq5chpehkcpxf87rnjryjqwymdheptpvnljqqrjqzjwkc2ma6hcq666kgwfytxwac8eyex6ndgr6ezte66706e3vaqrd25dzvzkc69kw0jgywtd0cmq52q5lkw6uh7hyvzjse8ksx";
/// let example_ua: &str = address_from_user();
///
/// // We can parse this directly as a `unified::Address`:
/// let (network, _revision, ua) = unified::Address::decode(example_ua)?;
///
/// // Or we can parse via `ZcashAddress` (which you should do):
/// struct MyUnifiedAddress(unified::Address);
/// impl TryFromAddress for MyUnifiedAddress {
///     // In this example we aren't checking the validity of the
///     // inner Unified Address, but your code should do so!
///     type Error = Infallible;
///
///     fn try_from_unified(
///         _net: NetworkType,
///         ua: unified::Address
///     ) -> Result<Self, ConversionError<Self::Error>> {
///         Ok(MyUnifiedAddress(ua))
///     }
/// }
/// let addr: ZcashAddress = example_ua.parse()?;
/// let parsed = addr.convert_if_network::<MyUnifiedAddress>(network)?;
/// assert_eq!(parsed.0, ua);
///
/// // We can obtain the receivers for the UA in preference order
/// // (the order in which wallets should prefer to use them):
/// let receivers: Vec<unified::Receiver> = ua.items();
///
/// // And we can create the UA from a list of receivers:
/// let new_ua = unified::Address::try_from_items(
///     unified::Revision::R0,
///     receivers.into_iter().map(unified::Uitem::Data).collect(),
/// )?;
/// assert_eq!(new_ua, ua);
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Address {
    pub(crate) revision: Revision,
    pub(crate) items: Vec<Uitem<Receiver>>,
}

impl Address {
    /// Returns whether this address has the ability to receive transfers of the given pool type.
    pub fn has_receiver_of_type(&self, pool_type: PoolType) -> bool {
        self.items.iter().any(|item| match item {
            Uitem::Data(Receiver::Orchard(_)) => pool_type == PoolType::ORCHARD,
            Uitem::Data(Receiver::Sapling(_)) => pool_type == PoolType::SAPLING,
            Uitem::Data(
                Receiver::P2pkh(_) | Receiver::P2sh(_) | Receiver::PqTransparent { .. },
            ) => pool_type == PoolType::TRANSPARENT,
            Uitem::Data(Receiver::Unknown { .. }) => false,
            Uitem::Metadata(_) => false,
        })
    }

    /// Returns whether this address contains the given receiver.
    pub fn contains_receiver(&self, receiver: &Receiver) -> bool {
        self.items.iter().any(|item| match item {
            Uitem::Data(r) => r == receiver,
            Uitem::Metadata(_) => false,
        })
    }

    /// Returns whether this address can receive a memo.
    pub fn can_receive_memo(&self) -> bool {
        self.items.iter().any(|item| {
            matches!(
                item,
                Uitem::Data(Receiver::Sapling(_)) | Uitem::Data(Receiver::Orchard(_))
            )
        })
    }
}

impl super::private::SealedContainer for Address {
    const MAINNET: &'static str = constants::mainnet::HRP_UNIFIED_ADDRESS;
    const TESTNET: &'static str = constants::testnet::HRP_UNIFIED_ADDRESS;
    const REGTEST: &'static str = constants::regtest::HRP_UNIFIED_ADDRESS;

    const MAINNET_R2: &'static str = constants::mainnet::HRP_UNIFIED_ADDRESS_R2;
    const TESTNET_R2: &'static str = constants::testnet::HRP_UNIFIED_ADDRESS_R2;
    const REGTEST_R2: &'static str = constants::regtest::HRP_UNIFIED_ADDRESS_R2;

    const MAINNET_R2_TI: &'static str = constants::mainnet::HRP_UNIFIED_ADDRESS_R2_TI;
    const TESTNET_R2_TI: &'static str = constants::testnet::HRP_UNIFIED_ADDRESS_R2_TI;
    const REGTEST_R2_TI: &'static str = constants::regtest::HRP_UNIFIED_ADDRESS_R2_TI;

    const IS_ADDRESS: bool = true;

    fn from_inner(revision: Revision, items: Vec<Uitem<Receiver>>) -> Self {
        Self { revision, items }
    }
}

impl super::Encoding for Address {}
impl super::Container for Address {
    type Item = Receiver;

    fn revision(&self) -> Revision {
        self.revision
    }

    fn items_as_parsed(&self) -> &[Uitem<Receiver>] {
        &self.items
    }
}

#[cfg(any(test, feature = "test-dependencies"))]
pub mod testing {
    use alloc::collections::BTreeSet;
    use alloc::vec::Vec;

    use crate::unified::Revision;
    use proptest::{
        array::{uniform11, uniform20, uniform32},
        collection::vec,
        prelude::*,
        sample::select,
        strategy::Strategy,
    };

    use super::{Address, Receiver};
    use crate::unified::{DataTypecode, MetadataItem, PqScheme, Uitem};

    prop_compose! {
        fn uniform43()(a in uniform11(0u8..), b in uniform32(0u8..)) -> [u8; 43] {
            let mut c = [0; 43];
            c[..11].copy_from_slice(&a);
            c[11..].copy_from_slice(&b);
            c
        }
    }

    /// A strategy to generate an arbitrary transparent data typecode.
    pub fn arb_transparent_typecode() -> impl Strategy<Value = DataTypecode> {
        select(vec![DataTypecode::P2pkh, DataTypecode::P2sh])
    }

    /// A strategy to generate an arbitrary PQ transparent data typecode.
    pub fn arb_pq_typecode() -> impl Strategy<Value = DataTypecode> {
        select(vec![
            DataTypecode::PqTransparent(PqScheme::Bonsai),
            DataTypecode::PqTransparent(PqScheme::BonsaiSchnorr),
        ])
    }

    /// A strategy to generate an arbitrary shielded (Sapling, Orchard, or unknown) data
    /// typecode.
    ///
    /// The unknown arm must exclude the PQ typecodes: a `DataTypecode::Unknown` holding one of
    /// them parses back as `DataTypecode::PqTransparent`, which would fail an encoding round-trip
    /// rather than exercise one.
    pub fn arb_shielded_typecode() -> impl Strategy<Value = DataTypecode> {
        prop_oneof![
            Just(DataTypecode::Sapling),
            Just(DataTypecode::Orchard),
            ((<u32>::from(DataTypecode::Orchard) + 1)..0xC0u32)
                .prop_filter("PQ typecodes are known", |typecode| {
                    PqScheme::from_typecode(*typecode).is_none()
                })
                .prop_map(DataTypecode::Unknown)
        ]
    }

    /// A strategy to generate an arbitrary valid set of R0 data typecodes.
    ///
    /// A Bonsai-bearing address may contain only Bonsai and an Orchard-protocol receiver;
    /// addresses without Bonsai may combine at most one of P2PKH/P2SH with any shielded or
    /// unknown receivers.
    pub fn arb_typecodes() -> impl Strategy<Value = BTreeSet<DataTypecode>> {
        prop_oneof![
            3 => prop::option::of(arb_transparent_typecode()).prop_flat_map(|transparent| {
                prop::collection::hash_set(arb_shielded_typecode(), 1..4)
                    .prop_map(move |xs| xs.into_iter().chain(transparent).collect())
            }),
            1 => arb_pq_typecode().prop_map(|pq| {
                [DataTypecode::Orchard, pq].into_iter().collect()
            }),
        ]
    }

    /// Generates an arbitrary sequence of Unified address items containing receivers
    /// corresponding to the provided set of typecodes, in canonical encoding order. The
    /// receivers of this address are likely to not represent valid protocol receivers,
    /// and should only be used for testing parsing and/or encoding functions that do not
    /// concern themselves with the validity of the underlying receivers.
    pub fn arb_unified_address_for_typecodes(
        typecodes: BTreeSet<DataTypecode>,
    ) -> impl Strategy<Value = Vec<Uitem<Receiver>>> {
        typecodes
            .into_iter()
            .map(|tc| match tc {
                DataTypecode::P2pkh => uniform20(0u8..).prop_map(Receiver::P2pkh).boxed(),
                DataTypecode::P2sh => uniform20(0u8..).prop_map(Receiver::P2sh).boxed(),
                DataTypecode::Sapling => uniform43().prop_map(Receiver::Sapling).boxed(),
                DataTypecode::Orchard => uniform43().prop_map(Receiver::Orchard).boxed(),
                DataTypecode::PqTransparent(scheme) => uniform32(0u8..)
                    .prop_map(move |commitment| Receiver::PqTransparent { scheme, commitment })
                    .boxed(),
                DataTypecode::Unknown(typecode) => vec(any::<u8>(), 32..256)
                    .prop_map(move |data| Receiver::Unknown { typecode, data })
                    .boxed(),
            })
            .map(|s| s.prop_map(Uitem::Data))
            .collect::<Vec<_>>()
    }

    /// Generates an arbitrary R0 Unified address (shielded with optional transparent).
    pub fn arb_unified_address() -> impl Strategy<Value = Address> {
        arb_typecodes()
            .prop_flat_map(arb_unified_address_for_typecodes)
            .prop_map(|items| Address {
                revision: Revision::R0,
                items,
            })
    }

    /// Generates an arbitrary set of metadata items.
    pub fn arb_metadata_items() -> impl Strategy<Value = Vec<Uitem<Receiver>>> {
        (
            prop::option::of(
                any::<u32>().prop_map(|h| Uitem::Metadata(MetadataItem::ExpiryHeight(h))),
            ),
            prop::option::of(
                any::<u64>().prop_map(|t| Uitem::Metadata(MetadataItem::ExpiryTime(t))),
            ),
        )
            .prop_map(|(h, t)| h.into_iter().chain(t).collect())
    }

    /// A strategy to generate a known shielded typecode (Sapling or Orchard only).
    /// Unlike `arb_shielded_typecode`, this excludes unknown typecodes which are not
    /// recognized as shielded for `zu` address validation.
    pub fn arb_known_shielded_typecode() -> impl Strategy<Value = DataTypecode> {
        select(vec![DataTypecode::Sapling, DataTypecode::Orchard])
    }

    /// Generates an arbitrary R2 shielded-only (`zu`) Unified address: at least one known
    /// shielded receiver (Sapling or Orchard), no transparent receivers, with optional metadata.
    pub fn arb_r2_shielded_address() -> impl Strategy<Value = Address> {
        (
            prop::collection::btree_set(arb_known_shielded_typecode(), 1..2),
            arb_metadata_items(),
        )
            .prop_flat_map(|(shielded_tcs, metadata)| {
                arb_unified_address_for_typecodes(shielded_tcs).prop_map(move |mut items| {
                    items.extend(metadata.clone());
                    Address {
                        revision: Revision::R2,
                        items,
                    }
                })
            })
    }

    /// Generates an arbitrary R2 transparent-including (`tu`) Unified address: at least one
    /// shielded receiver plus a transparent receiver, with optional metadata.
    pub fn arb_r2_transparent_including_address() -> impl Strategy<Value = Address> {
        (
            prop::collection::hash_set(arb_shielded_typecode(), 1..3),
            arb_transparent_typecode(),
            arb_metadata_items(),
        )
            .prop_flat_map(|(shielded_tcs, transparent_tc, metadata)| {
                let typecodes: BTreeSet<DataTypecode> = shielded_tcs
                    .into_iter()
                    .chain(Some(transparent_tc))
                    .collect();
                arb_unified_address_for_typecodes(typecodes).prop_map(move |mut items| {
                    items.extend(metadata.clone());
                    Address {
                        revision: Revision::R2,
                        items,
                    }
                })
            })
    }
}

#[cfg(feature = "test-dependencies")]
pub mod test_vectors;

#[cfg(test)]
mod tests {
    use alloc::borrow::ToOwned;
    use alloc::vec::Vec;

    use crate::unified::Revision;
    use assert_matches::assert_matches;
    use zcash_protocol::consensus::NetworkType;
    use zcash_protocol::encoding::MAX_COMPACT_SIZE;

    use crate::{
        kind::unified::{
            Container, Encoding, MetadataItem, Uitem,
            private::{SealedContainer, SealedItem},
        },
        unified::address::testing::{
            arb_r2_shielded_address, arb_r2_transparent_including_address, arb_unified_address,
        },
    };

    use proptest::{prelude::*, sample::select};

    use zcash_protocol::PoolType;

    use super::{Address, ParseError, Receiver};
    use crate::unified::{DataTypecode, PqScheme, Typecode};

    proptest! {
        #[test]
        fn ua_roundtrip(
            network in select(vec![NetworkType::Main, NetworkType::Test, NetworkType::Regtest]),
            ua in arb_unified_address(),
        ) {
            let encoded = ua.encode(&network);
            let decoded = Address::decode(&encoded);
            let decoded = decoded.map(|(net, _rev, addr)| (net, addr));
            prop_assert_eq!(&decoded, &Ok((network, ua)));
            let reencoded = decoded.unwrap().1.encode(&network);
            prop_assert_eq!(reencoded, encoded);
        }

        #[test]
        fn r2_shielded_ua_roundtrip(
            network in select(vec![NetworkType::Main, NetworkType::Test, NetworkType::Regtest]),
            ua in arb_r2_shielded_address(),
        ) {
            let encoded = ua.encode(&network);
            let decoded = Address::decode(&encoded);
            let decoded = decoded.map(|(net, _rev, addr)| (net, addr));
            prop_assert_eq!(&decoded, &Ok((network, ua)));
            let reencoded = decoded.unwrap().1.encode(&network);
            prop_assert_eq!(reencoded, encoded);
        }

        #[test]
        fn r2_transparent_including_ua_roundtrip(
            network in select(vec![NetworkType::Main, NetworkType::Test, NetworkType::Regtest]),
            ua in arb_r2_transparent_including_address(),
        ) {
            let encoded = ua.encode(&network);
            let decoded = Address::decode(&encoded);
            let decoded = decoded.map(|(net, _rev, addr)| (net, addr));
            prop_assert_eq!(&decoded, &Ok((network, ua)));
            let reencoded = decoded.unwrap().1.encode(&network);
            prop_assert_eq!(reencoded, encoded);
        }
    }

    #[test]
    fn padding() {
        // The test cases below use `Address { revision: R0, items: vec![Uitem::Data(Receiver::Orchard([1; 43]))] }` as base.
        let _ua = Address {
            revision: Revision::R0,
            items: vec![Uitem::Data(Receiver::Orchard([1; 43]))],
        };

        // Invalid padding ([0xff; 16] instead of [0x75, 0x00, 0x00, 0x00...])
        let invalid_padding = [
            0xe6, 0x59, 0xd1, 0xed, 0xf7, 0x4b, 0xe3, 0x5e, 0x5a, 0x54, 0x0e, 0x41, 0x5d, 0x2f,
            0x0c, 0x0d, 0x33, 0x42, 0xbd, 0xbe, 0x9f, 0x82, 0x62, 0x01, 0xc1, 0x1b, 0xd4, 0x1e,
            0x42, 0x47, 0x86, 0x23, 0x05, 0x4b, 0x98, 0xd7, 0x76, 0x86, 0xa5, 0xe3, 0x1b, 0xd3,
            0x03, 0xca, 0x24, 0x44, 0x8e, 0x72, 0xc1, 0x4a, 0xc6, 0xbf, 0x3f, 0x2b, 0xce, 0xa7,
            0x7b, 0x28, 0x69, 0xc9, 0x84,
        ];
        assert_eq!(
            Address::parse_internal(Address::MAINNET, &invalid_padding[..], Revision::R0),
            Err(ParseError::InvalidEncoding(
                "Invalid padding bytes".to_owned()
            ))
        );

        // Short padding (padded to 15 bytes instead of 16)
        let truncated_padding = [
            0x9a, 0x56, 0x12, 0xa3, 0x43, 0x45, 0xe0, 0x82, 0x6c, 0xac, 0x24, 0x8b, 0x3b, 0x45,
            0x72, 0x9a, 0x53, 0xd5, 0xf8, 0xda, 0xec, 0x07, 0x7c, 0xba, 0x9f, 0xa8, 0xd2, 0x97,
            0x5b, 0xda, 0x73, 0x1b, 0xd2, 0xd1, 0x32, 0x6b, 0x7b, 0x36, 0xdd, 0x57, 0x84, 0x2a,
            0xa0, 0x21, 0x23, 0x89, 0x73, 0x85, 0xe1, 0x4b, 0x3e, 0x95, 0xb7, 0xd4, 0x67, 0xbc,
            0x4b, 0x31, 0xee, 0x5a,
        ];
        assert_eq!(
            Address::parse_internal(Address::MAINNET, &truncated_padding[..], Revision::R0),
            Err(ParseError::InvalidEncoding(
                "Invalid padding bytes".to_owned()
            ))
        );
    }

    #[test]
    fn truncated() {
        // - Missing the last data byte of the Sapling receiver.
        let truncated_sapling_data = [
            0xaa, 0xb0, 0x6e, 0x7b, 0x26, 0x7a, 0x22, 0x17, 0x39, 0xfa, 0x07, 0x69, 0xe9, 0x32,
            0x2b, 0xac, 0x8c, 0x9e, 0x5e, 0x8a, 0xd9, 0x24, 0x06, 0x5a, 0x13, 0x79, 0x3a, 0x8d,
            0xb4, 0x52, 0xfa, 0x18, 0x4e, 0x33, 0x4d, 0x8c, 0x17, 0x77, 0x4d, 0x63, 0x69, 0x34,
            0x22, 0x70, 0x3a, 0xea, 0x30, 0x82, 0x5a, 0x6b, 0x37, 0xd1, 0x0d, 0xbe, 0x20, 0xab,
            0x82, 0x86, 0x98, 0x34, 0x6a, 0xd8, 0x45, 0x40, 0xd0, 0x25, 0x60, 0xbf, 0x1e, 0xb6,
            0xeb, 0x06, 0x85, 0x70, 0x4c, 0x42, 0xbc, 0x19, 0x14, 0xef, 0x7a, 0x05, 0xa0, 0x71,
            0xb2, 0x63, 0x80, 0xbb, 0xdc, 0x12, 0x08, 0x48, 0x28, 0x8f, 0x1c, 0x9e, 0xc3, 0x42,
            0xc6, 0x5e, 0x68, 0xa2, 0x78, 0x6c, 0x9e,
        ];
        assert_matches!(
            Address::parse_internal(Address::MAINNET, &truncated_sapling_data[..], Revision::R0),
            Err(ParseError::InvalidEncoding(_))
        );

        // - Truncated after the typecode of the Sapling receiver.
        let truncated_after_sapling_typecode = [
            0x87, 0x7a, 0xdf, 0x79, 0x6b, 0xe3, 0xb3, 0x40, 0xef, 0xe4, 0x5d, 0xc2, 0x91, 0xa2,
            0x81, 0xfc, 0x7d, 0x76, 0xbb, 0xb0, 0x58, 0x98, 0x53, 0x59, 0xd3, 0x3f, 0xbc, 0x4b,
            0x86, 0x59, 0x66, 0x62, 0x75, 0x92, 0xba, 0xcc, 0x31, 0x1e, 0x60, 0x02, 0x3b, 0xd8,
            0x4c, 0xdf, 0x36, 0xa1, 0xac, 0x82, 0x57, 0xed, 0x0c, 0x98, 0x49, 0x8f, 0x49, 0x7e,
            0xe6, 0x70, 0x36, 0x5b, 0x7b, 0x9e,
        ];
        assert_matches!(
            Address::parse_internal(
                Address::MAINNET,
                &truncated_after_sapling_typecode[..],
                Revision::R0
            ),
            Err(ParseError::InvalidEncoding(_))
        );
    }

    #[test]
    fn duplicate_typecode() {
        let ua = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::Sapling([1; 43])),
                Uitem::Data(Receiver::Sapling([2; 43])),
            ],
        };
        let encoded = ua.to_jumbled_bytes(Address::MAINNET);
        assert_eq!(
            Address::parse_internal(Address::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::DuplicateTypecode(Typecode::Data(
                super::super::DataTypecode::Sapling
            )))
        );
    }

    #[test]
    fn p2pkh_and_p2sh() {
        let ua = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::P2pkh([0; 20])),
                Uitem::Data(Receiver::P2sh([0; 20])),
            ],
        };
        let encoded = ua.to_jumbled_bytes(Address::MAINNET);
        assert_eq!(
            Address::parse_internal(Address::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::BothP2phkAndP2sh)
        );
    }

    #[test]
    fn addresses_out_of_order() {
        let ua = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::Sapling([0; 43])),
                Uitem::Data(Receiver::P2pkh([0; 20])),
            ],
        };
        let encoded = ua.to_jumbled_bytes(Address::MAINNET);
        assert_eq!(
            Address::parse_internal(Address::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::InvalidTypecodeOrder)
        );
    }

    #[test]
    fn only_transparent() {
        // Encoding of `Address { items: vec![Uitem::Data(Receiver::P2pkh([0; 20]))] }`.
        let encoded = [
            0xf0, 0x9e, 0x9d, 0x6e, 0xf5, 0xa6, 0xac, 0x16, 0x50, 0xf0, 0xdb, 0xe1, 0x2c, 0xa5,
            0x36, 0x22, 0xa2, 0x04, 0x89, 0x86, 0xe9, 0x6a, 0x9b, 0xf3, 0xff, 0x6d, 0x2f, 0xe6,
            0xea, 0xdb, 0xc5, 0x20, 0x62, 0xf9, 0x6f, 0xa9, 0x86, 0xcc,
        ];

        assert_matches!(
            Address::parse_internal(Address::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::InvalidEncoding(_))
        );
    }

    /// Wraps receivers as the data items of a container.
    fn data_items(receivers: &[Receiver]) -> Vec<Uitem<Receiver>> {
        receivers.iter().cloned().map(Uitem::Data).collect()
    }

    /// Parses one receiver from its typecode and data, as a decoder does.
    fn parse_receiver(typecode: u32, data: &[u8]) -> Result<Receiver, ParseError> {
        match Typecode::try_from(typecode)? {
            Typecode::Data(typecode) => Receiver::parse(typecode, data),
            Typecode::Metadata(_) => panic!("{typecode:#x} is a metadata typecode"),
        }
    }

    #[test]
    fn pq_only_address_is_rejected() {
        // A PQ receiver is transparent, so an address offering nothing else is a
        // transparent-only address, which Revision 0 rejects.
        let pq = Receiver::PqTransparent {
            scheme: PqScheme::Bonsai,
            commitment: [1; 32],
        };
        assert_matches!(
            Address::try_from_items(Revision::R0, data_items(core::slice::from_ref(&pq))),
            Err(ParseError::OnlyTransparent)
        );

        let encoded = Address {
            revision: Revision::R0,
            items: data_items(&[pq]),
        }
        .to_jumbled_bytes(Address::MAINNET);
        assert_matches!(
            Address::parse_internal(Address::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::OnlyTransparent)
        );
    }

    #[test]
    fn bonsai_companion_rule_enforced_on_construction_and_decoding() {
        let bonsai = Receiver::PqTransparent {
            scheme: PqScheme::Bonsai,
            commitment: [2; 32],
        };
        let hybrid = Receiver::PqTransparent {
            scheme: PqScheme::BonsaiSchnorr,
            commitment: [8; 32],
        };
        let orchard = Receiver::Orchard([3; 43]);
        let sapling = Receiver::Sapling([4; 43]);
        let p2pkh = Receiver::P2pkh([5; 20]);
        let p2sh = Receiver::P2sh([6; 20]);
        let unknown = Receiver::Unknown {
            typecode: 0x06,
            data: vec![7; 32],
        };

        // Wallets without Orchard support retain its receiver bytes as an opaque item.
        let opaque_orchard = Receiver::Unknown {
            typecode: 3,
            data: vec![3; 43],
        };
        let mixed =
            Address::try_from_items(Revision::R2, data_items(&[bonsai.clone(), opaque_orchard]))
                .unwrap();
        assert_eq!(
            Address::decode(&mixed.encode(&NetworkType::Main))
                .unwrap()
                .2,
            mixed
        );
        let opaque_bonsai = Receiver::Unknown {
            typecode: 4,
            data: vec![2; 32],
        };
        assert_eq!(
            Address::try_from_items(Revision::R2, data_items(&[opaque_bonsai, sapling.clone()])),
            Err(ParseError::InvalidBonsaiCompanion(DataTypecode::Sapling))
        );
        let opaque_hybrid = Receiver::Unknown {
            typecode: 5,
            data: vec![8; 32],
        };
        assert_eq!(
            Address::try_from_items(Revision::R2, data_items(&[bonsai.clone(), opaque_hybrid])),
            Err(ParseError::InvalidBonsaiCompanion(
                DataTypecode::PqTransparent(PqScheme::BonsaiSchnorr)
            ))
        );

        assert_matches!(
            Address::try_from_items(
                Revision::R2,
                vec![
                    Uitem::Data(bonsai.clone()),
                    Uitem::Metadata(MetadataItem::Unknown {
                        typecode: 2,
                        data: vec![4; 43]
                    })
                ]
            ),
            Err(ParseError::InvalidEncoding(_))
        );

        // Allowed Bonsai-bearing addresses: Bonsai alone (R2 `tu`) and Bonsai + Orchard.
        let bonsai_only =
            Address::try_from_items(Revision::R2, data_items(core::slice::from_ref(&bonsai)))
                .expect("Bonsai alone is valid in R2");
        assert!(bonsai_only.has_receiver_of_type(PoolType::TRANSPARENT));
        assert!(!bonsai_only.can_receive_memo());
        let encoded_only = bonsai_only.encode(&NetworkType::Main);
        assert!(encoded_only.starts_with("tu1"));
        assert_eq!(
            Address::decode(&encoded_only),
            Ok((NetworkType::Main, Revision::R2, bonsai_only))
        );

        for revision in [Revision::R0, Revision::R2] {
            let mixed =
                Address::try_from_items(revision, data_items(&[orchard.clone(), bonsai.clone()]))
                    .expect("Bonsai + Orchard is valid");
            assert!(mixed.has_receiver_of_type(PoolType::TRANSPARENT));
            assert!(mixed.has_receiver_of_type(PoolType::ORCHARD));
            assert!(mixed.can_receive_memo());
            let encoded = mixed.encode(&NetworkType::Main);
            assert_eq!(
                Address::decode(&encoded),
                Ok((NetworkType::Main, revision, mixed))
            );
        }

        // Permitted ZIP 316 metadata does not count as a companion receiver.
        let with_meta = Address::try_from_items(
            Revision::R2,
            vec![
                Uitem::Data(orchard.clone()),
                Uitem::Data(bonsai.clone()),
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode: 0xC3,
                    data: vec![1, 2, 3],
                }),
                Uitem::Metadata(MetadataItem::ExpiryHeight(3_000_000)),
                Uitem::Metadata(MetadataItem::ExpiryTime(1_900_000_000)),
            ],
        )
        .expect("metadata is evaluated independently of the Bonsai companion rule");
        assert_eq!(
            Address::decode(&with_meta.encode(&NetworkType::Main)),
            Ok((NetworkType::Main, Revision::R2, with_meta))
        );

        // Forbidden companion receivers: rejected on both construction and decoding.
        // Includes non-adjacent combinations (`P2pkh + Orchard + Bonsai`) and
        // extra-receiver combinations (`Orchard + Bonsai + Unknown`).
        let forbidden_cases: &[(&str, Vec<Receiver>, DataTypecode)] = &[
            (
                "bonsai + p2pkh",
                vec![p2pkh.clone(), bonsai.clone()],
                DataTypecode::P2pkh,
            ),
            (
                "bonsai + p2sh",
                vec![p2sh.clone(), bonsai.clone()],
                DataTypecode::P2sh,
            ),
            (
                "bonsai + sapling",
                vec![sapling.clone(), bonsai.clone()],
                DataTypecode::Sapling,
            ),
            (
                "bonsai + hybrid",
                vec![bonsai.clone(), hybrid.clone()],
                DataTypecode::PqTransparent(PqScheme::BonsaiSchnorr),
            ),
            (
                "bonsai + unknown",
                vec![bonsai.clone(), unknown.clone()],
                DataTypecode::Unknown(0x06),
            ),
            (
                "p2pkh + orchard + bonsai",
                vec![p2pkh.clone(), orchard.clone(), bonsai.clone()],
                DataTypecode::P2pkh,
            ),
            (
                "p2sh + orchard + bonsai",
                vec![p2sh.clone(), orchard.clone(), bonsai.clone()],
                DataTypecode::P2sh,
            ),
            (
                "sapling + orchard + bonsai",
                vec![sapling.clone(), orchard.clone(), bonsai.clone()],
                DataTypecode::Sapling,
            ),
            (
                "orchard + bonsai + hybrid",
                vec![orchard.clone(), bonsai.clone(), hybrid.clone()],
                DataTypecode::PqTransparent(PqScheme::BonsaiSchnorr),
            ),
            (
                "orchard + bonsai + unknown",
                vec![orchard.clone(), bonsai.clone(), unknown.clone()],
                DataTypecode::Unknown(0x06),
            ),
        ];

        for (label, receivers, expected_bad) in forbidden_cases {
            let items = data_items(receivers);
            assert_eq!(
                Address::try_from_items(Revision::R2, items.clone()),
                Err(ParseError::InvalidBonsaiCompanion(*expected_bad)),
                "{label}: direct construction"
            );

            // Bypass `try_from_items` to encode wire bytes and verify decoding also rejects.
            let mut sorted = items;
            sorted.sort_unstable_by(Uitem::encoding_order);
            let encoded = Address {
                revision: Revision::R2,
                items: sorted,
            }
            .encode(&NetworkType::Main);
            assert_eq!(
                Address::decode(&encoded),
                Err(ParseError::InvalidBonsaiCompanion(*expected_bad)),
                "{label}: decoding"
            );
        }

        // Forward compatibility: an address *without* Bonsai containing a known receiver
        // and an unknown receiver remains valid, as do hybrid addresses without Bonsai.
        let non_bonsai_with_unknown = Address::try_from_items(
            Revision::R2,
            data_items(&[orchard.clone(), unknown.clone()]),
        )
        .expect("non-Bonsai addresses still allow unknown receivers");
        assert_eq!(
            Address::decode(&non_bonsai_with_unknown.encode(&NetworkType::Main)),
            Ok((NetworkType::Main, Revision::R2, non_bonsai_with_unknown))
        );
        let hybrid_with_orchard =
            Address::try_from_items(Revision::R2, data_items(&[orchard, hybrid]))
                .expect("hybrid without Bonsai remains valid alongside Orchard");
        assert_eq!(
            Address::decode(&hybrid_with_orchard.encode(&NetworkType::Main)),
            Ok((NetworkType::Main, Revision::R2, hybrid_with_orchard))
        );
    }

    #[test]
    fn two_receivers_of_one_pq_scheme_are_rejected() {
        assert_matches!(
            Address::try_from_items(
                Revision::R0,
                data_items(&[
                    Receiver::Orchard([0; 43]),
                    Receiver::PqTransparent {
                        scheme: PqScheme::Bonsai,
                        commitment: [3; 32],
                    },
                    Receiver::PqTransparent {
                        scheme: PqScheme::Bonsai,
                        commitment: [4; 32],
                    },
                ]),
            ),
            Err(ParseError::DuplicateTypecode(Typecode::Data(
                DataTypecode::PqTransparent(PqScheme::Bonsai)
            )))
        );
    }

    #[test]
    fn a_pq_commitment_has_one_length() {
        // Two PQ typecodes are defined, so the next code up is still an unknown receiver.
        assert_eq!(
            Typecode::try_from(0x06).unwrap(),
            Typecode::Data(DataTypecode::Unknown(0x06))
        );
        for scheme in [PqScheme::Bonsai, PqScheme::BonsaiSchnorr] {
            assert_eq!(scheme.commitment_bytes(), 32);
            assert_matches!(
                parse_receiver(scheme.typecode(), &[0; 32][..]),
                Ok(Receiver::PqTransparent { .. })
            );
            for wrong in [0usize, 20, 31, 33, 34, 64] {
                assert_matches!(
                    parse_receiver(scheme.typecode(), &vec![0; wrong][..]),
                    Err(ParseError::InvalidEncoding(_))
                );
            }
            // Specifically reject a 34-byte payload that prepends the literal format and
            // scheme bytes (`00 01` or `00 02`) to the commitment.
            let mut with_prefix = vec![scheme.format(), scheme.scheme()];
            with_prefix.extend_from_slice(&[0x20; 32]);
            assert_matches!(
                parse_receiver(scheme.typecode(), &with_prefix),
                Err(ParseError::InvalidEncoding(_))
            );
        }
    }

    #[test]
    fn preference_order_is_the_documented_one() {
        // `DataTypecode::preference_order` matches on wildcards, so a missing rung compiles
        // and silently mis-sorts. This pins the whole order instead, and checks that
        // `Typecode::preference_order` agrees for data items.
        let unsorted = vec![
            DataTypecode::Unknown(0xff),
            DataTypecode::P2pkh,
            DataTypecode::P2sh,
            DataTypecode::PqTransparent(PqScheme::Bonsai),
            DataTypecode::PqTransparent(PqScheme::BonsaiSchnorr),
            DataTypecode::Sapling,
            DataTypecode::Orchard,
        ];
        let expected = vec![
            DataTypecode::Orchard,
            DataTypecode::Sapling,
            DataTypecode::PqTransparent(PqScheme::BonsaiSchnorr),
            DataTypecode::PqTransparent(PqScheme::Bonsai),
            DataTypecode::P2sh,
            DataTypecode::P2pkh,
            DataTypecode::Unknown(0xff),
        ];

        let mut typecodes = unsorted.clone();
        typecodes.sort_by(DataTypecode::preference_order);
        assert_eq!(typecodes, expected);

        let mut typecodes: Vec<_> = unsorted.into_iter().map(Typecode::Data).collect();
        typecodes.sort_by(Typecode::preference_order);
        assert_eq!(
            typecodes,
            expected.into_iter().map(Typecode::Data).collect::<Vec<_>>()
        );
    }

    #[test]
    fn a_pq_receiver_round_trips_through_an_address() {
        let receivers = vec![
            Receiver::Orchard([7; 43]),
            Receiver::PqTransparent {
                scheme: PqScheme::Bonsai,
                commitment: [9; 32],
            },
        ];
        let ua = Address::try_from_items(Revision::R0, data_items(&receivers))
            .expect("the address is well formed");

        for network in [NetworkType::Main, NetworkType::Test, NetworkType::Regtest] {
            let encoded = ua.encode(&network);
            let (decoded_network, decoded_revision, decoded) =
                Address::decode(&encoded).expect("the address decodes");
            assert_eq!(decoded_network, network);
            assert_eq!(decoded_revision, Revision::R0);
            assert_eq!(decoded, ua);
            // The PQ receiver is preferred over neither shielded receiver, and survives
            // encoding with its scheme and commitment intact.
            assert_eq!(decoded.items(), receivers);
        }
    }

    #[test]
    fn receivers_are_sorted() {
        let ua = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::P2pkh([0; 20])),
                Uitem::Data(Receiver::Orchard([0; 43])),
                Uitem::Data(Receiver::Unknown {
                    typecode: 0xff,
                    data: vec![],
                }),
                Uitem::Data(Receiver::Sapling([0; 43])),
            ],
        };

        assert_eq!(
            ua.items(),
            vec![
                Receiver::Orchard([0; 43]),
                Receiver::Sapling([0; 43]),
                Receiver::P2pkh([0; 20]),
                Receiver::Unknown {
                    typecode: 0xff,
                    data: vec![],
                },
            ]
        )
    }

    #[test]
    fn address_receiver_queries() {
        use zcash_protocol::PoolType;

        // A UA with all receiver types
        let ua = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::Orchard([0; 43])),
                Uitem::Data(Receiver::Sapling([1; 43])),
                Uitem::Data(Receiver::P2pkh([2; 20])),
            ],
        };

        // has_receiver_of_type
        assert!(ua.has_receiver_of_type(PoolType::ORCHARD));
        assert!(ua.has_receiver_of_type(PoolType::SAPLING));
        assert!(ua.has_receiver_of_type(PoolType::TRANSPARENT));

        // can_receive_memo: true only when Sapling or Orchard is present
        assert!(ua.can_receive_memo());

        // contains_receiver: exact data match required
        assert!(ua.contains_receiver(&Receiver::Orchard([0; 43])));
        assert!(!ua.contains_receiver(&Receiver::Orchard([1; 43]))); // same type, different data

        // Transparent-only address cannot receive memos
        let transparent_only = Address {
            revision: Revision::R0,
            items: vec![Uitem::Data(Receiver::P2pkh([0; 20]))],
        };
        assert!(!transparent_only.can_receive_memo());
        assert!(!transparent_only.has_receiver_of_type(PoolType::ORCHARD));
        assert!(!transparent_only.has_receiver_of_type(PoolType::SAPLING));
        assert!(transparent_only.has_receiver_of_type(PoolType::TRANSPARENT));

        // Unknown receiver does not count for any pool type
        let with_unknown = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::Orchard([0; 43])),
                Uitem::Data(Receiver::Unknown {
                    typecode: 0xAA,
                    data: vec![0; 32],
                }),
            ],
        };
        assert!(!with_unknown.has_receiver_of_type(PoolType::SAPLING));
        // Unknown receiver is NOT counted as transparent
        assert!(!with_unknown.has_receiver_of_type(PoolType::TRANSPARENT));
    }

    /// The vectors come from `scripts/generate_pq_ua_test_vectors.py`, which encodes them
    /// without this crate, so this is a check against an independent implementation rather
    /// than a snapshot of our own output. Both directions are asserted, because a mistake
    /// that is symmetric would survive a round-trip test on its own.
    #[test]
    fn pq_addresses_match_the_generated_vectors() {
        use alloc::vec::Vec;

        use crate::kind::unified::{f4jumble, pq_test_vectors::TEST_VECTORS};

        for vector in TEST_VECTORS {
            let receivers = vector
                .receivers
                .iter()
                .map(|(typecode, data)| {
                    parse_receiver(*typecode, data).unwrap_or_else(|e| {
                        panic!(
                            "{}: the vector's receivers are well formed: {e}",
                            vector.name
                        )
                    })
                })
                .collect::<Vec<_>>();

            let ua =
                Address::try_from_items(Revision::R0, data_items(&receivers)).unwrap_or_else(|e| {
                    panic!("{}: the vector's address is well formed: {e}", vector.name)
                });

            // The item encoding, independent of Bech32m: F4Jumble is injective, so equal
            // jumbled bytes mean the generator and this crate wrote the same items and
            // padding in the same order.
            assert_eq!(
                ua.to_jumbled_bytes(Address::MAINNET),
                f4jumble::f4jumble(vector.padded).expect("the vector's length is valid"),
                "{}: raw item encoding",
                vector.name
            );

            for (hrp, encoded) in vector.encoded {
                let network = match *hrp {
                    Address::MAINNET => NetworkType::Main,
                    Address::TESTNET => NetworkType::Test,
                    Address::REGTEST => NetworkType::Regtest,
                    other => panic!("{}: unexpected HRP {other}", vector.name),
                };

                assert_eq!(&ua.encode(&network), encoded, "{}: encoding", vector.name);

                let (decoded_network, decoded_revision, decoded) = Address::decode(encoded)
                    .unwrap_or_else(|e| panic!("{}: decoding: {e}", vector.name));
                assert_eq!(decoded_network, network, "{}: network", vector.name);
                assert_eq!(decoded_revision, Revision::R0, "{}: revision", vector.name);
                // Encoding order, which is what the vector lists, rather than preference
                // order.
                assert_eq!(
                    decoded.items_as_parsed(),
                    &data_items(&receivers)[..],
                    "{}: receivers",
                    vector.name
                );
            }
        }
    }

    #[test]
    fn r2_address_with_expiry() {
        // Construct an R2 address with Orchard + ExpiryHeight (no transparent = zu).
        let items = vec![
            Uitem::Data(Receiver::Orchard([7; 43])),
            Uitem::Metadata(MetadataItem::ExpiryHeight(1_000_000)),
        ];
        let ua = Address::try_from_items(Revision::R2, items).unwrap();
        assert_eq!(ua.revision(), Revision::R2);

        // Round-trip through encoding.
        let encoded = ua.encode(&NetworkType::Main);
        assert!(encoded.starts_with("zu1")); // shielded-only R2 mainnet HRP
        let (net, rev, decoded) = Address::decode(&encoded).unwrap();
        assert_eq!(net, NetworkType::Main);
        assert_eq!(rev, Revision::R2);
        assert_eq!(decoded, ua);

        // Check that metadata is preserved.
        let meta: Vec<_> = decoded.metadata_items();
        assert_eq!(meta.len(), 1);
        assert_eq!(*meta[0], MetadataItem::ExpiryHeight(1_000_000));
    }

    #[test]
    fn r2_tu_address_with_transparent() {
        // R2 addresses with transparent receivers encode as tu.
        let items = vec![
            Uitem::Data(Receiver::P2pkh([0; 20])),
            Uitem::Data(Receiver::Orchard([0; 43])),
            Uitem::Metadata(MetadataItem::ExpiryHeight(1_000_000)),
        ];
        let ua = Address::try_from_items(Revision::R2, items).unwrap();

        let encoded = ua.encode(&NetworkType::Main);
        assert!(encoded.starts_with("tu1")); // transparent-including R2 mainnet HRP

        // Round-trip decode.
        let (net, rev, decoded) = Address::decode(&encoded).unwrap();
        assert_eq!(net, NetworkType::Main);
        assert_eq!(rev, Revision::R2);
        assert_eq!(decoded, ua);
    }

    #[test]
    fn zu_address_rejects_transparent() {
        // Manually construct a zu-encoded payload containing transparent data.
        // The parse_internal with zu HRP should reject it.
        use crate::kind::unified::private::SealedContainer;

        let ua = Address {
            revision: Revision::R2,
            items: vec![
                Uitem::Data(Receiver::P2pkh([0; 20])),
                Uitem::Data(Receiver::Orchard([0; 43])),
                Uitem::Metadata(MetadataItem::ExpiryHeight(1_000_000)),
            ],
        };
        let encoded = ua.to_jumbled_bytes(Address::MAINNET_R2);
        assert_eq!(
            Address::parse_internal(Address::MAINNET_R2, &encoded[..], Revision::R2),
            Err(ParseError::TransparentReceiverInR2Address)
        );
    }

    #[test]
    fn tu_transparent_only_roundtrip() {
        // A tu address with only P2pkh + ExpiryHeight (no shielded) is valid.
        let items = vec![
            Uitem::Data(Receiver::P2pkh([1; 20])),
            Uitem::Metadata(MetadataItem::ExpiryHeight(500_000)),
        ];
        let ua = Address::try_from_items(Revision::R2, items).unwrap();

        let encoded = ua.encode(&NetworkType::Main);
        assert!(encoded.starts_with("tu1")); // transparent-including HRP

        // Round-trip.
        let (net, rev, decoded) = Address::decode(&encoded).unwrap();
        assert_eq!(net, NetworkType::Main);
        assert_eq!(rev, Revision::R2);
        assert_eq!(decoded, ua);
    }

    #[test]
    fn r2_rejects_metadata_only_container() {
        // An R2 address with only metadata (no data items) should fail.
        let items = vec![Uitem::Metadata(MetadataItem::ExpiryHeight(100))];
        assert_eq!(
            Address::try_from_items(Revision::R2, items),
            Err(ParseError::NoDataItems)
        );
    }

    #[test]
    fn r0_rejects_metadata_only_container() {
        // A container holding only metadata items has no data item whatever its
        // revision, which is distinct from holding only transparent items.
        // A metadata typecode below the MUST-understand range (which starts at
        // `0xE0`), so that a Revision 0 container may carry it without being
        // rejected as not understood.
        const SHOULD_UNDERSTAND_METADATA_TYPECODE: u32 = 0xC0;

        let items = vec![Uitem::Metadata(MetadataItem::Unknown {
            typecode: SHOULD_UNDERSTAND_METADATA_TYPECODE,
            data: vec![],
        })];
        assert_eq!(
            Address::try_from_items(Revision::R0, items),
            Err(ParseError::NoDataItems)
        );
    }

    #[test]
    fn zu_address_allows_unrecognised_only_receiver() {
        // ZIP 316 requires only that a `zu` address contain no transparent receiver;
        // one whose sole data item is of an unrecognised type is well-formed, and must
        // round-trip through the `zu` encoding the encoder selects for it.
        // A data typecode from the range ZIP 316 reserves for experiments
        // (`0xFFFA..=0xFFFF`), which no revision assigns a meaning to.
        const EXPERIMENTAL_TYPECODE: u32 = 0xFFFA;

        let items = vec![Uitem::Data(Receiver::Unknown {
            typecode: EXPERIMENTAL_TYPECODE,
            data: vec![0; 32],
        })];
        let ua = Address::try_from_items(Revision::R2, items).unwrap();

        let encoded = ua.encode(&NetworkType::Main);
        assert!(
            encoded.starts_with("zu1"),
            "expected a zu address: {encoded}"
        );

        let (net, rev, decoded) = Address::decode(&encoded).unwrap();
        assert_eq!(net, NetworkType::Main);
        assert_eq!(rev, Revision::R2);
        assert_eq!(decoded, ua);
    }

    #[test]
    fn rejects_typecode_above_compact_size_bound() {
        // A typecode is encoded as a CompactSize, so a container holding a typecode
        // above the CompactSize bound has no valid encoding.
        let oversized_typecode = MAX_COMPACT_SIZE + 1;
        let items = vec![Uitem::Data(Receiver::Unknown {
            typecode: oversized_typecode,
            data: vec![0; 32],
        })];
        assert_eq!(
            Address::try_from_items(Revision::R2, items),
            Err(ParseError::InvalidTypecodeValue(u64::from(
                oversized_typecode
            )))
        );
    }

    #[test]
    fn r0_rejects_must_understand_metadata() {
        // Construct an R0 address encoding that contains a MUST-understand metadata item.
        // We build the raw bytes manually: Orchard receiver + ExpiryHeight metadata.
        use crate::kind::unified::private::SealedContainer;

        let ua = Address {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Receiver::Orchard([1; 43])),
                Uitem::Metadata(MetadataItem::ExpiryHeight(100)),
            ],
        };
        let encoded = ua.to_jumbled_bytes(Address::MAINNET);
        // Parsing as R0 should fail with NotUnderstood.
        assert_matches!(
            Address::parse_internal(Address::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::NotUnderstood(0xE0))
        );
    }

    #[test]
    fn r2_rejects_unknown_must_understand_metadata() {
        // An unknown MUST-understand metadata (e.g. 0xE5) should fail in R2 too.
        use crate::kind::unified::private::SealedContainer;

        let ua = Address {
            revision: Revision::R2,
            items: vec![
                Uitem::Data(Receiver::Orchard([1; 43])),
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode: 0xE5,
                    data: vec![0; 4],
                }),
            ],
        };
        let encoded = ua.to_jumbled_bytes(Address::MAINNET_R2);
        assert_matches!(
            Address::parse_internal(Address::MAINNET_R2, &encoded[..], Revision::R2),
            Err(ParseError::NotUnderstood(0xE5))
        );
    }

    #[test]
    fn r0_construction_rejects_must_understand_metadata() {
        // Revision 0 defines no MUST-understand metadata, so an R0 container holding an
        // expiry item has no encoding that an R0 decoder accepts.
        use crate::kind::unified::MetadataTypecode;

        const EXPIRY_HEIGHT: u32 = 100;
        const EXPIRY_TIME: u64 = 1_700_000_000;

        for (meta, typecode) in [
            (
                MetadataItem::ExpiryHeight(EXPIRY_HEIGHT),
                MetadataTypecode::ExpiryHeight,
            ),
            (
                MetadataItem::ExpiryTime(EXPIRY_TIME),
                MetadataTypecode::ExpiryTime,
            ),
        ] {
            let items = vec![
                Uitem::Data(Receiver::Orchard([1; 43])),
                Uitem::Metadata(meta.clone()),
            ];
            assert_eq!(
                Address::try_from_items(Revision::R0, items.clone()),
                Err(ParseError::NotDefinedInRevision {
                    typecode: Typecode::Metadata(typecode),
                    revision: Revision::R0,
                })
            );
            assert!(Address::try_from_items(Revision::R2, items).is_ok());
        }
    }

    #[test]
    fn construction_rejects_unknown_must_understand_metadata() {
        // A MUST-understand metadata typecode that no revision assigns a meaning to.
        const UNKNOWN_MUST_UNDERSTAND_TYPECODE: u32 = 0xE5;

        for revision in [Revision::R0, Revision::R2] {
            let items = vec![
                Uitem::Data(Receiver::Orchard([1; 43])),
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode: UNKNOWN_MUST_UNDERSTAND_TYPECODE,
                    data: vec![0; 4],
                }),
            ];
            assert_eq!(
                Address::try_from_items(revision, items),
                Err(ParseError::NotUnderstood(UNKNOWN_MUST_UNDERSTAND_TYPECODE))
            );
        }
    }

    #[test]
    fn construction_rejects_encodings_outside_f4jumble_range() {
        // A data typecode from the range ZIP 316 reserves for experiments
        // (`0xFFFA..=0xFFFF`), which no revision assigns a meaning to.
        const EXPERIMENTAL_TYPECODE: u32 = 0xFFFA;

        // The 3-byte typecode, the 1-byte length, and the 16 bytes of padding are below
        // F4Jumble's minimum input length.
        let too_short = vec![Uitem::Data(Receiver::Unknown {
            typecode: EXPERIMENTAL_TYPECODE,
            data: vec![],
        })];
        assert_matches!(
            Address::try_from_items(Revision::R2, too_short),
            Err(ParseError::InvalidEncodedLength(length))
                if length < *crate::unified::f4jumble::VALID_LENGTH.start()
        );

        let too_long = vec![Uitem::Data(Receiver::Unknown {
            typecode: EXPERIMENTAL_TYPECODE,
            data: vec![0; *crate::unified::f4jumble::VALID_LENGTH.end()],
        })];
        assert_matches!(
            Address::try_from_items(Revision::R2, too_long),
            Err(ParseError::InvalidEncodedLength(length))
                if length > *crate::unified::f4jumble::VALID_LENGTH.end()
        );
    }

    #[test]
    fn transparent_only_r2_address_round_trips() {
        // A lone P2PKH receiver has the shortest encoding that F4Jumble accepts.
        let ua = Address::try_from_items(Revision::R2, vec![Uitem::Data(Receiver::P2pkh([1; 20]))])
            .expect("a P2PKH receiver alone is a valid Revision 2 address");
        let encoded = ua.encode(&NetworkType::Main);
        assert!(
            encoded.starts_with("tu1"),
            "expected a tu address: {encoded}"
        );
        assert_eq!(
            Address::decode(&encoded),
            Ok((NetworkType::Main, Revision::R2, ua))
        );
    }

    #[test]
    fn each_pq_scheme_alone_is_a_tu_address() {
        // Under Revision 2 a PQ receiver is transparent, so an address holding only one is a
        // `tu` address, whichever scheme it carries.
        for scheme in [PqScheme::Bonsai, PqScheme::BonsaiSchnorr] {
            let ua = Address::try_from_items(
                Revision::R2,
                data_items(&[Receiver::PqTransparent {
                    scheme,
                    commitment: [7; 32],
                }]),
            )
            .expect("a PQ receiver alone is a valid Revision 2 address");
            let encoded = ua.encode(&NetworkType::Main);
            assert!(
                encoded.starts_with("tu1"),
                "expected a tu address: {encoded}"
            );
            assert_eq!(
                Address::decode(&encoded),
                Ok((NetworkType::Main, Revision::R2, ua))
            );
        }
    }

    #[test]
    fn a_zu_address_rejects_each_pq_scheme() {
        use crate::kind::unified::private::SealedContainer;

        for scheme in [PqScheme::Bonsai, PqScheme::BonsaiSchnorr] {
            let ua = Address {
                revision: Revision::R2,
                items: data_items(&[
                    Receiver::Orchard([0; 43]),
                    Receiver::PqTransparent {
                        scheme,
                        commitment: [7; 32],
                    },
                ]),
            };
            let encoded = ua.to_jumbled_bytes(Address::MAINNET_R2);
            assert_eq!(
                Address::parse_internal(Address::MAINNET_R2, &encoded[..], Revision::R2),
                Err(ParseError::TransparentReceiverInR2Address)
            );
        }
    }
}
