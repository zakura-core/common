use alloc::vec::Vec;
use core::{convert::TryInto, fmt};

use super::{
    Container, DataTypecode, Encoding, P2shItemKind, PQ_RECEIVER_BYTES, ParseError, Uitem,
    private::{SealedContainer, SealedItem, validate_p2sh_item},
};
use crate::{constants, unified::Revision};

/// The set of known IVKs for Unified IVKs.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Ivk {
    /// The raw encoding of an Orchard Incoming Viewing Key.
    ///
    /// `(dk, ivk)` each 32 bytes.
    Orchard([u8; 64]),

    /// Data contained within the Sapling component of a Unified Incoming Viewing Key.
    ///
    /// In order to ensure that Unified Addresses can always be derived from UIVKs, we
    /// store more data here than was specified to be part of a Sapling IVK. Specifically,
    /// we store the same data here as we do for Orchard.
    ///
    /// `(dk, ivk)` each 32 bytes.
    Sapling([u8; 64]),

    /// A pruned version of the extended public key for the BIP 44 account corresponding to the
    /// transparent address subtree from which transparent addresses are derived,
    /// at the external `change` BIP 44 path, i.e. `m/44'/133'/<account_id>'/0`. This
    /// includes just the chain code (32 bytes) and the compressed public key (33 bytes), and excludes
    /// the depth of in the derivation tree, the parent key fingerprint, and the child key
    /// number (which would reveal the wallet account number for which this UFVK was generated).
    ///
    /// Transparent addresses don't have "viewing keys" - the addresses themselves serve
    /// that purpose. However, we want the ability to derive diversified Unified Addresses
    /// from Unified Viewing Keys, and to not break the unlinkability property when they
    /// include transparent receivers. To achieve this, we treat the last hardened node in
    /// the BIP 44 derivation path as the "transparent viewing key"; all addresses derived
    /// from this node use non-hardened derivation, and can thus be derived just from this
    /// pruned extended public key.
    P2pkh([u8; 65]),

    /// The payload of a P2SH viewing key item: the canonical encoding of a [BIP 388]
    /// wallet policy (a descriptor template using `/*` multipath notation, followed by a
    /// key information vector), as specified for [ZIP 316] Revision 2.
    ///
    /// The payload is structurally validated during parsing; interpretation of the
    /// policy is the responsibility of the consumer.
    ///
    /// [BIP 388]: https://github.com/bitcoin/bips/blob/master/bip-0388.mediawiki
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    P2sh(Vec<u8>),

    Unknown {
        typecode: u32,
        data: Vec<u8>,
    },
}

impl fmt::Debug for Ivk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ivk::Orchard(_) => f.debug_tuple("Ivk::Orchard").field(&"...").finish(),
            Ivk::Sapling(_) => f.debug_tuple("Ivk::Sapling").field(&"...").finish(),
            Ivk::P2pkh(_) => f.debug_tuple("Ivk::P2pkh").field(&"...").finish(),
            Ivk::P2sh(_) => f.debug_tuple("Ivk::P2sh").field(&"...").finish(),
            Ivk::Unknown { typecode, .. } => f
                .debug_struct("Ivk::Unknown")
                .field("typecode", typecode)
                .field("data", &"...")
                .finish(),
        }
    }
}

impl SealedItem for Ivk {
    fn parse(typecode: DataTypecode, data: &[u8]) -> Result<Self, ParseError> {
        if typecode == DataTypecode::P2sh {
            validate_p2sh_item(P2shItemKind::IncomingViewing, data)
                .map_err(ParseError::InvalidP2shItem)?;
            return Ok(Ivk::P2sh(data.to_vec()));
        }
        let data = data.to_vec();
        match typecode {
            DataTypecode::P2pkh => data.try_into().map(Ivk::P2pkh),
            DataTypecode::P2sh => unreachable!("handled above"),
            // ZIP 273 defines the post-quantum item of a Revision 2 UIVK: one or more
            // post-quantum receivers, each a scheme byte and a 32-byte commitment, with no
            // count. Its length is checked here, so a decoded key and a constructed one are
            // held to the same rule. The scheme is not checked: a consumer must not reject a
            // receiver because it does not know its scheme. This crate does not interpret
            // the receivers, so the item is kept as an opaque item. The container checks
            // that it is not paired with a P2PKH, P2SH or Sapling item, and that the
            // revision defines it.
            DataTypecode::PqTransparent => {
                if data.is_empty() || data.len() % PQ_RECEIVER_BYTES != 0 {
                    return Err(ParseError::InvalidPqItemLength(data.len()));
                }
                Ok(Ivk::Unknown {
                    typecode: u32::from(typecode),
                    data,
                })
            }
            DataTypecode::Sapling => data.try_into().map(Ivk::Sapling),
            DataTypecode::Orchard => data.try_into().map(Ivk::Orchard),
            #[cfg(feature = "hybrid-kem")]
            DataTypecode::PQHybridIronwood => {
                // As for PQ transparent, retain the wire bytes here. The keys
                // crate validates and interprets the supported external IVK.
                if data.is_empty()
                    || (data[0] == super::hybrid::INLINE_ML_KEM_1024
                        && data.len() != super::hybrid::IVK_LEN)
                {
                    return Err(ParseError::InvalidEncoding(
                        "Invalid PQHybridIronwood IVK length".into(),
                    ));
                }
                Ok(Ivk::Unknown {
                    typecode: u32::from(typecode),
                    data,
                })
            }
            DataTypecode::Unknown(tc) => Ok(Ivk::Unknown { typecode: tc, data }),
        }
        .map_err(|e| {
            ParseError::InvalidEncoding(format!(
                "Invalid ivk for typecode {}: {e:?}",
                u32::from(typecode)
            ))
        })
    }

    fn typecode(&self) -> DataTypecode {
        match self {
            Ivk::P2pkh(_) => DataTypecode::P2pkh,
            Ivk::P2sh(_) => DataTypecode::P2sh,
            Ivk::Sapling(_) => DataTypecode::Sapling,
            Ivk::Orchard(_) => DataTypecode::Orchard,
            Ivk::Unknown { typecode, .. } => DataTypecode::Unknown(*typecode),
        }
    }

    fn data(&self) -> &[u8] {
        match self {
            Ivk::P2pkh(data) => data,
            Ivk::P2sh(data) => data,
            Ivk::Sapling(data) => data,
            Ivk::Orchard(data) => data,
            Ivk::Unknown { data, .. } => data,
        }
    }
}

/// A Unified Incoming Viewing Key.
///
/// # Examples
///
/// ```
/// use zcash_address::unified::{self, Container, Encoding, Uitem};
///
/// # #[cfg(not(feature = "std"))]
/// # fn main() {}
/// # #[cfg(feature = "std")]
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// # let uivk_from_user = || "uivk1djetqg3fws7y7qu5tekynvcdhz69gsyq07ewvppmzxdqhpfzdgmx8urnkqzv7ylz78ez43ux266pqjhecd59fzhn7wpe6zarnzh804hjtkyad25ryqla5pnc8p5wdl3phj9fczhz64zprun3ux7y9jc08567xryumuz59rjmg4uuflpjqwnq0j0tzce0x74t4tv3gfjq7nczkawxy6y7hse733ae3vw7qfjd0ss0pytvezxp42p6rrpzeh6t2zrz7zpjk0xhngcm6gwdppxs58jkx56gsfflugehf5vjlmu7vj3393gj6u37wenavtqyhdvcdeaj86s6jczl4zq";
/// let example_uivk: &str = uivk_from_user();
///
/// let (network, _revision, uivk) = unified::Uivk::decode(example_uivk)?;
///
/// // We can obtain the pool-specific Incoming Viewing Keys for the UIVK in
/// // preference order (the order in which wallets should prefer to use their
/// // corresponding address receivers):
/// let ivks: Vec<unified::Ivk> = uivk.items();
///
/// // And we can create the UIVK from a list of IVKs:
/// let new_uivk = unified::Uivk::try_from_items(
///     unified::Revision::R0,
///     ivks.into_iter().map(Uitem::Data).collect(),
/// )?;
/// assert_eq!(new_uivk, uivk);
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Uivk {
    pub(crate) revision: Revision,
    pub(crate) items: Vec<Uitem<Ivk>>,
}

impl Container for Uivk {
    type Item = Ivk;

    fn revision(&self) -> Revision {
        self.revision
    }

    /// Returns the IVKs and metadata items contained within this UIVK, in the order they
    /// were parsed from the string encoding.
    ///
    /// This API is for advanced usage; in most cases you should use `Uivk::items`.
    fn items_as_parsed(&self) -> &[Uitem<Ivk>] {
        &self.items
    }
}

impl Encoding for Uivk {}

impl SealedContainer for Uivk {
    const MAINNET: &'static str = constants::mainnet::HRP_UNIFIED_IVK;
    const TESTNET: &'static str = constants::testnet::HRP_UNIFIED_IVK;
    const REGTEST: &'static str = constants::regtest::HRP_UNIFIED_IVK;

    const MAINNET_R2: &'static str = constants::mainnet::HRP_UNIFIED_IVK_R2;
    const TESTNET_R2: &'static str = constants::testnet::HRP_UNIFIED_IVK_R2;
    const REGTEST_R2: &'static str = constants::regtest::HRP_UNIFIED_IVK_R2;

    const MAINNET_R2_TI: &'static str = constants::mainnet::HRP_UNIFIED_IVK_R2;
    const TESTNET_R2_TI: &'static str = constants::testnet::HRP_UNIFIED_IVK_R2;
    const REGTEST_R2_TI: &'static str = constants::regtest::HRP_UNIFIED_IVK_R2;

    const IS_ADDRESS: bool = false;
    #[cfg(feature = "hybrid-kem")]
    const IS_UIVK: bool = true;

    fn from_inner(revision: Revision, items: Vec<Uitem<Ivk>>) -> Self {
        Self { revision, items }
    }
}

#[cfg(test)]
mod tests {
    use alloc::borrow::ToOwned;
    use alloc::vec::Vec;

    use assert_matches::assert_matches;

    use proptest::{
        array::{uniform1, uniform32},
        prelude::*,
        sample::select,
    };

    use super::{Ivk, ParseError, Uivk};
    use crate::kind::unified::{
        Container, DataTypecode, Encoding, Revision, Typecode, Uitem, private::SealedContainer,
    };
    use zcash_protocol::consensus::NetworkType;

    prop_compose! {
        fn uniform64()(a in uniform32(0u8..), b in uniform32(0u8..)) -> [u8; 64] {
            let mut c = [0; 64];
            c[..32].copy_from_slice(&a);
            c[32..].copy_from_slice(&b);
            c
        }
    }

    prop_compose! {
        fn uniform65()(a in uniform1(0u8..), b in uniform64()) -> [u8; 65] {
            let mut c = [0; 65];
            c[..1].copy_from_slice(&a);
            c[1..].copy_from_slice(&b);
            c
        }
    }

    fn arb_shielded_ivk() -> impl Strategy<Value = Vec<Ivk>> {
        prop_oneof![
            vec![uniform64().prop_map(Ivk::Sapling)],
            vec![uniform64().prop_map(Ivk::Orchard)],
            vec![
                uniform64().prop_map(Ivk::Sapling as fn([u8; 64]) -> Ivk),
                uniform64().prop_map(Ivk::Orchard)
            ],
        ]
    }

    fn arb_transparent_ivk() -> impl Strategy<Value = Ivk> {
        uniform65().prop_map(Ivk::P2pkh)
    }

    prop_compose! {
        fn arb_unified_ivk()(
            shielded in arb_shielded_ivk(),
            transparent in prop::option::of(arb_transparent_ivk()),
        ) -> Uivk {
            let mut items: Vec<Uitem<Ivk>> = transparent
                .into_iter()
                .chain(shielded)
                .map(Uitem::Data)
                .collect();
            items.sort_unstable_by(Uitem::encoding_order);
            Uivk {
                revision: Revision::R0,
                items,
            }
        }
    }

    use crate::kind::unified::MetadataItem;

    fn arb_metadata_items() -> impl Strategy<Value = Vec<Uitem<Ivk>>> {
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

    prop_compose! {
        fn arb_r2_unified_ivk()(
            shielded in arb_shielded_ivk(),
            transparent in prop::option::of(arb_transparent_ivk()),
            metadata in arb_metadata_items(),
        ) -> Uivk {
            let mut items: Vec<Uitem<Ivk>> = transparent
                .into_iter()
                .chain(shielded)
                .map(Uitem::Data)
                .chain(metadata)
                .collect();
            items.sort_unstable_by(Uitem::encoding_order);
            Uivk {
                revision: Revision::R2,
                items,
            }
        }
    }

    // R2 allows transparent-only UIVKs.
    prop_compose! {
        fn arb_r2_transparent_only_ivk()(
            transparent in arb_transparent_ivk(),
            metadata in arb_metadata_items(),
        ) -> Uivk {
            let mut items: Vec<Uitem<Ivk>> = core::iter::once(Uitem::Data(transparent))
                .chain(metadata)
                .collect();
            items.sort_unstable_by(Uitem::encoding_order);
            Uivk {
                revision: Revision::R2,
                items,
            }
        }
    }

    proptest! {
        #[test]
        fn uivk_roundtrip(
            network in select(vec![NetworkType::Main, NetworkType::Test, NetworkType::Regtest]),
            uivk in arb_unified_ivk(),
        ) {
            let encoded = uivk.encode(&network);
            let decoded = Uivk::decode(&encoded);
            let decoded = decoded.map(|(net, _rev, uivk)| (net, uivk));
            prop_assert_eq!(decoded, Ok((network, uivk)));
        }

        #[test]
        fn r2_uivk_roundtrip(
            network in select(vec![NetworkType::Main, NetworkType::Test, NetworkType::Regtest]),
            uivk in arb_r2_unified_ivk(),
        ) {
            let encoded = uivk.encode(&network);
            let decoded = Uivk::decode(&encoded);
            let decoded = decoded.map(|(net, _rev, uivk)| (net, uivk));
            prop_assert_eq!(decoded, Ok((network, uivk)));
        }

        #[test]
        fn r2_transparent_only_uivk_roundtrip(
            network in select(vec![NetworkType::Main, NetworkType::Test, NetworkType::Regtest]),
            uivk in arb_r2_transparent_only_ivk(),
        ) {
            let encoded = uivk.encode(&network);
            let decoded = Uivk::decode(&encoded);
            let decoded = decoded.map(|(net, _rev, uivk)| (net, uivk));
            prop_assert_eq!(decoded, Ok((network, uivk)));
        }
    }

    #[test]
    fn padding() {
        // Invalid padding ([0xff; 16] instead of [b'u', 0x00, 0x00, 0x00...])
        let invalid_padding = [
            0xba, 0xbc, 0xc0, 0x71, 0xcd, 0x3b, 0xfd, 0x9a, 0x32, 0x19, 0x7e, 0xeb, 0x8a, 0xa7,
            0x6e, 0xd4, 0xac, 0xcb, 0x59, 0xc2, 0x54, 0x26, 0xc6, 0xab, 0x71, 0xc7, 0xc3, 0x72,
            0xc, 0xa9, 0xad, 0xa4, 0xad, 0x8c, 0x9e, 0x35, 0x7b, 0x4c, 0x5d, 0xc7, 0x66, 0x12,
            0x8a, 0xc5, 0x42, 0x89, 0xc1, 0x77, 0x32, 0xdc, 0xe8, 0x4b, 0x51, 0x31, 0x30, 0x3,
            0x20, 0xe3, 0xb6, 0x8c, 0xbb, 0xab, 0xe8, 0x89, 0xf8, 0xed, 0xac, 0x6d, 0x8e, 0xb1,
            0x83, 0xe8, 0x92, 0x18, 0x28, 0x70, 0x1e, 0x81, 0x76, 0x56, 0xb6, 0x15,
        ];
        assert_eq!(
            Uivk::parse_internal(Uivk::MAINNET, &invalid_padding[..], Revision::R0),
            Err(ParseError::InvalidEncoding(
                "Invalid padding bytes".to_owned()
            ))
        );

        // Short padding (padded to 15 bytes instead of 16)
        let truncated_padding = [
            0x96, 0x73, 0x6a, 0x56, 0xbc, 0x44, 0x38, 0xe2, 0x47, 0x41, 0x1c, 0x70, 0xe4, 0x6,
            0x87, 0xbe, 0xb6, 0x90, 0xbd, 0xab, 0x1b, 0xd8, 0x27, 0x10, 0x0, 0x21, 0x30, 0x2, 0x77,
            0x87, 0x0, 0x25, 0x96, 0x94, 0x8f, 0x1e, 0x39, 0xd2, 0xd8, 0x65, 0xb4, 0x3c, 0x72,
            0xd8, 0xac, 0xec, 0x5b, 0xa2, 0x18, 0x62, 0x3f, 0xb, 0x88, 0xb4, 0x41, 0xf1, 0x55,
            0x39, 0x53, 0xbf, 0x2a, 0xd6, 0xcf, 0xdd, 0x46, 0xb7, 0xd8, 0xc1, 0x39, 0x34, 0x4d,
            0xf9, 0x65, 0x49, 0x14, 0xab, 0x7c, 0x55, 0x7b, 0x39, 0x47,
        ];
        assert_eq!(
            Uivk::parse_internal(Uivk::MAINNET, &truncated_padding[..], Revision::R0),
            Err(ParseError::InvalidEncoding(
                "Invalid padding bytes".to_owned()
            ))
        );
    }

    #[test]
    fn truncated() {
        // - Missing the last data byte of the Sapling ivk.
        let truncated_sapling_data = [
            0xce, 0xbc, 0xfe, 0xc5, 0xef, 0x2d, 0xe, 0x66, 0xc2, 0x8c, 0x34, 0xdc, 0x2e, 0x24,
            0xd2, 0xc7, 0x4b, 0xac, 0x36, 0xe0, 0x43, 0x72, 0xa7, 0x33, 0xa4, 0xe, 0xe0, 0x52,
            0x15, 0x64, 0x66, 0x92, 0x36, 0xa7, 0x60, 0x8e, 0x48, 0xe8, 0xb0, 0x30, 0x4d, 0xcb,
            0xd, 0x6f, 0x5, 0xd4, 0xb8, 0x72, 0x6a, 0xdc, 0x6c, 0x5c, 0xa, 0xf8, 0xdf, 0x95, 0x5a,
            0xba, 0xe1, 0xaa, 0x82, 0x51, 0xe2, 0x70, 0x8d, 0x13, 0x16, 0x88, 0x6a, 0xc0, 0xc1,
            0x99, 0x3c, 0xaf, 0x2c, 0x16, 0x54, 0x80, 0x7e, 0xb, 0xad, 0x31, 0x29, 0x26, 0xdd,
            0x7a, 0x55, 0x98, 0x1, 0x18, 0xb, 0x14, 0x94, 0xb2, 0x6b, 0x81, 0x67, 0x73, 0xa6, 0xd0,
            0x20, 0x94, 0x17, 0x3a, 0xf9, 0x98, 0x43, 0x58, 0xd6, 0x1, 0x10, 0x73, 0x32, 0xb4,
            0x99, 0xad, 0x6b, 0xfe, 0xc0, 0x97, 0xaf, 0xd2, 0xee, 0x8, 0xe5, 0x83, 0x6b, 0xb6,
            0xd9, 0x0, 0xef, 0x84, 0xff, 0xe8, 0x58, 0xba, 0xe8, 0x10, 0xea, 0x2d, 0xee, 0x72,
            0xf5, 0xd5, 0x8a, 0xb5, 0x1a,
        ];
        assert_matches!(
            Uivk::parse_internal(Uivk::MAINNET, &truncated_sapling_data[..], Revision::R0),
            Err(ParseError::InvalidEncoding(_))
        );

        // - Truncated after the typecode of the Sapling ivk.
        let truncated_after_sapling_typecode = [
            0xf7, 0x3, 0xd8, 0xbe, 0x6a, 0x27, 0xfa, 0xa1, 0xd3, 0x11, 0xea, 0x25, 0x94, 0xe2, 0xb,
            0xde, 0xed, 0x6a, 0xaa, 0x8, 0x46, 0x7d, 0xe4, 0xb1, 0xe, 0xf1, 0xde, 0x61, 0xd7, 0x95,
            0xf7, 0x82, 0x62, 0x32, 0x7a, 0x73, 0x8c, 0x55, 0x93, 0xa1, 0x63, 0x75, 0xe2, 0xca,
            0xcb, 0x73, 0xd5, 0xe5, 0xa3, 0xbd, 0xb3, 0xf2, 0x26, 0xfa, 0x1c, 0xa2, 0xad, 0xb6,
            0xd8, 0x21, 0x5e, 0x8, 0xa, 0x82, 0x95, 0x21, 0x74,
        ];
        assert_matches!(
            Uivk::parse_internal(
                Uivk::MAINNET,
                &truncated_after_sapling_typecode[..],
                Revision::R0
            ),
            Err(ParseError::InvalidEncoding(_))
        );
    }

    #[test]
    fn duplicate_typecode() {
        let uivk = Uivk {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Ivk::Sapling([1; 64])),
                Uitem::Data(Ivk::Sapling([2; 64])),
            ],
        };
        let encoded = uivk.encode(&NetworkType::Main);
        assert_eq!(
            Uivk::decode(&encoded).map(|(net, _rev, uivk)| (net, uivk)),
            Err(ParseError::DuplicateTypecode(Typecode::Data(
                DataTypecode::Sapling
            )))
        );
    }

    #[test]
    fn only_transparent() {
        // Raw Encoding of `Uivk { items: vec![Uitem::Data(Ivk::P2pkh([0; 65]))] }`.
        let encoded = [
            0x12, 0x51, 0x37, 0xc7, 0xac, 0x8c, 0xd, 0x13, 0x3a, 0x5f, 0xc6, 0x84, 0x53, 0x90,
            0xf8, 0xe7, 0x23, 0x34, 0xfb, 0xda, 0x49, 0x3c, 0x87, 0x1c, 0x8f, 0x1a, 0xe1, 0x63,
            0xba, 0xdf, 0x77, 0x64, 0x43, 0xcf, 0xdc, 0x37, 0x1f, 0xd2, 0x89, 0x60, 0xe3, 0x77,
            0x20, 0xd0, 0x1c, 0x5, 0x40, 0xe5, 0x43, 0x55, 0xc4, 0xe5, 0xf8, 0xaa, 0xe, 0x7a, 0xe7,
            0x8c, 0x53, 0x15, 0xb8, 0x8f, 0x90, 0x14, 0x33, 0x30, 0x52, 0x2b, 0x8, 0x89, 0x90,
            0xbd, 0xfe, 0xa4, 0xb7, 0x47, 0x20, 0x92, 0x6, 0xf0, 0x0, 0xf9, 0x64,
        ];

        assert_eq!(
            Uivk::parse_internal(Uivk::MAINNET, &encoded[..], Revision::R0),
            Err(ParseError::OnlyTransparent)
        );
    }

    #[test]
    fn ivks_are_sorted() {
        let uivk = Uivk {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Ivk::P2pkh([0; 65])),
                Uitem::Data(Ivk::Orchard([0; 64])),
                Uitem::Data(Ivk::Unknown {
                    typecode: 0x50,
                    data: vec![],
                }),
                Uitem::Data(Ivk::Sapling([0; 64])),
            ],
        };

        assert_eq!(
            uivk.items(),
            vec![
                Ivk::Orchard([0; 64]),
                Ivk::Sapling([0; 64]),
                Ivk::P2pkh([0; 65]),
                Ivk::Unknown {
                    typecode: 0x50,
                    data: vec![],
                },
            ]
        )
    }

    #[test]
    fn ivk_debug_redaction() {
        assert_eq!(
            format!("{:?}", Ivk::Orchard([0; 64])),
            "Ivk::Orchard(\"...\")"
        );
        assert_eq!(
            format!("{:?}", Ivk::Sapling([0; 64])),
            "Ivk::Sapling(\"...\")"
        );
        assert_eq!(format!("{:?}", Ivk::P2pkh([0; 65])), "Ivk::P2pkh(\"...\")");
        assert_eq!(
            format!(
                "{:?}",
                Ivk::Unknown {
                    typecode: 31337,
                    data: vec![4, 5, 6],
                }
            ),
            "Ivk::Unknown { typecode: 31337, data: \"...\" }"
        );
    }

    #[test]
    fn uivk_debug_redaction() {
        let uivk = Uivk {
            revision: Revision::R0,
            items: vec![
                Uitem::Data(Ivk::Sapling([0; 64])),
                Uitem::Data(Ivk::Unknown {
                    typecode: 9,
                    data: vec![8, 8, 8],
                }),
            ],
        };

        assert_eq!(
            format!("{uivk:?}"),
            "Uivk { revision: R0, items: [Data(Ivk::Sapling(\"...\")), Data(Ivk::Unknown { typecode: 9, data: \"...\" })] }"
        );
    }

    #[test]
    fn p2sh_ivk_item_parsing() {
        use crate::kind::unified::{P2shItemError, ParseError, private::SealedItem};

        /// Chain code plus compressed pubkey.
        const KEY_INFO_LEN: usize = 65;
        let payload = |template: &str, n_keys: usize| {
            let mut payload = vec![];
            zcash_protocol::encoding::CompactSize::write(&mut payload, template.len()).unwrap();
            payload.extend_from_slice(template.as_bytes());
            zcash_protocol::encoding::CompactSize::write(&mut payload, n_keys).unwrap();
            payload.extend_from_slice(&vec![0u8; n_keys * KEY_INFO_LEN]);
            payload
        };

        let valid = payload("sh(sortedmulti(2,@0/*,@1/*,@2/*))", 3);
        assert_eq!(
            Ivk::parse(DataTypecode::P2sh, &valid),
            Ok(Ivk::P2sh(valid.clone()))
        );

        // A UIVK template must use `/*` notation, not the `/**` multipath notation.
        let fvk_notation = payload("sh(sortedmulti(2,@0/**,@1/**,@2/**))", 3);
        assert_eq!(
            Ivk::parse(DataTypecode::P2sh, &fvk_notation),
            Err(ParseError::InvalidP2shItem(P2shItemError::Multipath))
        );
    }

    #[test]
    fn r0_uivk_treats_p2sh_item_as_unrecognised() {
        // ZIP 316 gives Typecode 0x01 no meaning in a Revision 0 UIVK, so a consumer
        // must retain it as an unrecognised item rather than interpret it as a P2SH
        // viewing key item. This holds whether or not the payload happens to be a
        // well-formed BIP 388 wallet policy.
        const P2SH_TYPECODE: u32 = 0x01;
        /// Chain code plus compressed pubkey.
        const KEY_INFO_LEN: usize = 65;

        let policy = |template: &str, n_keys: usize| {
            let mut payload = vec![];
            zcash_protocol::encoding::CompactSize::write(&mut payload, template.len()).unwrap();
            payload.extend_from_slice(template.as_bytes());
            zcash_protocol::encoding::CompactSize::write(&mut payload, n_keys).unwrap();
            payload.extend_from_slice(&vec![0u8; n_keys * KEY_INFO_LEN]);
            payload
        };

        for payload in [
            policy("sh(sortedmulti(2,@0/*,@1/*,@2/*))", 3),
            b"not a wallet policy".to_vec(),
        ] {
            let uivk = Uivk::try_from_items(
                Revision::R0,
                vec![
                    Uitem::Data(Ivk::Unknown {
                        typecode: P2SH_TYPECODE,
                        data: payload.clone(),
                    }),
                    Uitem::Data(Ivk::Sapling([0; 64])),
                ],
            )
            .unwrap();

            let (_, revision, decoded) = Uivk::decode(&uivk.encode(&NetworkType::Main)).unwrap();
            assert_eq!(revision, Revision::R0);
            assert!(decoded.items().contains(&Ivk::Unknown {
                typecode: P2SH_TYPECODE,
                data: payload,
            }));
            assert!(
                !decoded
                    .items()
                    .iter()
                    .any(|ivk| matches!(ivk, Ivk::P2sh(_)))
            );
        }
    }

    /// A Revision 2 UIVK's post-quantum item, as a decoder that does not check it would
    /// hold it.
    fn pq_item(data: Vec<u8>) -> Uitem<Ivk> {
        Uitem::Data(Ivk::Unknown {
            typecode: crate::kind::unified::PQ_FORMAT_0_TYPECODE,
            data,
        })
    }

    /// Encodes `items` as a Revision 2 UIVK without the checks that the constructors
    /// apply, as another implementation might write it.
    fn encode_unchecked(network: NetworkType, items: Vec<Uitem<Ivk>>) -> alloc::string::String {
        Uivk {
            revision: Revision::R2,
            items,
        }
        .encode(&network)
    }

    /// `n` post-quantum receivers, the first with an unassigned scheme byte.
    fn pq_receivers(n: usize) -> Vec<u8> {
        let mut data: Vec<u8> = (0..n)
            .flat_map(|i| {
                let mut entry = vec![0u8; 33];
                entry[1..].fill(i as u8 + 1);
                entry
            })
            .collect();
        if n > 0 {
            data[0] = 0xff;
        }
        data
    }

    /// The post-quantum item's data is one or more 33-byte receivers. Any other length,
    /// empty included, is rejected by the decoder and by both constructors.
    #[test]
    fn pq_item_length_must_be_a_nonzero_multiple_of_33() {
        for length in [0, 1, 32, 34, 65, 67, 98, 100] {
            let items = vec![Uitem::Data(Ivk::Orchard([4; 64])), pq_item(vec![7; length])];
            let expected = Err(ParseError::InvalidPqItemLength(length));
            assert_eq!(
                Uivk::decode(&encode_unchecked(NetworkType::Main, items.clone())).map(|_| ()),
                expected,
                "length {length}"
            );
            assert_eq!(
                Uivk::try_from_items(Revision::R2, items.clone()).map(|_| ()),
                expected,
                "length {length}"
            );
            assert_eq!(
                Uivk::try_from_decoded_items(Revision::R2, items).map(|_| ()),
                expected,
                "length {length}"
            );
        }
    }

    /// A UIVK with the post-quantum item must not also hold a P2PKH, P2SH or Sapling item,
    /// with or without an Orchard item beside them.
    #[test]
    fn pq_item_rejects_forbidden_companions() {
        const KEY_INFO_LEN: usize = 65;
        let mut p2sh = vec![];
        let template = "sh(sortedmulti(2,@0/*,@1/*,@2/*))";
        zcash_protocol::encoding::CompactSize::write(&mut p2sh, template.len()).unwrap();
        p2sh.extend_from_slice(template.as_bytes());
        zcash_protocol::encoding::CompactSize::write(&mut p2sh, 3).unwrap();
        p2sh.extend_from_slice(&[0u8; 3 * KEY_INFO_LEN]);

        for (companion, typecode) in [
            (Ivk::P2pkh([2; 65]), DataTypecode::P2pkh),
            (Ivk::P2sh(p2sh), DataTypecode::P2sh),
            (Ivk::Sapling([3; 64]), DataTypecode::Sapling),
        ] {
            for with_orchard in [false, true] {
                let mut items = vec![Uitem::Data(companion.clone()), pq_item(pq_receivers(1))];
                if with_orchard {
                    items.insert(1, Uitem::Data(Ivk::Orchard([4; 64])));
                }
                let expected = Err(ParseError::InvalidPqCompanion(typecode));
                assert_eq!(
                    Uivk::decode(&encode_unchecked(NetworkType::Main, items.clone())).map(|_| ()),
                    expected,
                    "{typecode:?}, with Orchard: {with_orchard}"
                );
                assert_eq!(
                    Uivk::try_from_decoded_items(Revision::R2, items.clone()).map(|_| ()),
                    expected,
                    "{typecode:?}, with Orchard: {with_orchard}"
                );
                assert_eq!(
                    Uivk::try_from_items(Revision::R2, items).map(|_| ()),
                    expected,
                    "{typecode:?}, with Orchard: {with_orchard}"
                );
            }
        }
    }

    /// A well-formed post-quantum item decodes and re-encodes to the same string on every
    /// network: alone, beside an Orchard item, and with metadata. An unassigned scheme
    /// byte is accepted.
    #[test]
    fn pq_item_with_allowed_companions_round_trips() {
        use crate::kind::unified::MetadataItem;

        for n in [1, 2, 3] {
            let pq = || pq_item(pq_receivers(n));
            let containers = [
                vec![pq()],
                vec![Uitem::Data(Ivk::Orchard([4; 64])), pq()],
                vec![
                    Uitem::Data(Ivk::Orchard([4; 64])),
                    pq(),
                    Uitem::Metadata(MetadataItem::ExpiryHeight(1_000_000)),
                ],
            ];
            for items in containers {
                for network in [NetworkType::Main, NetworkType::Test, NetworkType::Regtest] {
                    let uivk = Uivk::try_from_items(Revision::R2, items.clone()).unwrap();
                    let encoded = uivk.encode(&network);
                    assert_eq!(encoded, encode_unchecked(network, items.clone()));
                    assert_eq!(
                        Uivk::decode(&encoded),
                        Ok((network, Revision::R2, uivk)),
                        "{n} receivers, {items:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn unknown_pq_companion_is_accepted_only_when_importing() {
        let items = vec![
            pq_item(pq_receivers(1)),
            Uitem::Data(Ivk::Unknown {
                typecode: 0x06,
                data: vec![5; 20],
            }),
        ];
        assert_eq!(
            Uivk::try_from_items(Revision::R2, items.clone()),
            Err(ParseError::InvalidPqCompanion(DataTypecode::Unknown(0x06)))
        );
        let encoded = encode_unchecked(NetworkType::Main, items.clone());
        let rebuilt = Uivk::try_from_decoded_items(Revision::R2, items).unwrap();
        assert_eq!(rebuilt.encode(&NetworkType::Main), encoded);
        assert_eq!(
            Uivk::decode(&encoded),
            Ok((NetworkType::Main, Revision::R2, rebuilt))
        );
    }
}
