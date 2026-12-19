//! A Revision 2 Unified Full or Incoming Viewing Key has one canonical lowercase encoding.
//! Its all-uppercase spelling decodes to the same key.
//!
//! The strings are written from raw item encodings, below the container types, so they
//! can spell what an encoder never writes: items out of typecode order, repeated
//! typecodes, item data of the wrong length, CompactSize values in a wider form than they
//! need, and MUST-understand metadata that this crate does not know. ZIP 316 requires a
//! consumer to reject each of these. The tests check this rejection directly,
//! and also check the encoding of every accepted string.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use bech32::Hrp;
use proptest::prelude::*;
use zcash_protocol::{consensus::NetworkType, encoding::CompactSize};

use super::{
    Bech32mZip316, Encoding, METADATA_TYPECODE_MAX, METADATA_TYPECODE_MIN,
    MUST_UNDERSTAND_METADATA_MIN, PADDING_LEN, PQ_FORMAT_0_TYPECODE, Revision, f4jumble,
};
use crate::unified::{Ufvk, Uivk};

const P2PKH: u32 = 0x00;
const SAPLING: u32 = 0x02;
const ORCHARD: u32 = 0x03;
const EXPIRY_HEIGHT: u32 = 0xE0;
const EXPIRY_TIME: u32 = 0xE1;

/// One raw item: its typecode and data, and whether each CompactSize is written in the
/// three-byte form even when one byte would do.
#[derive(Clone, Debug)]
struct RawItem {
    typecode: u32,
    data: Vec<u8>,
    wide_typecode: bool,
    wide_length: bool,
}

impl RawItem {
    fn write(&self, out: &mut Vec<u8>) {
        let compact = |out: &mut Vec<u8>, value: usize, wide: bool| {
            if wide && value < 0xfd {
                out.push(0xfd);
                out.extend_from_slice(&(value as u16).to_le_bytes());
            } else {
                CompactSize::write(&mut *out, value).unwrap();
            }
        };
        compact(out, self.typecode as usize, self.wide_typecode);
        compact(out, self.data.len(), self.wide_length);
        out.extend_from_slice(&self.data);
    }

    fn is_minimal(&self) -> bool {
        !(self.wide_typecode && self.typecode < 0xfd || self.wide_length && self.data.len() < 0xfd)
    }
}

/// The container kinds, which differ in their known items' lengths.
#[derive(Clone, Copy, Debug)]
enum Kind {
    Full,
    Incoming,
}

impl Kind {
    /// The data length of each known item, and the PQ item's length unit (a UIVK only).
    fn known_length(self, typecode: u32) -> Option<usize> {
        match (self, typecode) {
            (_, P2PKH) => Some(65),
            (Kind::Full, SAPLING) => Some(128),
            (Kind::Full, ORCHARD) => Some(96),
            (Kind::Incoming, SAPLING | ORCHARD) => Some(64),
            (_, EXPIRY_HEIGHT) => Some(4),
            (_, EXPIRY_TIME) => Some(8),
            _ => None,
        }
    }
}

/// An item whose typecode is drawn from those a viewing key may hold and some it may
/// not, with data of the length its typecode needs or, sometimes, one byte more or less.
fn arb_item(kind: Kind) -> impl Strategy<Value = RawItem> {
    let typecode = prop_oneof![
        Just(P2PKH),
        Just(SAPLING),
        Just(ORCHARD),
        Just(PQ_FORMAT_0_TYPECODE),
        Just(EXPIRY_HEIGHT),
        Just(EXPIRY_TIME),
        // Unknown data items, which a consumer ignores.
        0x05u32..=0x08,
        Just(0xFFFA),
        // Unknown SHOULD-understand metadata, which a consumer ignores.
        METADATA_TYPECODE_MIN..MUST_UNDERSTAND_METADATA_MIN,
        // Unknown MUST-understand metadata, which a consumer rejects.
        Just(0xe2),
        (EXPIRY_TIME + 2)..=METADATA_TYPECODE_MAX,
    ];
    (
        typecode,
        1usize..=3,
        prop_oneof![8 => Just(0isize), 1 => Just(-1), 1 => Just(1)],
        proptest::collection::vec(any::<u8>(), 0..=24),
        any::<u8>(),
        prop::bool::weighted(0.05),
        prop::bool::weighted(0.05),
    )
        .prop_map(
            move |(typecode, entries, off_by, filler, byte, wide_typecode, wide_length)| {
                let length = if typecode == PQ_FORMAT_0_TYPECODE {
                    Some(33 * entries)
                } else {
                    kind.known_length(typecode)
                };
                let data = match length {
                    Some(length) => vec![byte; length.saturating_add_signed(off_by)],
                    None if typecode == 0xe2 => {
                        if filler.is_empty() {
                            vec![]
                        } else {
                            vec![0; 7]
                        }
                    }
                    None => filler,
                };
                RawItem {
                    typecode,
                    data,
                    wide_typecode,
                    wide_length,
                }
            },
        )
}

/// A list of one to five items, in ascending typecode order most of the time.
fn arb_items(kind: Kind) -> impl Strategy<Value = Vec<RawItem>> {
    (
        proptest::collection::vec(arb_item(kind), 1..=5),
        prop::bool::weighted(0.8),
    )
        .prop_map(|(mut items, sorted)| {
            if sorted {
                items.sort_by_key(|item| item.typecode);
            }
            items
        })
}

/// The ZIP 316 Revision 2 and ZIP 273 acceptance rules for the items generated here.
fn well_formed(kind: Kind, items: &[RawItem]) -> bool {
    let has = |typecode: u32| items.iter().any(|item| item.typecode == typecode);
    let pq_allowed = (!has(0xe2) || has(PQ_FORMAT_0_TYPECODE))
        && (!has(PQ_FORMAT_0_TYPECODE) || (!has(SAPLING) && (!has(P2PKH) || has(0xe2))));
    items.iter().all(|item| {
        let length_ok = match (item.typecode, kind.known_length(item.typecode)) {
            (0xe2, _) => item.data.is_empty(),
            (PQ_FORMAT_0_TYPECODE, _) => match kind {
                Kind::Incoming => !item.data.is_empty() && item.data.len().is_multiple_of(33),
                // The generator fills the entire item with the same byte.
                // 01 is an invalid policy, 02..fd are opaque patterns with
                // valid counts, fe and ff exceed the allowed count.
                Kind::Full => matches!(item.data.first(), Some(2..=253)),
            },
            (_, Some(length)) => item.data.len() == length,
            (typecode, None) => {
                !(MUST_UNDERSTAND_METADATA_MIN..=METADATA_TYPECODE_MAX).contains(&typecode)
            }
        };
        item.is_minimal() && length_ok
    }) && items.windows(2).all(|w| w[0].typecode < w[1].typecode)
        && items
            .iter()
            .any(|item| !(METADATA_TYPECODE_MIN..=METADATA_TYPECODE_MAX).contains(&item.typecode))
        && pq_allowed
}

/// The Revision 2 string for `network` that holds `items` exactly as written, or `None` if
/// no string can hold them: F4Jumble needs a padded encoding of at least 38 bytes.
fn spell<C: Encoding>(network: NetworkType, items: &[RawItem]) -> Option<String> {
    let hrp = C::network_hrp(&network, Revision::R2, false);
    let mut padded = Vec::new();
    for item in items {
        item.write(&mut padded);
    }
    let mut padding = [0u8; PADDING_LEN];
    padding[..hrp.len()].copy_from_slice(hrp.as_bytes());
    padded.extend_from_slice(&padding);
    let jumbled = f4jumble::f4jumble(&padded).ok()?;
    Some(bech32::encode::<Bech32mZip316>(Hrp::parse_unchecked(hrp), &jumbled).unwrap())
}

fn check<C: Encoding + PartialEq + core::fmt::Debug>(
    kind: Kind,
    network: NetworkType,
    items: &[RawItem],
) -> Result<(), TestCaseError> {
    let Some(s) = spell::<C>(network, items) else {
        return Ok(());
    };
    match C::decode(&s) {
        Ok((found, revision, container)) => {
            prop_assert!(
                well_formed(kind, items),
                "accepted malformed key: {:?}",
                items
            );
            prop_assert_eq!(found, network);
            prop_assert_eq!(revision, Revision::R2);
            prop_assert_eq!(container.encode(&network), s.clone(), "{:?}", items);
            // The all-uppercase spelling decodes to the same container.
            prop_assert_eq!(
                C::decode(&s.to_ascii_uppercase()),
                Ok((found, revision, container))
            );
        }
        Err(e) => prop_assert!(
            !well_formed(kind, items),
            "a well-formed key was rejected: {:?}: {:?}",
            e,
            items
        ),
    }
    Ok(())
}

#[test]
fn incoming_key_requires_whole_pq_receivers_and_unique_typecodes() {
    let item = |typecode, length| RawItem {
        typecode,
        data: vec![0; length],
        wide_typecode: false,
        wide_length: false,
    };
    let network = NetworkType::Main;
    // The Orchard item keeps even the empty PQ case long enough to encode.
    for length in [0, 32, 33, 34, 65, 66, 67] {
        let items = [item(ORCHARD, 64), item(PQ_FORMAT_0_TYPECODE, length)];
        let key = spell::<Uivk>(network, &items).unwrap();
        assert_eq!(
            Uivk::decode(&key).is_ok(),
            matches!(length, 33 | 66),
            "length {length}"
        );
    }
    let duplicate = [
        item(PQ_FORMAT_0_TYPECODE, 33),
        item(PQ_FORMAT_0_TYPECODE, 33),
    ];
    let key = spell::<Uivk>(network, &duplicate).unwrap();
    assert!(matches!(
        Uivk::decode(&key),
        Err(super::ParseError::DuplicateTypecode(_))
    ));
}

fn arb_network() -> impl Strategy<Value = NetworkType> {
    prop_oneof![
        Just(NetworkType::Main),
        Just(NetworkType::Test),
        Just(NetworkType::Regtest),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// A well-formed Revision 2 UFVK decodes in either case and encodes canonically in lowercase.
    #[test]
    fn a_ufvk_string_that_decodes_is_canonical(
        network in arb_network(),
        items in arb_items(Kind::Full),
    ) {
        check::<Ufvk>(Kind::Full, network, &items)?;
    }

    /// A well-formed Revision 2 UIVK decodes in either case and encodes canonically in lowercase.
    #[test]
    fn a_uivk_string_that_decodes_is_canonical(
        network in arb_network(),
        items in arb_items(Kind::Incoming),
    ) {
        check::<Uivk>(Kind::Incoming, network, &items)?;
    }
}
