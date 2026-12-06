//! A unified container is valid exactly when `Encoding::encode` can write it: its padded
//! raw encoding is in `ENCODABLE_LENGTH`.

use alloc::vec;
use alloc::vec::Vec;

use bech32::Hrp;
use zcash_protocol::{consensus::NetworkType, encoding::CompactSize};

use super::{
    Bech32mZip316, ENCODABLE_LENGTH, Encoding, PADDING_LEN, ParseError, Revision, Uitem, f4jumble,
};
use crate::unified::{Address, Fvk, Ivk, Receiver, Ufvk, Uivk};

/// A data typecode from the range that ZIP 316 reserves for experiments
/// (`0xFFFA..=0xFFFF`), which no revision assigns a meaning to.
const EXPERIMENTAL_TYPECODE: u32 = 0xFFFA;

const NETWORKS: [NetworkType; 3] = [NetworkType::Main, NetworkType::Test, NetworkType::Regtest];
const REVISIONS: [Revision; 2] = [Revision::R0, Revision::R2];

/// The items of a container whose padded raw encoding is `padded_length` bytes: one data
/// item of the experimental typecode.
fn items<I>(padded_length: usize, item: fn(u32, Vec<u8>) -> I) -> Vec<Uitem<I>> {
    // The raw encoding of the item is its CompactSize typecode, its CompactSize data
    // length and its data.
    let rest =
        padded_length - PADDING_LEN - CompactSize::serialized_size(EXPERIMENTAL_TYPECODE as usize);
    let data_length = [1, 3, 5]
        .into_iter()
        .map(|width| rest - width)
        .find(|&length| CompactSize::serialized_size(length) + length == rest)
        .expect("one CompactSize width fits every length these tests use");
    vec![Uitem::Data(item(
        EXPERIMENTAL_TYPECODE,
        vec![0; data_length],
    ))]
}

/// Checks the property for one container kind over the padded lengths around both ends
/// of `ENCODABLE_LENGTH`: `try_from_items` accepts exactly the encodable lengths, and
/// every container it accepts passes both fallible steps of `encode` with the
/// Human-Readable Part of every network. Those steps are F4Jumble, which keeps the
/// length, and the Bech32m length check, which depends only on the length; so a buffer
/// of the padded length stands in for the jumbled encoding.
fn check_encodable_lengths<C: Encoding>(item: fn(u32, Vec<u8>) -> C::Item) {
    let (min, max) = (*ENCODABLE_LENGTH.start(), *ENCODABLE_LENGTH.end());
    let jumbled = vec![0; max + 8];
    for padded_length in (min - 4..=min + 4).chain(max - 8..=max + 8) {
        for revision in REVISIONS {
            let result = C::try_from_items(revision, items(padded_length, item));
            if !ENCODABLE_LENGTH.contains(&padded_length) {
                assert_eq!(
                    result.err(),
                    Some(ParseError::InvalidEncodedLength(padded_length))
                );
                continue;
            }
            assert!(result.is_ok(), "{padded_length} bytes in {revision:?}");
            assert!(f4jumble::VALID_LENGTH.contains(&padded_length));
            for network in NETWORKS {
                // An experimental item is not transparent.
                let hrp = C::network_hrp(&network, revision, false);
                assert!(
                    bech32::encoded_length::<Bech32mZip316>(
                        Hrp::parse_unchecked(hrp),
                        &jumbled[..padded_length]
                    )
                    .is_ok(),
                    "{padded_length} bytes in {revision:?} with {hrp}"
                );
            }
        }
    }
}

#[test]
fn construction_accepts_exactly_the_encodable_lengths() {
    // `ParseError::InvalidEncodedLength` documents this range.
    assert_eq!(ENCODABLE_LENGTH, 38..=2_621_465);
    check_encodable_lengths::<Address>(|typecode, data| Receiver::Unknown { typecode, data });
    check_encodable_lengths::<Uivk>(|typecode, data| Ivk::Unknown { typecode, data });
    check_encodable_lengths::<Ufvk>(|typecode, data| Fvk::Unknown { typecode, data });
}

/// The maximum is exact: a Human-Readable Part of `PADDING_LEN` characters fits the
/// longest encodable container in `Bech32mZip316::CODE_LENGTH` characters, and not one
/// byte more.
#[test]
fn the_maximum_fills_the_bech32m_length_limit() {
    let max = *ENCODABLE_LENGTH.end();
    let longest_hrp = Hrp::parse("abcdefghijklmnop").unwrap();
    assert_eq!(longest_hrp.len(), PADDING_LEN);
    let jumbled = vec![0; max + 1];
    assert!(bech32::encoded_length::<Bech32mZip316>(longest_hrp, &jumbled[..max]).is_ok());
    assert!(bech32::encoded_length::<Bech32mZip316>(longest_hrp, &jumbled).is_err());
}

/// `encode` writes the longest encodable container with the longest Human-Readable Part
/// that a network uses (`uviewregtest`), and `decode` returns it. This is the only test
/// here that jumbles a full-size container.
#[test]
fn the_longest_container_round_trips() {
    let max = *ENCODABLE_LENGTH.end();
    let ufvk = Ufvk::try_from_items(
        Revision::R0,
        items(max, |typecode, data| Fvk::Unknown { typecode, data }),
    )
    .unwrap();
    let encoded = ufvk.encode(&NetworkType::Regtest);
    assert!(encoded.starts_with("uviewregtest1"));
    assert_eq!(
        Ufvk::decode(&encoded),
        Ok((NetworkType::Regtest, Revision::R0, ufvk))
    );
}
