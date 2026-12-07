//! `Encoding::encode` can write every unified container that `try_from_items` accepts:
//! F4Jumble's range bounds the padded raw encoding, and `Bech32mZip316::CODE_LENGTH` holds
//! that whole range.

use alloc::vec;
use alloc::vec::Vec;

use bech32::{Checksum, Hrp};
use zcash_protocol::{consensus::NetworkType, encoding::CompactSize};

use super::{Bech32mZip316, Encoding, PADDING_LEN, ParseError, Revision, Uitem, f4jumble};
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
/// of F4Jumble's range: `try_from_items` accepts exactly F4Jumble's range, and every
/// length it accepts passes the checks of `encode` behind every Human-Readable Part that
/// the kind uses. Those checks are the padding's room for the Human-Readable Part,
/// F4Jumble's range and the Bech32m length limit. F4Jumble keeps the length, and the
/// Bech32m check depends only on the length, so a buffer of the padded length stands in
/// for the jumbled encoding.
fn check_encodable_lengths<C: Encoding>(item: fn(u32, Vec<u8>) -> C::Item) {
    let (min, max) = (
        *f4jumble::VALID_LENGTH.start(),
        *f4jumble::VALID_LENGTH.end(),
    );
    let jumbled = vec![0; max + 8];
    for padded_length in (min - 4..=min + 4).chain(max - 8..=max + 8) {
        for revision in REVISIONS {
            let result = C::try_from_items(revision, items(padded_length, item));
            if !f4jumble::VALID_LENGTH.contains(&padded_length) {
                assert_eq!(
                    result.err(),
                    Some(ParseError::InvalidEncodedLength(padded_length))
                );
                continue;
            }
            assert!(result.is_ok(), "{padded_length} bytes in {revision:?}");
            for network in NETWORKS {
                for has_transparent in [false, true] {
                    let hrp = C::network_hrp(&network, revision, has_transparent);
                    // `encode` asserts that the padding holds the Human-Readable Part.
                    assert!(hrp.len() <= PADDING_LEN, "{hrp}");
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
}

#[test]
fn every_constructible_container_fits_the_bech32m_length_limit() {
    check_encodable_lengths::<Address>(|typecode, data| Receiver::Unknown { typecode, data });
    check_encodable_lengths::<Uivk>(|typecode, data| Ivk::Unknown { typecode, data });
    check_encodable_lengths::<Ufvk>(|typecode, data| Fvk::Unknown { typecode, data });
}

/// `CODE_LENGTH` is exact: behind a Human-Readable Part of `PADDING_LEN` characters, it
/// holds F4Jumble's maximum input of 4,194,368 bytes and not one byte more.
#[test]
fn the_code_length_holds_exactly_the_f4jumble_maximum() {
    // 16 characters of Human-Readable Part, the separator, 6,710,989 data characters
    // (4,194,368 bytes at 5 bits per character, rounded up) and 6 checksum characters.
    assert_eq!(Bech32mZip316::CODE_LENGTH, 6_711_012);
    let max = *f4jumble::VALID_LENGTH.end();
    let longest_hrp = Hrp::parse("abcdefghijklmnop").unwrap();
    assert_eq!(longest_hrp.len(), PADDING_LEN);
    let jumbled = vec![0; max + 1];
    assert_eq!(
        bech32::encoded_length::<Bech32mZip316>(longest_hrp, &jumbled[..max]),
        Ok(Bech32mZip316::CODE_LENGTH)
    );
    assert!(bech32::encoded_length::<Bech32mZip316>(longest_hrp, &jumbled).is_err());
}

/// `encode` writes a container of F4Jumble's maximum length behind the longest
/// Human-Readable Part that a network uses (`uviewregtest`), and `decode` returns it. The
/// string is longer than 4,194,368 characters.
#[test]
#[ignore = "jumbles 4 MB twice, which takes seconds unoptimized; \
            `every_constructible_container_fits_the_bech32m_length_limit` checks the length \
            limit that `encode` applies, and `decode` applies the same `CODE_LENGTH` to the \
            same string length"]
fn the_longest_container_round_trips() {
    let max = *f4jumble::VALID_LENGTH.end();
    let ufvk = Ufvk::try_from_items(
        Revision::R0,
        items(max, |typecode, data| Fvk::Unknown { typecode, data }),
    )
    .unwrap();
    let encoded = ufvk.encode(&NetworkType::Regtest);
    assert!(encoded.starts_with("uviewregtest1"));
    assert!(encoded.len() > 4_194_368);
    assert_eq!(
        Ufvk::decode(&encoded),
        Ok((NetworkType::Regtest, Revision::R0, ufvk))
    );
}
