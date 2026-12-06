//! Unified Address (`0x04` PQ receiver) and viewing-key conformance tests for `zcash_address`.
//!
//! Includes:
//! - Independent ZIP 316 raw encoder (F4Jumble + Bech32m) for crafting malformed/boundary inputs
//! - All 74 vectors from `pq_ua_lookup_vectors.json` (`pq_lookup::parse` + probe strings)
//! - Exhaustive scheme-byte, length, HRP, companion, preference-order, and metadata rules
//! - Fast `proptest` round-trip and single-character damage rejection properties
//! - Spec-correct tests exposing unfixed issues on `origin/main` (`common-5`, `common-6`,
//!   `common-7`, `common-10` / Decision D-11).

use bech32::{Bech32m, Checksum, Hrp};
use blake2b_simd::Params as Blake2bParams;
use proptest::prelude::*;
use serde_json::Value;
use zcash_address::unified::{
    Address, Container, DataTypecode, Encoding, Ivk, MetadataItem, ParseError, PqReceiver,
    PqScheme, Receiver, Revision, Ufvk, Uitem, Uivk, pq_lookup,
};
use zcash_protocol::consensus::NetworkType;

const LOOKUP_VECTORS_JSON: &str = include_str!("../src/kind/unified/pq_ua_lookup_vectors.json");

const NETS: [NetworkType; 3] = [NetworkType::Main, NetworkType::Test, NetworkType::Regtest];
const TU: [&str; 3] = ["tu", "tutest", "turegtest"];
const ZU: [&str; 3] = ["zu", "zutest", "zuregtest"];
const U0: [&str; 3] = ["u", "utest", "uregtest"];
const UVI: [&str; 3] = ["uvi", "uvitest", "uviregtest"];
const UVF: [&str; 3] = ["uvf", "uvftest", "uvfregtest"];

// ---------------------------------------------------------------------------
// Independent ZIP 316 raw encoder (F4Jumble + Bech32m)
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Bech32mLong {}
impl Checksum for Bech32mLong {
    type MidstateRepr = <Bech32m as Checksum>::MidstateRepr;
    const CODE_LENGTH: usize = 4_194_368 * 2;
    const CHECKSUM_LENGTH: usize = Bech32m::CHECKSUM_LENGTH;
    const GENERATOR_SH: [u32; 5] = Bech32m::GENERATOR_SH;
    const TARGET_RESIDUE: u32 = Bech32m::TARGET_RESIDUE;
}

/// Independent ZIP 316 F4Jumble forward transform over `48..=4,194,368` bytes.
fn f4jumble(input: &[u8]) -> Vec<u8> {
    assert!((48..=4_194_368).contains(&input.len()));
    let mut buf = input.to_vec();
    let l_left = 64.min(buf.len() / 2);
    let (left, right) = buf.split_at_mut(l_left);

    let h_round = |i: u8, left: &mut [u8], right: &[u8]| {
        let mut pers = [0u8; 16];
        pers[..13].copy_from_slice(b"UA_F4Jumble_H");
        pers[13] = i;
        let hash = Blake2bParams::new()
            .hash_length(left.len())
            .personal(&pers)
            .hash(right);
        for (l, h) in left.iter_mut().zip(hash.as_bytes()) {
            *l ^= *h;
        }
    };
    let g_round = |i: u8, left: &[u8], right: &mut [u8]| {
        for (j, chunk) in right.chunks_mut(64).enumerate() {
            let mut pers = [0u8; 16];
            pers[..13].copy_from_slice(b"UA_F4Jumble_G");
            pers[13] = i;
            pers[14..16].copy_from_slice(&(j as u16).to_le_bytes());
            // ZIP 316 F4Jumble always uses 64-byte BLAKE2b-512 output, truncated to chunk.len().
            let hash = Blake2bParams::new()
                .hash_length(64)
                .personal(&pers)
                .hash(left);
            for (r, h) in chunk.iter_mut().zip(hash.as_bytes()) {
                *r ^= *h;
            }
        }
    };

    // ZIP 316 F4Jumble forward rounds: G_0, H_0, G_1, H_1.
    g_round(0, left, right);
    h_round(0, left, right);
    g_round(1, left, right);
    h_round(1, left, right);
    buf
}

#[derive(Clone, Debug)]
struct RawItem {
    typecode: u64,
    data: Vec<u8>,
    nonminimal_typecode: bool,
    nonminimal_length: bool,
}

impl RawItem {
    fn new(typecode: u64, data: impl Into<Vec<u8>>) -> Self {
        Self {
            typecode,
            data: data.into(),
            nonminimal_typecode: false,
            nonminimal_length: false,
        }
    }
}

fn compact_size(n: u64, nonminimal: bool) -> Vec<u8> {
    if nonminimal {
        return if n <= 0xffff {
            let mut v = vec![0xfd];
            v.extend_from_slice(&(n as u16).to_le_bytes());
            v
        } else {
            let mut v = vec![0xfe];
            v.extend_from_slice(&(n as u32).to_le_bytes());
            v
        };
    }
    match n {
        0..=252 => vec![n as u8],
        253..=0xffff => {
            let mut v = vec![0xfd];
            v.extend_from_slice(&(n as u16).to_le_bytes());
            v
        }
        0x1_0000..=0xffff_ffff => {
            let mut v = vec![0xfe];
            v.extend_from_slice(&(n as u32).to_le_bytes());
            v
        }
        _ => {
            let mut v = vec![0xff];
            v.extend_from_slice(&n.to_le_bytes());
            v
        }
    }
}

fn raw_items(items: &[RawItem]) -> Vec<u8> {
    let mut raw = Vec::new();
    for item in items {
        raw.extend(compact_size(item.typecode, item.nonminimal_typecode));
        raw.extend(compact_size(item.data.len() as u64, item.nonminimal_length));
        raw.extend_from_slice(&item.data);
    }
    raw
}

fn encode_raw_with_padding(hrp: &str, padding_hrp: &[u8], mut raw: Vec<u8>) -> String {
    let mut padding = [0u8; 16];
    padding[..padding_hrp.len()].copy_from_slice(padding_hrp);
    raw.extend_from_slice(&padding);
    let jumbled = f4jumble(&raw);
    bech32::encode::<Bech32mLong>(Hrp::parse(hrp).unwrap(), &jumbled).expect("valid bech32m")
}

fn encode_raw(hrp: &str, raw: Vec<u8>) -> String {
    encode_raw_with_padding(hrp, hrp.as_bytes(), raw)
}

fn encode_items(hrp: &str, items: &[RawItem]) -> String {
    encode_raw(hrp, raw_items(items))
}

fn pq_item(scheme: u8, fill: u8) -> RawItem {
    let mut data = vec![scheme];
    data.extend_from_slice(&[fill; 32]);
    RawItem::new(0x04, data)
}

fn orchard_item(fill: u8) -> RawItem {
    RawItem::new(0x03, vec![fill; 43])
}

fn sapling_item(fill: u8) -> RawItem {
    RawItem::new(0x02, vec![fill; 43])
}

fn p2pkh_item(fill: u8) -> RawItem {
    RawItem::new(0x00, vec![fill; 20])
}

fn p2sh_item(fill: u8) -> RawItem {
    RawItem::new(0x01, vec![fill; 20])
}

fn pq_uivk_list(n: usize) -> RawItem {
    let mut data = Vec::with_capacity(33 * n);
    for i in 0..n {
        data.push(1);
        data.extend_from_slice(&[(i as u8) ^ 0xa5; 32]);
    }
    RawItem::new(0x04, data)
}

fn orchard_ivk() -> RawItem {
    RawItem::new(0x03, vec![4u8; 64])
}

fn parse_network(name: &str) -> NetworkType {
    match name {
        "main" => NetworkType::Main,
        "test" => NetworkType::Test,
        "regtest" => NetworkType::Regtest,
        _ => panic!("unknown network {name}"),
    }
}

// ---------------------------------------------------------------------------
// Passing address & lookup conformance tests
// ---------------------------------------------------------------------------

// Properties: PP-102, PP-103, PP-104, PP-105, PP-106
/// Verifies all 74 vectors from `pq_ua_lookup_vectors.json` against `pq_lookup::parse`
/// (eligibility, canonical string, format/scheme/commitment extraction, canonical idempotence)
/// and checks the three network probe strings.
#[test]
fn all_74_pq_lookup_vectors_match_expected_verdicts() {
    let v: Value = serde_json::from_str(LOOKUP_VECTORS_JSON).expect("valid JSON");
    assert_eq!(
        v["max_lookup_length"].as_u64().unwrap() as usize,
        pq_lookup::MAX_LENGTH
    );

    for (name, net) in [
        ("main", NetworkType::Main),
        ("test", NetworkType::Test),
        ("regtest", NetworkType::Regtest),
    ] {
        assert_eq!(
            pq_lookup::encode(net, PqReceiver::new(PqScheme::Bonsai, [0; 32])),
            v["probe"][name].as_str().unwrap(),
            "probe {name}"
        );
    }

    let cases = v["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 74, "expected 74 pinned lookup vectors");
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let net = parse_network(case["network"].as_str().unwrap());
        let addr = case["address"].as_str().unwrap();
        let eligible = case["lookup_eligible"].as_bool().unwrap();

        let parsed = pq_lookup::parse(addr, net);
        assert_eq!(
            parsed.is_ok(),
            eligible,
            "{name} ({net:?}): expected eligible={eligible}, got {parsed:?}"
        );
        if let Ok(lookup) = parsed {
            assert_eq!(
                lookup.canonical(),
                case["canonical"].as_str().unwrap(),
                "{name}"
            );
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
            // Canonical string re-parses to itself.
            assert_eq!(
                pq_lookup::parse(lookup.canonical(), net)
                    .unwrap()
                    .canonical(),
                lookup.canonical(),
                "{name}: canonical idempotence"
            );
        }
    }
}

// Properties: PP-102, PP-103, PP-104, PP-105, PP-106
/// Exhaustive scheme bytes (`0..=255`) across all three networks, receiver length rejection
/// (`0..=80` except `33`), `zu` rejection, companion & preference-order rules, and ZIP 316
/// structural/metadata/HRP-binding checks.
#[test]
fn pq_receiver_scheme_length_companion_and_structure_rules() {
    // Every scheme byte 0..=255 round-trips on all three networks and matches our independent encoder.
    for (net_idx, net) in NETS.into_iter().enumerate() {
        for scheme in 0u8..=255 {
            let fill = scheme.wrapping_mul(7) ^ 0x5a;
            let commitment = [fill; 32];
            let s = encode_items(TU[net_idx], &[pq_item(scheme, fill)]);
            let (found_net, rev, addr) = Address::decode(&s).unwrap();
            assert_eq!(found_net, net);
            assert_eq!(rev, Revision::R2);
            let items = addr.items();
            assert_eq!(items.len(), 1);
            match &items[0] {
                Receiver::PqTransparent(r) => {
                    assert_eq!(r.scheme().byte(), scheme);
                    assert_eq!(r.commitment(), &commitment);
                    assert_eq!(matches!(r.scheme(), PqScheme::Bonsai), scheme == 1);
                }
                other => panic!("unexpected receiver {other:?}"),
            }
            assert_eq!(addr.encode(&net), s);
        }
    }

    // Lengths other than 33 are rejected (alone or beside Orchard) in both `tu` and `u`.
    for len in (0usize..=80).filter(|&l| l != 33) {
        for hrp in TU.into_iter().chain(U0) {
            for with_orchard in [false, true] {
                let mut items = Vec::new();
                if with_orchard {
                    items.push(orchard_item(9));
                }
                items.push(RawItem::new(0x04, vec![1u8; len]));
                if raw_items(&items).len() + 16 < 48 {
                    continue;
                }
                let s = encode_items(hrp, &items);
                assert!(
                    matches!(Address::decode(&s), Err(ParseError::InvalidEncoding(_))),
                    "len={len} hrp={hrp} orchard={with_orchard}"
                );
            }
        }
    }

    // `zu` never carries a PQ transparent receiver.
    for hrp in ZU {
        assert_eq!(
            Address::decode(&encode_items(hrp, &[pq_item(1, 3)])).unwrap_err(),
            ParseError::TransparentReceiverInR2Address
        );
        assert_eq!(
            Address::decode(&encode_items(hrp, &[orchard_item(2), pq_item(1, 3)])).unwrap_err(),
            ParseError::TransparentReceiverInR2Address
        );
    }

    // Companion rules: P2PKH, P2SH, Sapling, duplicate 0x04 rejected; Orchard preferred over PQ.
    for companion in [p2pkh_item(1), p2sh_item(1), sapling_item(1)] {
        for with_orchard in [false, true] {
            let mut items = vec![pq_item(1, 7), companion.clone()];
            if with_orchard {
                items.push(orchard_item(4));
            }
            items.sort_by_key(|i| i.typecode);
            let s = encode_items("tu", &items);
            assert!(
                matches!(Address::decode(&s), Err(ParseError::InvalidPqCompanion(_))),
                "companion {:#x} orchard={with_orchard}",
                companion.typecode
            );
        }
    }
    assert!(matches!(
        Address::decode(&encode_items("tu", &[pq_item(1, 1), pq_item(1, 2)])),
        Err(ParseError::DuplicateTypecode(_))
    ));
    let (_, _, both) =
        Address::decode(&encode_items("tu", &[orchard_item(2), pq_item(1, 3)])).unwrap();
    let pref = both.items();
    assert!(matches!(pref[0], Receiver::Orchard(_)));
    assert!(matches!(pref[1], Receiver::PqTransparent(_)));
    assert_eq!(
        DataTypecode::preference_order(&DataTypecode::Orchard, &DataTypecode::PqTransparent),
        core::cmp::Ordering::Less
    );

    // Revision 0 PQ-only is rejected (`OnlyTransparent`).
    for hrp in U0 {
        assert_eq!(
            Address::decode(&encode_items(hrp, &[pq_item(1, 3)])).unwrap_err(),
            ParseError::OnlyTransparent
        );
    }

    // ZIP 316 structural & metadata rules beside 0x04.
    assert_eq!(
        Address::decode(&encode_items("tu", &[pq_item(1, 1), orchard_item(2)])).unwrap_err(),
        ParseError::InvalidTypecodeOrder
    );
    for (nm_tc, nm_len) in [(true, false), (false, true)] {
        let mut item = pq_item(1, 1);
        item.nonminimal_typecode = nm_tc;
        item.nonminimal_length = nm_len;
        assert!(matches!(
            Address::decode(&encode_items("tu", &[item])),
            Err(ParseError::InvalidEncoding(_))
        ));
    }
    assert!(
        Address::decode(&encode_raw_with_padding(
            "tu",
            b"zu",
            raw_items(&[pq_item(1, 1)])
        ))
        .is_err()
    );
    for extra in [vec![0u8], vec![0x04], vec![0x04, 0x21]] {
        let mut raw = raw_items(&[pq_item(1, 1)]);
        raw.extend(extra);
        assert!(Address::decode(&encode_raw("tu", raw)).is_err());
    }
    for tc in 0xe2u64..=0xfc {
        assert_eq!(
            Address::decode(&encode_items(
                "tu",
                &[pq_item(1, 1), RawItem::new(tc, vec![0; 4])]
            ))
            .unwrap_err(),
            ParseError::NotUnderstood(tc as u32)
        );
    }
    for tc in [0xc0u64, 0xc5, 0xdf] {
        assert!(
            Address::decode(&encode_items(
                "tu",
                &[pq_item(1, 1), RawItem::new(tc, vec![0; 4])]
            ))
            .is_ok()
        );
    }
    assert!(
        Address::decode(&encode_items(
            "tu",
            &[
                pq_item(1, 1),
                RawItem::new(0xe0, vec![0; 4]),
                RawItem::new(0xe1, vec![0; 8]),
            ]
        ))
        .is_ok()
    );

    // HRP network binding: swapping HRP without re-jumbling always fails.
    let raw = raw_items(&[pq_item(1, 1)]);
    for (i, hrp) in TU.into_iter().enumerate() {
        let (net, _, _) = Address::decode(&encode_raw(hrp, raw.clone())).unwrap();
        assert_eq!(net, NETS[i]);
        for other in TU
            .into_iter()
            .chain(ZU)
            .chain(U0)
            .chain(UVI)
            .chain(UVF)
            .filter(|o| *o != hrp)
        {
            let relabelled = encode_raw_with_padding(other, hrp.as_bytes(), raw.clone());
            assert!(Address::decode(&relabelled).is_err(), "{hrp} -> {other}");
        }
    }
}

fn arb_pq_address() -> impl Strategy<Value = (Revision, Vec<Uitem<Receiver>>)> {
    (
        any::<u8>(),
        any::<[u8; 32]>(),
        proptest::option::of(proptest::collection::vec(any::<u8>(), 43)),
        proptest::option::of(any::<u32>()),
        proptest::option::of(any::<u64>()),
        proptest::collection::btree_map(
            0xc0u32..=0xdf,
            proptest::collection::vec(any::<u8>(), 0..32),
            0..3,
        ),
    )
        .prop_map(|(scheme, commitment, orchard, eh, et, unknown_md)| {
            let mut items = vec![Uitem::Data(Receiver::PqTransparent(PqReceiver::new(
                PqScheme::from_byte(scheme),
                commitment,
            )))];
            if let Some(o) = orchard {
                items.push(Uitem::Data(Receiver::Orchard(o.try_into().unwrap())));
            }
            if let Some(h) = eh {
                items.push(Uitem::Metadata(MetadataItem::ExpiryHeight(h)));
            }
            if let Some(t) = et {
                items.push(Uitem::Metadata(MetadataItem::ExpiryTime(t)));
            }
            for (typecode, data) in unknown_md {
                items.push(Uitem::Metadata(MetadataItem::Unknown { typecode, data }));
            }
            (Revision::R2, items)
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    // Properties: PP-102, PP-103, PP-104, PP-105, PP-106
    /// Canonical encode/decode round-trip, input-order invariance, and byte-for-byte parity with
    /// the independent ZIP 316 encoder.
    #[test]
    fn prop_valid_pq_addresses_round_trip(
        (revision, items) in arb_pq_address(),
        net in 0usize..3,
        rot in 0usize..8,
    ) {
        let address = Address::try_from_items(revision, items.clone()).unwrap();
        let s = address.encode(&NETS[net]);
        let want_hrp = TU[net];
        let prefix = format!("{want_hrp}1");
        prop_assert!(s.starts_with(&prefix));
        prop_assert_eq!(s.to_ascii_lowercase(), s.clone());

        let (found_net, found_rev, decoded) = Address::decode(&s).unwrap();
        prop_assert_eq!(found_net, NETS[net]);
        prop_assert_eq!(found_rev, revision);
        prop_assert_eq!(&decoded, &address);
        prop_assert_eq!(decoded.encode(&NETS[net]), s.clone());

        let mut rotated = items;
        let n = rotated.len();
        rotated.rotate_left(rot % n);
        prop_assert_eq!(
            Address::try_from_items(revision, rotated).unwrap().encode(&NETS[net]),
            s.clone()
        );

        let raw: Vec<RawItem> = decoded
            .items_as_parsed()
            .iter()
            .map(|item| match item {
                Uitem::Data(Receiver::PqTransparent(r)) => RawItem::new(4, r.as_bytes().to_vec()),
                Uitem::Data(Receiver::Orchard(o)) => RawItem::new(3, o.to_vec()),
                Uitem::Metadata(m) => RawItem::new(u32::from(m.typecode()) as u64, m.data()),
                other => panic!("{other:?}"),
            })
            .collect();
        prop_assert_eq!(encode_items(want_hrp, &raw), s);
    }

    // Properties: PP-102
    /// Any single-character substitution, truncation, or extension of a valid PQ Unified Address
    /// fails Bech32m / ZIP 316 decoding.
    #[test]
    fn prop_single_character_damage_is_rejected(
        (revision, items) in arb_pq_address(),
        pos in any::<prop::sample::Index>(),
        sub in 0usize..32,
        cut in 1usize..12,
    ) {
        const CHARSET: &[u8] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
        let s = Address::try_from_items(revision, items)
            .unwrap()
            .encode(&NetworkType::Main);
        let sep = s.find('1').unwrap();
        let i = sep + 1 + pos.index(s.len() - sep - 1);
        let mut bytes = s.clone().into_bytes();
        if bytes[i] != CHARSET[sub] {
            bytes[i] = CHARSET[sub];
            prop_assert!(Address::decode(core::str::from_utf8(&bytes).unwrap()).is_err());
        }
        prop_assert!(Address::decode(&s[..s.len() - cut]).is_err());
        let extended = format!("{s}{}", &s[sep + 1..sep + 1 + cut]);
        prop_assert!(Address::decode(&extended).is_err());
    }
}

// ---------------------------------------------------------------------------
// Spec-correct tests exposing unfixed issues on origin/main
// ---------------------------------------------------------------------------

// Properties: PP-105
/// common-7: `Address::try_from_items` MUST NOT accept `Receiver::Unknown` carrying a known
/// typecode (`0x00..=0x03`) with invalid length; every container accepted by `try_from_items`
/// MUST round-trip through `encode` and `decode`.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): `Encoding::try_from_items` in
/// `crates/zcash_address/src/kind/unified.rs` re-parses only `DataTypecode::Unknown(0x04)` and
/// leaves `Receiver::Unknown { typecode: 0x03, data: [1; 5] }` unchecked, producing an encoded
/// address that `Address::decode` rejects.
///
/// Suggested fix (non-consensus, wallet/address):
/// - File & function: `crates/zcash_address/src/kind/unified.rs`, `Encoding::try_from_items`.
/// - Root cause: Only `DataTypecode::Unknown(PQ_FORMAT_0_TYPECODE)` is re-parsed; other known
///   data typecodes (`0x00..=0x03`) wrapped in `Unknown` bypass length validation.
/// - Proposed fix: Re-parse every `Unknown` item whose numeric typecode is defined (`0x00..=0x04`)
///   via `Self::Item::parse`, or reject `Unknown` for defined typecodes across all container kinds.
#[test]
fn common_7_unknown_receiver_with_known_typecode_rejected_at_construction() {
    let pq = Receiver::PqTransparent(PqReceiver::from_bytes([1; 33]));
    for typecode in [0x00u32, 0x01, 0x02, 0x03] {
        let made = Address::try_from_items(
            Revision::R2,
            vec![
                Uitem::Data(pq.clone()),
                Uitem::Data(Receiver::Unknown {
                    typecode,
                    data: vec![1; 5],
                }),
            ],
        );
        assert!(
            made.is_err(),
            "common-7 (PP-105): Receiver::Unknown with known typecode {typecode:#04x} and 5-byte payload must be rejected at try_from_items"
        );
    }
}

// Properties: PP-102
/// common-10 / Decision D-11: Revision 2 `Address::decode` MUST conform to BIP 350 and agree
/// with `pq_lookup::parse` on all 74 vectors — accepting all-uppercase strings (`TU1...`) and
/// rejecting non-zero Bech32m padding bits so each address has one canonical spelling.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): `Encoding::decode` in
/// `crates/zcash_address/src/kind/unified.rs` rejects `pq_only_uppercase` (passes un-lowercased
/// HRP to `hrp_network`) and accepts `nonzero_padding_bits` (`byte_iter()` ignores non-zero
/// trailing bits), diverging from `pq_lookup::parse`.
///
/// Suggested fix (non-consensus, address wire interoperability):
/// - File & function: `crates/zcash_address/src/kind/unified.rs`, `Encoding::decode`.
/// - Root cause: `CheckedHrpstring::new` leaves case handling to `hrp.as_str()` without
///   lowercasing for Revision 2 HRPs, and `parsed.byte_iter()` does not reject non-zero / excess
///   padding bits.
/// - Proposed fix: For Revision 2 HRPs (`tu`, `zu`, `uvi`, `uvf`, and testnet/regtest variants),
///   enforce BIP 350 case-folding (accept all-uppercase, reject mixed case) and reject non-zero or
///   >=5-bit padding as `pq_lookup::parse` already does, then empty `GENERAL_DECODER_DIVERGENCES`.
#[test]
fn common_10_general_decoder_conforms_to_bip350_on_r2_pq_addresses() {
    let v: Value = serde_json::from_str(LOOKUP_VECTORS_JSON).expect("valid JSON");
    let cases = v["cases"].as_array().expect("cases array");
    let mut divergences = Vec::new();
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let net = parse_network(case["network"].as_str().unwrap());
        let addr = case["address"].as_str().unwrap();
        let expected_valid = case["ua_valid"].as_bool().unwrap();
        let decoded_valid =
            matches!(Address::decode(addr), Ok((found_net, _, _)) if found_net == net);
        if decoded_valid != expected_valid {
            divergences.push(format!(
                "{name}: expected {expected_valid}, got {decoded_valid}"
            ));
        }
    }
    assert!(
        divergences.is_empty(),
        "common-10 (D-11 / PP-102): Address::decode diverged from BIP 350 ua_valid on: {divergences:?}"
    );
}

// Properties: PP-109, PP-111, PP-112
/// common-5 / pzip-13 / Decision D-11: Viewing-key rules for typecode `0x04`:
/// - `Uivk::decode` accepts non-empty 33*N-byte `0x04` items (alone or beside Orchard IVK,
///   including 1,056 bytes = 32 entries of 33 bytes) and rejects empty, 32-, 34-, 65-, and
///   67-byte items as well as P2PKH (`0x00`) and Sapling (`0x02`) companions.
/// - `Ufvk::decode` rejects any `0x04` item in both Revision 2 (`uvf`) and Revision 0 (`uview`).
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): viewing keys treat typecode `0x04` as opaque
/// `Unknown` and implement none of the zcash/zips#1518 viewing-key validation rules (addressed in
/// draft PR #816).
///
/// Suggested fix (non-consensus, wallet viewing keys):
/// - File & function: `crates/zcash_address/src/kind/unified.rs`, `Uivk` / `Ufvk` item parsing
///   and `try_from_items_internal` (landing the rules of #816).
/// - Root cause: `Ivk::parse` and `Fvk::parse` leave typecode `0x04` in `Unknown`, skipping
///   length (`len > 0 && len % 33 == 0`), companion, and UFVK prohibition checks.
/// - Proposed fix: Parse `0x04` as a typed PQ receiver list (`Vec<PqReceiver>`, `len > 0`,
///   `len % 33 == 0`, capped per D-11) in `Uivk` with Orchard-only companion checks, and reject
///   typecode `0x04` unconditionally in `Ufvk`.
#[test]
fn common_5_viewing_key_pq_rules_and_fixtures() {
    // 13 pinned fixtures from the pre-deployment audit viewing-keys and shared-width suites.
    const FIXTURES: &[(&str, &str, bool, &str)] = &[
        (
            "uivk",
            "orchard-length-0",
            false,
            "uvi1tvv5fhvfjpnc2yadk4jj9znavxu9se5e6ct53d8s9q9y2drsk2tne6lmn5yccvd26gxx20ysnq47uhdpymrfcs3gk26z79m3jzarqamqarvdvp96aw3ylmf222wxs4nvp4t8urc44wjsf",
        ),
        (
            "uivk",
            "orchard-length-1",
            false,
            "uvi1j8ks90vfznsnv942dw58m3a5fqvms85mwx5h635eejpadxvsttuk7fu9lkcspfvy6pc4l7v7djfzg3n4dkfhhtxqnucq90t8hazrgvg6zlrr68py87z5dmzdnsmdn3etlww9f2rznem0gl",
        ),
        (
            "uivk",
            "orchard-length-32",
            false,
            "uvi1fr4f7245vf348kut6kw3h3sakp6e99e2l4gcwl65s5luf7k25tt8vj2kpw8xt4e6plwzwykzcm4wzzakxcq6v3qlgxx85le6m2gxmqvusvfg3s00he9rtnlz7aryr7z5uwkhm6kmjpl92kutp97zv3mjtynztevf3rjtatr5fj7fsv2xa4jzfnyy9vaqfsny",
        ),
        (
            "uivk",
            "orchard-length-33",
            true,
            "uvi1vt88wpmc025ejyxlhsyac8qua0nez9kqkrqdh6355c4u5kcxsp8tx9c4aveze2jxske4xq390fw3s20860elnvj2mmk5qhd7whdfhy6v7yz636raadp8s3sjmk8xmcrtzjd59fgjke586cdtmeucu43sgj0jx4ee52ju6cxn8ta6enkwhnueh5g70wdsf5zgg2",
        ),
        (
            "uivk",
            "orchard-length-34",
            false,
            "uvi1gm4cdat7d7qpd7xggz7lx0qxlcw4wdfk25ssd3glly9l36qp4u8te5r5qu9lhkhcm4gqpvmwyeetcx70tut0097ctlx9lua8d829n93sj4kktrtee4d3w2gelwvx5udmrdcgnrart0nyme8edeuky0q2kjulvw2yy93d6x0p0muu7l9u2xragrg3l6n3kw242vn",
        ),
        (
            "uivk",
            "orchard-length-65",
            false,
            "uvi1nd2x8gdsdrwtwscrkfsjck5x9w744nzzr76yllqug7ws5pk84052llcs0a3pv23ujmcudfqjp4hv00sj6klfj6d07g5xv2xvlpz6xmrat24n72uwahsxhvp8rf4t562rjnz0lhde5vluwa7edu6f8tsx4pzrlplca35pdyrs54vka6pyed74w8ae7z7g9t8lw806phj2y2pkau7dlu2x7u28zdzx4p9qd9cn3d0ln5qppgsuxtcsj",
        ),
        (
            "uivk",
            "orchard-length-66",
            true,
            "uvi1t9t9fjs6n6kfmqzz4nljmskr6d6jtq935nemhdt3sllsuv9x0qmkm744wdk84pjnzwjhmexyduzd5areqtjsy8url8hlua38krrwv5r6qkcn2nfeqn3ctlljtxrzfss9fac2w45jgmy3sk4fna2lsekhlgay8upttjlrv39ln3ye5etarjemclc8utkrqr9h0aen7xu3epyznj4x6dmuz7m963z55pkqjnrrj8adgjmzj9xrv08d9j",
        ),
        (
            "uivk",
            "orchard-length-67",
            false,
            "uvi1rqgaq489f8z6mslk8vujwrgajk4c8phgndkftz2fmd370ru5pynqal2dfdvl2jenn8cj2zkq8ycz6l8nr9wppuvzmajttu2wkamszvwhglkjtfmv27skale3eyysv2axtpjgl3992qkw3zav25kanwa9r87xx8v7tejs644awystl83f4wu5ak5grnpc7x9ctejkm39q86c9v5yhrn2farjg82zh60lp30w8tn4vcvqwwt2rty7evafm",
        ),
        (
            "uivk",
            "orchard-length-99",
            true,
            "uvi1kuw7nx9r9ycf2qwjhfqulygl3385ksdn77ytg4vdmqlz58drvj9lgt3dmqxdsspc4x4mg3lwu2yatv98lqq68jgrcvtpjm6uz52q9e2f9klc3haxyn8499e25pkgxvkyav0sxt9m7lj2luyr0lu23c6zkcdzep5dxpr6w5gf8x4q8sxcswt6e6tg2f8xa3f0yd3fsgck5s7kag9ea6ud8lwanvmt9w3f8ud0ftptr377cfy5r59kezxdec0py2skl7qunfc79287ry97y7sxvc9t260kgp3zkux3jl468uz",
        ),
        (
            "uivk",
            "sapling-companion",
            false,
            "uvi1zxx0mhq5ysfl3yvax3snd7e2x3up9nqv6paj2rk3365ct2rlkfnw27uhhtn96x0zwfckuemw7jwr6hqdpcl6xvea9h9znzd2zsw62vnsskwrz9k57ml4dcd6937qcuugg3sry2yyypfkx355w6mgg7zpl560emhn4p2w4srvexcnsg94gg5jxssq34xsqdrpvm",
        ),
        (
            "ufvk",
            "forbidden-item",
            false,
            "uvf196un7tknr6z6pc3z5e0w5k28nx9ekl2ycyljewm3e63ry3durks0rerch5s7f4lt8fqw8knl0sl3ffm37emdzlpfd4lgh3s28tgm96r5ftyr42s5pav625jkh8jfe0v8tl2trsn2zguqf5l4m4gdfw24hte25sxh7qzy4uzsfkyrak3xh7j786mwtvtrpjle8tvw808nkjsugzhv2pr7mt8qryye5j4na3z2p469aegf8nqtz2qsp",
        ),
    ];

    let mut mismatches = Vec::new();
    for &(kind, name, expected, encoded) in FIXTURES {
        let accepted = match kind {
            "uivk" => Uivk::decode(encoded).is_ok(),
            "ufvk" => Ufvk::decode(encoded).is_ok(),
            _ => unreachable!(),
        };
        if accepted != expected {
            mismatches.push(format!(
                "{kind}/{name}: expected {expected}, got {accepted}"
            ));
        }
    }

    // Matrix rows via independent raw encoder: P2PKH companion in UIVK, 0x04 in Revision 0 UFVK,
    // and 1,056-byte shared-width UIVK (32 entries of 33 bytes).
    let mut p2pkh_uivk = vec![pq_uivk_list(2), RawItem::new(0x00, vec![5u8; 65])];
    p2pkh_uivk.sort_by_key(|i| i.typecode);
    if Uivk::decode(&encode_items("uvi", &p2pkh_uivk)).is_ok() {
        mismatches.push("uivk/p2pkh-companion: expected false, got true".to_string());
    }
    let mut r0_ufvk = vec![pq_uivk_list(1), RawItem::new(0x02, vec![5u8; 128])];
    r0_ufvk.sort_by_key(|i| i.typecode);
    if Ufvk::decode(&encode_items("uview", &r0_ufvk)).is_ok() {
        mismatches.push("ufvk/r0-forbidden-item: expected false, got true".to_string());
    }
    let shared_width = vec![orchard_ivk(), pq_uivk_list(32)];
    if Uivk::decode(&encode_items("uvi", &shared_width)).is_err() {
        mismatches.push("uivk/shared-width-1056: expected true, got false".to_string());
    }

    assert!(
        mismatches.is_empty(),
        "common-5 (D-11 / pzip-13 / PP-109..112): viewing-key rules departed from spec on: {mismatches:?}"
    );
}

// Properties: PP-109, PP-111
/// common-6 / Decision D-11: `Uivk::try_from_items` MUST reject a container whose encoded
/// Bech32m representation exceeds `Bech32mZip316::CODE_LENGTH` (4,194,368 characters, reached
/// around ~79,439 entries / ~2.62 MB) or the D-11 65,536-entry list cap, rather than accepting
/// it and panicking in `Encoding::encode`.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): `try_from_items` bounds raw bytes against
/// F4Jumble (`<= 4,194,368` bytes) instead of Bech32m 5-bit characters, so 80,000 entries
/// (2,640,000 bytes -> ~4,224,000 chars) pass `try_from_items` and panic in `encode()`.
///
/// Suggested fix (non-consensus, wallet/address):
/// - File & function: `crates/zcash_address/src/kind/unified.rs`, `Encoding::try_from_items` /
///   container length validation (and `Bech32mZip316::CODE_LENGTH`).
/// - Root cause: Raw payload length is checked against `4,194,368` bytes (F4Jumble limit) while
///   `bech32::encode::<Bech32mZip316>` enforces `4,194,368` characters (roughly 5/8 as many bytes).
/// - Proposed fix: Enforce the Bech32m character ceiling (plus the D-11 65,536-entry UIVK PQ list
///   bound) inside `try_from_items_internal` so `encode()` is panic-free for every constructed value.
#[test]
fn common_6_uivk_container_exceeding_bech32m_code_length_rejected_at_construction() {
    let over_cap = Uivk::try_from_items(
        Revision::R2,
        vec![
            Uitem::Data(Ivk::Orchard([7; 64])),
            Uitem::Data(Ivk::Unknown {
                typecode: 0x04,
                data: vec![1; 33 * 80_000],
            }),
        ],
    );
    assert!(
        over_cap.is_err(),
        "common-6 (D-11 / PP-109): 80,000-entry UIVK (~4.22M Bech32m chars > CODE_LENGTH) must be rejected in try_from_items"
    );
}
