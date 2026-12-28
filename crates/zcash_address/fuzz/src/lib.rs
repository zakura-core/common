//! Reusable fuzzing entry points for `zcash_address`.
//!
//! Both `libFuzzer` binaries and `tests/replay.rs` call into this crate so every
//! seed and regression vector exercises the exact same decoding and round-trip checks.

use zcash_address::{
    ZcashAddress,
    unified::{
        self, Container, Encoding, Fvk, Ivk, MetadataItem, PqReceiver, PqScheme, Receiver,
        Revision, Uitem, pq_lookup,
    },
};
use zcash_protocol::consensus::NetworkType;

const NETWORKS: [NetworkType; 3] = [NetworkType::Main, NetworkType::Test, NetworkType::Regtest];
const MAX_MAPPED_LEN: usize = 4096;
const MAX_ITEMS: usize = 8;
const MAX_ITEM_PAYLOAD: usize = 256;

/// Alphabet weighted toward valid Bech32/Bech32m, Base58, and uppercase characters.
const ADDRESS_ALPHABET: &[u8] =
    b"023456789acdefghjklmnpqrstuvwxyz1ACDEFGHJKLMNPQRSTUVWXYZtuizvfkregst ";

/// Small cursor over arbitrary fuzzer bytes with bounded extraction.
struct Cursor<'a> {
    bytes: &'a [u8],
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    fn u8(&mut self) -> u8 {
        if let Some((&b, rest)) = self.bytes.split_first() {
            self.bytes = rest;
            b
        } else {
            0
        }
    }

    fn bool(&mut self) -> bool {
        self.u8() & 1 != 0
    }

    fn below(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            usize::from(self.u8()) % n
        }
    }

    fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        let take = self.bytes.len().min(N);
        out[..take].copy_from_slice(&self.bytes[..take]);
        self.bytes = &self.bytes[take..];
        out
    }

    fn vec(&mut self, len: usize) -> Vec<u8> {
        let take = self.bytes.len().min(len);
        let mut out = Vec::with_capacity(len);
        out.extend_from_slice(&self.bytes[..take]);
        out.resize(len, 0);
        self.bytes = &self.bytes[take..];
        out
    }
}

/// Checks decoding and round-tripping of arbitrary strings across all `zcash_address`
/// entry points: `ZcashAddress`, `unified::{Address, Ufvk, Uivk}`, and `pq_lookup::parse`.
pub fn fuzz_address_decode(data: &[u8]) {
    let Some((&selector, rest)) = data.split_first() else {
        return;
    };
    let mapped;
    let s = if selector & 1 == 0 {
        let Ok(s) = core::str::from_utf8(rest) else {
            return;
        };
        s
    } else {
        let len = rest.len().min(MAX_MAPPED_LEN);
        mapped = rest[..len]
            .iter()
            .map(|&b| ADDRESS_ALPHABET[usize::from(b) % ADDRESS_ALPHABET.len()] as char)
            .collect::<String>();
        mapped.as_str()
    };
    check_decode_string(s);
}

/// Runs every decoder and round-trip invariant against `s`.
pub fn check_decode_string(s: &str) {
    if let Ok(addr) = ZcashAddress::try_from_encoded(s) {
        let re = addr.encode();
        assert_eq!(
            ZcashAddress::try_from_encoded(&re),
            Ok(addr),
            "ZcashAddress round-trip failed for {s:?}"
        );
    }

    let decoded_ua = unified::Address::decode(s);
    if let Ok((net, rev, ref ua)) = decoded_ua {
        let re = ua.encode(&net);
        assert_eq!(
            unified::Address::decode(&re),
            Ok((net, rev, ua.clone())),
            "unified::Address round-trip failed for {s:?}"
        );
    }

    if let Ok((net, rev, ufvk)) = unified::Ufvk::decode(s) {
        let re = ufvk.encode(&net);
        assert_eq!(
            unified::Ufvk::decode(&re),
            Ok((net, rev, ufvk)),
            "unified::Ufvk round-trip failed for {s:?}"
        );
    }

    if let Ok((net, rev, uivk)) = unified::Uivk::decode(s) {
        let re = uivk.encode(&net);
        assert_eq!(
            unified::Uivk::decode(&re),
            Ok((net, rev, uivk)),
            "unified::Uivk round-trip failed for {s:?}"
        );
    }

    for net in NETWORKS {
        if let Ok(lookup) = pq_lookup::parse(s, net) {
            let (found, rev, ua) = decoded_ua
                .as_ref()
                .expect("pq_lookup::parse accepted a string rejected by unified::Address::decode");
            assert_eq!(*found, net, "pq_lookup network mismatch for {s:?}");
            assert_eq!(*rev, Revision::R2, "pq_lookup accepted non-R2 string {s:?}");
            assert!(
                ua.items()
                    .contains(&Receiver::PqTransparent(lookup.receiver())),
                "pq_lookup receiver missing from decoded UA for {s:?}"
            );
            let reparsed = pq_lookup::parse(lookup.canonical(), net)
                .expect("canonical pq_lookup string failed to re-parse");
            assert_eq!(reparsed.canonical(), lookup.canonical());
            assert_eq!(reparsed.receiver(), lookup.receiver());
        }
    }
}

fn pick_metadata(cursor: &mut Cursor<'_>) -> MetadataItem {
    match cursor.below(3) {
        0 => MetadataItem::ExpiryHeight(u32::from_le_bytes(cursor.array::<4>())),
        1 => MetadataItem::ExpiryTime(u64::from_le_bytes(cursor.array::<8>())),
        _ => {
            let typecode = 0xC0 + u32::from(cursor.u8() % 0x3D);
            let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
            MetadataItem::Unknown {
                typecode,
                data: cursor.vec(len),
            }
        }
    }
}

fn pick_unknown_data_typecode(cursor: &mut Cursor<'_>) -> u32 {
    match cursor.below(3) {
        0 => 0x05 + u32::from(cursor.u8() % 0xBB),
        1 => 0xFD + u32::from(cursor.u8()) * 16,
        _ => 0xFFFA + u32::from(cursor.below(6) as u8),
    }
}

fn make_mixed_case(s: &str) -> String {
    let mut out = s.to_ascii_uppercase();
    if let Some((idx, ch)) = out.char_indices().find(|(_, c)| c.is_ascii_uppercase()) {
        let lower = ch.to_ascii_lowercase();
        let mut buf = [0u8; 4];
        out.replace_range(idx..idx + ch.len_utf8(), lower.encode_utf8(&mut buf));
    }
    out
}

fn exercise_encoded_mutations<C>(encoded: &str, net: NetworkType, rev: Revision, expected: &C)
where
    C: Container + Encoding + PartialEq + core::fmt::Debug,
{
    let decoded = C::decode(encoded).expect("freshly encoded container must decode");
    assert_eq!(decoded.0, net);
    assert_eq!(decoded.1, rev);
    assert_eq!(&decoded.2, expected);

    let upper = encoded.to_ascii_uppercase();
    let upper_res = C::decode(&upper);
    if rev == Revision::R2 {
        let (u_net, u_rev, u_val) = upper_res.expect("R2 all-uppercase encoding must decode");
        assert_eq!(u_net, net);
        assert_eq!(u_rev, rev);
        assert_eq!(&u_val, expected);
    } else {
        assert!(upper_res.is_err(), "R0 all-uppercase encoding must fail");
    }

    let mixed = make_mixed_case(encoded);
    assert!(
        C::decode(&mixed).is_err(),
        "mixed-case encoding must be rejected: {mixed:?}"
    );

    if let Some((last_idx, _)) = encoded.char_indices().next_back() {
        let _ = C::decode(&encoded[..last_idx]);
    }
    let mut flipped = encoded.as_bytes().to_vec();
    if let Some(pos) = flipped.len().checked_sub(2) {
        flipped[pos] ^= 1;
        if let Ok(mutated) = core::str::from_utf8(&flipped) {
            let _ = C::decode(mutated);
        }
    }
}

/// Builds structured `unified::{Address, Ufvk, Uivk}` containers across Revision 0 and
/// Revision 2, tests `try_from_items`, encoding without panics, round-tripping, and
/// case/truncation/bit-flip decoding mutations.
pub fn fuzz_unified_containers(data: &[u8]) {
    let mut cursor = Cursor::new(data);
    let kind = cursor.below(3);
    let net = NETWORKS[cursor.below(NETWORKS.len())];
    let rev = if cursor.bool() {
        Revision::R2
    } else {
        Revision::R0
    };
    let count = cursor.below(MAX_ITEMS + 1);

    match kind {
        0 => {
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                if cursor.below(5) == 0 {
                    items.push(Uitem::Metadata(pick_metadata(&mut cursor)));
                    continue;
                }
                let r = match cursor.below(6) {
                    0 => Receiver::P2pkh(cursor.array::<20>()),
                    1 => Receiver::P2sh(cursor.array::<20>()),
                    2 => Receiver::Sapling(cursor.array::<43>()),
                    3 => Receiver::Orchard(cursor.array::<43>()),
                    4 => Receiver::PqTransparent(PqReceiver::new(
                        PqScheme::from_byte(cursor.u8()),
                        cursor.array::<32>(),
                    )),
                    _ => {
                        let typecode = pick_unknown_data_typecode(&mut cursor);
                        let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
                        Receiver::Unknown {
                            typecode,
                            data: cursor.vec(len),
                        }
                    }
                };
                items.push(Uitem::Data(r));
            }
            if let Ok(ua) = unified::Address::try_from_items(rev, items) {
                let encoded = ua.encode(&net);
                exercise_encoded_mutations(&encoded, net, rev, &ua);
            }
        }
        1 => {
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                if cursor.below(5) == 0 {
                    items.push(Uitem::Metadata(pick_metadata(&mut cursor)));
                    continue;
                }
                let f = match cursor.below(6) {
                    0 => Fvk::P2pkh(cursor.array::<65>()),
                    1 => {
                        let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
                        Fvk::P2sh(cursor.vec(len))
                    }
                    2 => Fvk::Sapling(cursor.array::<128>()),
                    3 => Fvk::Orchard(cursor.array::<96>()),
                    4 => {
                        let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
                        Fvk::Unknown {
                            typecode: unified::PQ_FORMAT_0_TYPECODE,
                            data: cursor.vec(len),
                        }
                    }
                    _ => {
                        let typecode = pick_unknown_data_typecode(&mut cursor);
                        let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
                        Fvk::Unknown {
                            typecode,
                            data: cursor.vec(len),
                        }
                    }
                };
                items.push(Uitem::Data(f));
            }
            if let Ok(ufvk) = unified::Ufvk::try_from_items(rev, items) {
                let encoded = ufvk.encode(&net);
                exercise_encoded_mutations(&encoded, net, rev, &ufvk);
            }
        }
        _ => {
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                if cursor.below(5) == 0 {
                    items.push(Uitem::Metadata(pick_metadata(&mut cursor)));
                    continue;
                }
                let ivk = match cursor.below(6) {
                    0 => Ivk::P2pkh(cursor.array::<65>()),
                    1 => {
                        let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
                        Ivk::P2sh(cursor.vec(len))
                    }
                    2 => Ivk::Sapling(cursor.array::<64>()),
                    3 => Ivk::Orchard(cursor.array::<64>()),
                    4 => {
                        let len = if cursor.bool() {
                            (cursor.below(5) + 1) * unified::PQ_RECEIVER_BYTES
                        } else {
                            cursor.below(MAX_ITEM_PAYLOAD + 1)
                        };
                        Ivk::Unknown {
                            typecode: unified::PQ_FORMAT_0_TYPECODE,
                            data: cursor.vec(len),
                        }
                    }
                    _ => {
                        let typecode = pick_unknown_data_typecode(&mut cursor);
                        let len = cursor.below(MAX_ITEM_PAYLOAD + 1);
                        Ivk::Unknown {
                            typecode,
                            data: cursor.vec(len),
                        }
                    }
                };
                items.push(Uitem::Data(ivk));
            }
            if let Ok(uivk) = unified::Uivk::try_from_items(rev, items) {
                let encoded = uivk.encode(&net);
                exercise_encoded_mutations(&encoded, net, rev, &uivk);
            }
        }
    }
}
