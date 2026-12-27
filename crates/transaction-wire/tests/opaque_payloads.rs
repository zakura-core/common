//! The prototype Ironwood opaque payload variant `(4, 2)`: frozen Common vectors,
//! the opaque payloads digest known answers, and malformed opaque payloads encodings.
//!
//! After the flags, every Action has exactly 1,600 bytes.
mod common;

use common::offset_of;
use zcash_protocol::consensus::BranchId;
use zcash_transaction_wire::{
    DecodeError, OPAQUE_PAYLOAD_LEN, TransactionView, ironwood_opaque_payload_hash,
    ironwood_opaque_payloads_digest,
};

const MIXED: &str = include_str!("fixtures/v7/opaque_payload_mixed.hex");
const SHIELDING: &str = include_str!("fixtures/v7/opaque_payload_shielding.hex");
const VECTOR_ACTIONS: usize = 2;
const ACTION_SIZE: usize = 820;
const VECTORS: &[(&str, &str, usize)] = &[
    (
        MIXED,
        "b930e2d45e2bbb63cf4dd4508261c3828ebabb25023b10b73495b7c28421cbd5",
        OPAQUE_PAYLOAD_LEN,
    ),
    (
        SHIELDING,
        "0555ec8d8358037af0947cb61c87a87c1f41c9d6c7ada054d6336c7339034cd6",
        OPAQUE_PAYLOAD_LEN,
    ),
];
fn bytes(hex_str: &str) -> Vec<u8> {
    hex::decode(hex_str.trim()).unwrap()
}

/// The opaque payload Common's vector generator puts in an action: `len` bytes that
/// differ for each `seed` (1 for the first action, 2 for the second).
fn expected_payload(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| i.to_le_bytes()[0].wrapping_mul(151).wrapping_add(seed))
        .collect()
}

#[test]
fn independent_digest_vectors() {
    let entry = [1; 1600];
    assert_eq!(
        hex::encode(ironwood_opaque_payload_hash(&entry)),
        "f38d4b4dec7be47ca3c504c2649c1bf8332e1231f0437f073b6233959501773e"
    );
    assert_eq!(
        hex::encode(ironwood_opaque_payloads_digest([&entry, &[2; 1600]])),
        "315b47e076c7f79998371cb16593d7c575182162bcf12f62756b80a4d586e677"
    );
}
#[test]
fn single_action() {
    let raw = bytes(include_str!("fixtures/v7/opaque_payload_single.hex"));
    common::assert_matches_oracle(&raw);
    assert_eq!(
        hex::encode(txid(&raw)),
        "efac254953a8e54d858339d52eb515aa4ed93bfb0ed3d1b6e974b33e5cdbf9be"
    );
}
#[test]
fn frozen_vectors_parse_with_their_transaction_ids() {
    for (wire, txid, _) in VECTORS {
        let raw = bytes(wire);
        let tx = TransactionView::parse_exact(&raw).unwrap();
        assert_eq!(hex::encode(tx.txid()), *txid);
        assert_eq!(tx.branch_id(), Some(0x3d9f_4c21));
    }
}

#[test]
fn frozen_vectors_match_the_typed_reader() {
    for (wire, _, _) in VECTORS {
        common::assert_matches_oracle(&bytes(wire));
    }
}

#[test]
fn payloads_are_borrowed_per_action_in_order() {
    for (wire, _, len) in VECTORS {
        let raw = bytes(wire);
        let tx = TransactionView::parse_exact(&raw).unwrap();
        let ironwood = tx.ironwood().unwrap();
        assert!(ironwood.has_opaque_payloads());
        assert_eq!(ironwood.actions.len(), VECTOR_ACTIONS);
        let mut previous_end = 0;
        for (action, seed) in ironwood.actions.iter().zip(1..) {
            let payload = action.opaque_payload.unwrap();
            assert_eq!(payload.as_slice(), expected_payload(*len, seed));
            // The payload is a slice of the input, right after the previous one.
            let at = offset_of(&raw, payload);
            if previous_end != 0 {
                assert_eq!(at, previous_end);
            }
            previous_end = at + payload.len();
        }
        // Orchard actions never carry opaque payloads, even next to a (4, 2) bundle.
        if let Some(orchard) = tx.orchard() {
            assert!(!orchard.has_opaque_payloads());
            assert!(orchard.actions.iter().all(|a| a.opaque_payload.is_none()));
        }
    }
}

#[test]
fn variant_zero_bundles_have_no_opaque_payloads() {
    let raw = bytes(include_str!("fixtures/v7/shielded.hex"));
    let tx = TransactionView::parse_exact(&raw).unwrap();
    let ironwood = tx.ironwood().unwrap();
    assert!(!ironwood.has_opaque_payloads());
    assert!(ironwood.actions.iter().all(|a| a.opaque_payload.is_none()));
}

/// The three v7 maps of a transaction, split into entries that the malformed-input
/// tests can edit and re-encode.
struct Maps {
    /// Version, version group, branch ID and expiry height.
    header: Vec<u8>,
    /// `(type, variant, 8-byte delta)`.
    deltas: Vec<(u64, u64, Vec<u8>)>,
    /// `(type, variant, payload)`.
    effects: Vec<(u64, u64, Vec<u8>)>,
    /// `(type, variant, payload)`.
    auths: Vec<(u64, u64, Vec<u8>)>,
}

fn read_compact(r: &mut &[u8]) -> u64 {
    let (value, used) = match r[0] {
        n @ 0..=252 => (u64::from(n), 1),
        253 => (u64::from(u16::from_le_bytes([r[1], r[2]])), 3),
        254 => (
            u64::from(u32::from_le_bytes(r[1..5].try_into().unwrap())),
            5,
        ),
        255 => (u64::from_le_bytes(r[1..9].try_into().unwrap()), 9),
    };
    *r = &r[used..];
    value
}

fn compact(n: u64) -> Vec<u8> {
    match n {
        0..=252 => vec![n as u8],
        253..=0xffff => [&[253][..], &(n as u16).to_le_bytes()].concat(),
        _ => [&[254][..], &(n as u32).to_le_bytes()].concat(),
    }
}

impl Maps {
    fn split(raw: &[u8]) -> Self {
        let header = raw[..16].to_vec();
        let mut r = &raw[16..];
        let deltas = (0..read_compact(&mut r))
            .map(|_| {
                let ty = read_compact(&mut r);
                let variant = read_compact(&mut r);
                let delta = r[..8].to_vec();
                r = &r[8..];
                (ty, variant, delta)
            })
            .collect();
        let payloads = |r: &mut &[u8]| -> Vec<(u64, u64, Vec<u8>)> {
            (0..read_compact(r))
                .map(|_| {
                    let ty = read_compact(r);
                    let variant = read_compact(r);
                    let len = read_compact(r) as usize;
                    let payload = r[..len].to_vec();
                    *r = &r[len..];
                    (ty, variant, payload)
                })
                .collect()
        };
        let effects = payloads(&mut r);
        let auths = payloads(&mut r);
        assert!(r.is_empty());
        Maps {
            header,
            deltas,
            effects,
            auths,
        }
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = self.header.clone();
        out.extend(compact(self.deltas.len() as u64));
        for (ty, variant, delta) in &self.deltas {
            out.extend(compact(*ty));
            out.extend(compact(*variant));
            out.extend(delta);
        }
        for map in [&self.effects, &self.auths] {
            out.extend(compact(map.len() as u64));
            for (ty, variant, payload) in map {
                out.extend(compact(*ty));
                out.extend(compact(*variant));
                out.extend(compact(payload.len() as u64));
                out.extend(payload);
            }
        }
        out
    }

    fn ironwood(map: &mut [(u64, u64, Vec<u8>)]) -> &mut (u64, u64, Vec<u8>) {
        map.iter_mut().find(|(ty, _, _)| *ty == 4).unwrap()
    }

    /// Replace the two payloads after the flags.
    fn with_opaque_payload_tail(mut self, tail: &[u8]) -> Vec<u8> {
        let payload = &mut Self::ironwood(&mut self.effects).2;
        payload.truncate(1 + VECTOR_ACTIONS * ACTION_SIZE + 1);
        payload.extend_from_slice(tail);
        self.encode()
    }

    /// Replaces the whole Ironwood effecting payload with `payload`.
    fn with_ironwood_effects(mut self, payload: Vec<u8>) -> Vec<u8> {
        Self::ironwood(&mut self.effects).2 = payload;
        self.encode()
    }
}

fn shielding() -> Maps {
    Maps::split(&bytes(SHIELDING))
}
fn mixed() -> Maps {
    Maps::split(&bytes(MIXED))
}
fn tail(len: usize, seeds: &[u8]) -> Vec<u8> {
    let mut tail = Vec::new();
    for seed in seeds {
        tail.extend(expected_payload(len, *seed));
    }
    tail
}

fn err(raw: &[u8]) -> DecodeError {
    TransactionView::parse_exact(raw).expect_err("must be rejected")
}

#[test]
fn the_split_maps_re_encode_exactly() {
    for (wire, _, len) in VECTORS {
        assert_eq!(Maps::split(&bytes(wire)).encode(), bytes(wire));
        // And the opaque payloads tail the tests rebuild is the vector's own.
        assert_eq!(
            Maps::split(&bytes(wire)).with_opaque_payload_tail(&tail(*len, &[1, 2])),
            bytes(wire)
        );
    }
}

#[test]
fn payloads_have_exact_width() {
    let body = tail(1600, &[1, 2]);
    for size in [0, 1, 1600, 3199, 3201, 4800] {
        let raw = shielding().with_opaque_payload_tail(&vec![0; size]);
        assert!(TransactionView::parse_exact(&raw).is_err());
    }
    for mut prefix in [compact(1600), compact(0)] {
        prefix.extend_from_slice(&body);
        assert!(
            TransactionView::parse_exact(&shielding().with_opaque_payload_tail(&prefix)).is_err()
        );
    }
}
#[test]
fn an_opaque_payload_bundle_with_no_actions_is_rejected_in_both_shapes() {
    // The action count alone.
    assert_eq!(
        err(&mixed().with_ironwood_effects(compact(0))),
        DecodeError::InvalidV7("empty action bundle")
    );
    // The action count, the flags byte and an opaque payload length.
    let flags = Maps::ironwood(&mut mixed().effects).2[1 + VECTOR_ACTIONS * ACTION_SIZE];
    assert_eq!(
        err(&mixed().with_ironwood_effects([compact(0), vec![flags], compact(1)].concat())),
        DecodeError::InvalidV7("empty action bundle")
    );
}

#[test]
fn trailing_bytes_after_the_transaction_are_rejected() {
    for (wire, _, _) in VECTORS {
        let mut raw = bytes(wire);
        raw.push(0);
        assert_eq!(err(&raw), DecodeError::TrailingBytes { count: 1 });
    }
}

#[test]
fn every_map_must_name_the_same_ironwood_variant() {
    let mut maps = shielding();
    Maps::ironwood(&mut maps.deltas).1 = 0;
    assert_eq!(
        err(&maps.encode()),
        DecodeError::MismatchedBundleVariant {
            bundle_type: 4,
            first: 0,
            second: 2
        }
    );

    let mut maps = shielding();
    Maps::ironwood(&mut maps.effects).1 = 0;
    assert_eq!(
        err(&maps.encode()),
        DecodeError::MismatchedBundleVariant {
            bundle_type: 4,
            first: 2,
            second: 0
        }
    );

    let mut maps = shielding();
    Maps::ironwood(&mut maps.auths).1 = 0;
    assert_eq!(
        err(&maps.encode()),
        DecodeError::MismatchedBundleVariant {
            bundle_type: 4,
            first: 2,
            second: 0
        }
    );
}

#[test]
fn opaque_actions_reject_recovery_authorization() {
    let mut maps = shielding();
    Maps::ironwood(&mut maps.auths).1 = 3;
    assert_eq!(
        err(&maps.encode()),
        DecodeError::MismatchedBundleVariant {
            bundle_type: 4,
            first: 2,
            second: 3
        }
    );
}

#[test]
fn unregistered_ironwood_variants_and_other_pools_at_variant_two_are_rejected() {
    for variant in [1, 4] {
        let mut maps = shielding();
        Maps::ironwood(&mut maps.deltas).1 = variant;
        Maps::ironwood(&mut maps.effects).1 = variant;
        Maps::ironwood(&mut maps.auths).1 = variant;
        assert_eq!(
            err(&maps.encode()),
            DecodeError::UnsupportedBundle {
                bundle_type: 4,
                variant: variant as usize
            }
        );
    }

    // Orchard has no opaque payload variant.
    let mut maps = mixed();
    for map in [&mut maps.deltas, &mut maps.effects, &mut maps.auths] {
        map.iter_mut().find(|(ty, _, _)| *ty == 3).unwrap().1 = 2;
    }
    assert_eq!(
        err(&maps.encode()),
        DecodeError::UnsupportedBundle {
            bundle_type: 3,
            variant: 2
        }
    );
}

#[test]
fn the_variant_zero_encoding_of_an_opaque_payload_bundle_is_rejected() {
    // Dropping the variant number in all three maps leaves the opaque payloads as bytes
    // after a variant-zero bundle.
    let mut maps = mixed();
    for map in [&mut maps.deltas, &mut maps.effects, &mut maps.auths] {
        Maps::ironwood(map).1 = 0;
    }
    assert_eq!(
        err(&maps.encode()),
        DecodeError::InvalidV7("trailing bytes in bundle")
    );
}

fn txid(raw: &[u8]) -> [u8; 32] {
    TransactionView::parse_exact(raw).unwrap().txid()
}

#[test]
fn opaque_payloads_are_committed_by_the_transaction_id() {
    for (wire, _, len) in VECTORS {
        let original = txid(&bytes(wire));
        let maps = || Maps::split(&bytes(wire));

        // One bit of either payload, at its first, middle and last byte.
        for action in 0..VECTOR_ACTIONS {
            for at in [0, len / 2, len - 1] {
                let mut tail = tail(*len, &[1, 2]);
                tail[action * len + at] ^= 1;
                assert_ne!(txid(&maps().with_opaque_payload_tail(&tail)), original);
            }
        }

        // The two payloads swapped.
        assert_ne!(
            txid(&maps().with_opaque_payload_tail(&tail(*len, &[2, 1]))),
            original
        );
    }
}

/// A minimal v7 coinbase payload: a nonzero height, a zero amount, no lockbox
/// deposits, no miner data and no miner signals.
fn coinbase_payload() -> Vec<u8> {
    let mut payload = 5u32.to_le_bytes().to_vec();
    payload.extend([0; 8]);
    payload.extend([0, 0, 0]);
    payload
}

#[test]
fn coinbase_accepts_opaque_payloads_with_spends_disabled() {
    for (wire, _, _) in VECTORS {
        let mut maps = Maps::split(&bytes(wire));
        maps.deltas.retain(|(ty, _, _)| *ty == 4);
        maps.effects.retain(|(ty, _, _)| *ty == 4);
        maps.auths.retain(|(ty, _, _)| *ty == 4);
        Maps::ironwood(&mut maps.effects).2[1 + VECTOR_ACTIONS * ACTION_SIZE] &= !1;
        maps.effects.insert(0, (1, 0, coinbase_payload()));
        let raw = maps.encode();
        assert!(TransactionView::parse_exact(&raw).unwrap().is_coinbase());
        common::assert_matches_oracle(&raw);
    }
}

/// Replaces the consensus branch ID in the header (bytes 8 to 12).
fn with_branch(wire: &str, branch_id: u32) -> Vec<u8> {
    let mut raw = bytes(wire);
    raw[8..12].copy_from_slice(&branch_id.to_le_bytes());
    raw
}

/// The variant is rejected under NU8, the one known branch that allows v7 but not
/// the variant, accepted under NU9, and accepted under a branch ID this reader does
/// not know, which may be a later upgrade.
#[test]
fn the_opaque_payload_variant_is_rejected_before_nu9() {
    let nu8 = u32::from(BranchId::Nu8);
    let nu9 = u32::from(BranchId::Nu9);
    for (wire, _, _) in VECTORS {
        assert_eq!(bytes(wire)[8..12], nu9.to_le_bytes());
        assert_eq!(
            err(&with_branch(wire, nu8)),
            DecodeError::OpaquePayloadsNotActiveInBranch { branch_id: nu8 }
        );
        let unknown = 0x7a6b_5c4d;
        assert!(BranchId::try_from(unknown).is_err());
        assert!(TransactionView::parse_exact(&with_branch(wire, unknown)).is_ok());
    }
}

#[test]
fn signed_ironwood_payment_matches_common_and_frozen_txid() {
    let raw = bytes(include_str!("fixtures/v7/signed_ironwood.hex"));
    let view = common::assert_matches_oracle(&raw);
    assert_eq!(
        hex::encode(view.txid()),
        "9864a0ceb58578ebea7bfb5d8134146df3c32fb7b2b1b7a8c25dc55a5500eb73"
    );
}
