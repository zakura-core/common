//! Frozen Common v7 encodings and independently computed transaction IDs.
mod common;
use zcash_transaction_wire::{DecodeError, TransactionView, TxVersion};

const VECTORS: &[(&str, &str)] = &[
    (
        include_str!("fixtures/v7/shielded.hex"),
        "b4b5170da6cc5b5d6a52b71749beb62823cc5f32051dff76d268e65040473c72",
    ),
    (
        include_str!("fixtures/v7/removal.hex"),
        "a091ed255c2a01b03fa467e4e9fe9cb87bf4668721a810beddeeea1e98e53406",
    ),
    (
        include_str!("fixtures/v7/mixed.hex"),
        "bf2c40320aa50fbe578818378378c6a59cdc23f5051b77bb119f3d5b08b7227c",
    ),
    (
        include_str!("fixtures/v7/pq_only.hex"),
        "d765acc70476c25586e2abb1a03674ad656112465515558bb320f6df3996093d",
    ),
    (
        include_str!("fixtures/v7/coinbase.hex"),
        "c59326e8091f823136ca0e2032f0813a5cd8a492da134835c1e646b175476602",
    ),
];
#[test]
fn every_v7_transaction_has_the_expected_id_and_block_boundary() {
    let block: Vec<_> = VECTORS
        .iter()
        .flat_map(|(tx, _)| hex::decode(tx.trim()).unwrap())
        .collect();
    let mut rest = block.as_slice();
    for (wire, id) in VECTORS {
        let (tx, remaining) = TransactionView::parse_prefix(rest).unwrap();
        assert_eq!(tx.version(), TxVersion::V7);
        assert_eq!(hex::encode(tx.raw()), wire.trim());
        assert_eq!(hex::encode(tx.txid()), *id);
        rest = remaining;
    }
    assert!(rest.is_empty());
}
#[test]
fn mixed_outputs_keep_their_shared_indices_and_spending_conditions() {
    let bytes = hex::decode(include_str!("fixtures/v7/mixed.hex").trim()).unwrap();
    let tx = TransactionView::parse_exact(&bytes).unwrap();
    let fields = tx.v7().unwrap();
    assert_eq!(tx.transparent_outputs().len(), 2);
    assert_eq!(tx.transparent_inputs().len(), 1);
    assert_eq!(tx.lock_time(), 2_999_990);
    assert_eq!(fields.pq_inputs()[0].prevout_index, 5);
    assert_eq!(fields.pq_inputs()[0].prevout_txid, &[2; 32]);
    assert_eq!(fields.pq_inputs()[1].script_sig, &[1, 0x51]);
    let out = &fields.pq_outputs()[0];
    assert_eq!(
        (
            out.outpoint_index,
            out.value.into_u64(),
            out.format,
            out.scheme
        ),
        (2, 400, 0, 1)
    );
    assert_eq!(out.commitment, &[0x11; 32]);
    assert_eq!(fields.pq_outputs()[1].outpoint_index, 3);
}
#[test]
fn shielded_fields_coinbase_and_monetary_removals_are_visible() {
    let bytes = hex::decode(include_str!("fixtures/v7/shielded.hex").trim()).unwrap();
    let tx = TransactionView::parse_exact(&bytes).unwrap();
    assert!(tx.sapling().is_some() && tx.orchard().is_some() && tx.ironwood().is_some());
    assert!(!tx.is_coinbase());
    assert_eq!(i64::from(tx.sapling_value_balance()), -300_000);
    assert_eq!(i64::from(tx.orchard_value_balance()), 200_000);
    assert_eq!(i64::from(tx.ironwood_value_balance()), -1_130_000);
    let bytes = hex::decode(include_str!("fixtures/v7/coinbase.hex").trim()).unwrap();
    let tx = TransactionView::parse_exact(&bytes).unwrap();
    assert!(tx.is_coinbase());
    assert_eq!(tx.v7().unwrap().coinbase_height(), Some(3_000_001));
    assert_eq!(tx.v7().unwrap().pq_outputs()[0].outpoint_index, 0);
    let bytes = hex::decode(include_str!("fixtures/v7/removal.hex").trim()).unwrap();
    let tx = TransactionView::parse_exact(&bytes).unwrap();
    assert_eq!(
        i64::from(tx.v7().unwrap().monetary_removal_delta()),
        -1_000_000
    );
    assert_eq!(i64::from(tx.v7().unwrap().fee_delta()), -20_000);
}
#[test]
fn maps_are_canonical_and_unrecognized_bundles_are_explicit() {
    let header = hex::decode("0700008020a387879230e14200000000").unwrap();
    for maps in [
        "01060000000000000000000000",
        "000001000000",
        "000105000000",
        "000002000000000000",
    ] {
        let mut bytes = header.clone();
        bytes.extend(hex::decode(maps).unwrap());
        assert!(TransactionView::parse_exact(&bytes).is_err());
    }
    let mut bytes = header;
    bytes.extend([0, 1, 9, 0, 0, 0]);
    assert!(matches!(
        TransactionView::parse_exact(&bytes),
        Err(DecodeError::UnsupportedBundle {
            bundle_type: 9,
            variant: 0
        })
    ));
}

#[test]
fn supported_fixtures_match_the_typed_reader_field_for_field() {
    for wire in [
        include_str!("fixtures/v7/shielded.hex"),
        include_str!("fixtures/v7/mixed.hex"),
        include_str!("fixtures/v7/pq_only.hex"),
        include_str!("fixtures/v7/coinbase.hex"),
    ] {
        common::assert_matches_oracle(&hex::decode(wire.trim()).unwrap());
    }
}

use zcash_primitives::transaction::v7::{BundleType, Envelope};

#[test]
fn v7_maps_match_common_including_monetary_removal() {
    for (wire, _) in VECTORS {
        let bytes = hex::decode(wire.trim()).unwrap();
        let envelope = Envelope::read(&bytes[..]).unwrap();
        let tx = TransactionView::parse_exact(&bytes).unwrap();
        let fields = tx.v7().unwrap();
        for ty in 0..=6 {
            assert_eq!(
                i64::from(fields.value_pool_delta(ty).unwrap()),
                envelope.value_pool_delta(BundleType::new(ty.into()))
            );
        }
        assert_eq!(
            i64::from(fields.fee_delta()),
            envelope.value_pool_delta(BundleType::FEE)
        );
        assert_eq!(
            i64::from(fields.monetary_removal_delta()),
            envelope.value_pool_delta(BundleType::NSM)
        );
        assert_eq!(
            fields.coinbase_payload(),
            envelope
                .effect_bundle(BundleType::COINBASE)
                .map(|b| b.data.as_slice())
        );
    }
}

#[test]
fn v7_id_excludes_input_scripts_but_commits_to_pq_outputs() {
    let mut bytes = hex::decode(include_str!("fixtures/v7/mixed.hex").trim()).unwrap();
    let tx = common::assert_matches_oracle(&bytes);
    let id = tx.txid();
    let fields = tx.v7().unwrap();
    let script = fields.pq_inputs()[0].script_sig.as_ptr() as usize - bytes.as_ptr() as usize;
    let commitment = fields.pq_outputs()[0].commitment.as_ptr() as usize - bytes.as_ptr() as usize;
    bytes[script] ^= 1;
    assert_eq!(common::assert_matches_oracle(&bytes).txid(), id);
    bytes[script] ^= 1;
    bytes[commitment] ^= 1;
    assert_ne!(common::assert_matches_oracle(&bytes).txid(), id);
}

fn coinbase_bytes(height: u32, deposits: &[(u8, u64)], data_len: u8, codes: &[u8]) -> Vec<u8> {
    let bytes = hex::decode(include_str!("fixtures/v7/coinbase.hex").trim()).unwrap();
    let (header, deltas, mut effects, auth) = Envelope::read(&bytes[..]).unwrap().into_parts();
    let payload = &mut effects
        .iter_mut()
        .find(|b| b.bundle.bundle_type == BundleType::COINBASE)
        .unwrap()
        .data;
    payload.clear();
    payload.extend(height.to_le_bytes());
    payload.extend(100u64.to_le_bytes());
    payload.push(deposits.len() as u8);
    for &(id, value) in deposits {
        payload.push(id);
        payload.extend(value.to_le_bytes());
    }
    payload.push(data_len);
    payload.extend(vec![0; data_len as usize]);
    payload.push(codes.len() as u8);
    for &code in codes {
        payload.extend([code, 0]);
    }
    if !codes.is_empty() {
        payload.extend([0; 16]);
    }
    let mut wire = Vec::new();
    Envelope::new(header, deltas, effects, auth)
        .unwrap()
        .write(&mut wire)
        .unwrap();
    wire
}

#[test]
fn coinbase_checks_local_encoding_limits() {
    let valid = coinbase_bytes(1, &[(0, 1), (1, 1)], 94, &[0, 1]);
    common::assert_matches_oracle(&valid);
    for malformed in [
        coinbase_bytes(0, &[], 0, &[]),
        coinbase_bytes(1, &[(0, 0)], 0, &[]),
        coinbase_bytes(1, &[(1, 1), (1, 1)], 0, &[]),
        coinbase_bytes(1, &[(2, 1), (1, 1)], 0, &[]),
        coinbase_bytes(1, &[], 95, &[]),
        coinbase_bytes(1, &[], 0, &[1, 1]),
        coinbase_bytes(1, &[], 0, &[2, 1]),
    ] {
        assert!(matches!(
            TransactionView::parse_exact(&malformed),
            Err(DecodeError::InvalidV7(_))
        ));
    }
}

#[test]
fn v7_future_branch_ids_decode_and_match_independent_zip248_txid() {
    let future_branch = 0x9999_0001_u32;
    for (wire, nu8_id) in VECTORS {
        let mut bytes = hex::decode(wire.trim()).unwrap();
        bytes[8..12].copy_from_slice(&future_branch.to_le_bytes());

        let tx = TransactionView::parse_exact(&bytes).expect("future v7 branch ID decodes");
        assert_eq!(tx.version(), TxVersion::V7);
        assert_eq!(tx.branch_id(), Some(future_branch));
        assert_ne!(hex::encode(tx.txid()), *nu8_id);

        // Common's ZIP 248 Envelope accepts arbitrary u32 consensus_branch_id and
        // computes the full ZIP 248 txid for all registered effect bundles.
        let envelope = Envelope::read(&bytes[..]).expect("Common envelope reads future branch ID");
        assert_eq!(envelope.header().consensus_branch_id, future_branch);
        let expected = envelope
            .txid(|_| None)
            .expect("Common envelope computes txid for registered bundles");
        assert_eq!(tx.txid(), *expected.as_ref());
    }

    // Minimal v7 transaction with only a delta-only NSM burn (no effect bundles):
    // Envelope::txid computes the complete ZIP 248 root without any bundle callback.
    let mut delta_only = hex::decode("0700008020a38787").unwrap();
    delta_only.extend_from_slice(&future_branch.to_le_bytes());
    delta_only.extend_from_slice(&0u32.to_le_bytes()); // expiry_height = 0
    delta_only.push(1); // 1 delta entry
    delta_only.extend_from_slice(&[6, 0]); // BundleType::NSM (6), variant 0
    delta_only.extend_from_slice(&(-1_000i64).to_le_bytes());
    delta_only.extend_from_slice(&[0, 0]); // empty effects and auth maps

    let envelope = Envelope::read(&delta_only[..]).unwrap();
    let expected = envelope.txid(|_| None).unwrap();
    let tx = TransactionView::parse_exact(&delta_only).unwrap();
    assert_eq!(tx.branch_id(), Some(future_branch));
    assert_eq!(tx.txid(), *expected.as_ref());
}

#[test]
fn v7_coinbase_uses_its_own_bundle_instead_of_null_inputs() {
    let bytes = hex::decode(include_str!("fixtures/v7/mixed.hex").trim()).unwrap();
    let view = TransactionView::parse_exact(&bytes).unwrap();
    for (prevout, error) in [
        (
            view.transparent_inputs()[0].prevout_txid,
            "null legacy prevout",
        ),
        (
            view.v7().unwrap().pq_inputs()[0].prevout_txid,
            "null PQ prevout",
        ),
    ] {
        let offset = common::offset_of(&bytes, prevout);
        let mut changed = bytes.clone();
        changed[offset..offset + 32].fill(0);
        changed[offset + 32..offset + 36].fill(0xff);
        assert_eq!(
            TransactionView::parse_exact(&changed).unwrap_err(),
            DecodeError::InvalidV7(error)
        );
    }
}
