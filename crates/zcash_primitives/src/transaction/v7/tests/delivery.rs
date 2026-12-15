//! Tests of the Ironwood delivery variant, `(4, 2)`: an Ironwood bundle whose effecting
//! data ends with one opaque byte string per action, active from NU9.

// The tests use `std` even when the crate is built without it.
extern crate std;

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use assert_matches::assert_matches;
use orchard::bundle::{
    delivery::{DeliveryBytes, MAX_DELIVERY_LEN},
    testing::with_delivery_unchecked,
};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};
use zcash_protocol::consensus::BranchId;

use super::delivery_vectors::TEST_VECTORS;
use super::transaction::{
    Shape, VectorParts, all_signature_digests, arb_vector_parts, position, rich_coinbase_shape,
    shaped_tx, shielding_shape, standard_shape, verifying_vector, with_spent_outputs,
    write_vector_for_oracle,
};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxIdDigester, TxVersion,
    v7::{
        BundleData, BundleId, BundleRuleError, BundleType, BundleVariant, DigestError, Envelope,
        EnvelopeError, Header, MapKind, ValuePoolDelta,
    },
};

/// The delivery lengths that the round trips cover: the empty string, the boundaries of
/// the one-byte and three-byte `CompactSize` length prefixes, the largest permitted
/// length, and lengths around the sizes of ML-KEM-768 and ML-KEM-1024 ciphertexts.
const LENGTHS: [usize; 9] = [0, 32, 252, 253, 1088, 1120, 1568, 1600, 2048];

/// The delivery vector that spends from every pool, with delivery data of 253 and 2048
/// bytes.
const MIXED: usize = 0;
/// The delivery vector that shields transparent inputs, with two empty delivery strings.
const EMPTY: usize = 1;
/// The delivery vector that shields transparent inputs, with delivery data of 32 and 1600
/// bytes.
const SHIELDING: usize = 2;

/// The shape and delivery lengths of each frozen delivery vector, in order.
fn delivery_vector_shapes() -> [(Shape, [usize; 2]); 3] {
    [
        (standard_shape(), [253, MAX_DELIVERY_LEN]),
        (shielding_shape(), [0, 0]),
        (shielding_shape(), [32, 1600]),
    ]
}

/// A delivery string of `len` bytes that differs for each `seed`.
fn entry(len: usize, seed: u8) -> DeliveryBytes {
    DeliveryBytes::from_bytes(
        (0..len)
            .map(|i| i.to_le_bytes()[0].wrapping_mul(151).wrapping_add(seed))
            .collect(),
    )
    .unwrap()
}

fn entries(lengths: &[usize]) -> Vec<DeliveryBytes> {
    lengths
        .iter()
        .zip(1..)
        .map(|(len, seed)| entry(*len, seed))
        .collect()
}

fn runner() -> TestRunner {
    TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    )
}

fn vector_parts(runner: &mut TestRunner) -> VectorParts {
    arb_vector_parts().new_tree(runner).unwrap().current()
}

/// Rebuilds `tx` for the consensus branch `branch`, with `delivery`, if given, attached
/// to its Ironwood bundle in place of any it has.
fn rebuild(
    tx: &TransactionData<Authorized>,
    branch: BranchId,
    delivery: Option<Vec<DeliveryBytes>>,
) -> Result<TransactionData<Authorized>, BundleRuleError> {
    let ironwood = tx.ironwood_bundle().cloned().map(|bundle| match delivery {
        Some(delivery) => with_delivery_unchecked(bundle, delivery).unwrap(),
        None => bundle,
    });
    TransactionData::from_parts_v7_with_pq(
        branch,
        tx.lock_time(),
        tx.expiry_height(),
        tx.transparent_bundle().cloned(),
        tx.sapling_bundle().cloned(),
        tx.orchard_bundle().cloned(),
        ironwood,
        tx.v7_fields().cloned().unwrap(),
        tx.pq_parts().cloned(),
    )
}

fn encode(tx: &Transaction) -> Vec<u8> {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    bytes
}

fn encoded_len(delivery: &[DeliveryBytes]) -> usize {
    let mut bytes = Vec::new();
    for entry in delivery {
        entry.write(&mut bytes).unwrap();
    }
    bytes.len()
}

/// Writes the delivery vectors with their digests for the independent Python oracle, to
/// the file named by `V7_DELIVERY_VECTOR_DUMP`. The frozen vectors in
/// `delivery_vectors.rs` were made this way; `scripts/zip248/README.md` describes how to
/// check and format them.
#[test]
#[ignore = "generates vectors for the Python oracle"]
fn dump_delivery_vectors_for_oracle() {
    let mut runner = runner();
    let mut out = String::new();
    for (shape, lengths) in delivery_vector_shapes() {
        let (tx, spent) = shaped_tx(&vector_parts(&mut runner), shape);
        let tx = rebuild(&tx, BranchId::Nu9, Some(entries(&lengths)))
            .unwrap()
            .freeze()
            .unwrap();
        write_vector_for_oracle(&mut out, &tx, spent);
    }
    std::fs::write(std::env::var("V7_DELIVERY_VECTOR_DUMP").unwrap(), out).unwrap();
}

#[test]
fn delivery_vectors_match() {
    assert_eq!(TEST_VECTORS.len(), delivery_vector_shapes().len());
    for (tv, (_, lengths)) in TEST_VECTORS.iter().zip(delivery_vector_shapes()) {
        let (tx, verifying) = verifying_vector(tv);
        assert_eq!(tx.consensus_branch_id(), BranchId::Nu9);
        assert_eq!(
            tx.ironwood_bundle().unwrap().delivery(),
            Some(&entries(&lengths)[..])
        );
        assert_eq!(hex::encode(tx.txid().as_ref()), tv.txid, "{}", tv.bundles);
        assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), tv.auth_digest);
        assert_eq!(hex::encode(encode(&tx)), tv.tx);

        // The envelope path decodes each payload on its own and must agree.
        let envelope = Envelope::read(&encode(&tx)[..]).unwrap();
        assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
        assert_eq!(
            envelope.auth_digest(|_| None).unwrap(),
            tx.auth_commitment()
        );

        let txid_parts = verifying.digest(TxIdDigester);
        let digests = all_signature_digests(&verifying, &txid_parts, &[]);
        assert_eq!(digests.len(), tv.sighashes.len());
        for ((label, digest), (expected_label, expected)) in digests.iter().zip(tv.sighashes) {
            assert_eq!(label, expected_label);
            assert_eq!(&hex::encode(digest), expected, "{label} in {}", tv.bundles);
        }
    }
}

/// Changing a transaction's authorization state keeps its delivery data, and so its
/// txid and authorizing digest.
#[test]
fn delivery_survives_map_authorization() {
    for tv in TEST_VECTORS {
        let (tx, _) = verifying_vector(tv);
        let delivery = tx.ironwood_bundle().unwrap().delivery().unwrap().to_vec();
        let mapped = tx.clone().into_data().map_authorization((), (), ());
        assert_eq!(
            mapped.ironwood_bundle().unwrap().delivery(),
            Some(&delivery[..])
        );
        let frozen = mapped.freeze().unwrap();
        assert_eq!(frozen.txid(), tx.txid());
        assert_eq!(frozen.auth_commitment(), tx.auth_commitment());
    }
}

/// Each delivery length round-trips through the typed and the envelope encodings, next
/// to an action with a different length, in a transaction with transparent, Sapling,
/// Orchard, and Ironwood bundles. All three maps name the delivery variant.
#[test]
fn delivery_round_trips_at_each_length() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), standard_shape());
    for (i, len) in LENGTHS.iter().enumerate() {
        let delivery = vec![entry(*len, 7), entry(LENGTHS[(i + 1) % LENGTHS.len()], 8)];
        let tx = rebuild(&tx, BranchId::Nu9, Some(delivery.clone()))
            .unwrap()
            .freeze()
            .unwrap();
        let bytes = encode(&tx);

        let decoded = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
        assert_eq!(
            decoded.ironwood_bundle().unwrap().delivery(),
            Some(&delivery[..])
        );
        assert_eq!(decoded.txid(), tx.txid());
        assert_eq!(decoded.auth_commitment(), tx.auth_commitment());
        assert_eq!(encode(&decoded), bytes, "length {len}");

        let envelope = Envelope::read(&bytes[..]).unwrap();
        assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
        assert_eq!(
            envelope.auth_digest(|_| None).unwrap(),
            tx.auth_commitment()
        );
        let (_, deltas, effects, auths) = envelope.into_parts();
        let ironwood = |bundles: Vec<BundleId>| {
            bundles
                .into_iter()
                .filter(|id| id.bundle_type == BundleType::IRONWOOD)
                .collect::<Vec<_>>()
        };
        for ids in [
            deltas.iter().map(|d| d.bundle).collect(),
            effects.iter().map(|e| e.bundle).collect(),
            auths.iter().map(|a| a.bundle).collect(),
        ] {
            assert_eq!(ironwood(ids), [BundleId::IRONWOOD_DELIVERY]);
        }
        // The delivery entries end the effecting payload.
        let payload = &effects[position(&effects, BundleType::IRONWOOD)].data;
        let mut tail = Vec::new();
        for entry in &delivery {
            entry.write(&mut tail).unwrap();
        }
        assert!(payload.ends_with(&tail));
    }
}

/// Variant 0 stays valid under NU9: each variant 0 vector, moved to NU9, keeps variant 0
/// in every map and decodes without delivery data.
#[test]
fn variant_0_stays_valid_under_nu9() {
    for tv in super::vectors::TEST_VECTORS {
        let (tx, _) = verifying_vector(tv);
        let nu9 = rebuild(&tx, BranchId::Nu9, None).unwrap().freeze().unwrap();
        let bytes = encode(&nu9);
        let decoded = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
        assert_eq!(decoded.txid(), nu9.txid());
        assert!(
            decoded
                .ironwood_bundle()
                .is_none_or(|b| b.delivery().is_none())
        );
        let (_, deltas, effects, auths) = Envelope::read(&bytes[..]).unwrap().into_parts();
        assert!(
            deltas
                .iter()
                .map(|d| d.bundle)
                .chain(effects.iter().chain(&auths).map(|b| b.bundle))
                .all(|id| id.variant == BundleVariant::V0),
            "{}",
            tv.bundles
        );
    }
}

/// The digests of `tx` that commit to its effecting data: its txid and the digest of
/// each signature.
fn effect_digests(tx: &Transaction) -> (Vec<u8>, Vec<(String, [u8; 32])>) {
    // The spent outputs are arbitrary: both transactions compared spend the same ones.
    let inputs = tx.transparent_bundle().map_or(0, |b| b.vin.len());
    let spent = super::transaction::SpentOutputs {
        reads: Default::default(),
        amounts: vec![zcash_protocol::value::Zatoshis::ZERO; inputs],
        script_pubkeys: vec![
            ::transparent::address::Script(zcash_script::script::Code(vec![]));
            inputs
        ],
    };
    let verifying = with_spent_outputs(tx, spent);
    let txid_parts = verifying.digest(TxIdDigester);
    (
        tx.txid().as_ref().to_vec(),
        all_signature_digests(&verifying, &txid_parts, &[]),
    )
}

/// The delivery variant changes the txid, the authorizing data commitment, and every
/// signature digest, even with only empty delivery strings. Changing one delivery byte
/// changes the txid and every signature digest. The authorizing data commitment does not
/// depend on the effecting data, so it does not change with a delivery byte.
#[test]
fn delivery_is_committed_by_the_txid_and_every_signature() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), standard_shape());
    let freeze = |delivery| {
        rebuild(&tx, BranchId::Nu9, delivery)
            .unwrap()
            .freeze()
            .unwrap()
    };
    let without = freeze(None);
    let empty = freeze(Some(entries(&[0, 0])));
    let some = freeze(Some(entries(&[32, 1088])));
    let mut flipped_entries = entries(&[32, 1088]);
    let mut bytes = flipped_entries[1].as_bytes().to_vec();
    bytes[1000] ^= 1;
    flipped_entries[1] = DeliveryBytes::from_bytes(bytes).unwrap();
    let flipped = freeze(Some(flipped_entries));

    assert_ne!(without.auth_commitment(), empty.auth_commitment());
    assert_eq!(some.auth_commitment(), flipped.auth_commitment());
    assert_eq!(empty.auth_commitment(), some.auth_commitment());
    for (a, b) in [(&without, &empty), (&empty, &some), (&some, &flipped)] {
        let (txid_a, sigs_a) = effect_digests(a);
        let (txid_b, sigs_b) = effect_digests(b);
        assert_ne!(txid_a, txid_b);
        assert_eq!(sigs_a.len(), sigs_b.len());
        for ((label, digest_a), (_, digest_b)) in sigs_a.iter().zip(&sigs_b) {
            assert_ne!(digest_a, digest_b, "{label}");
        }
    }
}

/// Re-encodes the delivery vector at `index` after `edit` changes its envelope.
fn edit_vector(
    index: usize,
    edit: impl FnOnce(&mut Header, &mut Vec<ValuePoolDelta>, &mut Vec<BundleData>, &mut Vec<BundleData>),
) -> Result<Vec<u8>, EnvelopeError> {
    edit_bytes(
        &hex::decode(TEST_VECTORS[index].tx.as_bytes()).unwrap(),
        edit,
    )
}

fn edit_bytes(
    bytes: &[u8],
    edit: impl FnOnce(&mut Header, &mut Vec<ValuePoolDelta>, &mut Vec<BundleData>, &mut Vec<BundleData>),
) -> Result<Vec<u8>, EnvelopeError> {
    let (mut header, mut deltas, mut effects, mut auths) =
        Envelope::read(bytes).unwrap().into_parts();
    edit(&mut header, &mut deltas, &mut effects, &mut auths);
    let mut edited = Vec::new();
    Envelope::new(header, deltas, effects, auths)?
        .write(&mut edited)
        .unwrap();
    Ok(edited)
}

/// Replaces the delivery entries at the end of the Ironwood effecting payload of the
/// delivery vector at `index` with `tail`.
fn with_delivery_tail(index: usize, tail: &[u8]) -> Vec<u8> {
    let delivery = entries(&delivery_vector_shapes()[index].1);
    edit_vector(index, |_, _, effects, _| {
        let ironwood = position(effects, BundleType::IRONWOOD);
        let payload = &mut effects[ironwood].data;
        payload.truncate(payload.len() - encoded_len(&delivery));
        payload.extend_from_slice(tail);
    })
    .unwrap()
}

/// Checks that neither the typed layer nor the envelope digests accept `bytes`, whose
/// Ironwood delivery payload is malformed.
fn assert_malformed_delivery(bytes: &[u8], case: &str) {
    let err = Transaction::read(bytes, BranchId::Nu9).unwrap_err();
    // A payload that ends inside an entry runs out of bytes; any other is invalid.
    assert!(
        matches!(
            err.kind(),
            corez::io::ErrorKind::InvalidData | corez::io::ErrorKind::UnexpectedEof
        ),
        "{case}: {err}"
    );
    assert_matches!(
        Envelope::read(bytes).unwrap().txid(|_| None),
        Err(DigestError::InvalidPayload {
            bundle: BundleId::IRONWOOD_DELIVERY,
            map: MapKind::EffectBundles,
            ..
        }),
        "{case}"
    );
}

/// The first byte of a `compactSize` whose value follows as a little-endian `u16`.
const COMPACT_SIZE_U16: u8 = 0xfd;
/// The first byte of a `compactSize` whose value follows as a little-endian `u32`.
const COMPACT_SIZE_U32: u8 = 0xfe;
/// The first byte of a `compactSize` whose value follows as a little-endian `u64`.
const COMPACT_SIZE_U64: u8 = 0xff;
/// A byte that follows the last entry, where the payload must end.
const TRAILING_BYTE: u8 = 0x07;
/// The filler byte of an over-long entry.
const OVER_LONG_FILLER: u8 = 0xab;

/// `len` behind a `compactSize` prefix of `marker`, which is non-canonical (or too long)
/// for every delivery length.
fn wide_len_prefix(marker: u8, len: u64) -> Vec<u8> {
    let mut prefix = vec![marker];
    match marker {
        COMPACT_SIZE_U16 => prefix.extend_from_slice(&u16::try_from(len).unwrap().to_le_bytes()),
        COMPACT_SIZE_U32 => prefix.extend_from_slice(&u32::try_from(len).unwrap().to_le_bytes()),
        COMPACT_SIZE_U64 => prefix.extend_from_slice(&len.to_le_bytes()),
        _ => unreachable!("only the wide compactSize markers are used"),
    }
    prefix
}

#[test]
fn malformed_delivery_payloads_are_rejected() {
    const SHORT: usize = 32;
    let too_long = MAX_DELIVERY_LEN + 1;
    let mut over = wide_len_prefix(COMPACT_SIZE_U16, u64::try_from(too_long).unwrap());
    over.extend(core::iter::repeat_n(OVER_LONG_FILLER, too_long));
    let mut mixed_tail = Vec::new();
    entry(253, 1).write(&mut mixed_tail).unwrap();
    mixed_tail.extend_from_slice(&over);
    assert_malformed_delivery(&with_delivery_tail(MIXED, &mixed_tail), "2049 bytes");

    // 32 bytes behind a wide length prefix, then the second entry.
    for marker in [COMPACT_SIZE_U16, COMPACT_SIZE_U32, COMPACT_SIZE_U64] {
        let mut non_canonical = wide_len_prefix(marker, u64::try_from(SHORT).unwrap());
        non_canonical.extend_from_slice(entry(SHORT, 1).as_bytes());
        entry(1600, 2).write(&mut non_canonical).unwrap();
        assert_malformed_delivery(
            &with_delivery_tail(SHIELDING, &non_canonical),
            &format!("non-canonical length behind {marker:#x}"),
        );
        // An empty string with a wide length prefix, then the second, canonical, one.
        let mut empty = wide_len_prefix(marker, 0);
        empty.push(0);
        assert_malformed_delivery(
            &with_delivery_tail(EMPTY, &empty),
            &format!("non-canonical empty length behind {marker:#x}"),
        );
    }
    // A length that does not fit in any delivery entry, behind the widest prefix.
    assert_malformed_delivery(
        &with_delivery_tail(EMPTY, &wide_len_prefix(COMPACT_SIZE_U64, u64::MAX)),
        "u64 length",
    );

    let mut truncated = Vec::new();
    for entry in entries(&[32, 1600]) {
        entry.write(&mut truncated).unwrap();
    }
    truncated.pop();
    assert_malformed_delivery(&with_delivery_tail(SHIELDING, &truncated), "truncated");

    assert_malformed_delivery(&with_delivery_tail(EMPTY, &[0]), "missing entry");
    assert_malformed_delivery(&with_delivery_tail(EMPTY, &[]), "missing entries");
    assert_malformed_delivery(&with_delivery_tail(EMPTY, &[0, 0, 0]), "extra entry");
    assert_malformed_delivery(
        &with_delivery_tail(EMPTY, &[0, 0, TRAILING_BYTE]),
        "trailing byte",
    );
}

/// Sets the variant of every Ironwood entry in the maps chosen by `maps`, which lists the
/// delta, effecting, and authorizing maps in that order.
fn set_ironwood_variant(
    variant: BundleVariant,
    maps: [bool; 3],
) -> impl FnOnce(&mut Header, &mut Vec<ValuePoolDelta>, &mut Vec<BundleData>, &mut Vec<BundleData>)
{
    move |_, deltas, effects, auths| {
        let id = BundleId::new(BundleType::IRONWOOD, variant);
        if maps[0] {
            for delta in deltas
                .iter_mut()
                .filter(|d| d.bundle.bundle_type == BundleType::IRONWOOD)
            {
                delta.bundle = id;
            }
        }
        for (set, map) in [(maps[1], effects), (maps[2], auths)] {
            if set {
                let i = position(map, BundleType::IRONWOOD);
                map[i].bundle = id;
            }
        }
    }
}

#[test]
fn ironwood_variants_must_agree_across_the_maps() {
    for maps in [
        [false, true, true],
        [true, false, true],
        [true, true, false],
    ] {
        assert_eq!(
            edit_vector(MIXED, set_ironwood_variant(BundleVariant::V0, maps)),
            Err(EnvelopeError::InconsistentVariant(BundleType::IRONWOOD)),
            "variant 0 in the maps {maps:?}"
        );
    }
    // As variant 0, the delivery entries are trailing bytes.
    let variant_0 = edit_vector(EMPTY, set_ironwood_variant(BundleVariant::V0, [true; 3])).unwrap();
    assert!(Transaction::read(&variant_0[..], BranchId::Nu9).is_err());
    assert_matches!(
        Envelope::read(&variant_0[..]).unwrap().txid(|_| None),
        Err(DigestError::InvalidPayload {
            bundle: BundleId::IRONWOOD,
            ..
        })
    );
}

#[test]
fn other_ironwood_variants_stay_unregistered() {
    for variant in [1, 3] {
        let id = BundleId::new(BundleType::IRONWOOD, BundleVariant::new(variant));
        let bytes = edit_vector(
            EMPTY,
            set_ironwood_variant(BundleVariant::new(variant), [true; 3]),
        )
        .unwrap();
        let err = Transaction::read(&bytes[..], BranchId::Nu9).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::InvalidData);
        assert_matches!(
            Envelope::read(&bytes[..]).unwrap().txid(|_| None),
            Err(DigestError::MissingDigest(missing)) if missing == id
        );
    }
}

#[test]
fn delivery_variant_is_rejected_before_nu9() {
    let (tx, _) = verifying_vector(&TEST_VECTORS[MIXED]);
    assert_eq!(
        rebuild(&tx, BranchId::Nu8, None).unwrap_err(),
        BundleRuleError::InactiveBundleVariant {
            bundle: BundleId::IRONWOOD_DELIVERY,
            branch: BranchId::Nu8,
        }
    );

    let nu8 = edit_vector(MIXED, |header, _, _, _| {
        header.consensus_branch_id = u32::from(BranchId::Nu8);
    })
    .unwrap();
    let err = Transaction::read(&nu8[..], BranchId::Nu8).unwrap_err();
    assert_eq!(err.kind(), corez::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("not active"), "{err}");
}

#[test]
fn delivery_variant_is_rejected_in_a_coinbase_transaction() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), rich_coinbase_shape());
    assert!(tx.ironwood_bundle().is_some());
    assert!(rebuild(&tx, BranchId::Nu9, None).is_ok());
    assert_eq!(
        rebuild(&tx, BranchId::Nu9, Some(entries(&[0, 0]))).unwrap_err(),
        BundleRuleError::CoinbaseBundleVariant(BundleId::IRONWOOD_DELIVERY)
    );

    // The same transaction encoded with the delivery variant does not decode.
    let nu9 = rebuild(&tx, BranchId::Nu9, None).unwrap().freeze().unwrap();
    let coinbase = edit_bytes(&encode(&nu9), |header, deltas, effects, auths| {
        assert_eq!(header.consensus_branch_id, u32::from(BranchId::Nu9));
        set_ironwood_variant(BundleVariant::V2, [true; 3])(header, deltas, effects, auths);
        let ironwood = position(effects, BundleType::IRONWOOD);
        effects[ironwood].data.extend_from_slice(&[0, 0]);
    })
    .unwrap();
    let err = Transaction::read(&coinbase[..], BranchId::Nu9).unwrap_err();
    assert_eq!(err.kind(), corez::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("coinbase"), "{err}");
}

/// Only the v7 encoding has the delivery variant, so an earlier transaction cannot carry
/// delivery data.
#[test]
fn delivery_variant_is_rejected_before_v7() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let ironwood = tx.ironwood_bundle().unwrap().clone();
    let delivery = entries(&vec![0; ironwood.actions().len()]);
    let with_delivery = with_delivery_unchecked(ironwood, delivery).unwrap();
    let v6 = |orchard, ironwood| {
        TransactionData::<Authorized>::from_parts_v6(
            BranchId::Nu6_3,
            0,
            1u32.into(),
            None,
            None,
            orchard,
            ironwood,
        )
    };
    // In either Orchard-family slot, the bundle is an Ironwood delivery bundle.
    for (orchard, ironwood) in [
        (None, Some(with_delivery.clone())),
        (Some(with_delivery.clone()), None),
    ] {
        assert_eq!(
            v6(orchard, ironwood).err(),
            Some(BundleRuleError::BundleVariantBeforeV7(
                BundleId::IRONWOOD_DELIVERY
            ))
        );
    }

    // The v5 and v6 bundle encodings refuse it too.
    use crate::transaction::components::orchard::{write_v5_bundle, write_v6_bundle};
    type WriteBundle = fn(
        &orchard::Bundle<orchard::bundle::Authorized, zcash_protocol::value::ZatBalance>,
        &mut Vec<u8>,
    ) -> corez::io::Result<()>;
    let writes: [WriteBundle; 2] = [
        |bundle, bytes| write_v5_bundle(Some(bundle), bytes),
        |bundle, bytes| write_v6_bundle(Some(bundle), bytes),
    ];
    for write in writes {
        let mut bytes = Vec::new();
        let err = write(&with_delivery, &mut bytes).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::InvalidInput);
        assert!(bytes.is_empty(), "nothing is written before the refusal");
    }
}

/// The v5 constructor takes only the Orchard slot, which cannot hold delivery data.
#[test]
#[should_panic(expected = "only a v7 transaction can carry delivery data")]
fn v5_constructor_refuses_delivery_data() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let ironwood = tx.ironwood_bundle().unwrap().clone();
    let delivery = entries(&vec![0; ironwood.actions().len()]);
    TransactionData::<Authorized>::from_parts(
        TxVersion::V5,
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(with_delivery_unchecked(ironwood, delivery).unwrap()),
    );
}

/// Arbitrary NU9 Ironwood bundles round-trip with their delivery data.
#[test]
fn arbitrary_nu9_ironwood_bundles_round_trip() {
    let strategy =
        crate::transaction::components::orchard::testing::arb_ironwood_bundle_for_branch(
            TxVersion::V7,
            BranchId::Nu9,
        )
        .prop_filter_map("needs a bundle with delivery data", |b| {
            b.filter(|b| b.delivery().is_some())
        });
    let mut runner = runner();
    for _ in 0..4 {
        let bundle = strategy.new_tree(&mut runner).unwrap().current();
        let tx = TransactionData::<Authorized>::from_parts_v7(
            BranchId::Nu9,
            0,
            1u32.into(),
            None,
            None,
            None,
            Some(bundle.clone()),
            Default::default(),
        )
        .unwrap()
        .freeze()
        .unwrap();
        let decoded = Transaction::read(&encode(&tx)[..], BranchId::Nu9).unwrap();
        assert_eq!(
            decoded.ironwood_bundle().unwrap().delivery(),
            bundle.delivery()
        );
        assert_eq!(decoded.txid(), tx.txid());
    }
}
