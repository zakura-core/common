//! Tests of the Ironwood delivery variant, `(4, 2)`: an Ironwood bundle whose effecting
//! data ends with the length of its delivery entries and then one entry of that length
//! per action, active from NU9.

// The tests use `std` even when the crate is built without it.
extern crate std;

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use assert_matches::assert_matches;
use nonempty::NonEmpty;
use orchard::bundle::{
    delivery::{DeliveryEntry, DeliveryLen, MAX_DELIVERY_LEN, OpaquePayloads},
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
    shaped_tx, shaped_tx_with_ironwood_actions, shielding_shape, standard_shape, verifying_vector,
    with_spent_outputs, write_vector_for_oracle,
};
use crate::transaction::{
    Authorized, Transaction, TransactionBranch, TransactionData, TxIdDigester, TxVersion,
    v7::{
        BundleData, BundleId, BundleRuleError, BundleType, BundleVariant, DigestError, Envelope,
        EnvelopeError, Header, MapKind, ValuePoolDelta,
    },
};

/// The smallest length whose `compactSize` takes three bytes.
const FIRST_THREE_BYTE_LEN: usize = 253;
/// The length of an ML-KEM-768 ciphertext.
const KEM_CIPHERTEXT_LEN: usize = 1088;

/// The entry lengths that the round trips cover: the shortest, the boundaries of the
/// one-byte and three-byte `CompactSize` length prefixes, the largest permitted length,
/// and lengths around the sizes of ML-KEM-768 and ML-KEM-1024 ciphertexts.
const LENGTHS: [usize; 10] = [
    0,
    1,
    32,
    FIRST_THREE_BYTE_LEN - 1,
    FIRST_THREE_BYTE_LEN,
    KEM_CIPHERTEXT_LEN,
    1120,
    1568,
    1600,
    MAX_DELIVERY_LEN,
];

/// The delivery vector that spends from every pool, with entries of the largest length.
const MIXED: usize = 0;
/// The delivery vector that shields transparent inputs, with one-byte entries.
const SHORTEST: usize = 1;
/// The delivery vector that shields transparent inputs, with entries of the shortest
/// length whose `CompactSize` takes three bytes.
const BOUNDARY: usize = 2;
/// The delivery vector that spends from every pool, with entries of the length of an
/// ML-KEM-768 ciphertext.
const KEM: usize = 3;

/// The shape, payload length and Ironwood Action count of each frozen vector.
fn delivery_vector_shapes() -> [(Shape, usize, usize); 6] {
    [
        (standard_shape(), MAX_DELIVERY_LEN, 2),
        (shielding_shape(), 1, 2),
        (shielding_shape(), FIRST_THREE_BYTE_LEN, 2),
        (standard_shape(), KEM_CIPHERTEXT_LEN, 2),
        (shielding_shape(), 0, 1),
        (shielding_shape(), 0, 2),
    ]
}

/// A payload of `len` bytes, distinct for each seed when nonempty.
fn entry(len: usize, seed: u8) -> DeliveryEntry {
    DeliveryEntry::from_bytes(
        (0..len)
            .map(|i| i.to_le_bytes()[0].wrapping_mul(151).wrapping_add(seed))
            .collect(),
    )
    .unwrap()
}

/// One payload of `len` bytes for each of `n_actions` Actions.
fn delivery(len: usize, n_actions: usize) -> OpaquePayloads {
    OpaquePayloads::from_entries(
        NonEmpty::from_vec(
            (1..=n_actions)
                .map(|seed| entry(len, u8::try_from(seed).unwrap()))
                .collect(),
        )
        .unwrap(),
    )
    .unwrap()
}

/// Delivery data of entries of `len` bytes for the Ironwood bundle of `tx`.
fn delivery_for(tx: &TransactionData<Authorized>, len: usize) -> OpaquePayloads {
    delivery(len, tx.ironwood_bundle().unwrap().actions().len())
}

/// `delivery` with one byte of one entry changed.
fn with_one_byte_changed(delivery: &OpaquePayloads) -> OpaquePayloads {
    let mut entries = delivery
        .entries()
        .map(|bytes| DeliveryEntry::from_bytes(bytes.to_vec()).unwrap())
        .collect::<Vec<_>>();
    let last = entries.len() - 1;
    let mut bytes = entries[last].as_bytes().to_vec();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    entries[last] = DeliveryEntry::from_bytes(bytes).unwrap();
    OpaquePayloads::from_entries(NonEmpty::from_vec(entries).unwrap()).unwrap()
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
    delivery: Option<OpaquePayloads>,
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

fn encoded(delivery: &OpaquePayloads) -> Vec<u8> {
    let mut bytes = Vec::new();
    delivery.write(&mut bytes).unwrap();
    bytes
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
    for (shape, len, count) in delivery_vector_shapes() {
        let (tx, spent) = shaped_tx_with_ironwood_actions(&vector_parts(&mut runner), shape, count);
        let tx = rebuild(&tx, BranchId::Nu9, Some(delivery_for(&tx, len)))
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
    for (tv, (_, len, count)) in TEST_VECTORS.iter().zip(delivery_vector_shapes()) {
        let (tx, verifying) = verifying_vector(tv);
        assert_eq!(tx.consensus_branch_id(), BranchId::Nu9);
        assert_eq!(
            tx.ironwood_bundle().unwrap().delivery(),
            Some(&delivery(len, count))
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

/// The nonempty vectors cover the shortest entries, the shortest whose length takes a
/// three-byte `CompactSize`, those of an ML-KEM-768 ciphertext, and the longest.
#[test]
fn delivery_vectors_cover_the_length_boundaries() {
    for (index, len) in [
        (MIXED, MAX_DELIVERY_LEN),
        (SHORTEST, 1),
        (BOUNDARY, FIRST_THREE_BYTE_LEN),
        (KEM, KEM_CIPHERTEXT_LEN),
    ] {
        assert_eq!(
            vector_delivery(index).entry_len().get(),
            len,
            "vector {index}"
        );
    }
}

/// Changing a transaction's authorization state keeps its delivery data, and so its
/// txid and authorizing digest.
#[test]
fn delivery_survives_map_authorization() {
    for tv in TEST_VECTORS {
        let (tx, _) = verifying_vector(tv);
        let delivery = tx.ironwood_bundle().unwrap().delivery().unwrap().clone();
        let mapped = tx.clone().into_data().map_authorization((), (), ());
        assert_eq!(
            mapped.ironwood_bundle().unwrap().delivery(),
            Some(&delivery)
        );
        let frozen = mapped.freeze().unwrap();
        assert_eq!(frozen.txid(), tx.txid());
        assert_eq!(frozen.auth_commitment(), tx.auth_commitment());
    }
}

/// Each entry length round-trips through the typed and the envelope encodings, in a
/// transaction with transparent, Sapling, Orchard, and Ironwood bundles. All three maps
/// name the delivery variant.
#[test]
fn delivery_round_trips_at_each_length() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), standard_shape());
    for len in LENGTHS {
        let delivery = delivery_for(&tx, len);
        let tx = rebuild(&tx, BranchId::Nu9, Some(delivery.clone()))
            .unwrap()
            .freeze()
            .unwrap();
        let bytes = encode(&tx);

        let decoded = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
        assert_eq!(
            decoded.ironwood_bundle().unwrap().delivery(),
            Some(&delivery)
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
        // The length and the entries end the effecting payload.
        let payload = &effects[position(&effects, BundleType::IRONWOOD)].data;
        assert!(payload.ends_with(&encoded(&delivery)), "length {len}");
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
/// signature digest, even with one-byte entries. Changing the entries' length, or one
/// byte of one entry, changes the txid and every signature digest. The authorizing data
/// commitment does not depend on the effecting data, so it does not change with them.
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
    let empty = freeze(Some(delivery_for(&tx, 0)));
    let shortest = freeze(Some(delivery_for(&tx, 1)));
    let kem = delivery_for(&tx, KEM_CIPHERTEXT_LEN);
    let some = freeze(Some(kem.clone()));
    let flipped = freeze(Some(with_one_byte_changed(&kem)));

    assert_ne!(without.auth_commitment(), empty.auth_commitment());
    assert_eq!(empty.auth_commitment(), shortest.auth_commitment());
    assert_eq!(some.auth_commitment(), flipped.auth_commitment());
    assert_eq!(shortest.auth_commitment(), some.auth_commitment());
    let reversed = freeze(Some(
        OpaquePayloads::from_entries(
            NonEmpty::from_vec(
                kem.entries()
                    .rev()
                    .map(|bytes| DeliveryEntry::from_bytes(bytes.to_vec()).unwrap())
                    .collect(),
            )
            .unwrap(),
        )
        .unwrap(),
    ));
    for (a, b) in [
        (&without, &empty),
        (&empty, &shortest),
        (&shortest, &some),
        (&some, &flipped),
        (&some, &reversed),
    ] {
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

/// The delivery data of the delivery vector at `index`.
fn vector_delivery(index: usize) -> OpaquePayloads {
    let (tx, _) = verifying_vector(&TEST_VECTORS[index]);
    tx.ironwood_bundle().unwrap().delivery().unwrap().clone()
}

/// Replaces the delivery data at the end of the Ironwood effecting payload of the
/// delivery vector at `index` with `tail`.
fn with_delivery_tail(index: usize, tail: &[u8]) -> Vec<u8> {
    let delivery = vector_delivery(index);
    edit_vector(index, |_, _, effects, _| {
        let ironwood = position(effects, BundleType::IRONWOOD);
        let payload = &mut effects[ironwood].data;
        payload.truncate(payload.len() - encoded(&delivery).len());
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

/// The entries of `delivery` one after another, without their length.
fn entry_bytes(delivery: &OpaquePayloads) -> Vec<u8> {
    delivery.entries().flatten().copied().collect()
}

/// The canonical one-byte `CompactSize` of a length below [`FIRST_THREE_BYTE_LEN`].
fn short_len_prefix(len: DeliveryLen) -> u8 {
    u8::try_from(len.get()).unwrap()
}

#[test]
fn malformed_delivery_payloads_are_rejected() {
    // A well-formed tail is accepted, so each rejection below is the edit's doing.
    let shortest = vector_delivery(SHORTEST);
    let well_formed = with_delivery_tail(SHORTEST, &encoded(&shortest));
    Transaction::read(&well_formed[..], BranchId::Nu9).unwrap();

    // A canonical zero length consumes no bytes after the prefix.
    Transaction::read(&with_delivery_tail(SHORTEST, &[0])[..], BranchId::Nu9).unwrap();
    let mut zero_then_entries = vec![0];
    zero_then_entries.extend(entry_bytes(&shortest));
    assert_malformed_delivery(
        &with_delivery_tail(SHORTEST, &zero_then_entries),
        "zero length before entries",
    );

    // A length of 2,049 bytes, with that many bytes for each entry.
    let too_long = MAX_DELIVERY_LEN + 1;
    let mut over = wide_len_prefix(COMPACT_SIZE_U16, u64::try_from(too_long).unwrap());
    over.extend(core::iter::repeat_n(
        OVER_LONG_FILLER,
        too_long * shortest.num_entries(),
    ));
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &over), "2049 bytes");
    // A length that does not fit in any entry, behind the widest prefix.
    assert_malformed_delivery(
        &with_delivery_tail(SHORTEST, &wide_len_prefix(COMPACT_SIZE_U64, u64::MAX)),
        "u64 length",
    );

    // The one-byte entries behind each wider, non-canonical, length prefix.
    let len = u64::try_from(shortest.entry_len().get()).unwrap();
    for marker in [COMPACT_SIZE_U16, COMPACT_SIZE_U32, COMPACT_SIZE_U64] {
        assert_malformed_delivery(
            &with_delivery_tail(SHORTEST, &wide_len_prefix(marker, 0)),
            "non-canonical zero length",
        );
        let mut non_canonical = wide_len_prefix(marker, len);
        non_canonical.extend(entry_bytes(&shortest));
        assert_malformed_delivery(
            &with_delivery_tail(SHORTEST, &non_canonical),
            &format!("non-canonical length behind {marker:#x}"),
        );
    }

    // The last entry one byte short.
    let mut truncated = encoded(&shortest);
    truncated.pop();
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &truncated), "truncated");
    let kem = vector_delivery(KEM);
    let mut truncated = encoded(&kem);
    truncated.pop();
    assert_malformed_delivery(&with_delivery_tail(KEM, &truncated), "truncated long");

    // One entry missing, and one extra.
    let prefix = short_len_prefix(shortest.entry_len());
    let bytes = entry_bytes(&shortest);
    let entry_len = shortest.entry_len().get();
    let mut missing = vec![prefix];
    missing.extend_from_slice(&bytes[..bytes.len() - entry_len]);
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &missing), "missing entry");
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &[prefix]), "no entries");
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &[]), "no length");
    let mut extra = encoded(&shortest);
    extra.extend_from_slice(&bytes[..entry_len]);
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &extra), "extra entry");

    // A byte after the last entry.
    let mut trailing = encoded(&shortest);
    trailing.push(TRAILING_BYTE);
    assert_malformed_delivery(&with_delivery_tail(SHORTEST, &trailing), "trailing byte");
}

/// An action count of zero, the first field of the effecting data.
const NO_ACTIONS: u8 = 0;

/// Effecting data of the delivery variant with an action count of zero is invalid,
/// whether the count stands alone or is followed by flags and a delivery length. A
/// bundle's actions are never empty, so the writer cannot emit either shape.
#[test]
fn delivery_payloads_without_actions_are_rejected() {
    let delivery = vector_delivery(SHORTEST);
    let (tx, _) = verifying_vector(&TEST_VECTORS[SHORTEST]);
    let flag_byte = tx.ironwood_bundle().unwrap().flag_byte();
    let mut with_flags_and_length = vec![NO_ACTIONS, flag_byte];
    delivery
        .entry_len()
        .write(&mut with_flags_and_length)
        .unwrap();
    for (payload, case) in [
        (vec![NO_ACTIONS], "the count alone"),
        (
            with_flags_and_length,
            "the count, flags and a delivery length",
        ),
    ] {
        let bytes = edit_vector(SHORTEST, |_, _, effects, _| {
            let ironwood = position(effects, BundleType::IRONWOOD);
            effects[ironwood].data = payload;
        })
        .unwrap();
        assert_malformed_delivery(&bytes, case);
        let err = Transaction::read(&bytes[..], BranchId::Nu9).unwrap_err();
        assert!(err.to_string().contains("empty"), "{case}: {err}");
    }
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
    // As variant 0, the delivery data is trailing bytes.
    let variant_0 =
        edit_vector(SHORTEST, set_ironwood_variant(BundleVariant::V0, [true; 3])).unwrap();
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
            SHORTEST,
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
    for (index, vector) in TEST_VECTORS.iter().enumerate() {
        let (tx, _) = verifying_vector(vector);
        assert_eq!(
            rebuild(&tx, BranchId::Nu8, None).unwrap_err(),
            BundleRuleError::InactiveBundleVariant {
                bundle: BundleId::IRONWOOD_DELIVERY,
                branch: BranchId::Nu8,
            }
        );

        let nu8 = edit_vector(index, |header, _, _, _| {
            header.consensus_branch_id = u32::from(BranchId::Nu8);
        })
        .unwrap();
        let err = Transaction::read(&nu8[..], BranchId::Nu8).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("not active"), "{err}");
    }
}

#[test]
fn delivery_variant_is_rejected_in_a_coinbase_transaction() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), rich_coinbase_shape());
    assert!(tx.ironwood_bundle().is_some());
    assert!(rebuild(&tx, BranchId::Nu9, None).is_ok());
    for len in [0, 1] {
        let delivery = delivery_for(&tx, len);
        assert_eq!(
            rebuild(&tx, BranchId::Nu9, Some(delivery.clone())).unwrap_err(),
            BundleRuleError::CoinbaseBundleVariant(BundleId::IRONWOOD_DELIVERY)
        );

        // The same transaction encoded with the delivery variant does not decode.
        let nu9 = rebuild(&tx, BranchId::Nu9, None).unwrap().freeze().unwrap();
        let coinbase = edit_bytes(&encode(&nu9), |header, deltas, effects, auths| {
            assert_eq!(header.consensus_branch_id, u32::from(BranchId::Nu9));
            set_ironwood_variant(BundleVariant::V2, [true; 3])(header, deltas, effects, auths);
            let ironwood = position(effects, BundleType::IRONWOOD);
            effects[ironwood].data.extend(encoded(&delivery));
        })
        .unwrap();
        let err = Transaction::read(&coinbase[..], BranchId::Nu9).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("coinbase"), "{err}");
    }
}

/// Only the v7 encoding has the delivery variant, so an earlier transaction cannot carry
/// delivery data.
#[test]
fn delivery_variant_is_rejected_before_v7() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let delivery = delivery_for(&tx, 1);
    let ironwood = tx.ironwood_bundle().unwrap().clone();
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

/// The constructor for a wallet-selected branch refuses delivery data in a v6
/// transaction, in either Orchard-family slot, and in the Orchard slot of a v5
/// transaction, on a known branch and on an unfamiliar NU8-compatible one, so no digest
/// is ever computed over it. Without the delivery data the same parts are accepted and
/// digest normally.
#[test]
fn branch_constructor_refuses_delivery_data_before_v7() {
    /// A branch ID this code does not know, read under NU8 rules.
    const UNFAMILIAR_BRANCH_ID: u32 = 0x1234_5678;

    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let delivery = delivery_for(&tx, 1);
    let ironwood = tx.ironwood_bundle().unwrap().clone();
    let with_delivery = with_delivery_unchecked(ironwood.clone(), delivery).unwrap();
    let build = |version, branch: TransactionBranch, orchard, ironwood| {
        TransactionData::<Authorized>::from_parts_on_branch(
            version,
            branch,
            0,
            1u32.into(),
            None,
            None,
            orchard,
            ironwood,
        )
    };

    let branches = [
        (TxVersion::V6, TransactionBranch::from(BranchId::Nu6_3)),
        (
            TxVersion::V6,
            TransactionBranch::compatible_nu8(UNFAMILIAR_BRANCH_ID).unwrap(),
        ),
    ];
    for (version, branch) in branches {
        for (orchard, ironwood) in [
            (None, Some(with_delivery.clone())),
            (Some(with_delivery.clone()), None),
        ] {
            assert!(build(version, branch, orchard, ironwood).is_none());
        }
        let plain = build(version, branch, None, Some(ironwood.clone())).unwrap();
        plain.digest(TxIdDigester);
    }
    assert!(
        build(
            TxVersion::V5,
            BranchId::Nu6_3.into(),
            Some(with_delivery),
            None
        )
        .is_none()
    );
}

/// The v5 constructor takes only the Orchard slot, which cannot hold delivery data.
#[test]
#[should_panic(expected = "only a v7 transaction can carry delivery data")]
fn v5_constructor_refuses_delivery_data() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let delivery = delivery_for(&tx, 1);
    let ironwood = tx.ironwood_bundle().unwrap().clone();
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
