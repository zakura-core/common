//! Tests of the Ironwood opaque payload variant, `(4, 2)`: an Ironwood bundle whose effecting
//! data ends with one 1,600-byte opaque payload
//! per action, active from NU9.

// The tests use `std` even when the crate is built without it.
extern crate std;

use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use assert_matches::assert_matches;
use nonempty::NonEmpty;
use orchard::bundle::{
    opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload, OpaquePayloads},
    testing::with_opaque_payloads_unchecked,
};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};
use zcash_protocol::consensus::BranchId;

use super::opaque_payload_vectors::TEST_VECTORS;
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

const MIXED: usize = 0;
const SHIELDING: usize = 1;

fn opaque_payload_vector_shapes() -> [(Shape, usize, usize); 3] {
    [
        (standard_shape(), OPAQUE_PAYLOAD_LEN, 2),
        (shielding_shape(), OPAQUE_PAYLOAD_LEN, 2),
        (shielding_shape(), OPAQUE_PAYLOAD_LEN, 1),
    ]
}

/// A payload of `len` bytes, distinct for each seed.
fn entry(len: usize, seed: u8) -> OpaquePayload {
    OpaquePayload::from_bytes(
        (0..len)
            .map(|i| i.to_le_bytes()[0].wrapping_mul(151).wrapping_add(seed))
            .collect(),
    )
    .unwrap()
}

/// One payload of `len` bytes for each of `n_actions` Actions.
fn opaque_payloads(len: usize, n_actions: usize) -> OpaquePayloads {
    OpaquePayloads::from_payloads(
        NonEmpty::from_vec(
            (1..=n_actions)
                .map(|seed| entry(len, u8::try_from(seed).unwrap()))
                .collect(),
        )
        .unwrap(),
    )
}

/// Opaque payloads of entries of `len` bytes for the Ironwood bundle of `tx`.
fn opaque_payloads_for(tx: &TransactionData<Authorized>, len: usize) -> OpaquePayloads {
    opaque_payloads(len, tx.ironwood_bundle().unwrap().actions().len())
}

/// `opaque_payloads` with one byte of one entry changed.
fn with_one_byte_changed(opaque_payloads: &OpaquePayloads) -> OpaquePayloads {
    let mut entries = opaque_payloads
        .payloads()
        .map(|bytes| OpaquePayload::from_bytes(bytes.to_vec()).unwrap())
        .collect::<Vec<_>>();
    let last = entries.len() - 1;
    let mut bytes = entries[last].as_bytes().to_vec();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    entries[last] = OpaquePayload::from_bytes(bytes).unwrap();
    OpaquePayloads::from_payloads(NonEmpty::from_vec(entries).unwrap())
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

/// Rebuilds `tx` for the consensus branch `branch`, with `opaque_payloads`, if given, attached
/// to its Ironwood bundle in place of any it has.
fn rebuild(
    tx: &TransactionData<Authorized>,
    branch: BranchId,
    opaque_payloads: Option<OpaquePayloads>,
) -> Result<TransactionData<Authorized>, BundleRuleError> {
    let ironwood = tx
        .ironwood_bundle()
        .cloned()
        .map(|bundle| match opaque_payloads {
            Some(opaque_payloads) => {
                with_opaque_payloads_unchecked(bundle, opaque_payloads).unwrap()
            }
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

fn encoded(opaque_payloads: &OpaquePayloads) -> Vec<u8> {
    let mut bytes = Vec::new();
    opaque_payloads.write(&mut bytes).unwrap();
    bytes
}

/// Writes the opaque payload vectors with their digests for the independent Python oracle, to
/// the file named by `V7_OPAQUE_PAYLOAD_VECTOR_DUMP`. The frozen vectors in
/// `opaque_payload_vectors.rs` were made this way; `scripts/zip248/README.md` describes how to
/// check and format them.
#[test]
#[ignore = "generates vectors for the Python oracle"]
fn dump_opaque_payload_vectors_for_oracle() {
    let mut runner = runner();
    let mut out = String::new();
    for (shape, len, count) in opaque_payload_vector_shapes() {
        let (tx, spent) = shaped_tx_with_ironwood_actions(&vector_parts(&mut runner), shape, count);
        let tx = rebuild(&tx, BranchId::Nu9, Some(opaque_payloads_for(&tx, len)))
            .unwrap()
            .freeze()
            .unwrap();
        write_vector_for_oracle(&mut out, &tx, spent);
    }
    std::fs::write(std::env::var("V7_OPAQUE_PAYLOAD_VECTOR_DUMP").unwrap(), out).unwrap();
}

#[test]
fn opaque_payload_vectors_match() {
    assert_eq!(TEST_VECTORS.len(), opaque_payload_vector_shapes().len());
    for (tv, (_, len, count)) in TEST_VECTORS.iter().zip(opaque_payload_vector_shapes()) {
        let (tx, verifying) = verifying_vector(tv);
        assert_eq!(tx.consensus_branch_id(), BranchId::Nu9);
        assert_eq!(
            tx.ironwood_bundle().unwrap().opaque_payloads(),
            Some(&opaque_payloads(len, count))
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

/// Changing a transaction's authorization state keeps its opaque payloads, and so its
/// txid and authorizing digest.
#[test]
fn opaque_payloads_survive_map_authorization() {
    for tv in TEST_VECTORS {
        let (tx, _) = verifying_vector(tv);
        let opaque_payloads = tx
            .ironwood_bundle()
            .unwrap()
            .opaque_payloads()
            .unwrap()
            .clone();
        let mapped = tx.clone().into_data().map_authorization((), (), ());
        assert_eq!(
            mapped.ironwood_bundle().unwrap().opaque_payloads(),
            Some(&opaque_payloads)
        );
        let frozen = mapped.freeze().unwrap();
        assert_eq!(frozen.txid(), tx.txid());
        assert_eq!(frozen.auth_commitment(), tx.auth_commitment());
    }
}

/// The fixed payload vector round-trips through the typed and the envelope encodings, in a
/// transaction with transparent, Sapling, Orchard, and Ironwood bundles. All three maps
/// name the opaque payload variant.
#[test]
fn opaque_payloads_round_trip_in_both_encodings() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), standard_shape());
    {
        let len = OPAQUE_PAYLOAD_LEN;
        let opaque_payloads = opaque_payloads_for(&tx, len);
        let tx = rebuild(&tx, BranchId::Nu9, Some(opaque_payloads.clone()))
            .unwrap()
            .freeze()
            .unwrap();
        let bytes = encode(&tx);

        let decoded = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
        assert_eq!(
            decoded.ironwood_bundle().unwrap().opaque_payloads(),
            Some(&opaque_payloads)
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
            assert_eq!(ironwood(ids), [BundleId::IRONWOOD_OPAQUE_PAYLOADS]);
        }
        // The entries end the effecting payload.
        let payload = &effects[position(&effects, BundleType::IRONWOOD)].data;
        assert!(
            payload.ends_with(&encoded(&opaque_payloads)),
            "length {len}"
        );
    }
}

/// Variant 0 stays valid under NU9: each variant 0 vector, moved to NU9, keeps variant 0
/// in every map and decodes without opaque payloads.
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
                .is_none_or(|b| b.opaque_payloads().is_none())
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

/// The opaque payload variant changes the txid, the authorizing data commitment, and every
/// signature digest. Reordering entries or changing one
/// byte of one entry, changes the txid and every signature digest. The authorizing data
/// commitment does not depend on the effecting data, so it does not change with them.
#[test]
fn opaque_payloads_are_committed_by_the_txid_and_every_signature() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), standard_shape());
    let freeze = |opaque_payloads| {
        rebuild(&tx, BranchId::Nu9, opaque_payloads)
            .unwrap()
            .freeze()
            .unwrap()
    };
    let without = freeze(None);
    let long_payloads = opaque_payloads_for(&tx, OPAQUE_PAYLOAD_LEN);
    let some = freeze(Some(long_payloads.clone()));
    let flipped = freeze(Some(with_one_byte_changed(&long_payloads)));

    assert_ne!(without.auth_commitment(), some.auth_commitment());
    assert_eq!(some.auth_commitment(), flipped.auth_commitment());
    let reversed = freeze(Some(OpaquePayloads::from_payloads(
        NonEmpty::from_vec(
            long_payloads
                .payloads()
                .rev()
                .map(|bytes| OpaquePayload::from_bytes(bytes.to_vec()).unwrap())
                .collect(),
        )
        .unwrap(),
    )));
    for (a, b) in [(&without, &some), (&some, &flipped), (&some, &reversed)] {
        let (txid_a, sigs_a) = effect_digests(a);
        let (txid_b, sigs_b) = effect_digests(b);
        assert_ne!(txid_a, txid_b);
        assert_eq!(sigs_a.len(), sigs_b.len());
        for ((label, digest_a), (_, digest_b)) in sigs_a.iter().zip(&sigs_b) {
            assert_ne!(digest_a, digest_b, "{label}");
        }
    }
}

/// Re-encodes the opaque payloads vector at `index` after `edit` changes its envelope.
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

/// The opaque payloads of the opaque payloads vector at `index`.
fn vector_opaque_payloads(index: usize) -> OpaquePayloads {
    let (tx, _) = verifying_vector(&TEST_VECTORS[index]);
    tx.ironwood_bundle()
        .unwrap()
        .opaque_payloads()
        .unwrap()
        .clone()
}

/// Replaces the opaque payloads at the end of the Ironwood effecting payload of the
/// opaque payloads vector at `index` with `tail`.
fn with_opaque_payload_tail(index: usize, tail: &[u8]) -> Vec<u8> {
    let opaque_payloads = vector_opaque_payloads(index);
    edit_vector(index, |_, _, effects, _| {
        let ironwood = position(effects, BundleType::IRONWOOD);
        let payload = &mut effects[ironwood].data;
        payload.truncate(payload.len() - encoded(&opaque_payloads).len());
        payload.extend_from_slice(tail);
    })
    .unwrap()
}

/// Checks that neither the typed layer nor the envelope digests accept `bytes`, whose
/// Ironwood opaque payload encoding is malformed.
fn assert_malformed_opaque_payloads(bytes: &[u8], case: &str) {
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
            bundle: BundleId::IRONWOOD_OPAQUE_PAYLOADS,
            map: MapKind::EffectBundles,
            ..
        }),
        "{case}"
    );
}

#[test]
fn malformed_opaque_payloads_are_rejected() {
    let body = encoded(&vector_opaque_payloads(SHIELDING));
    assert_eq!(body.len(), 2 * OPAQUE_PAYLOAD_LEN);
    for n in [
        0,
        OPAQUE_PAYLOAD_LEN,
        body.len() - 1,
        body.len() + 1,
        3 * OPAQUE_PAYLOAD_LEN,
    ] {
        assert_malformed_opaque_payloads(
            &with_opaque_payload_tail(SHIELDING, &vec![42; n]),
            "wrong fixed payload length",
        );
    }
    let mut prefixed = vec![0xfd, 0x40, 0x06];
    prefixed.extend_from_slice(&body);
    assert_malformed_opaque_payloads(
        &with_opaque_payload_tail(SHIELDING, &prefixed),
        "obsolete length prefix",
    );
}

const NO_ACTIONS: u8 = 0;

/// Effecting data of the opaque payload variant with an action count of zero is invalid,
/// whether the count stands alone or is followed by flags. A
/// bundle's actions are never empty, so the writer cannot emit either shape.
#[test]
fn opaque_payloads_without_actions_are_rejected() {
    let (tx, _) = verifying_vector(&TEST_VECTORS[SHIELDING]);
    let flag_byte = tx.ironwood_bundle().unwrap().flag_byte();
    let with_flags = vec![NO_ACTIONS, flag_byte];
    for (payload, case) in [
        (vec![NO_ACTIONS], "the count alone"),
        (with_flags, "the count and flags"),
    ] {
        let bytes = edit_vector(SHIELDING, |_, _, effects, _| {
            let ironwood = position(effects, BundleType::IRONWOOD);
            effects[ironwood].data = payload;
        })
        .unwrap();
        assert_malformed_opaque_payloads(&bytes, case);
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
fn ironwood_payloads_require_matching_effects_and_authorization() {
    // Keep the Ironwood value delta in both cases.
    for remove_effects in [false, true] {
        let raw = edit_vector(MIXED, |_, deltas, effects, auths| {
            assert!(
                deltas
                    .iter()
                    .any(|d| d.bundle == BundleId::IRONWOOD_OPAQUE_PAYLOADS)
            );
            auths.remove(position(auths, BundleType::IRONWOOD));
            if remove_effects {
                effects.remove(position(effects, BundleType::IRONWOOD));
            }
        })
        .unwrap();
        let reason = Transaction::read(&raw[..], BranchId::Nu9)
            .unwrap_err()
            .to_string();
        let expected = if remove_effects {
            "bundle type 4 has no effecting bundle"
        } else {
            "type 4 needs authorizing data"
        };
        assert!(reason.contains(expected), "{reason}");
    }
}

#[test]
fn ironwood_payload_signatures_require_variant_zero_and_empty_associated_data() {
    use crate::transaction::v7::sighash_info::SIGHASH_INFO_V0;

    // The last fields are one signature per Action and the binding signature.
    // Walk backwards to avoid depending on the proof size or its length prefix.
    const SIGNATURE_BYTES: usize = 64;
    let field_len = SIGHASH_INFO_V0.len() + SIGNATURE_BYTES;
    for from_end in 1..=vector_opaque_payloads(SHIELDING).payload_count() + 1 {
        for replacement in [&[1, 1][..], &[2, 0, 0xff][..]] {
            let raw = edit_vector(SHIELDING, |_, _, _, auths| {
                let index = position(auths, BundleType::IRONWOOD);
                let data = &mut auths[index].data;
                let at = data.len() - from_end * field_len;
                let info = at..at + SIGHASH_INFO_V0.len();
                assert_eq!(data[info.clone()], SIGHASH_INFO_V0);
                data.splice(info, replacement.iter().copied());
            })
            .unwrap();
            let reason = Transaction::read(&raw[..], BranchId::Nu9)
                .unwrap_err()
                .to_string();
            assert!(reason.contains("sighash variant 0"), "{reason}");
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
    // As variant 0, the opaque payloads are trailing bytes.
    let variant_0 = edit_vector(
        SHIELDING,
        set_ironwood_variant(BundleVariant::V0, [true; 3]),
    )
    .unwrap();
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
            SHIELDING,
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
fn opaque_payload_variant_is_rejected_before_nu9() {
    for (index, vector) in TEST_VECTORS.iter().enumerate() {
        let (tx, _) = verifying_vector(vector);
        assert_eq!(
            rebuild(&tx, BranchId::Nu8, None).unwrap_err(),
            BundleRuleError::InactiveBundleVariant {
                bundle: BundleId::IRONWOOD_OPAQUE_PAYLOADS,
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
fn coinbase_payloads_round_trip_but_spends_remain_disabled() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), rich_coinbase_shape());
    {
        let len = OPAQUE_PAYLOAD_LEN;
        let opaque_payloads = opaque_payloads_for(&tx, len);
        let nu9 = rebuild(&tx, BranchId::Nu9, Some(opaque_payloads.clone()))
            .unwrap()
            .freeze()
            .unwrap();
        let bytes = encode(&nu9);
        let decoded = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
        assert_eq!(
            decoded.ironwood_bundle().unwrap().opaque_payloads(),
            Some(&opaque_payloads)
        );
        assert_eq!(decoded.txid(), nu9.txid());

        let spending = edit_bytes(&bytes, |_, _, effects, _| {
            let index = position(effects, BundleType::IRONWOOD);
            let data = &mut effects[index].data;
            let flags = data.len() - encoded(&opaque_payloads).len() - 1;
            data[flags] |= 1;
        })
        .unwrap();
        let err = Transaction::read(&spending[..], BranchId::Nu9).unwrap_err();
        assert!(err.to_string().contains("coinbase"), "{err}");
    }
}

/// Only the v7 encoding has the opaque payload variant, so an earlier transaction cannot carry
/// opaque payloads.
#[test]
fn opaque_payload_variant_is_rejected_before_v7() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let opaque_payloads = opaque_payloads_for(&tx, OPAQUE_PAYLOAD_LEN);
    let ironwood = tx.ironwood_bundle().unwrap().clone();
    let with_opaque_payloads = with_opaque_payloads_unchecked(ironwood, opaque_payloads).unwrap();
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
    // In either Orchard-family slot, the bundle is an Ironwood opaque payload bundle.
    for (orchard, ironwood) in [
        (None, Some(with_opaque_payloads.clone())),
        (Some(with_opaque_payloads.clone()), None),
    ] {
        assert_eq!(
            v6(orchard, ironwood).err(),
            Some(BundleRuleError::BundleVariantBeforeV7(
                BundleId::IRONWOOD_OPAQUE_PAYLOADS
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
        let err = write(&with_opaque_payloads, &mut bytes).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::InvalidInput);
        assert!(bytes.is_empty(), "nothing is written before the refusal");
    }
}

/// The constructor for a wallet-selected branch refuses opaque payloads in a v6
/// transaction, in either Orchard-family slot, and in the Orchard slot of a v5
/// transaction, on a known branch and on an unfamiliar NU8-compatible one, so no digest
/// is ever computed over it. Without the opaque payloads the same parts are accepted and
/// digest normally.
#[test]
fn branch_constructor_refuses_opaque_payloads_before_v7() {
    /// A branch ID this code does not know, read under NU8 rules.
    const UNFAMILIAR_BRANCH_ID: u32 = 0x1234_5678;

    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let opaque_payloads = opaque_payloads_for(&tx, OPAQUE_PAYLOAD_LEN);
    let ironwood = tx.ironwood_bundle().unwrap().clone();
    let with_opaque_payloads =
        with_opaque_payloads_unchecked(ironwood.clone(), opaque_payloads).unwrap();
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
            (None, Some(with_opaque_payloads.clone())),
            (Some(with_opaque_payloads.clone()), None),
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
            Some(with_opaque_payloads),
            None
        )
        .is_none()
    );
}

/// The v5 constructor takes only the Orchard slot, which cannot hold opaque payloads.
#[test]
#[should_panic(expected = "only a v7 transaction can carry opaque payloads")]
fn v5_constructor_refuses_opaque_payloads() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let opaque_payloads = opaque_payloads_for(&tx, OPAQUE_PAYLOAD_LEN);
    let ironwood = tx.ironwood_bundle().unwrap().clone();
    TransactionData::<Authorized>::from_parts(
        TxVersion::V5,
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(with_opaque_payloads_unchecked(ironwood, opaque_payloads).unwrap()),
    );
}

/// Arbitrary NU9 Ironwood bundles round-trip with their opaque payloads.
#[test]
fn arbitrary_nu9_ironwood_bundles_round_trip() {
    let strategy =
        crate::transaction::components::orchard::testing::arb_ironwood_bundle_for_branch(
            TxVersion::V7,
            BranchId::Nu9,
        )
        .prop_filter_map("needs a bundle with opaque payloads", |b| {
            b.filter(|b| b.opaque_payloads().is_some())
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
            decoded.ironwood_bundle().unwrap().opaque_payloads(),
            bundle.opaque_payloads()
        );
        assert_eq!(decoded.txid(), tx.txid());
    }
}
