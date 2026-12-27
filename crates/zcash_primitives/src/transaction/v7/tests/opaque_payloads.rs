//! Historical NU9 action payloads must never decode as standard actions or JoinSplits.
use alloc::vec::Vec;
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

use super::super::ironwood_joinsplit;
use super::opaque_payload_vectors::TEST_VECTORS;
use super::transaction::{
    VectorParts, arb_vector_parts, shaped_tx, shielding_shape, verifying_vector, with_spent_outputs,
};
use crate::transaction::{
    Authorized, Transaction, TransactionBranch, TransactionData, TxIdDigester, TxVersion,
    v7::{BundleRuleError, BundleType, BundleVariant, Envelope},
};

#[test]
fn retired_actions_need_external_digests_and_fail_typed_decoding() {
    use super::super::{BundleId, DigestError};
    use alloc::string::ToString;

    // Per-bundle digests from the ZIP 248 Python oracle, in historical vector order.
    let digests = [
        (
            "a83cd073c6d7385dd7cd80c78b10b206404dd59beff0e6b30315e358253db8db",
            "2571938316bf0d1ad6d482677c089e766e330d6d2e95b863b93e1e441c23f2d9",
        ),
        (
            "590bf440ae51ea75b4fed524220c528dcfcbe2c30ea0b3e39e19dcef09514df8",
            "4e5c3ee2cdf3cbcb22d7878eef44c22c5a532a709dbc17b30ab3133d9fcb1137",
        ),
        (
            "ea61437294bd746e0649b1f83478a38fbfb798842f6b1add22c5b69446166fe4",
            "19c3471e723d65a991332a85af97f09d421bcaf8c38d68dedc12a582388ea6cb",
        ),
    ];
    let retired = BundleId::new(BundleType::IRONWOOD, BundleVariant::new(2));
    assert_eq!(TEST_VECTORS.len(), digests.len());
    for (vector, (effect, auth)) in TEST_VECTORS.iter().zip(digests) {
        let bytes = hex::decode(vector.tx).unwrap();
        let envelope = Envelope::read(&bytes[..]).unwrap();
        assert!(
            matches!(envelope.txid(|_| None), Err(DigestError::MissingDigest(id)) if id == retired)
        );
        assert!(
            matches!(envelope.auth_digest(|_| None), Err(DigestError::MissingDigest(id)) if id == retired)
        );
        let supplied = |digest: &str| {
            let bytes: [u8; 32] = hex::decode(digest).unwrap().try_into().unwrap();
            move |id| (id == retired).then_some(bytes)
        };
        assert_eq!(
            hex::encode(envelope.txid(supplied(effect)).unwrap().as_ref()),
            vector.txid
        );
        assert_eq!(
            hex::encode(envelope.auth_digest(supplied(auth)).unwrap().as_bytes()),
            vector.auth_digest
        );
        let error = Transaction::read(&bytes[..], BranchId::Nu9).unwrap_err();
        assert_eq!(error.kind(), corez::io::ErrorKind::InvalidData);
        assert_eq!(error.to_string(), "the v7 bundle is not registered");

        // The v7 reader takes the branch from the encoded header.
        let (mut header, deltas, effects, auth) = envelope.into_parts();
        header.consensus_branch_id = BranchId::Nu8.into();
        let nu8 = Envelope::new(header, deltas, effects, auth).unwrap();
        let mut encoded = Vec::new();
        nu8.write(&mut encoded).unwrap();
        let error = Transaction::read(&encoded[..], BranchId::Nu8).unwrap_err();
        assert_eq!(error.kind(), corez::io::ErrorKind::InvalidData);
        assert_eq!(error.to_string(), "the v7 bundle is not registered");
    }
}

#[test]
fn changing_the_variant_cannot_turn_retired_actions_into_a_valid_bundle() {
    for vector in TEST_VECTORS {
        let bytes = hex::decode(vector.tx).unwrap();
        for variant in [
            BundleVariant::V0,
            ironwood_joinsplit::IRONWOOD_JOINSPLIT.variant,
        ] {
            let (header, mut deltas, mut effects, mut auth) =
                Envelope::read(&bytes[..]).unwrap().into_parts();
            for id in deltas
                .iter_mut()
                .map(|d| &mut d.bundle)
                .chain(effects.iter_mut().chain(&mut auth).map(|b| &mut b.bundle))
            {
                if id.bundle_type == BundleType::IRONWOOD {
                    id.variant = variant;
                }
            }
            let altered = Envelope::new(header, deltas, effects, auth).unwrap();
            assert!(altered.txid(|_| None).is_err());
            assert!(altered.auth_digest(|_| None).is_err());
            let mut encoded = Vec::new();
            altered.write(&mut encoded).unwrap();
            assert!(Transaction::read(&encoded[..], BranchId::Nu9).is_err());

            if variant == ironwood_joinsplit::IRONWOOD_JOINSPLIT.variant {
                // Isolate the relabeled actions so the parser reaches the pair layout check.
                let (header, _, mut effects, mut auth) = altered.into_parts();
                effects.retain(|b| b.bundle == ironwood_joinsplit::IRONWOOD_JOINSPLIT);
                auth.retain(|b| b.bundle == ironwood_joinsplit::IRONWOOD_JOINSPLIT);
                let standalone = Envelope::new(header, Vec::new(), effects, auth).unwrap();
                assert!(matches!(
                    ironwood_joinsplit::Transaction::parse(standalone),
                    Err(ironwood_joinsplit::Error::Shape)
                ));
            }
        }
    }
}

#[test]
fn standard_actions_cannot_carry_payloads() {
    let (tx, _) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    for branch in [BranchId::Nu8, BranchId::Nu9] {
        let payloads = opaque_payloads_for(&tx, OPAQUE_PAYLOAD_LEN);
        assert_eq!(
            rebuild(&tx, branch, Some(payloads)).err(),
            Some(BundleRuleError::UnexpectedActionPayload)
        );
    }
}

pub(super) fn map_ironwood_payloads<A: crate::transaction::Authorization>(
    tx: TransactionData<A>,
) -> TransactionData<A> {
    tx.map_bundles(
        |t| t,
        |s| s,
        |bundle| {
            bundle.map(|b| {
                if b.bundle_version().value_pool() == orchard::ValuePool::Ironwood {
                    let payloads = opaque_payloads(OPAQUE_PAYLOAD_LEN, b.actions().len());
                    with_opaque_payloads_unchecked(b, payloads).unwrap()
                } else {
                    b
                }
            })
        },
        |pq| pq,
    )
}

#[test]
fn signing_rejects_action_payloads_added_after_construction() {
    use crate::transaction::{
        sighash::{SighashError, SignableInput, V7SignatureHashes, signature_hash},
        v7::{ShieldedBundleType, ShieldedSignature},
    };
    let (tx, spent) = shaped_tx(&vector_parts(&mut runner()), shielding_shape());
    let tx = with_spent_outputs(&rebuild(&tx, BranchId::Nu9, None).unwrap(), spent);
    let input = SignableInput::V7Shielded {
        bundle_type: ShieldedBundleType::Ironwood,
        signature: ShieldedSignature::Binding,
    };
    assert!(signature_hash(&tx, &input, &tx.digest(TxIdDigester)).is_ok());
    let mapped = map_ironwood_payloads(tx);
    let expected = Some(SighashError::UnexpectedActionPayload);
    assert_eq!(V7SignatureHashes::new(&mapped, &[]).err(), expected);
    assert_eq!(
        signature_hash(&mapped, &input, &mapped.digest(TxIdDigester)).err(),
        expected
    );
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

fn opaque_payloads_for(tx: &TransactionData<Authorized>, len: usize) -> OpaquePayloads {
    opaque_payloads(len, tx.ironwood_bundle().unwrap().actions().len())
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
    for (orchard, ironwood) in [
        (None, Some(with_opaque_payloads.clone())),
        (Some(with_opaque_payloads.clone()), None),
    ] {
        assert_eq!(
            v6(orchard, ironwood).err(),
            Some(BundleRuleError::UnexpectedActionPayload)
        );
    }

    use crate::transaction::components::orchard::{write_v5_bundle, write_v6_bundle};
    type WriteBundle = fn(
        &orchard::Bundle<orchard::bundle::Authorized, zcash_protocol::value::ZatBalance>,
        &mut Vec<u8>,
    ) -> corez::io::Result<()>;
    let writes: [WriteBundle; 3] = [
        |bundle, bytes| crate::transaction::components::orchard::write_v7_effects(bytes, bundle),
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

#[test]
#[should_panic(expected = "opaque payloads require an Ironwood JoinSplit")]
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
