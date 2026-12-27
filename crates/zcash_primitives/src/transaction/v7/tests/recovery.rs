//! Wire fixtures from zakura-chain's V7 tests at 15b49ab6. The expected hashes
//! were recorded with Common's standalone readers before registering variant 3.
//! These proofs belong to the node’s pinned Orchard release. Live verification
//! uses the prover round trips in ironwood_joinsplit so that both sides use
//! the same proof format.
//! The existing vectors, opaque_payloads and pq_vectors modules cover ordinary
//! NU8, coinbase, opaque Ironwood, and individual and shared PQ authorization.
use super::super::{
    BundleId, BundleType, DigestError, Envelope, MapKind,
    ironwood_joinsplit::{
        Error, Transaction as Payment,
        closed::{self, Transfer},
    },
};
use crate::transaction::Transaction;
use alloc::vec::Vec;
use zcash_protocol::consensus::BranchId;

fn invalid_payload<T>(result: Result<T, DigestError>, expected: BundleId, location: MapKind) {
    assert!(
        matches!(
            result,
            Err(DigestError::InvalidPayload { bundle, map, .. })
                if bundle == expected && map == location
        ),
        "expected invalid {expected} payload in {location:?}"
    );
}

#[test]
fn envelope_digests_reject_malformed_recovery_effects() {
    for fixture in SIGNED {
        let (header, deltas, effects, auth) = Envelope::read(fixture.bytes).unwrap().into_parts();
        for (index, effect) in effects.iter().enumerate() {
            for length in [effect.data.len() - 1, effect.data.len() + 1] {
                let mut malformed = effects.clone();
                malformed[index].data.resize(length, 0);
                let envelope =
                    Envelope::new(header, deltas.clone(), malformed, auth.clone()).unwrap();
                invalid_payload(
                    envelope.txid(|_| panic!("registered effect")),
                    effect.bundle,
                    MapKind::EffectBundles,
                );
                invalid_payload(
                    envelope.auth_digest(|_| panic!("registered proof")),
                    effect.bundle,
                    MapKind::EffectBundles,
                );
            }
        }
    }
}

#[test]
fn empty_recovery_proofs_only_invalidate_the_authorizing_commitment() {
    for fixture in SIGNED {
        let (header, deltas, effects, auth) = Envelope::read(fixture.bytes).unwrap().into_parts();
        for (index, proof) in auth.iter().enumerate() {
            let mut malformed = auth.clone();
            malformed[index].data.clear();
            let envelope =
                Envelope::new(header, deltas.clone(), effects.clone(), malformed).unwrap();
            assert_eq!(
                hex::encode(envelope.txid(|_| None).unwrap().as_ref()),
                fixture.id
            );
            invalid_payload(
                envelope.auth_digest(|_| panic!("registered proof")),
                proof.bundle,
                MapKind::AuthBundles,
            );
        }
    }
}

#[test]
fn recovery_delta_without_an_effect_is_not_an_ordinary_transaction() {
    let (header, deltas, _, _) = Envelope::read(SIGNED[2].bytes).unwrap().into_parts();
    for bundle in [
        closed::SAPLING,
        closed::ORCHARD,
        BundleId::IRONWOOD_JOINSPLIT,
    ] {
        let mut delta = deltas[0];
        delta.bundle = bundle;
        let envelope = Envelope::new(header, alloc::vec![delta], Vec::new(), Vec::new()).unwrap();
        assert!(matches!(envelope.recovery_bundles(), Err(Error::Bundles)));
        let mut bytes = Vec::new();
        envelope.write(&mut bytes).unwrap();
        assert!(Transaction::read(&bytes[..], BranchId::Nu9).is_err());
    }
}

#[test]
fn recovery_parsers_require_nu9() {
    for fixture in SIGNED {
        let original = Envelope::read(fixture.bytes).unwrap();
        let (mut header, deltas, effects, auth) = original.clone().into_parts();
        header.consensus_branch_id = u32::from(BranchId::Nu8);
        let other = Envelope::new(header, deltas, effects, auth).unwrap();
        // Raw envelope digests remain available on any branch.
        assert_ne!(
            other.txid(|_| None).unwrap(),
            original.txid(|_| None).unwrap()
        );
        assert!(matches!(other.recovery_bundles(), Err(Error::Branch)));
        assert!(Transaction::from_v7_envelope_with_recovery(other.clone()).is_err());
        if fixture.source.is_some() {
            assert!(matches!(Transfer::parse(other), Err(Error::Branch)));
        } else {
            assert!(matches!(Payment::parse(other), Err(Error::Branch)));
        }
    }
}

struct Fixture {
    bytes: &'static [u8],
    source: Option<BundleId>,
    pairs: usize,
    fee: i64,
    id: &'static str,
    auth: &'static str,
    #[cfg(feature = "ironwood-joinsplit-verification")]
    signature: &'static str,
}

const SIGNED: &[Fixture] = &[
    Fixture {
        bytes: include_bytes!("signed/ironwood-joinsplit-2x2.bin"),
        source: None,
        pairs: 2,
        fee: 64_000,
        id: "2043b8cb45cb90b4615b3684b90e75f25b72266df93c93a41057cb2d34846a96",
        auth: "02aed5d9027bcb57268965a405da772a53afc03eb6800c460b0490fbcb51b459",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "47d1add1346e19c23c6b536dc645d1c593d8877369eea409d124d7db3edf02c5",
    },
    Fixture {
        bytes: include_bytes!("signed/ironwood-joinsplit-5x5.bin"),
        source: None,
        pairs: 5,
        fee: 80_000,
        id: "e2532123afbe8cca336f14b483b9fd5d193c1d25cc460db8d04529d0d03e0a91",
        auth: "e9d16877c11a665500f83cfb0fc52857f7c0d41568055bab3939dd31b1f1b2a3",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "55fe6367009829ddb78ad72b1ca165957d077ff5fd707d5465fba2209caa5893",
    },
    Fixture {
        bytes: include_bytes!("signed/sapling-recovery.bin"),
        source: Some(closed::SAPLING),
        pairs: 2,
        fee: 128_000,
        id: "1666c3fcc18d6e91d13c531d4eff0ecc789c28a159696dea5cddecec5ed1ce75",
        auth: "a0293b1709e4bf52e17d7c22dc2d9df96351f6608e37f55d5c052b4902aec87e",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "0629b7cea0f67c6bf721ccdf191cfe3038ffbe681c28bcc1ee57136ba3850604",
    },
    Fixture {
        bytes: include_bytes!("signed/orchard-recovery.bin"),
        source: Some(closed::ORCHARD),
        pairs: 2,
        fee: 128_000,
        id: "954f7ae871bf16a6b901c9e86e81e3a1f7a2659d16d1d74aeed849b3c1ca7aa2",
        auth: "295cebe07e43afd92a795d817b0f0d560335a2bb457e020c9f4778998ff6b985",
        #[cfg(feature = "ironwood-joinsplit-verification")]
        signature: "62d03e4a8436fa676cfd5956b085c3c740c2bf2d0e4fa61a7030ed2d0aa6602b",
    },
];

#[test]
fn signed_wire_vectors() {
    for f in SIGNED {
        let e = Envelope::read(f.bytes).unwrap();
        let mut encoded = Vec::new();
        e.write(&mut encoded).unwrap();
        assert_eq!(encoded, f.bytes);
        assert_eq!(e.value_pool_delta(BundleType::FEE), -f.fee);
        let withdrawn = if let Some(pool) = f.source {
            assert_eq!(e.value_pool_delta(pool.bundle_type), 200_000);
            200_000
        } else {
            0
        };
        assert_eq!(e.value_pool_delta(BundleType::IRONWOOD), f.fee - withdrawn);
        let (id, auth, pairs) = if let Some(pool) = f.source {
            let t = Transfer::parse(e.clone()).unwrap();
            assert_eq!(t.pool(), pool);
            (t.txid(), t.auth_digest(), t.pairs().collect::<Vec<_>>())
        } else {
            let p = Payment::parse(e.clone()).unwrap();
            (p.txid(), p.auth_digest(), p.pairs().collect::<Vec<_>>())
        };
        let bundles = e.recovery_bundles().unwrap().unwrap();
        let output = bundles.joinsplit();
        assert_eq!(bundles.withdrawal().map(|w| w.bundle()), f.source);
        assert_eq!(output.pairs().len(), f.pairs);
        assert_eq!(output.opaque_payloads().len(), f.pairs);
        for (payload, pair) in output.opaque_payloads().zip(&pairs) {
            assert_eq!(payload, pair.payload);
        }
        assert_eq!(output.value_balance(), f.fee - withdrawn);
        assert_eq!(output.effects(), e.effect_bundles().last().unwrap().data);
        assert_eq!(output.proof(), e.auth_bundles().last().unwrap().data);
        assert_eq!(output.anchor(), output.effects()[1..33]);
        if let Some(withdrawal) = bundles.withdrawal() {
            let effect = &e.effect_bundles()[0].data;
            let statement = withdrawal.statement();
            assert_eq!(withdrawal.effects(), effect);
            assert_eq!(statement.root, effect[..32]);
            assert_eq!(statement.nullifiers[0], effect[32..64]);
            assert_eq!(statement.nullifiers[1], effect[64..96]);
            assert_eq!(statement.balance, withdrawn);
            assert_eq!(withdrawal.proof(), e.auth_bundles()[0].data);
        }
        assert_eq!(e.txid(|_| None).unwrap(), id);
        assert_eq!(e.auth_digest(|_| None).unwrap().as_bytes(), auth);
        assert_eq!(hex::encode(id.as_ref()), f.id);
        assert_eq!(hex::encode(auth), f.auth);
        #[cfg(feature = "ironwood-joinsplit-verification")]
        assert_eq!(
            hex::encode(crate::transaction::sighash_v7::ironwood_joinsplit_digest(
                id
            )),
            f.signature
        );
        assert_eq!(pairs.len(), f.pairs);
        let mut records = Vec::new();
        for pair in pairs {
            records.extend_from_slice(&pair.nullifier);
            records.extend_from_slice(&pair.cmx);
            records.extend_from_slice(&pair.epk);
            records.extend_from_slice(&pair.enc_ciphertext);
            records.extend_from_slice(&pair.out_ciphertext);
            records.extend_from_slice(&pair.payload);
        }
        assert_eq!(
            records,
            e.effect_bundle(BundleType::IRONWOOD).unwrap().data[33..]
        );
        // Decoding the envelope alone never opts an ordinary reader into recovery.
        assert!(Transaction::read(f.bytes, BranchId::Nu9).is_err());
    }
}

#[test]
fn base_ironwood_stays_available_on_nu9() {
    let mut bytes = hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap();
    bytes[8..12].copy_from_slice(&u32::from(BranchId::Nu9).to_le_bytes());
    let tx = Transaction::read(&bytes[..], BranchId::Nu9).unwrap();
    tx.check_v7_transaction_rules().unwrap();
    assert!(tx.ironwood_bundle().unwrap().opaque_payloads().is_none());
    assert_eq!(
        hex::encode(tx.txid().as_ref()),
        "1671f075ef7da658f206748a4894aca7bba6c47f89574438f4b4770d01ac4e87"
    );
    assert_eq!(
        hex::encode(tx.auth_commitment().as_bytes()),
        "93955c2b7bca1695e8877e77e77ff41e6b9338bf80beeb4c40060b85f102500f"
    );
    let mut encoded = Vec::new();
    tx.write(&mut encoded).unwrap();
    assert_eq!(encoded, bytes);
}

#[test]
fn registration_is_not_activation() {
    for id in [
        BundleId::SAPLING_RECOVERY,
        BundleId::ORCHARD_RECOVERY,
        BundleId::IRONWOOD_JOINSPLIT,
    ] {
        assert_eq!(id.registration(), BundleId::IRONWOOD.registration());
        assert!(!id.is_active_in(BranchId::Nu8));
        assert!(!id.is_active_in(BranchId::Nu9));
    }
    for f in SIGNED {
        let (mut h, d, e, a) = Envelope::read(f.bytes).unwrap().into_parts();
        h.consensus_branch_id = u32::from(BranchId::Nu8);
        let other = Envelope::new(h, d, e, a).unwrap();
        assert!(other.recovery_bundles().is_err());
        assert!(Transaction::from_v7_envelope_with_recovery(other).is_err());
    }
}

#[test]
fn recovery_maps_select_exactly_one_variant_per_pool() {
    use super::super::{BundleData, EnvelopeError};
    let (h, d, e, a) = Envelope::read(SIGNED[2].bytes).unwrap().into_parts();
    let mut effects = e.clone();
    effects.insert(
        0,
        BundleData {
            bundle: BundleId::SAPLING,
            data: Vec::new(),
        },
    );
    assert!(matches!(
        Envelope::new(h, d.clone(), effects, a.clone()),
        Err(EnvelopeError::UnorderedMap { .. })
    ));
    let mut deltas = d.clone();
    deltas[0].bundle = BundleId::SAPLING;
    assert!(Envelope::new(h, deltas, e.clone(), a.clone()).is_err());
    let mut proofs = a.clone();
    proofs[1].bundle = BundleId::IRONWOOD;
    assert!(Envelope::new(h, d.clone(), e.clone(), proofs).is_err());

    // These maps have valid framing but cannot describe a withdrawal.
    let orchard = Envelope::read(SIGNED[3].bytes).unwrap();
    let mut both = e.clone();
    both.insert(1, orchard.effect_bundles()[0].clone());
    let mut both_proofs = a.clone();
    both_proofs.insert(1, orchard.auth_bundles()[0].clone());
    let mut extra = e.clone();
    extra.insert(
        0,
        BundleData {
            bundle: BundleId::TRANSPARENT,
            data: Vec::new(),
        },
    );
    let mut unbalanced = d.clone();
    unbalanced[2].value = core::num::NonZeroI64::new(-1).unwrap();
    for malformed in [
        Envelope::new(h, d.clone(), both, both_proofs),
        Envelope::new(h, d.clone(), extra, a.clone()),
        Envelope::new(h, d.clone(), e[..1].to_vec(), a[..1].to_vec()),
        Envelope::new(h, d.clone(), e.clone(), a[..1].to_vec()),
        Envelope::new(h, d.clone(), e.clone(), a[1..].to_vec()),
        Envelope::new(h, d, e.clone(), Vec::new()),
        Envelope::new(h, unbalanced, e, a),
    ] {
        let malformed = malformed.unwrap();
        assert!(malformed.recovery_bundles().is_err());
        assert!(Transaction::from_v7_envelope_with_recovery(malformed).is_err());
    }
}

fn typed(envelope: Envelope) -> Transaction {
    Transaction::from_v7_envelope_with_recovery(envelope).unwrap()
}

#[test]
fn typed_recovery_moves_the_checked_effects_and_proof_buffers() {
    for f in SIGNED {
        let envelope = Envelope::read(f.bytes).unwrap();
        let view = envelope.recovery_bundles().unwrap().unwrap();
        let payment = view.joinsplit();
        let effects = payment.effects().as_ptr();
        let proof = payment.proof().as_ptr();
        let withdrawal = view
            .withdrawal()
            .map(|w| (w.bundle(), w.statement(), w.proof().as_ptr()));

        let tx = typed(envelope);
        let owned = tx.recovery_bundles().unwrap();
        assert_eq!(owned.joinsplit().effects().as_ptr(), effects);
        assert_eq!(owned.joinsplit().proof().as_ptr(), proof);
        assert_eq!(
            owned
                .withdrawal()
                .map(|w| (w.bundle(), w.statement(), w.proof().as_ptr())),
            withdrawal
        );
    }
}

#[test]
fn typed_signed_transactions_preserve_every_map() {
    use crate::transaction::{sighash::SighashError, sighash_v7::V7SignatureHashes};
    for f in SIGNED {
        let e = Envelope::read(f.bytes).unwrap();
        let tx = typed(e.clone());
        let payloads: Vec<_> = tx.ironwood_opaque_payloads().collect();
        assert_eq!(payloads.len(), f.pairs);
        for (payload, pair) in payloads
            .iter()
            .zip(e.recovery_bundles().unwrap().unwrap().joinsplit().pairs())
        {
            assert_eq!(*payload, pair.payload);
        }
        tx.check_v7_transaction_rules().unwrap();
        assert_eq!(tx.value_pool_deltas().unwrap(), e.value_pool_deltas());
        assert_eq!(hex::encode(tx.txid().as_ref()), f.id);
        assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), f.auth);
        let mut bytes = Vec::new();
        tx.write(&mut bytes).unwrap();
        assert_eq!(bytes, f.bytes);
        let converted = if f.source.is_some() {
            Transaction::try_from(Transfer::parse(e.clone()).unwrap()).unwrap()
        } else {
            Transaction::try_from(Payment::parse(e.clone()).unwrap()).unwrap()
        };
        assert_eq!(converted.txid(), tx.txid());
        assert_eq!(converted.auth_commitment(), tx.auth_commitment());
        let data = tx
            .clone()
            .into_data()
            .map_bundles::<super::transaction::Verifying>(|_| None, |s| s, |o| o, |_| None);
        assert!(matches!(
            V7SignatureHashes::new(&data, &[]),
            Err(SighashError::SignerVersionMismatch)
        ));
        let mapped = data
            .map_bundles::<crate::transaction::Authorized>(|_| None, |s| s, |o| o, |_| None)
            .freeze()
            .unwrap();
        assert_eq!(mapped.txid(), tx.txid());
        assert_eq!(mapped.auth_commitment(), tx.auth_commitment());
    }
}

#[test]
fn ordinary_v7_uses_the_same_reader_with_recovery_enabled() {
    for v in super::vectors::TEST_VECTORS {
        let bytes = hex::decode(v.tx).unwrap();
        let tx = typed(Envelope::read(&bytes[..]).unwrap());
        assert!(tx.recovery_bundles().is_none());
        assert!(tx.ironwood_opaque_payloads().next().is_none());
        assert_eq!(hex::encode(tx.txid().as_ref()), v.txid);
        assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), v.auth_digest);
    }
}

#[test]
fn ordinary_bundles_cannot_be_mapped_into_a_payment() {
    let ordinary = typed(
        Envelope::read(&hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap()[..]).unwrap(),
    );
    let payment = typed(Envelope::read(SIGNED[0].bytes).unwrap());
    let mixed = payment
        .into_data()
        .map_bundles::<crate::transaction::Authorized>(
            |_| None,
            |_| ordinary.sapling_bundle().cloned(),
            |o| o,
            |_| None,
        );
    assert!(mixed.freeze().is_err());
}

#[test]
fn omitted_zero_deltas_preserve_the_joinsplit() {
    let (h, _, e, a) = Envelope::read(SIGNED[0].bytes).unwrap().into_parts();
    let envelope = Envelope::new(h, Vec::new(), e, a).unwrap();
    let tx = typed(envelope.clone());
    tx.check_v7_transaction_rules().unwrap();
    assert!(tx.value_pool_deltas().unwrap().is_empty());
    assert_eq!(
        tx.recovery_bundles().unwrap().joinsplit().value_balance(),
        0
    );
    assert_eq!(tx.txid(), envelope.txid(|_| None).unwrap());
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    assert_eq!(Envelope::read(&bytes[..]).unwrap(), envelope);
}

#[test]
fn typed_effects_commit_to_the_selected_source_and_destination_in_order() {
    use crate::transaction::txid::{TxIdDigester, v7_bundle_effects_digests};
    for f in SIGNED {
        let tx = typed(Envelope::read(f.bytes).unwrap());
        let parts = tx.digest(TxIdDigester);
        let digests = v7_bundle_effects_digests(&parts).unwrap();
        let expected = f.source.into_iter().chain([BundleId::IRONWOOD_JOINSPLIT]);
        assert!(digests.iter().map(|(id, _)| *id).eq(expected));
        let source = parts.v7_digests.unwrap().withdrawal;
        assert_eq!(source.map(|pool| pool.id()), f.source);
    }
}

#[test]
fn changing_only_a_proof_changes_only_the_authorizing_commitment() {
    for f in SIGNED {
        let e = Envelope::read(f.bytes).unwrap();
        let tx = typed(e.clone());
        let (h, d, e, a) = e.into_parts();
        for i in 0..a.len() {
            let mut proofs = a.clone();
            proofs[i].data[0] ^= 1;
            let changed = typed(Envelope::new(h, d.clone(), e.clone(), proofs).unwrap());
            assert_eq!(changed.txid(), tx.txid());
            assert_ne!(changed.auth_commitment(), tx.auth_commitment());
        }
    }
}

#[test]
fn joinsplit_payloads_are_mandatory_inline_effects() {
    use orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;

    for fixture in SIGNED {
        let original = Envelope::read(fixture.bytes).unwrap();
        let id = original.txid(|_| None).unwrap();
        let (header, deltas, mut effects, auth) = original.into_parts();
        let data = &mut effects.last_mut().unwrap().data;
        let len = data.len();
        *data.last_mut().unwrap() ^= 1;
        let changed = Envelope::new(header, deltas.clone(), effects.clone(), auth.clone()).unwrap();
        assert_ne!(changed.txid(|_| None).unwrap(), id);

        // Neither omitting one payload nor appending a second array is valid.
        for size in [
            len - OPAQUE_PAYLOAD_LEN,
            len + fixture.pairs * OPAQUE_PAYLOAD_LEN,
        ] {
            let mut malformed = effects.clone();
            malformed.last_mut().unwrap().data.resize(size, 0);
            let altered = Envelope::new(header, deltas.clone(), malformed, auth.clone()).unwrap();
            assert!(altered.recovery_bundles().is_err());
            assert!(altered.txid(|_| None).is_err());
            assert!(Transaction::from_v7_envelope_with_recovery(altered).is_err());
        }
    }
}

#[test]
fn recovery_reader_refuses_retired_action_payloads() {
    for vector in super::opaque_payload_vectors::TEST_VECTORS {
        let bytes = hex::decode(vector.tx).unwrap();
        let envelope = Envelope::read(&bytes[..]).unwrap();
        assert!(Transaction::from_v7_envelope_with_recovery(envelope).is_err());
    }
}
