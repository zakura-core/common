//! The PQ shielded reader requires explicit opt-in and rejects retired formats.
use super::super::{BundleId, DigestError, Envelope, MapKind};
use super::ironwood_joinsplit::{payment, signed_key_switch};
use crate::transaction::Transaction;
use alloc::vec::Vec;
use zcash_protocol::consensus::BranchId;

fn envelope(tx: &Transaction) -> Envelope {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    Envelope::read(bytes.as_slice()).unwrap()
}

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
fn envelope_digests_reject_malformed_pq_shielded_effects() {
    for tx in [payment(), signed_key_switch()] {
        let (header, deltas, effects, auth) = envelope(&tx).into_parts();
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
fn missing_pq_shielded_proofs_leave_their_effects_out_of_the_authorizing_commitment() {
    for tx in [payment(), signed_key_switch()] {
        let (header, deltas, effects, auth) = envelope(&tx).into_parts();
        for (index, effect) in effects.iter().enumerate() {
            let mut proofs = auth.clone();
            proofs.remove(index);
            let incomplete =
                Envelope::new(header, deltas.clone(), effects.clone(), proofs.clone()).unwrap();
            assert!(Transaction::from_v7_envelope_with_pq_shielded(incomplete.clone()).is_err());
            assert_eq!(incomplete.txid(|_| None).unwrap(), tx.txid());

            let mut malformed = effects.clone();
            malformed[index].data.pop();
            let altered = Envelope::new(header, deltas.clone(), malformed, proofs).unwrap();
            invalid_payload(
                altered.txid(|_| None),
                effect.bundle,
                MapKind::EffectBundles,
            );
            assert_eq!(
                altered.auth_digest(|_| None).unwrap(),
                incomplete.auth_digest(|_| None).unwrap()
            );
        }
    }
}

#[test]
fn empty_pq_shielded_proofs_only_invalidate_the_authorizing_commitment() {
    for tx in [payment(), signed_key_switch()] {
        let (header, deltas, effects, auth) = envelope(&tx).into_parts();
        for (index, proof) in auth.iter().enumerate() {
            let mut malformed = auth.clone();
            malformed[index].data.clear();
            let envelope =
                Envelope::new(header, deltas.clone(), effects.clone(), malformed).unwrap();
            assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
            assert!(Transaction::from_v7_envelope_with_pq_shielded(envelope.clone()).is_err());
            invalid_payload(
                envelope.auth_digest(|_| panic!("registered proof")),
                proof.bundle,
                MapKind::AuthBundles,
            );
        }
    }
}

#[test]
fn pq_shielded_delta_without_an_effect_is_not_an_ordinary_transaction() {
    let (header, deltas, _, _) =
        Envelope::read(include_bytes!("signed/sapling-recovery.bin").as_slice())
            .unwrap()
            .into_parts();
    for bundle in [
        BundleId::SAPLING_WITHDRAWAL,
        BundleId::ORCHARD_KEY_SWITCH,
        BundleId::IRONWOOD_JOINSPLIT,
    ] {
        let mut delta = deltas[0];
        delta.bundle = bundle;
        let envelope = Envelope::new(header, alloc::vec![delta], Vec::new(), Vec::new()).unwrap();
        assert!(Transaction::from_v7_envelope_with_pq_shielded(envelope.clone()).is_err());
        let mut bytes = Vec::new();
        envelope.write(&mut bytes).unwrap();
        assert_requires_opt_in(&bytes, BranchId::Nu9);
    }
}

#[test]
fn retired_transactions_cannot_be_hashed_as_payments_or_key_switches() {
    let ironwood = BundleId::IRONWOOD_JOINSPLIT;
    for (bytes, invalid_bundle) in [
        (
            include_bytes!("signed/ironwood-joinsplit-2x2.bin").as_slice(),
            ironwood,
        ),
        (
            include_bytes!("signed/ironwood-joinsplit-5x5.bin").as_slice(),
            ironwood,
        ),
        (
            include_bytes!("signed/sapling-recovery.bin").as_slice(),
            ironwood,
        ),
        // The retired Orchard statement must fail before reaching the Ironwood bundle.
        (
            include_bytes!("signed/orchard-recovery.bin").as_slice(),
            BundleId::ORCHARD_KEY_SWITCH,
        ),
    ] {
        let envelope = Envelope::read(bytes).unwrap();
        let mut encoded = Vec::new();
        envelope.write(&mut encoded).unwrap();
        assert_eq!(encoded, bytes);
        invalid_payload(
            envelope.txid(|_| None),
            invalid_bundle,
            MapKind::EffectBundles,
        );
        invalid_payload(
            envelope.auth_digest(|_| None),
            invalid_bundle,
            MapKind::EffectBundles,
        );
        assert!(Transaction::from_v7_envelope_with_pq_shielded(envelope).is_err());
        assert_requires_opt_in(bytes, BranchId::Nu9);
    }
    let inline = Envelope::read(include_bytes!("inline/orchard-recovery.bin").as_slice()).unwrap();
    assert!(Transaction::from_v7_envelope_with_pq_shielded(inline).is_err());
}

// The ordinary reader and the PQ shielded reader must agree on a standard bundle on NU9.
#[test]
fn base_ironwood_stays_available_on_nu9() {
    let mut bytes = hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap();
    bytes[8..12].copy_from_slice(&u32::from(BranchId::Nu9).to_le_bytes());
    for tx in [
        Transaction::read(&bytes[..], BranchId::Nu9).unwrap(),
        Transaction::from_v7_envelope_with_pq_shielded(Envelope::read(&bytes[..]).unwrap())
            .unwrap(),
    ] {
        tx.check_v7_transaction_rules().unwrap();
        assert!(tx.ironwood_joinsplits().is_none());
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
}

fn assert_requires_opt_in(bytes: &[u8], branch: BranchId) {
    let error = Transaction::read(bytes, branch).unwrap_err();
    assert_eq!(
        alloc::format!("{error}"),
        "PQ shielded bundles require explicit opt-in"
    );
}
#[test]
fn ordinary_v7_uses_the_same_reader_with_pq_shielded_enabled() {
    for v in super::vectors::TEST_VECTORS {
        let bytes = hex::decode(v.tx).unwrap();
        let tx =
            Transaction::from_v7_envelope_with_pq_shielded(Envelope::read(&bytes[..]).unwrap())
                .unwrap();
        assert_eq!(tx.pq_shielded_heap_bytes(), None);
        assert!(tx.ironwood_joinsplits().is_none());
        assert!(tx.ironwood_opaque_payloads().next().is_none());
        assert_eq!(hex::encode(tx.txid().as_ref()), v.txid);
        assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), v.auth_digest);
    }
}

/// Keys for one kind of PQ shielded transaction accept no other kind and no ordinary one.
#[cfg(feature = "pq-shielded-verification")]
#[test]
fn payment_keys_accept_only_payments() {
    use super::super::pq_shielded::Verifier;

    let keys = || Verifier::IronwoodPayment {
        two: None,
        five: None,
    };
    // The key switch and the withdrawal carry no payment at all.
    assert!(!signed_key_switch().verify_pq_shielded(keys()));
    assert!(!super::sapling_withdrawal::withdrawal().verify_pq_shielded(keys()));
    // A payment needs the key for the size of each of its JoinSplits.
    assert!(!payment().verify_pq_shielded(keys()));
    for v in super::vectors::TEST_VECTORS {
        let bytes = hex::decode(v.tx).unwrap();
        let tx =
            Transaction::from_v7_envelope_with_pq_shielded(Envelope::read(&bytes[..]).unwrap())
                .unwrap();
        assert!(!tx.verify_pq_shielded(keys()));
    }
}
