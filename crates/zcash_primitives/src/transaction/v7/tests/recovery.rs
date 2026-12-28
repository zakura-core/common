//! The recovery reader requires explicit opt-in and rejects retired formats.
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
fn envelope_digests_reject_malformed_recovery_effects() {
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
fn missing_recovery_proofs_leave_their_effects_out_of_the_authorizing_commitment() {
    for tx in [payment(), signed_key_switch()] {
        let (header, deltas, effects, auth) = envelope(&tx).into_parts();
        for (index, effect) in effects.iter().enumerate() {
            let mut proofs = auth.clone();
            proofs.remove(index);
            let incomplete =
                Envelope::new(header, deltas.clone(), effects.clone(), proofs.clone()).unwrap();
            assert!(Transaction::from_v7_envelope_with_recovery(incomplete.clone()).is_err());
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
fn empty_recovery_proofs_only_invalidate_the_authorizing_commitment() {
    for tx in [payment(), signed_key_switch()] {
        let (header, deltas, effects, auth) = envelope(&tx).into_parts();
        for (index, proof) in auth.iter().enumerate() {
            let mut malformed = auth.clone();
            malformed[index].data.clear();
            let envelope =
                Envelope::new(header, deltas.clone(), effects.clone(), malformed).unwrap();
            assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
            assert!(Transaction::from_v7_envelope_with_recovery(envelope.clone()).is_err());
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
    let (header, deltas, _, _) =
        Envelope::read(include_bytes!("signed/sapling-recovery.bin").as_slice())
            .unwrap()
            .into_parts();
    for bundle in [
        BundleId::SAPLING_RECOVERY,
        BundleId::ORCHARD_KEY_SWITCH,
        BundleId::IRONWOOD_JOINSPLIT,
    ] {
        let mut delta = deltas[0];
        delta.bundle = bundle;
        let envelope = Envelope::new(header, alloc::vec![delta], Vec::new(), Vec::new()).unwrap();
        assert!(Transaction::from_v7_envelope_with_recovery(envelope.clone()).is_err());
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
        assert!(Transaction::from_v7_envelope_with_recovery(envelope).is_err());
        assert_requires_opt_in(bytes, BranchId::Nu9);
    }
    let inline = Envelope::read(include_bytes!("inline/orchard-recovery.bin").as_slice()).unwrap();
    assert!(Transaction::from_v7_envelope_with_recovery(inline).is_err());
}

// The ordinary reader and the recovery reader must agree on a standard bundle on NU9.
#[test]
fn base_ironwood_stays_available_on_nu9() {
    let mut bytes = hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap();
    bytes[8..12].copy_from_slice(&u32::from(BranchId::Nu9).to_le_bytes());
    for tx in [
        Transaction::read(&bytes[..], BranchId::Nu9).unwrap(),
        Transaction::from_v7_envelope_with_recovery(Envelope::read(&bytes[..]).unwrap()).unwrap(),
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
        "recovery requires explicit opt-in"
    );
}
#[test]
fn ordinary_v7_uses_the_same_reader_with_recovery_enabled() {
    for v in super::vectors::TEST_VECTORS {
        let bytes = hex::decode(v.tx).unwrap();
        let tx = Transaction::from_v7_envelope_with_recovery(Envelope::read(&bytes[..]).unwrap())
            .unwrap();
        assert!(tx.ironwood_joinsplits().is_none());
        assert!(tx.ironwood_opaque_payloads().next().is_none());
        assert_eq!(hex::encode(tx.txid().as_ref()), v.txid);
        assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), v.auth_digest);
    }
}

/// Archived proofs still bind their public inputs even though the transactions are retired.
#[cfg(feature = "recovery-verification")]
mod proof_binding {
    use crate::transaction::v7::{BundleType, Envelope};
    use orchard::{
        ClosedPoolStatement,
        circuit::{OrchardRecoveryKey, SaplingRecoveryKey},
        note::ExtractedNoteCommitment,
    };

    /// The Pallas base field modulus, little-endian like the nullifiers and roots.
    const MODULUS: [u8; 32] = [
        0x01, 0x00, 0x00, 0x00, 0xed, 0x30, 0x2d, 0x99, 0x1b, 0xf9, 0x4c, 0x09, 0xfc, 0x98, 0x46,
        0x22, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x40,
    ];

    /// `value` plus the modulus and `value` minus the modulus, as 256-bit integers. A result
    /// that does not fit in 32 bytes is left out.
    fn shifted_by_modulus(value: [u8; 32]) -> impl Iterator<Item = [u8; 32]> {
        let shift = |sign: i16| {
            let mut shifted = [0; 32];
            let mut carry = 0;
            for (digit, (value, modulus)) in shifted.iter_mut().zip(value.into_iter().zip(MODULUS))
            {
                let sum = i16::from(value) + sign * i16::from(modulus) + carry;
                // `rem_euclid` leaves a value from 0 to 255, so the cast keeps it.
                *digit = sum.rem_euclid(256) as u8;
                carry = sum.div_euclid(256);
            }
            (carry == 0).then_some(shifted)
        };
        [shift(1), shift(-1)].into_iter().flatten()
    }

    /// A closed pool proof is checked against a root, two nullifiers, an amount and the
    /// transaction digest. A change to any part of any of them has to make the signed proof
    /// fail. So does a second byte string for the same field element, the value shifted by
    /// the field modulus: a nullifier with two spellings could be spent once under each.
    #[test]
    fn closed_pool_proofs_bind_every_part_of_their_statement() {
        // The constant is the modulus: the smallest value that is not a field element.
        let mut largest = MODULUS;
        largest[0] -= 1;
        assert!(bool::from(
            ExtractedNoteCommitment::from_bytes(&MODULUS).is_none()
        ));
        assert!(bool::from(
            ExtractedNoteCommitment::from_bytes(&largest).is_some()
        ));

        const VALUES: [&str; 4] = [
            "root",
            "first nullifier",
            "second nullifier",
            "transaction digest",
        ];
        let sapling = SaplingRecoveryKey::compile().unwrap();
        let orchard = OrchardRecoveryKey::compile().unwrap();
        // These proofs still bind the original signature hashes. Their retired
        // transaction format no longer has a digest in the live registry.
        for (source, bytes, digest) in [
            (
                BundleType::SAPLING,
                include_bytes!("signed/sapling-recovery.bin").as_slice(),
                "b67b4d0ba93893d2eab8bd61b5485acf6e31ba059fe7cc43582a921279858756",
            ),
            (
                BundleType::ORCHARD,
                include_bytes!("signed/orchard-recovery.bin").as_slice(),
                "9e539626b40f746a2fd6cdfeb2b23ac48812c38bb31097006a40f7704e30fd8e",
            ),
        ] {
            let envelope = Envelope::read(bytes).unwrap();
            let digest = hex::decode(digest).unwrap().try_into().unwrap();
            let from_sapling = source == BundleType::SAPLING;
            let pool = if from_sapling { "Sapling" } else { "Orchard" };
            let proof = envelope.auth_bundles()[0].data.as_slice();
            let verifies = |(statement, digest): (ClosedPoolStatement, [u8; 32])| {
                if from_sapling {
                    sapling.verify(statement, digest, proof)
                } else {
                    orchard.verify(statement, digest, proof)
                }
            };
            let fields: &[[u8; 32]; 3] = envelope.effect_bundles()[0]
                .data
                .as_chunks::<32>()
                .0
                .try_into()
                .unwrap();
            let signed = ClosedPoolStatement {
                root: fields[0],
                nullifiers: [fields[1], fields[2]],
                balance: envelope.value_pool_delta(source),
            };
            assert!(verifies((signed, digest)), "{pool}: the signed statement");

            // The signed statement and digest with one of the four values replaced.
            let with = |index: usize, value: [u8; 32]| {
                let mut changed = (signed, digest);
                match index {
                    0 => changed.0.root = value,
                    1 | 2 => changed.0.nullifiers[index - 1] = value,
                    _ => changed.1 = value,
                }
                changed
            };
            let values = [
                signed.root,
                signed.nullifiers[0],
                signed.nullifiers[1],
                digest,
            ];
            for (index, (name, value)) in VALUES.into_iter().zip(values).enumerate() {
                // The first and last byte of each part a verifier splits a value into: limbs
                // of 12, 12 and 8 bytes for a root or a Sapling nullifier, and two words of 16
                // bytes for the digest.
                for byte in [0, 11, 12, 15, 16, 23, 24, 31] {
                    for bit in [0, 7] {
                        let mut changed = value;
                        changed[byte] ^= 1 << bit;
                        assert!(
                            !verifies(with(index, changed)),
                            "{pool}: bit {bit} of byte {byte} of the {name}"
                        );
                    }
                }
                for shifted in shifted_by_modulus(value) {
                    assert!(
                        !verifies(with(index, shifted)),
                        "{pool}: the {name} shifted by the field modulus"
                    );
                }
            }

            let mut swapped = signed;
            swapped.nullifiers.swap(0, 1);
            assert!(
                !verifies((swapped, digest)),
                "{pool}: order of the nullifiers"
            );
            for balance in [
                signed.balance + 1,
                signed.balance - 1,
                -signed.balance,
                0,
                i64::MAX,
                i64::MIN,
            ] {
                assert!(
                    !verifies((ClosedPoolStatement { balance, ..signed }, digest)),
                    "{pool}: an amount of {balance}"
                );
            }
        }
    }
}
