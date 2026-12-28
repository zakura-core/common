//! Retired transactions keep their envelope commitments but cannot spend funds.
use super::super::{BundleId, BundleType, DigestError, Envelope, MapKind};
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
fn missing_recovery_proofs_leave_their_effects_out_of_the_authorizing_commitment() {
    for fixture in SIGNED {
        let (header, deltas, effects, auth) = Envelope::read(fixture.bytes).unwrap().into_parts();
        for (index, effect) in effects.iter().enumerate() {
            let mut proofs = auth.clone();
            proofs.remove(index);
            let incomplete =
                Envelope::new(header, deltas.clone(), effects.clone(), proofs.clone()).unwrap();
            assert!(Transaction::from_v7_envelope_with_recovery(incomplete.clone()).is_err());
            assert_eq!(
                hex::encode(incomplete.txid(|_| None).unwrap().as_ref()),
                fixture.id
            );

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
    let (header, deltas, _, _) = Envelope::read(SIGNED[2].bytes).unwrap().into_parts();
    for bundle in [
        BundleId::SAPLING_RECOVERY,
        BundleId::ORCHARD_RECOVERY,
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

struct Fixture {
    bytes: &'static [u8],
    source: Option<BundleId>,
    pairs: usize,
    fee: i64,
    id: &'static str,
    auth: &'static str,
    #[cfg(feature = "recovery-verification")]
    signature: &'static str,
}

const SIGNED: &[Fixture] = &[
    Fixture {
        bytes: include_bytes!("signed/ironwood-joinsplit-2x2.bin"),
        source: None,
        pairs: 2,
        fee: 64_000,
        id: "e1f2d2767779aaa64467fbb043b727225795b3e1b823e3ab155d462b7eb51621",
        auth: "52015193f4acd1fc410eeff96d2d78853bb65333e2ed0ff69900582e873bbd54",
        #[cfg(feature = "recovery-verification")]
        signature: "a028dd3479402a88026be7c2f1587ee17d3c2ebafd6046a8f80dedf377877e58",
    },
    Fixture {
        bytes: include_bytes!("signed/ironwood-joinsplit-5x5.bin"),
        source: None,
        pairs: 5,
        fee: 80_000,
        id: "cd8639a857e5cce2712e4dba88e7cf4c5e72e9b216e2f72048e56a8334bc1dfa",
        auth: "d4bb74759f6d9975418c766eaed878e469fd920d7d6fa33a7ff68de8a67c40b1",
        #[cfg(feature = "recovery-verification")]
        signature: "b925050173799517e2449474b525c6e28556f34cc17c57ab689e85e2c8012aad",
    },
    Fixture {
        bytes: include_bytes!("signed/sapling-recovery.bin"),
        source: Some(BundleId::SAPLING_RECOVERY),
        pairs: 2,
        fee: 128_000,
        id: "3eca20aecfdf2aafa5ee58fb33c208951331f62682fbcf2b15b1f05bb6648310",
        auth: "956702d5b77840d4a4d3fe5aec355b2b1f571f95ea6e5ee6687f551c76fda2f0",
        #[cfg(feature = "recovery-verification")]
        signature: "b67b4d0ba93893d2eab8bd61b5485acf6e31ba059fe7cc43582a921279858756",
    },
    Fixture {
        bytes: include_bytes!("signed/orchard-recovery.bin"),
        source: Some(BundleId::ORCHARD_RECOVERY),
        pairs: 2,
        fee: 128_000,
        id: "7197c3f9672695294789dc5d10ebf9ebd488e949d3ddeb3e68093a1df0f73b9e",
        auth: "a1cacf602ed32f3129d9b0175a2714bbfd582248c91407a7ddab0a336bd5fa60",
        #[cfg(feature = "recovery-verification")]
        signature: "9e539626b40f746a2fd6cdfeb2b23ac48812c38bb31097006a40f7704e30fd8e",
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
        let id = e.txid(|_| None).unwrap();
        let auth = e.auth_digest(|_| None).unwrap();
        assert_eq!(hex::encode(id.as_ref()), f.id);
        assert_eq!(hex::encode(auth.as_bytes()), f.auth);
        assert_eq!(
            usize::from(e.effect_bundles().last().unwrap().data[0]),
            f.pairs
        );
        #[cfg(feature = "recovery-verification")]
        assert_eq!(
            hex::encode(crate::transaction::sighash_v7::joinsplit_digest(
                BundleId::IRONWOOD_JOINSPLIT,
                id,
                &Default::default(),
            )),
            f.signature
        );
        assert!(Transaction::from_v7_envelope_with_recovery(e).is_err());
        assert_requires_opt_in(f.bytes, BranchId::Nu9);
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
        assert!(tx.bonsai_joinsplits().is_none());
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
        assert!(tx.bonsai_joinsplits().is_none());
        assert!(tx.ironwood_opaque_payloads().next().is_none());
        assert_eq!(hex::encode(tx.txid().as_ref()), v.txid);
        assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), v.auth_digest);
    }
}

/// Archived proofs still bind their public inputs even though the transactions are retired.
#[cfg(feature = "recovery-verification")]
mod proof_binding {
    use super::{BundleId, Envelope, SIGNED};
    use crate::transaction::sighash_v7::joinsplit_digest;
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
        // Check both circuits directly. The archived Orchard proof is still a
        // valid circuit fixture even though it cannot authorize a transaction.
        for fixture in SIGNED.iter().filter(|fixture| fixture.source.is_some()) {
            let envelope = Envelope::read(fixture.bytes).unwrap();
            let source = fixture.source.unwrap();
            let from_sapling = source == BundleId::SAPLING_RECOVERY;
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
                balance: envelope.value_pool_delta(source.bundle_type),
            };
            let digest = joinsplit_digest(
                BundleId::IRONWOOD_JOINSPLIT,
                envelope.txid(|_| None).unwrap(),
                &Default::default(),
            );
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
