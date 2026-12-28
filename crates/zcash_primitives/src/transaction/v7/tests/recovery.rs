//! NU9 recovery transactions with independently computed V7 commitments.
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
    for fixture in all_signed() {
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
    for fixture in all_signed() {
        let (header, deltas, effects, auth) = Envelope::read(fixture.bytes).unwrap().into_parts();
        for (index, effect) in effects.iter().enumerate() {
            let mut proofs = auth.clone();
            proofs.remove(index);
            let incomplete =
                Envelope::new(header, deltas.clone(), effects.clone(), proofs.clone()).unwrap();
            assert!(matches!(incomplete.recovery_bundles(), Err(Error::Bundles)));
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
    for fixture in all_signed() {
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
            if fixture.source == Some(BundleId::ORCHARD_RECOVERY) {
                // The retired bundle combination is rejected before reading either proof.
                assert!(matches!(envelope.recovery_bundles(), Err(Error::Bundles)));
            } else {
                assert!(matches!(
                    envelope.recovery_bundles(),
                    Err(Error::MissingProof)
                ));
            }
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
        BundleId::ORCHARD_RECOVERY,
        BundleId::IRONWOOD_JOINSPLIT,
    ] {
        let mut delta = deltas[0];
        delta.bundle = bundle;
        let envelope = Envelope::new(header, alloc::vec![delta], Vec::new(), Vec::new()).unwrap();
        assert!(matches!(envelope.recovery_bundles(), Err(Error::Bundles)));
        let mut bytes = Vec::new();
        envelope.write(&mut bytes).unwrap();
        assert_requires_opt_in(&bytes, BranchId::Nu9);
    }
}

#[test]
fn recovery_parsers_require_nu9() {
    for fixture in all_signed() {
        let original = Envelope::read(fixture.bytes).unwrap();
        let (mut header, deltas, effects, auth) = original.clone().into_parts();
        for branch in [
            u32::from(BranchId::Nu8),
            0x11223344,
            u32::from(BranchId::Nu9) ^ 1,
            u32::MAX,
        ] {
            header.consensus_branch_id = branch;
            let other =
                Envelope::new(header, deltas.clone(), effects.clone(), auth.clone()).unwrap();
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
        source: Some(closed::SAPLING),
        pairs: 2,
        fee: 128_000,
        id: "3eca20aecfdf2aafa5ee58fb33c208951331f62682fbcf2b15b1f05bb6648310",
        auth: "956702d5b77840d4a4d3fe5aec355b2b1f571f95ea6e5ee6687f551c76fda2f0",
        #[cfg(feature = "recovery-verification")]
        signature: "b67b4d0ba93893d2eab8bd61b5485acf6e31ba059fe7cc43582a921279858756",
    },
];

const RETIRED_ORCHARD: Fixture = Fixture {
    bytes: include_bytes!("signed/orchard-recovery.bin"),
    source: Some(BundleId::ORCHARD_RECOVERY),
    pairs: 2,
    fee: 128_000,
    id: "7197c3f9672695294789dc5d10ebf9ebd488e949d3ddeb3e68093a1df0f73b9e",
    auth: "a1cacf602ed32f3129d9b0175a2714bbfd582248c91407a7ddab0a336bd5fa60",
    #[cfg(feature = "recovery-verification")]
    signature: "9e539626b40f746a2fd6cdfeb2b23ac48812c38bb31097006a40f7704e30fd8e",
};

fn all_signed() -> impl Iterator<Item = &'static Fixture> {
    SIGNED.iter().chain([&RETIRED_ORCHARD])
}

#[test]
fn standalone_orchard_withdrawal_is_superseded_by_key_switches() {
    // Keep the original bytes and commitments as a record of the retired format.
    let f = &RETIRED_ORCHARD;
    let envelope = Envelope::read(f.bytes).unwrap();
    let mut encoded = Vec::new();
    envelope.write(&mut encoded).unwrap();
    assert_eq!(encoded, f.bytes);
    let id = envelope.txid(|_| None).unwrap();
    assert_eq!(hex::encode(id.as_ref()), f.id);
    assert_eq!(
        hex::encode(envelope.auth_digest(|_| None).unwrap().as_bytes()),
        f.auth
    );
    #[cfg(feature = "recovery-verification")]
    assert_eq!(
        hex::encode(crate::transaction::sighash_v7::ironwood_joinsplit_digest(
            id
        )),
        f.signature
    );

    assert!(matches!(envelope.recovery_bundles(), Err(Error::Bundles)));
    assert!(matches!(
        Transfer::parse(envelope.clone()),
        Err(Error::Bundles)
    ));
    assert!(Payment::parse(envelope.clone()).is_err());
    assert!(Transaction::from_v7_envelope_with_recovery(envelope).is_err());
    let inline = Envelope::read(include_bytes!("inline/orchard-recovery.bin").as_slice()).unwrap();
    assert!(Transaction::from_v7_envelope_with_recovery(inline).is_err());
    assert!(Transaction::read(f.bytes, BranchId::Nu9).is_err());
}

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
        assert!(output.pairs().eq(pairs.iter().cloned()));
        assert_eq!(output.opaque_payloads().len(), f.pairs);
        for (payload, pair) in output.opaque_payloads().zip(&pairs) {
            assert_eq!(payload, pair.payload);
        }
        assert_eq!(output.value_balance(), f.fee - withdrawn);
        assert_eq!(output.effects(), e.effect_bundles().last().unwrap().data);
        assert_eq!(output.proof(), e.auth_bundles().last().unwrap().data);
        assert_eq!(output.anchor(), output.effects()[1..33]);
        if let Some(withdrawal) = bundles.withdrawal() {
            assert_eq!(withdrawal.proof(), e.auth_bundles()[0].data);
            let effect = &e.effect_bundles()[0].data;
            let statement = withdrawal.statement();
            assert_eq!(withdrawal.effects(), effect);
            assert_eq!(statement.root, effect[..32]);
            assert_eq!(statement.nullifiers[0], effect[32..64]);
            assert_eq!(statement.nullifiers[1], effect[64..96]);
            assert_eq!(statement.balance, withdrawn);
        }
        assert_eq!(e.txid(|_| None).unwrap(), id);
        assert_eq!(e.auth_digest(|_| None).unwrap().as_bytes(), auth);
        assert_eq!(hex::encode(id.as_ref()), f.id);
        assert_eq!(hex::encode(auth), f.auth);
        #[cfg(feature = "recovery-verification")]
        assert_eq!(
            hex::encode(crate::transaction::sighash_v7::ironwood_joinsplit_digest(
                id
            )),
            f.signature
        );
        assert_eq!(pairs.len(), f.pairs);
        let mut records = Vec::new();
        for pair in &pairs {
            records.extend_from_slice(&pair.nullifier);
            records.extend_from_slice(&pair.cmx);
            records.extend_from_slice(&pair.epk);
            records.extend_from_slice(&pair.enc_ciphertext);
            records.extend_from_slice(&pair.out_ciphertext);
        }
        for pair in pairs {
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
    assert!(matches!(
        Envelope::read(&bytes[..]).unwrap().recovery_bundles(),
        Ok(None)
    ));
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
    let orchard = Envelope::read(RETIRED_ORCHARD.bytes).unwrap();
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

#[test]
fn joinsplit_payloads_are_mandatory_trailing_effects() {
    use orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;

    for fixture in all_signed() {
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

#[cfg(feature = "recovery-verification")]
#[test]
fn signed_recovery_proofs_verify_with_variant_one() {
    use super::super::ironwood_joinsplit::RecoveryVerifier;
    use closed::Verifier;
    use orchard::circuit::{SaplingRecoveryKey, ironwood_joinsplit::SpendingKeyJoinSplitKey};

    let two = SpendingKeyJoinSplitKey::<2>::new().unwrap();
    let five = SpendingKeyJoinSplitKey::<5>::new().unwrap();
    let sapling = SaplingRecoveryKey::compile().unwrap();
    let sapling_key = || Verifier::Sapling(&sapling);
    for f in SIGNED {
        let envelope = Envelope::read(f.bytes).unwrap();
        let tx = typed(envelope.clone());
        match f.source {
            Some(closed::SAPLING) => {
                assert!(tx.verify_recovery(RecoveryVerifier::Withdrawal(sapling_key(), &two)));
                assert!(!tx.verify_recovery(RecoveryVerifier::Two(&two)));
                assert!(
                    Transfer::parse(envelope)
                        .unwrap()
                        .verify(sapling_key(), &two)
                );
            }
            None if f.pairs == 2 => {
                assert!(Payment::parse(envelope).unwrap().verify(&two));
                assert!(tx.verify_recovery(RecoveryVerifier::Two(&two)));
            }
            None if f.pairs == 5 => {
                assert!(Payment::parse(envelope).unwrap().verify(&five));
                assert!(tx.verify_recovery(RecoveryVerifier::Five(&five)));
            }
            _ => panic!("unsupported recovery fixture"),
        }
    }
    // The old wire order has the same total length. Reorder its effects
    // without changing any proof to isolate the new transaction commitment.
    for (f, bytes) in SIGNED.iter().zip([
        include_bytes!("inline/ironwood-joinsplit-2x2.bin").as_slice(),
        include_bytes!("inline/ironwood-joinsplit-5x5.bin").as_slice(),
        include_bytes!("inline/sapling-recovery.bin").as_slice(),
    ]) {
        let key = || match f.source {
            Some(closed::SAPLING) => RecoveryVerifier::Withdrawal(sapling_key(), &two),
            None if f.pairs == 2 => RecoveryVerifier::Two(&two),
            None if f.pairs == 5 => RecoveryVerifier::Five(&five),
            _ => panic!("unsupported recovery fixture"),
        };
        let old = Envelope::read(bytes).unwrap();
        // The old bytes pass the structural checks, so only the proof rejects them.
        assert!(!typed(old.clone()).verify_recovery(key()));
        let (header, deltas, mut effects, proofs) = old.into_parts();
        let data = &mut effects.last_mut().unwrap().data;
        let inline = data.split_off(33);
        for record in inline.as_chunks::<2356>().0 {
            data.extend_from_slice(&record[..756]);
        }
        for record in inline.as_chunks::<2356>().0 {
            data.extend_from_slice(&record[756..]);
        }
        let replay = typed(Envelope::new(header, deltas, effects, proofs).unwrap());
        assert!(!replay.verify_recovery(key()));
    }
}

/// What the signed proofs have to keep refusing. A node tells one withdrawal from another by
/// the bytes these proofs are checked against, so the proof has to fix every one of them.
#[cfg(feature = "recovery-verification")]
mod proof_binding {
    use super::{
        Envelope, Payment, SIGNED, Transfer, all_signed,
        closed::{self, Verifier},
    };
    use crate::transaction::sighash_v7::ironwood_joinsplit_digest;
    use orchard::{
        ClosedPoolStatement,
        circuit::{
            OrchardRecoveryKey, SaplingRecoveryKey, ironwood_joinsplit::SpendingKeyJoinSplitKey,
        },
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

    /// Each signed transaction is accepted in exactly one way: as a payment under the key for
    /// its number of pairs, or as a withdrawal under the key of its closed pool.
    #[test]
    fn signed_transactions_verify_only_as_what_they_are() {
        const WAYS: [&str; 3] = [
            "a two-pair payment",
            "a five-pair payment",
            "a Sapling withdrawal",
        ];
        let two = SpendingKeyJoinSplitKey::<2>::new().unwrap();
        let five = SpendingKeyJoinSplitKey::<5>::new().unwrap();
        let sapling = SaplingRecoveryKey::compile().unwrap();
        for fixture in SIGNED {
            let own = match (fixture.source, fixture.pairs) {
                (None, 2) => 0,
                (None, 5) => 1,
                (Some(closed::SAPLING), _) => 2,
                _ => panic!("unsupported recovery fixture"),
            };
            let read = || Envelope::read(fixture.bytes).unwrap();
            let accepted = [
                Payment::parse(read()).is_ok_and(|payment| payment.verify(&two)),
                Payment::parse(read()).is_ok_and(|payment| payment.verify(&five)),
                Transfer::parse(read())
                    .is_ok_and(|transfer| transfer.verify(Verifier::Sapling(&sapling), &two)),
            ];
            for (way, accepted) in accepted.into_iter().enumerate() {
                assert_eq!(
                    accepted,
                    way == own,
                    "{} checked as {}",
                    WAYS[own],
                    WAYS[way]
                );
            }
        }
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
        for fixture in all_signed().filter(|fixture| fixture.source.is_some()) {
            let envelope = Envelope::read(fixture.bytes).unwrap();
            let source = fixture.source.unwrap();
            let from_sapling = source == closed::SAPLING;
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
            let digest = ironwood_joinsplit_digest(envelope.txid(|_| None).unwrap());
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

#[test]
fn recovery_uses_variant_one_in_every_map() {
    use super::super::BundleVariant;

    for fixture in all_signed() {
        let (header, mut deltas, mut effects, mut proofs) =
            Envelope::read(fixture.bytes).unwrap().into_parts();
        for id in deltas
            .iter_mut()
            .map(|d| &mut d.bundle)
            .chain(effects.iter_mut().chain(&mut proofs).map(|b| &mut b.bundle))
        {
            if *id != BundleId::FEE {
                assert_eq!(id.variant.id(), 1);
                id.variant = BundleVariant::new(3);
            }
        }
        let retired = Envelope::new(header, deltas, effects, proofs).unwrap();
        assert!(Payment::parse(retired.clone()).is_err());
        assert!(Transfer::parse(retired).is_err());
    }
}

#[test]
fn withdrawals_reject_variant_three_on_either_side() {
    use super::super::{BundleVariant, ironwood_joinsplit::Error};

    for fixture in SIGNED {
        let Some(source) = fixture.source else {
            continue;
        };
        let envelope = Envelope::read(fixture.bytes).unwrap();
        Transfer::parse(envelope.clone()).unwrap();

        // The source precedes Ironwood in every map. Keep the other pool on variant 1.
        for (index, pool) in [source.bundle_type, BundleType::IRONWOOD]
            .into_iter()
            .enumerate()
        {
            let (header, mut deltas, mut effects, mut proofs) = envelope.clone().into_parts();
            for id in [
                &mut deltas[index].bundle,
                &mut effects[index].bundle,
                &mut proofs[index].bundle,
            ] {
                assert_eq!(id.bundle_type, pool);
                id.variant = BundleVariant::new(3);
            }
            let mixed = Envelope::new(header, deltas, effects, proofs).unwrap();
            assert!(
                matches!(Transfer::parse(mixed), Err(Error::Bundles)),
                "withdrawal from {source} must reject variant 3 for pool {pool}"
            );
        }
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
fn ordinary_readers_reject_zero_fee_joinsplits() {
    // With no deltas, the effect is the first recovery entry the reader sees.
    // The fixture proof is only for framing after the fee changes.
    for fixture in SIGNED.iter().filter(|f| f.source.is_none()) {
        let (mut header, _, effects, auth) = Envelope::read(fixture.bytes).unwrap().into_parts();
        for branch in [BranchId::Nu8, BranchId::Nu9] {
            header.consensus_branch_id = branch.into();
            let envelope =
                Envelope::new(header, Vec::new(), effects.clone(), auth.clone()).unwrap();
            let mut bytes = Vec::new();
            envelope.write(&mut bytes).unwrap();
            assert_requires_opt_in(&bytes, branch);

            if branch == BranchId::Nu8 {
                assert!(matches!(Payment::parse(envelope), Err(Error::Branch)));
            } else {
                Payment::parse(envelope).unwrap();
            }
        }
    }
}

#[test]
fn recovery_registration_does_not_enable_ordinary_decoding() {
    use super::super::BundleVariant;
    for id in [
        BundleId::SAPLING_RECOVERY,
        BundleId::ORCHARD_RECOVERY,
        BundleId::IRONWOOD_JOINSPLIT,
    ] {
        assert_eq!(id.registration(), BundleId::IRONWOOD.registration());
        assert!(id.is_recovery());
        assert_eq!(
            BundleId::new(id.bundle_type, BundleVariant::new(3)).registration(),
            None
        );
    }
    for f in all_signed() {
        for branch in [BranchId::Nu8, BranchId::Nu9] {
            let mut bytes = f.bytes.to_vec();
            bytes[8..12].copy_from_slice(&u32::from(branch).to_le_bytes());
            assert_requires_opt_in(&bytes, branch);
        }
    }
}

#[test]
fn sapling_withdrawal_amounts_and_inputs_are_checked() {
    use core::num::NonZeroI64;
    use zcash_protocol::value::MAX_BALANCE;

    let max = MAX_BALANCE;
    for fixture in SIGNED.iter().filter(|f| f.source.is_some()) {
        let (header, deltas, effects, proofs) = Envelope::read(fixture.bytes).unwrap().into_parts();
        let with_amounts = |amounts: [i64; 3]| {
            let mut entries = deltas.clone();
            for (entry, amount) in entries.iter_mut().zip(amounts) {
                entry.value = NonZeroI64::new(amount).unwrap();
            }
            Envelope::new(header, entries, effects.clone(), proofs.clone()).unwrap()
        };
        let limit = with_amounts([max, 1 - max, -1]);
        let bundles = limit.recovery_bundles().unwrap().unwrap();
        assert_eq!(bundles.withdrawal().unwrap().statement().balance, max);
        assert_eq!(Transfer::parse(limit).unwrap().source().balance, max);
        for amounts in [
            [max + 1, -max, -1],
            [1, i64::MIN, -2],
            [1, 1, -2],
            [1, -2, 1],
            [1, -1, -2],
        ] {
            let bad = with_amounts(amounts);
            assert!(matches!(bad.recovery_bundles(), Err(Error::Balance)));
            assert!(matches!(Transfer::parse(bad), Err(Error::Balance)));
        }
        let mut duplicate = effects.clone();
        duplicate[0].data.copy_within(32..64, 64);
        let bad = Envelope::new(header, deltas, duplicate, proofs).unwrap();
        assert!(matches!(bad.recovery_bundles(), Err(Error::DuplicateInput)));
        assert!(matches!(Transfer::parse(bad), Err(Error::DuplicateInput)));
    }
}

#[test]
fn standalone_joinsplits_cannot_deposit_or_use_another_pool_to_pay_fees() {
    for fixture in SIGNED.iter().filter(|f| f.source.is_none()) {
        let (header, deltas, effects, proofs) = Envelope::read(fixture.bytes).unwrap().into_parts();
        let mut foreign = deltas.clone();
        foreign[0].bundle = BundleId::TRANSPARENT;
        let mut deposit = deltas;
        for delta in &mut deposit {
            delta.value = -delta.value;
        }
        for entries in [foreign, deposit] {
            let bad = Envelope::new(header, entries, effects.clone(), proofs.clone()).unwrap();
            assert!(matches!(bad.recovery_bundles(), Err(Error::Balance)));
            assert!(matches!(Payment::parse(bad), Err(Error::Balance)));
        }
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
fn mapped_bundles_are_digested_but_cannot_be_frozen_with_a_payment() {
    use crate::transaction::txid::{BlockTxCommitmentDigester, TxIdDigester};

    let ordinary = typed(
        Envelope::read(&hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap()[..]).unwrap(),
    );
    let payments = [
        typed(Envelope::read(SIGNED[0].bytes).unwrap()),
        super::bonsai_joinsplit::payment(),
    ];
    let standard = ordinary.digest(TxIdDigester);
    assert!(standard.sapling_digest.is_some() && standard.orchard_digest.is_some());
    for (payment, sapling) in payments.iter().flat_map(|p| [(p, true), (p, false)]) {
        let recovery = payment.digest(TxIdDigester);
        let mixed = payment
            .clone()
            .into_data()
            .map_bundles::<crate::transaction::Authorized>(
                |_| None,
                |_| ordinary.sapling_bundle().filter(|_| sapling).cloned(),
                |_| ordinary.orchard_bundle().filter(|_| !sapling).cloned(),
                |_| None,
            );
        let parts = mixed.digest(TxIdDigester);
        assert_eq!(
            parts.sapling_digest,
            standard.sapling_digest.filter(|_| sapling)
        );
        assert_eq!(
            parts.orchard_digest,
            standard.orchard_digest.filter(|_| !sapling)
        );
        assert_eq!(parts.ironwood_digest, recovery.ironwood_digest);
        assert_ne!(
            mixed.digest(BlockTxCommitmentDigester),
            payment.auth_commitment()
        );
        assert!(mixed.freeze().is_err());
    }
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
        assert_eq!(source.map(|_| BundleId::SAPLING_RECOVERY), f.source);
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
fn recovery_reader_refuses_retired_action_payloads() {
    for vector in super::opaque_payload_vectors::TEST_VECTORS {
        let bytes = hex::decode(vector.tx).unwrap();
        let envelope = Envelope::read(&bytes[..]).unwrap();
        assert!(Transaction::from_v7_envelope_with_recovery(envelope).is_err());
    }
}
