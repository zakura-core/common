use alloc::{vec, vec::Vec};

use orchard::{
    bundle::opaque_payloads::OpaquePayload,
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::JoinSplitOutput,
};
use zcash_note_encryption::EphemeralKeyBytes;
use zcash_protocol::value::{ZatBalance, Zatoshis};

use super::super::{
    BundleData, BundleId, Envelope, EnvelopeError, Header, ValuePoolDelta,
    bonsai_joinsplit::{
        Authorization, BONSAI_JOINSPLIT, Effects, Error, JoinSplit, KeySwitchAuthorization, Kind,
        ORCHARD_KEY_SWITCH, OrchardSpend, Transaction, minimum_fee,
    },
};

const HEADER: Header = Header {
    consensus_branch_id: 0x11223344,
    expiry_height: 123,
};

fn nullifier(byte: u8) -> Nullifier {
    Nullifier::from_bytes(&[byte; 32]).unwrap()
}

/// A JoinSplit whose fields count up from `first`. It is no valid spend.
fn joinsplit(first: u8, inputs: u8, outputs: u8, value_balance: i64) -> JoinSplit {
    JoinSplit {
        nullifiers: (0..inputs).map(|i| nullifier(first + i)).collect(),
        value_balance: ZatBalance::const_from_i64(value_balance),
        outputs: (0..outputs)
            .map(|i| {
                JoinSplitOutput::from_parts(
                    ExtractedNoteCommitment::from_bytes(&[first + 20 + i; 32]).unwrap(),
                    EphemeralKeyBytes([first + 30 + i; 32]),
                    core::array::from_fn(|k| (k + usize::from(i)) as u8),
                    [first + 40 + i; 80],
                )
            })
            .collect(),
    }
}

fn payloads(count: u8) -> Vec<OpaquePayload> {
    (0..count)
        .map(|i| OpaquePayload::from_bytes(vec![50 + i; 1600]).unwrap())
        .collect()
}

fn effects(kind: Kind, joinsplits: Vec<JoinSplit>) -> Result<Effects, Error> {
    let outputs = joinsplits.iter().map(|js| js.outputs.len() as u8).sum();
    let fee = Zatoshis::const_from_u64(800);
    Effects::new(HEADER, fee, kind, joinsplits, payloads(outputs))
}

fn payment() -> Transaction {
    effects(Kind::Payment, vec![joinsplit(1, 2, 2, 800)])
        .unwrap()
        .authorize(Authorization {
            anchor: [7; 32],
            proofs: vec![vec![1, 2, 3]],
            key_switch: None,
        })
        .unwrap()
}

fn orchard_spend() -> OrchardSpend {
    OrchardSpend {
        nullifiers: core::array::from_fn(|i| nullifier(5 + i as u8)),
        value_balance: Zatoshis::const_from_u64(5000),
    }
}

/// Two JoinSplits that take value from one Orchard spend.
fn key_switch() -> Transaction {
    let kind = Kind::KeySwitch {
        commitment: [9; 64],
        orchard: vec![orchard_spend()],
    };
    let joinsplits = vec![joinsplit(1, 10, 2, -4000), joinsplit(11, 10, 2, -200)];
    effects(kind, joinsplits)
        .unwrap()
        .authorize(Authorization {
            anchor: [7; 32],
            proofs: vec![vec![1, 2, 3], vec![4]],
            key_switch: Some(KeySwitchAuthorization {
                proof: vec![5, 6],
                orchard: Some(([8; 32], vec![vec![7, 8]])),
            }),
        })
        .unwrap()
}

fn hash(bytes: &[u8]) -> blake2b_simd::Hash {
    blake2b_simd::Params::new().hash_length(32).hash(bytes)
}

// Encoded and hashed separately with Python's struct and hashlib.blake2b. The proof bytes
// exercise framing only.
#[test]
fn independent_vectors() {
    for (tx, bytes, txid, auth_digest, sighash) in [
        (
            payment(),
            "8ef6af751e5743ceff8de593d079442fd77c3b4b5d7a2dbbd4b0b03139a4bb76",
            "76be2ccadaf00ed3a038f41a1ef58d7f9430811782c86dc786916b5421b13225",
            "f925711757976e16164aeebd91c217460783239ddcf566b83cbc0d359ef6dbb9",
            "4e545acd23d91ac30e1bf5a7720e680396f9df93965efbc24945565764f60cac",
        ),
        (
            key_switch(),
            "04afcb1d2c803ec10f4a181eef6ad1f0dedbee2f31d4e238ad3ef12b597dbcb9",
            "6e48031e2d49aaf4a0a5c5fdac041165c3ef9ca5941167665c9172e515b32980",
            "a0bab64b414e09320252e295a11680f62daab7187878cd9205a9d3d1222e948f",
            "9558191a6ce566620f32e15d965c73280ea3be7bc71fadced0ca1a47db3e3629",
        ),
    ] {
        let mut encoded = vec![];
        tx.envelope().write(&mut encoded).unwrap();
        assert_eq!(hash(&encoded).to_hex().as_str(), bytes);
        assert_eq!(hex::encode(tx.effects().txid().as_ref()), txid);
        assert_eq!(hex::encode(tx.auth_digest()), auth_digest);
        #[cfg(feature = "ironwood-joinsplit-verification")]
        assert_eq!(hex::encode(tx.effects().sighash()), sighash);
        let _ = sighash;
        let read = Envelope::read(&encoded[..]).unwrap();
        assert_eq!(Transaction::parse(&read).unwrap(), tx);
    }
    for bundle in [BONSAI_JOINSPLIT, ORCHARD_KEY_SWITCH] {
        assert!(bundle.registration().is_none());
    }
}

#[test]
fn fees() {
    let fee = |joinsplits: &[usize], orchard| minimum_fee(joinsplits, orchard).map(u64::from);
    assert_eq!(fee(&[2], 0), Some(64_000));
    assert_eq!(fee(&[5, 5], 0), Some(160_000));
    assert_eq!(fee(&[10], 0), Some(120_000));
    assert_eq!(fee(&[10, 10], 1), Some(260_000));
    // Sizes that no transaction has together.
    for (joinsplits, orchard) in [
        (&[][..], 0),
        (&[3], 0),
        (&[2, 10], 0),
        (&[10, 2], 0),
        (&[2], 1),
    ] {
        assert_eq!(fee(joinsplits, orchard), None);
    }
}

#[test]
fn malformed_effects() {
    let key_switch = |orchard| Kind::KeySwitch {
        commitment: [9; 64],
        orchard,
    };
    let size = |kind, joinsplits| matches!(effects(kind, joinsplits), Err(Error::Size));
    assert!(size(Kind::Payment, vec![]));
    assert!(size(Kind::Payment, vec![joinsplit(1, 10, 2, 800)]));
    assert!(size(key_switch(vec![]), vec![joinsplit(1, 2, 2, 800)]));

    // A nullifier may repeat only across the pools.
    let repeated = vec![joinsplit(1, 2, 2, 400), joinsplit(2, 2, 2, 400)];
    let error = effects(Kind::Payment, repeated);
    assert!(matches!(error, Err(Error::DuplicateNullifier)));
    let spends = vec![orchard_spend(), orchard_spend()];
    let error = effects(key_switch(spends), vec![joinsplit(1, 10, 2, -9200)]);
    assert!(matches!(error, Err(Error::DuplicateNullifier)));

    let error = effects(Kind::Payment, vec![joinsplit(1, 2, 2, 801)]);
    assert!(matches!(error, Err(Error::Balance)));

    let header = Header {
        consensus_branch_id: 0,
        ..HEADER
    };
    let fee = Zatoshis::const_from_u64(800);
    let joinsplits = vec![joinsplit(1, 2, 2, 800)];
    let error = Effects::new(header, fee, Kind::Payment, joinsplits, payloads(2));
    assert!(matches!(
        error,
        Err(Error::Envelope(EnvelopeError::ZeroConsensusBranchId))
    ));
}

#[test]
fn malformed_proofs() {
    let tx = key_switch();
    let rejects = |edit: fn(&mut Authorization)| {
        let mut changed = tx.authorization().clone();
        edit(&mut changed);
        matches!(tx.effects().clone().authorize(changed), Err(Error::Proofs))
    };
    assert!(rejects(|auth| auth.proofs.truncate(1)));
    assert!(rejects(|auth| auth.proofs[1].clear()));
    assert!(rejects(|auth| auth.key_switch = None));
    assert!(rejects(
        |auth| auth.key_switch.as_mut().unwrap().orchard = None
    ));
}

/// Changes to an envelope that its own rules still allow.
#[test]
fn malformed_envelopes() {
    type Parts = (
        Header,
        Vec<ValuePoolDelta>,
        Vec<BundleData>,
        Vec<BundleData>,
    );
    type Edit = fn(&mut Parts);
    let parse = |tx: Transaction, edit: Edit| {
        let mut parts = tx.envelope().into_parts();
        edit(&mut parts);
        let (header, deltas, effects, auth) = parts;
        Transaction::parse(&Envelope::new(header, deltas, effects, auth).unwrap())
    };
    assert!(parse(key_switch(), |_| ()).is_ok());
    // Trailing bytes, in each payload.
    for edit in [
        (|(_, _, effects, _)| effects[0].data.push(0)) as Edit,
        |(_, _, effects, _)| effects[1].data.push(0),
        |(_, _, _, auth)| auth[0].data.push(0),
        |(_, _, _, auth)| auth[1].data.push(0),
    ] {
        assert!(matches!(parse(key_switch(), edit), Err(Error::Encoding(_))));
    }
    // A payment can't spend Orchard notes.
    let edit: Edit = |(_, _, effects, _)| {
        let tag = 1 + 2 * (2 + 10 * 32 + 8 + 2 * 724);
        assert_eq!(core::mem::replace(&mut effects[1].data[tag], 1), 3);
    };
    assert!(matches!(parse(key_switch(), edit), Err(Error::Bundles)));
    // Another bundle can't take the place of ours.
    let edit: Edit = |(_, deltas, effects, auth)| {
        deltas[0].bundle = BundleId::IRONWOOD;
        effects[0].bundle = BundleId::IRONWOOD;
        auth[0].bundle = BundleId::IRONWOOD;
    };
    assert!(matches!(parse(payment(), edit), Err(Error::Bundles)));
    // The deltas must be those of the bundles.
    let edit: Edit = |(_, deltas, ..)| deltas.clear();
    assert!(matches!(parse(payment(), edit), Err(Error::Balance)));
}

/// Real proofs of both kinds, checked from the encoded transactions alone.
#[cfg(feature = "ironwood-joinsplit-transaction")]
mod proofs {
    use bonsai_reference::lite::{KeyMode, SigningKey};
    use orchard::{
        Address, Note, Proof,
        circuit::{
            KeyCommitment, KeyCommitmentExtra, KeySwitchAuthKey, KeySwitchOrchardKey,
            KeySwitchOrchardWitness, KeySwitchValidityKey, LegacyLeaf, OrchardRecoveryTree,
            RecoveryTree,
            ironwood_joinsplit::{BonsaiAuthorization, BonsaiJoinSplitKey, JoinSplitWitness},
        },
        hardware_wallet::{BONSAI_V2, DeviceSecrets, bonsai_viewing_key},
        keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
        note::{NoteVersion, RandomSeed, Rho},
        note_encryption::{CompactAction, OrchardDomain, OrchardNoteEncryption},
        value::NoteValue,
    };
    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::Domain;

    use super::*;

    fn address(fvk: &FullViewingKey) -> Address {
        fvk.address(Diversifier::from_bytes([1; 11]), Scope::External)
    }

    fn note(fvk: &FullViewingKey, value: u64, seed: u8, version: NoteVersion) -> Note {
        let rho = Rho::from_bytes(&[seed; 32]).unwrap();
        let rseed = RandomSeed::from_bytes([seed; 32], &rho).unwrap();
        Note::from_parts(
            address(fvk),
            NoteValue::from_raw(value),
            rho,
            rseed,
            version,
        )
        .unwrap()
    }

    /// The action that made `note` in the closed Orchard pool.
    fn action(note: Note) -> CompactAction {
        let encryption = OrchardNoteEncryption::new(None, note, [0; 512]);
        CompactAction::from_parts(
            Nullifier::from_bytes(&note.rho().to_bytes()).unwrap(),
            note.commitment().into(),
            OrchardDomain::epk_bytes(encryption.epk()),
            *encryption.encrypt_note_plaintext().first_chunk().unwrap(),
        )
    }

    /// `tx` as a node reads it.
    fn sent(tx: Transaction) -> Transaction {
        let mut bytes = vec![];
        tx.envelope().write(&mut bytes).unwrap();
        Transaction::parse(&Envelope::read(&bytes[..]).unwrap()).unwrap()
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "proof generation requires --release")]
    fn switch_old_notes_and_pay_with_them() {
        let mut rng = StdRng::seed_from_u64(1);
        let sk = SpendingKey::from_bytes([7; 32]).unwrap();
        let old = FullViewingKey::from(&sk);
        let mut secrets = DeviceSecrets::derive(&sk);
        let signer = SigningKey::from_seed(
            KeyMode::Regular,
            &mut secrets.bonsai_secret,
            secrets.bonsai_public_seed,
        );
        let new = bonsai_viewing_key(&old, &signer.public_key()).unwrap();
        let fee = Zatoshis::const_from_u64(800);

        // The key switch moves an Ironwood note and an Orchard note.
        let ironwood = note(&old, 1000, 2, NoteVersion::V3);
        let leaf = LegacyLeaf::from(&ironwood);
        let tree = RecoveryTree::build([leaf]).unwrap();
        let inputs = core::array::from_fn(|i| match i {
            0 => (ironwood, tree.path(0, leaf).unwrap()),
            _ => JoinSplitWitness::<10, 2>::dummy_input(&old, &mut rng),
        });
        let outputs = [5200, 0].map(|value| (address(&new), NoteValue::from_raw(value)));
        let anchor = tree.anchor();
        let witness =
            JoinSplitWitness::<10, 2>::new(old.clone(), anchor, inputs, outputs, &mut rng).unwrap();
        let closed = [action(note(&old, 5000, 3, NoteVersion::V2))];
        let closed = OrchardRecoveryTree::build(&closed).unwrap();
        let paths = [closed.path(0).unwrap()];
        let orchard =
            KeySwitchOrchardWitness::new(old.clone(), closed.anchor(), &paths, &mut rng).unwrap();

        let ovk = new.to_ovk(Scope::Internal);
        let memos = [(Some(&ovk), [0; 512]); 2];
        let (joinsplit, payloads) = JoinSplit::encrypt(&witness, memos, &mut rng).unwrap();
        let extra = KeyCommitmentExtra::for_key_switch(&witness.nullifiers()[0]);
        let trapdoor = secrets.trapdoor_secret.trapdoor(&extra);
        let kind = Kind::KeySwitch {
            commitment: KeyCommitment::derive(&old, &extra, &trapdoor).to_bytes(),
            orchard: vec![OrchardSpend::new(&orchard).unwrap()],
        };
        let effects = Effects::new(HEADER, fee, kind, vec![joinsplit], payloads).unwrap();
        let sighash = effects.sighash();
        let auth_key = KeySwitchAuthKey::new().unwrap();
        let validity_key = KeySwitchValidityKey::new().unwrap();
        let orchard_key = KeySwitchOrchardKey::new().unwrap();
        let approval = auth_key.prove(&sk, &extra, &trapdoor, &sighash).unwrap();
        let validity = validity_key
            .prove(&witness, &extra, &trapdoor, sighash)
            .unwrap();
        let recovery = orchard_key
            .prove(&orchard, &extra, &trapdoor, sighash)
            .unwrap();
        let bytes = |proof: &Proof| proof.as_ref().to_vec();
        let authorization = Authorization {
            anchor: anchor.to_bytes(),
            proofs: vec![bytes(&validity)],
            key_switch: Some(KeySwitchAuthorization {
                proof: approval.as_bytes().to_vec(),
                orchard: Some((closed.anchor().to_bytes(), vec![bytes(&recovery)])),
            }),
        };
        let tx = sent(effects.authorize(authorization.clone()).unwrap());
        let verify =
            |tx: &Transaction| tx.verify_key_switch(&auth_key, &validity_key, &orchard_key);
        assert!(verify(&tx));

        // Every proof is for these effects and these anchors.
        let mut later = *tx.effects().header();
        later.expiry_height += 1;
        let effects = tx.effects().clone();
        let changed = Effects::new(
            later,
            fee,
            effects.kind().clone(),
            effects.joinsplits().to_vec(),
            effects.payloads().to_vec(),
        );
        assert!(!verify(
            &changed.unwrap().authorize(authorization.clone()).unwrap()
        ));
        for edit in [
            (|auth| auth.anchor[0] ^= 1) as fn(&mut Authorization),
            |auth| {
                auth.key_switch
                    .as_mut()
                    .unwrap()
                    .orchard
                    .as_mut()
                    .unwrap()
                    .0[0] ^= 1
            },
            |auth| auth.key_switch.as_mut().unwrap().proof[100] ^= 1,
            |auth| auth.proofs[0][100] ^= 1,
        ] {
            let mut changed = authorization.clone();
            edit(&mut changed);
            assert!(!verify(&effects.clone().authorize(changed).unwrap()));
        }

        // A node adds the outputs of the key switch to its tree, and the payment spends them.
        let joinsplit = &tx.effects().joinsplits()[0];
        let leaves = [0, 1].map(|i| {
            let rho = Rho::from_bytes(&joinsplit.nullifiers[i].to_bytes()).unwrap();
            LegacyLeaf::from_parts(*joinsplit.outputs[i].cmx(), rho)
        });
        let tree = RecoveryTree::build(leaves).unwrap();
        let notes = *witness.output_notes();
        let inputs = [0, 1].map(|i| (notes[i], tree.path(i as u32, leaves[i]).unwrap()));
        let outputs = [4400, 0].map(|value| (address(&new), NoteValue::from_raw(value)));
        let anchor = tree.anchor();
        let witness = JoinSplitWitness::<2>::new(new, anchor, inputs, outputs, &mut rng).unwrap();
        let (joinsplit, payloads) = JoinSplit::encrypt(&witness, memos, &mut rng).unwrap();
        let effects = Effects::new(HEADER, fee, Kind::Payment, vec![joinsplit], payloads).unwrap();
        let sighash = effects.sighash();
        let signature = BonsaiAuthorization {
            public_key: signer.public_key(),
            signature: signer.sign(&sighash, BONSAI_V2.context).unwrap(),
        };
        let key = BonsaiJoinSplitKey::<2>::new().unwrap();
        let proof = key.prove(&signature, &witness, sighash).unwrap();
        let payment = effects.authorize(Authorization {
            anchor: anchor.to_bytes(),
            proofs: vec![bytes(&proof)],
            key_switch: None,
        });
        let payment = sent(payment.unwrap());
        let verifier = key.into_verifier();
        let five = || unreachable!("the payment has no 5x5 JoinSplit");
        assert!(payment.verify_payment(|| &verifier, five));
        // Neither kind passes for the other.
        assert!(!verify(&payment));
        assert!(!tx.verify_payment(|| &verifier, five));
    }
}
