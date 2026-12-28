//! End-to-end Sapling withdrawals through the public wallet and node paths.
use super::super::super::bonsai_joinsplit::RecoveryVerifier;
use super::{Authorization, Effects, JoinSplit, Kind, Transaction, Zatoshis, edited, header, sent};
use alloc::{vec, vec::Vec};
use bonsai_reference::{KeyMode, SigningKey};

use orchard::{
    Note,
    circuit::{
        ClosedPoolPath, LegacyLeaf, RecoveryTree, SaplingRecoveryKey, SaplingRecoveryWitness,
        ironwood_joinsplit::{BonsaiAuthorization, BonsaiJoinSplitKey, JoinSplitWitness},
    },
    hardware_wallet::{BONSAI_V2, DeviceSecrets, bonsai_viewing_key},
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{NoteVersion, RandomSeed, Rho},
    value::NoteValue,
};
use rand::{SeedableRng, rngs::StdRng};
use sapling::{
    Rseed,
    note_encryption::{SaplingDomain, sapling_note_encryption},
    zip32::ExtendedSpendingKey,
};
use zakura_recovery_primitives::{Leaf, Rows};
use zcash_note_encryption::Domain;

fn paths(notes: [(Leaf, [u8; 32], [u8; 52]); 2]) -> ([u8; 32], [ClosedPoolPath; 2]) {
    let pool = notes[0].0.pool();
    let rows = Rows::build(
        pool,
        (0..2).map(|i| notes[i].0.hash(i as u32)).collect(),
        0,
        0,
        pool.depth(),
    );
    (
        rows.root().unwrap(),
        core::array::from_fn(|i| ClosedPoolPath {
            position: i as u32,
            epk: notes[i].1,
            ciphertext: notes[i].2,
            siblings: rows.siblings(i).try_into().unwrap(),
        }),
    )
}

fn withdrawal(rng: &mut StdRng) -> SaplingRecoveryWitness {
    let parent = ExtendedSpendingKey::master(&[9; 32]);
    let child = parent.derive_child(zip32::ChildIndex::hardened(1));
    let notes = [1, 2].map(|i| {
        sapling::Note::from_parts(
            child.default_address().1,
            sapling::value::NoteValue::from_raw(100_000),
            Rseed::AfterZip212([i; 32]),
        )
    });
    let (root, path) = paths(notes.each_ref().map(|note| {
        let enc = sapling_note_encryption(None, note.clone(), [0; 512], rng);
        let epk = SaplingDomain::epk_bytes(enc.epk()).0;
        let ct = enc.encrypt_note_plaintext()[..52].try_into().unwrap();
        (Leaf::sapling(&note.cmu().to_bytes(), &epk, &ct), epk, ct)
    }));
    let inputs = core::array::from_fn(|i| (notes[i].clone(), zip32::Scope::External, path[i]));
    SaplingRecoveryWitness::new(&parent, 1, root, inputs).unwrap()
}

const FEE: i64 = 128_000;
fn prove(funded: bool, sap: &SaplingRecoveryKey, key: &BonsaiJoinSplitKey<2>) -> Vec<Transaction> {
    let mut rng = StdRng::seed_from_u64(43 + u64::from(funded));
    let source = withdrawal(&mut rng);
    let statement = source.effects();
    let sk = SpendingKey::from_bytes([7; 32]).unwrap();
    let mut secrets = DeviceSecrets::derive(&sk);
    let signer = SigningKey::from_seed(
        KeyMode::Regular,
        &mut secrets.bonsai_secret,
        secrets.bonsai_public_seed,
    );
    let fvk = bonsai_viewing_key(&FullViewingKey::from(&sk), &signer.public_key()).unwrap();
    let rho = Rho::from_bytes(&[3; 32]).unwrap();
    let address = fvk.address(Diversifier::from_bytes([1; 11]), Scope::External);
    let note = Note::from_parts(
        address,
        NoteValue::from_raw(10_000),
        rho,
        RandomSeed::from_bytes([4; 32], &rho).unwrap(),
        NoteVersion::V3,
    )
    .unwrap();
    let leaf = LegacyLeaf::from(&note);
    let tree = RecoveryTree::build([leaf]).unwrap();
    let mut inputs = core::array::from_fn(|_| JoinSplitWitness::<2>::dummy_input(&fvk, &mut rng));
    if funded {
        inputs[0] = (note, tree.path(0, leaf).unwrap());
    }
    let amount = if funded { 82_000 } else { 72_000 };
    let outputs = [amount, 0].map(|value| (address, NoteValue::from_raw(value)));
    // Replay only the output randomness when rebuilding the same notes at a later root.
    let output_seed = rand::Rng::next_u64(&mut rng);
    let output_rng = || StdRng::seed_from_u64(output_seed);
    let witness = JoinSplitWitness::<2>::new(
        fvk.clone(),
        tree.anchor(),
        inputs.clone(),
        outputs,
        output_rng(),
    )
    .unwrap();
    assert_eq!(statement.balance, 200_000);
    assert_eq!(witness.value_balance(), -72_000);
    assert_eq!(statement.balance + witness.value_balance(), FEE);
    let (js, payloads) = JoinSplit::encrypt(&witness, [(None, [0; 512]); 2], &mut rng).unwrap();
    let effects = Effects::new(
        header(),
        Zatoshis::const_from_u64(FEE as u64),
        Kind::SaplingWithdrawal(statement),
        vec![js],
        payloads,
    )
    .unwrap();
    let hash = effects.sighash();
    let sapling = sap.prove(&source, hash).unwrap();
    let auth = BonsaiAuthorization {
        public_key: signer.public_key(),
        signature: signer.sign(&hash, BONSAI_V2.context).unwrap(),
    };
    let authorize = |tree: &RecoveryTree, witness: &JoinSplitWitness<2>| {
        let proof = key.prove(&auth, witness, hash).unwrap();
        let tx = effects
            .clone()
            .authorize_with_sapling(
                Authorization {
                    anchor: tree.anchor().to_bytes(),
                    proofs: vec![proof],
                    key_switch: None,
                },
                sapling.clone(),
            )
            .unwrap();
        sent(&tx)
    };
    let original = authorize(&tree, &witness);
    assert_eq!(
        original.sapling_withdrawal().unwrap().statement(),
        statement
    );
    if !funded {
        return vec![original];
    }

    // A later block adds a note. Update the funded input's path and prove
    // again with the original Bonsai signature, Sapling proof and ciphertexts.
    let (extra, _) = JoinSplitWitness::<2>::dummy_input(&fvk, &mut rng);
    let later = RecoveryTree::build([leaf, LegacyLeaf::from(&extra)]).unwrap();
    inputs[0].1 = later.path(0, leaf).unwrap();
    let updated =
        JoinSplitWitness::<2>::new(fvk, later.anchor(), inputs, outputs, output_rng()).unwrap();
    let moved = authorize(&later, &updated);
    assert_ne!(
        original.bonsai_joinsplits().unwrap().anchor(),
        moved.bonsai_joinsplits().unwrap().anchor()
    );
    assert_eq!(original.txid(), moved.txid());
    assert_ne!(original.auth_commitment(), moved.auth_commitment());
    vec![original, moved]
}

#[test]
#[cfg_attr(debug_assertions, ignore = "requires release proof generation")]
fn sapling_with_bonsai_two_by_two_and_ironwood_reanchoring() {
    let sap = SaplingRecoveryKey::compile().unwrap();
    let key = BonsaiJoinSplitKey::<2>::new().unwrap();
    let cases = [false, true].map(|funded| prove(funded, &sap, &key));
    let verifier = key.into_verifier();
    // A node passes the root that its chain froze. Here that is the root each
    // transaction names, so only the proofs can refuse it.
    let named = |tx: &Transaction| tx.sapling_withdrawal().unwrap().statement().root;
    let verify_at = |tx: &Transaction, frozen_root| {
        tx.verify_recovery(RecoveryVerifier::SaplingWithdrawal {
            sapling: &sap,
            two: &verifier,
            frozen_root,
        })
    };
    let verify = |tx: &Transaction| verify_at(tx, named(tx));
    for tx in cases.into_iter().flatten() {
        assert!(verify(&tx));
        assert!(!verify_at(&tx, [0; 32]));
        assert!(!tx.verify_recovery(RecoveryVerifier::BonsaiPayment {
            two: Some(&verifier),
            five: None
        }));
        for change in [
            (|(header, ..)| header.expiry_height += 1) as super::Edit,
            |(_, _, _, auth)| auth[0].data[0] ^= 1,
            |(_, _, _, auth)| *auth[1].data.last_mut().unwrap() ^= 1,
            |(_, _, effects, _)| effects[0].data[0] ^= 1,
            |(_, _, effects, _)| *effects[1].data.last_mut().unwrap() ^= 1,
        ] {
            let changed = Transaction::from_v7_envelope_with_recovery(edited(&tx, change)).unwrap();
            assert!(!verify(&changed));
        }
    }
}
