//! Runs a key switch, a payment and a recovery through the public interface alone, as a
//! wallet and a transaction validator would.

use bonsai_reference::lite::{KeyMode, SigningKey};
use orchard::{
    Note, NoteVersion,
    circuit::{
        BonsaiAuthorization, JoinSplitInstance, JoinSplitKey, JoinSplitRecoveryInput,
        JoinSplitRecoveryKey, JoinSplitRecoveryProof, JoinSplitRecoveryStatement,
        JoinSplitRecoveryWitness, JoinSplitWitness, KeyCommitment, KeyCommitmentExtra,
        KeySwitchAuthKey, KeySwitchValidityKey, LegacyLeaf, MissingLeftSibling,
        OrchardRecoveryInstance, OrchardRecoveryKey, OrchardRecoveryTree, OrchardRecoveryWitness,
        RecoveryAnchor, RecoveryPath, RecoveryTree,
    },
    hardware_wallet::{BONSAI_V2, DeviceSecrets, OrchardRecoveryNotes, bonsai_viewing_key},
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier, RandomSeed, Rho},
    note_encryption::testing::fake_compact_action,
    value::NoteValue,
};
use rand::{SeedableRng, rngs::StdRng};

#[test]
fn a_switched_note_pays_with_a_signature() {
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
    let address = |fvk: &FullViewingKey| {
        let diversifier = Diversifier::from_bytes([1; 11]);
        fvk.address(diversifier, Scope::External)
    };

    // The key switch moves an Ironwood note and an Orchard note from the old address to the
    // new one. The wallet finds the Orchard note in the actions of the closed pool.
    let old_nullifier = Nullifier::from_bytes(&[8; 32]).unwrap();
    let value = NoteValue::from_raw(5);
    let (action, _) = fake_compact_action(&mut rng, old_nullifier, address(&old), value, None);
    let orchard_tree = OrchardRecoveryTree::build([&action]).unwrap();
    let anchor = orchard_tree.anchor();
    let path = orchard_tree.path(0).unwrap();
    let recovery = OrchardRecoveryWitness::new(old.clone(), anchor, &[path], &mut rng).unwrap();
    let rho = Rho::from_bytes(&[2; 32]).unwrap();
    let rseed = RandomSeed::from_bytes([3; 32], &rho).unwrap();
    let value = NoteValue::from_raw(10);
    let note = Note::from_parts(address(&old), value, rho, rseed, NoteVersion::V3).unwrap();
    let leaf = LegacyLeaf::from(&note);
    let tree = RecoveryTree::build([leaf]).unwrap();
    let inputs = core::array::from_fn(|index| match index {
        0 => (note, tree.path(0, leaf).unwrap()),
        _ => JoinSplitWitness::<10, 2>::dummy_input(&old, &mut rng),
    });
    let outputs = [14, 0].map(|value| (address(&new), NoteValue::from_raw(value)));
    let switch =
        JoinSplitWitness::<10, 2>::new(old.clone(), tree.anchor(), inputs, outputs, &mut rng)
            .unwrap();
    let extra = KeyCommitmentExtra::for_key_switch(&switch.nullifiers()[0]);
    let trapdoor = secrets.trapdoor_secret.trapdoor(&extra);
    let commitment = KeyCommitment::derive(&old, &extra, &trapdoor);
    let sighash = [4; 32];
    let authorization_key = KeySwitchAuthKey::new().unwrap();
    let authorization = authorization_key
        .prove(&sk, &extra, &trapdoor, &sighash)
        .unwrap();
    let key = KeySwitchValidityKey::new().unwrap();
    let proof = key.prove(&switch, &extra, &trapdoor, sighash).unwrap();
    let orchard_key = OrchardRecoveryKey::new().unwrap();
    let orchard_proof = orchard_key
        .prove(&recovery, &extra, &trapdoor, sighash)
        .unwrap();

    // The device rebuilds what the Orchard proof reveals. The fee is what leaves both pools.
    let shown = OrchardRecoveryNotes::new(&old, recovery.notes()).unwrap();
    let orchard_instance = OrchardRecoveryInstance::from_parts(
        RecoveryAnchor::from_bytes(anchor.to_bytes()),
        shown.nullifiers(),
        sighash,
        shown.value_balance(),
    );
    assert_eq!(switch.value_balance() + shown.value_balance(), 1);
    assert!(key.verify(
        &authorization_key,
        &orchard_key,
        &commitment,
        &authorization,
        &[(&switch.instance(sighash), &proof)],
        &[(&orchard_instance, &orchard_proof)],
    ));

    // The payment spends that note with a signature.
    let notes = *switch.output_notes();
    let leaves = notes.each_ref().map(LegacyLeaf::from);
    let tree = RecoveryTree::build(leaves).unwrap();
    let inputs = [0, 1].map(|index| {
        let path = tree.path(index as u32, leaves[index]).unwrap();
        (notes[index], path)
    });
    let outputs = [13, 0].map(|value| (address(&new), NoteValue::from_raw(value)));
    let payment = JoinSplitWitness::<2>::new(new, tree.anchor(), inputs, outputs, &mut rng);
    let payment = payment.unwrap();
    let sighash = [5; 32];
    let authorization = BonsaiAuthorization {
        public_key: signer.public_key(),
        signature: signer.sign(&sighash, BONSAI_V2.context).unwrap(),
    };
    let key = JoinSplitKey::<2>::new().unwrap();
    let proof = key.prove(&authorization, &payment, sighash).unwrap();

    // A validator reads these fields from the transaction.
    let instance = JoinSplitInstance::from_parts(
        RecoveryAnchor::from_bytes(tree.anchor().to_bytes()),
        payment.nullifiers(),
        payment.commitments(),
        sighash,
        payment.value_balance(),
    );
    assert_eq!(payment.value_balance(), 1);
    assert!(key.into_verifier().verify(&instance, &proof));
}

#[test]
fn a_spending_key_recovers_a_note() {
    let mut rng = StdRng::seed_from_u64(2);
    let sk = SpendingKey::from_bytes([7; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let address = fvk.address(Diversifier::from_bytes([1; 11]), Scope::External);

    // The tree holds the note at position 1.
    let notes = [2, 3].map(|byte| {
        let rho = Rho::from_bytes(&[byte; 32]).unwrap();
        let rseed = RandomSeed::from_bytes([byte; 32], &rho).unwrap();
        Note::from_parts(
            address,
            NoteValue::from_raw(10),
            rho,
            rseed,
            NoteVersion::V3,
        )
        .unwrap()
    });
    let leaves = notes.each_ref().map(LegacyLeaf::from);
    let tree = RecoveryTree::build(leaves).unwrap();
    let path = tree.path(1, leaves[1]).unwrap();
    assert_eq!(path.root(), tree.anchor());

    let inputs = [
        JoinSplitRecoveryInput::new(notes[1], path),
        JoinSplitRecoveryInput::dummy(&fvk, &mut rng),
    ];
    let outputs = [9, 0].map(|value| (address, NoteValue::from_raw(value)));
    let witness =
        JoinSplitRecoveryWitness::new(sk, tree.anchor(), inputs, outputs, &mut rng).unwrap();
    let sighash = [6; 32];
    let key = JoinSplitRecoveryKey::<2>::new().unwrap();
    let proof = key.prove(&witness, &sighash).unwrap();

    // A validator reads these fields from the transaction.
    let statement = JoinSplitRecoveryStatement {
        anchor: RecoveryAnchor::from_bytes(tree.anchor().to_bytes()),
        nullifiers: witness.statement().nullifiers,
        commitments: witness.statement().commitments,
        value_balance: 1,
    };
    let proof = JoinSplitRecoveryProof::from_bytes(proof.as_bytes().to_vec());
    assert!(key.verify(&statement, &sighash, &proof));

    // It adds the outputs to the tree from those fields alone. The wallet finds them there.
    let new_leaves: [_; 2] = core::array::from_fn(|index| {
        let rho = Rho::from_bytes(&statement.nullifiers[index].to_bytes()).unwrap();
        LegacyLeaf::from_parts(statement.commitments[index], rho)
    });
    assert_eq!(
        new_leaves,
        witness.outputs().each_ref().map(LegacyLeaf::from)
    );
}

/// A wallet that follows the chain without the whole tree has only the siblings.
#[test]
fn a_path_can_be_built_from_its_siblings() {
    let rho = Rho::from_bytes(&[2; 32]).unwrap();
    let commitment = ExtractedNoteCommitment::from_bytes(&[3; 32]).unwrap();
    let leaf = LegacyLeaf::from_parts(commitment, rho);
    let tree = RecoveryTree::build([leaf]).unwrap();
    let path = RecoveryPath::new(0, leaf, [None; 32]).unwrap();
    assert_eq!(path.root(), tree.anchor());
    assert_eq!(
        RecoveryPath::new(1, leaf, [None; 32]).unwrap_err(),
        MissingLeftSibling
    );
}
