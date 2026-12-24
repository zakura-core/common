//! Builds and proves an IronwoodJoinSplit through the public interface alone, as a
//! wallet and a transaction validator would.

use orchard::{
    Note, NoteVersion,
    circuit::{
        JoinSplitInstance, JoinSplitKey, JoinSplitWitness, KeySwitchTree, LegacyLeaf,
        RecoveryAnchor, RecoveryTree, SpendAuthorization,
    },
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{RandomSeed, Rho},
    value::NoteValue,
};
use rand::{SeedableRng, rngs::StdRng};

#[test]
fn proves_a_transaction_built_from_public_fields() {
    let mut rng = StdRng::seed_from_u64(1);
    let sk = SpendingKey::from_bytes([7; 32]).unwrap();
    let fvk = FullViewingKey::from(&sk);
    let address = fvk.address(Diversifier::from_bytes([1; 11]), Scope::External);
    let rho = Rho::from_bytes(&[2; 32]).unwrap();
    let note = Note::from_parts(
        address,
        NoteValue::from_raw(10),
        rho,
        RandomSeed::from_bytes([3; 32], &rho).unwrap(),
        NoteVersion::V3,
    )
    .unwrap();

    let leaf = LegacyLeaf::from(&note);
    let tree = RecoveryTree::build([leaf]).unwrap();
    let inputs = [
        (note, tree.path(0, leaf).unwrap()),
        JoinSplitWitness::<2>::dummy_input(&fvk, &mut rng),
    ];
    let outputs = [
        (address, NoteValue::from_raw(9)),
        (address, NoteValue::ZERO),
    ];
    let witness = JoinSplitWitness::new(fvk, tree.anchor(), inputs, outputs, &mut rng).unwrap();

    // The transaction carries these fields, and its digest covers them.
    let anchor = tree.anchor().to_bytes();
    let (nullifiers, commitments) = (witness.nullifiers(), witness.commitments());
    let value_balance = witness.value_balance();
    assert_eq!(value_balance, 1);
    let sighash = [4; 32];
    let key = JoinSplitKey::new().unwrap();
    // A software wallet needs only the root of the key switch tree.
    let root = KeySwitchTree::build([]).unwrap().root();
    let proof = key
        .prove(
            SpendAuthorization::SpendingKey(&sk),
            &witness,
            &root,
            sighash,
        )
        .unwrap();

    let instance = JoinSplitInstance::from_parts(
        RecoveryAnchor::from_bytes(anchor),
        nullifiers,
        commitments,
        sighash,
        value_balance,
    );
    assert!(key.into_verifier().verify(&instance, &root, &proof));
}
