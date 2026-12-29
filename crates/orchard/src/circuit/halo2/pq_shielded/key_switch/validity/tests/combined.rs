use super::*;

/// One authorization covers three JoinSplits and two spends of the Orchard pool. No two
/// of them can spend one note, wherever they are in the transaction.
#[test]
fn one_authorization_covers_a_switch_of_five_proofs() {
    let mut wallet = Wallet::new();
    // The last JoinSplit has two notes, and the one before it a single one.
    let witnesses: [Witness; 3] = [0..9, 9..10, 10..12].map(|mut notes| {
        let inputs = core::array::from_fn(|_| match notes.next() {
            Some(note) => wallet.input(note),
            None => Witness::dummy_input(&wallet.fvk, &mut wallet.rng),
        });
        wallet.spend(inputs, 1).unwrap()
    });
    let (extra, trapdoor) = opening(&wallet.sk, &witnesses[0]);
    let commitment = KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor);
    let authorization_key = KeySwitchAuthKey::new().unwrap();
    let key = KeySwitchValidityKey::new().unwrap();
    let orchard_key = KeySwitchOrchardKey::new().unwrap();
    let authorization = authorization_key
        .prove(&wallet.sk, &extra, &trapdoor, &SIGHASH)
        .unwrap();
    let proven = witnesses.each_ref().map(|witness| {
        let proof = key.prove(witness, &extra, &trapdoor, SIGHASH).unwrap();
        (witness.instance(SIGHASH), proof)
    });

    let address = wallet.fvk.address_at(0u32, Scope::External);
    let actions = [5, 6].map(|value| {
        let nullifier = Nullifier::dummy(&mut wallet.rng);
        let value = NoteValue::from_raw(value);
        fake_compact_action(&mut wallet.rng, nullifier, address, value, None).0
    });
    let tree = OrchardRecoveryTree::build(&actions).unwrap();
    let mut spend = |position| {
        let fvk = wallet.fvk.clone();
        let paths = [tree.path(position).unwrap()];
        let witness =
            KeySwitchOrchardWitness::new(fvk, tree.anchor(), &paths, &mut wallet.rng).unwrap();
        let proof = orchard_key.prove(&witness, &extra, &trapdoor, SIGHASH);
        (witness.instance(SIGHASH), proof.unwrap())
    };
    let [first, second, again] = [0, 1, 0].map(&mut spend);

    let verify = |join_splits: [usize; 3], spends: &[&(_, _)]| {
        let join_splits = join_splits.map(|index| &proven[index]).map(|(i, p)| (i, p));
        let spends: Vec<_> = spends.iter().map(|(i, p)| (i, p)).collect();
        key.verify(
            &authorization_key,
            &orchard_key,
            &commitment,
            authorization.as_bytes(),
            &join_splits,
            &spends,
        )
    };
    assert!(verify([0, 1, 2], &[&first, &second]));
    for repeated in [[0, 1, 0], [0, 1, 1], [0, 0, 2]] {
        assert!(!verify(repeated, &[&first, &second]), "{repeated:?}");
    }
    assert!(!verify([0, 1, 2], &[&first, &again]));
    assert!(!verify([0, 1, 2], &[&first, &second, &again]));
    // Each proof counts, also the last one.
    let swapped = (second.0.clone(), first.1.clone());
    assert!(!verify([0, 1, 2], &[&first, &swapped]));
}
