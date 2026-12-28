//! Exercise the node's public verifier without constructing a wallet or proving a spend.
use orchard::circuit::{SaplingRecoveryKey, ironwood_joinsplit::BonsaiJoinSplitKey};
use zcash_primitives::transaction::{
    Transaction,
    v7::{Envelope, bonsai_joinsplit::RecoveryVerifier},
};

#[test]
fn verify_signed_sapling_withdrawal() {
    // The funded 2×2 withdrawal before re-anchoring. The ZIP 248 Python
    // wire reader and hashlib independently computed all three digests.
    let bytes = include_bytes!("../src/transaction/v7/tests/signed/sapling-bonsai.bin");
    let envelope = Envelope::read(&bytes[..]).unwrap();
    let read = Transaction::from_v7_envelope_with_recovery;
    let tx = read(envelope.clone()).unwrap();
    tx.check_v7_transaction_rules().unwrap();
    assert_eq!(
        hex::encode(tx.txid().as_ref()),
        "13fa1b279ec35debd0abb18c48846afaeba0b836be9f8d80af975c3ebc4d6c98"
    );
    assert_eq!(
        hex::encode(tx.auth_commitment().as_bytes()),
        "fa1a6b789c1538120e1f9780ab1ef41aa67d1af87cb086fb0225784b1c176b5a"
    );
    let sapling = SaplingRecoveryKey::compile().unwrap();
    let two = BonsaiJoinSplitKey::<2>::new().unwrap().into_verifier();
    let withdrawal = tx.sapling_withdrawal().unwrap();
    let root = withdrawal.statement().root;
    let verify_at = |tx: &Transaction, frozen_root| {
        tx.verify_recovery(RecoveryVerifier::SaplingWithdrawal {
            sapling: &sapling,
            two: &two,
            frozen_root,
        })
    };
    let verify = |tx: &Transaction| verify_at(tx, root);
    assert!(verify(&tx));

    // The proofs hold for the tree that their maker built. A node whose frozen root
    // differs must refuse them.
    for byte in [0, 31] {
        let mut other = root;
        other[byte] ^= 1;
        assert!(!verify_at(&tx, other));
    }
    let sighash = hex::decode("953704e31728f5591f3cbf451bfbe45138bab89a1b1def629122ec01b2ca57a8")
        .unwrap()
        .try_into()
        .unwrap();
    assert!(sapling.verify(withdrawal.statement(), sighash, withdrawal.proof()));
    assert!(!tx.verify_recovery(RecoveryVerifier::BonsaiPayment {
        two: Some(&two),
        five: None,
    }));

    // Only the Sapling root is in the effects. Changing either root with
    // the original proofs must fail, even when the transaction ID is unchanged
    // and even for a node that expects the changed Sapling root.
    let (header, deltas, mut effects, auth) = envelope.into_parts();
    let changed = |effects, auth| {
        read(Envelope::new(header, deltas.clone(), effects, auth).unwrap()).unwrap()
    };
    let mut moved = auth.clone();
    moved[1].data[0] ^= 1;
    let stale = changed(effects.clone(), moved);
    assert_eq!(tx.txid(), stale.txid());
    assert_ne!(tx.auth_commitment(), stale.auth_commitment());
    assert!(!verify(&stale));
    for index in 0..auth.len() {
        let mut corrupted = auth.clone();
        *corrupted[index].data.last_mut().unwrap() ^= 1;
        assert!(!verify(&changed(effects.clone(), corrupted)));
    }
    effects[0].data[0] ^= 1;
    let changed_root = changed(effects, auth);
    assert_ne!(tx.txid(), changed_root.txid());
    assert!(!verify(&changed_root));
    let named = changed_root.sapling_withdrawal().unwrap().statement().root;
    assert_ne!(named, root);
    assert!(!verify_at(&changed_root, named));
}

#[test]
fn retired_recovery_transactions_are_not_payments() {
    for bytes in [
        include_bytes!("../src/transaction/v7/tests/signed/ironwood-joinsplit-2x2.bin").as_slice(),
        include_bytes!("../src/transaction/v7/tests/signed/ironwood-joinsplit-5x5.bin").as_slice(),
        include_bytes!("../src/transaction/v7/tests/signed/sapling-recovery.bin").as_slice(),
        include_bytes!("../src/transaction/v7/tests/signed/orchard-recovery.bin").as_slice(),
    ] {
        let envelope = Envelope::read(bytes).unwrap();
        assert!(Transaction::from_v7_envelope_with_recovery(envelope).is_err());
    }
}
