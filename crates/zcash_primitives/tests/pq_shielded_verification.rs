//! Exercise the node's public verifier without constructing a wallet or proving a spend.
use orchard::{PreQuantumSpendLimit, circuit::SaplingRecoveryKey};
use zcash_primitives::transaction::{
    Transaction,
    v7::{Envelope, PqTxOut, pq_shielded::Verifier, sapling_withdrawal::Effects},
};
use zcash_protocol::value::Zatoshis;

#[test]
fn verify_signed_sapling_withdrawal() {
    // Independent ZIP 248 Python calculations pin the effects, proof and signing domain.
    let bytes = include_bytes!("../src/transaction/v7/tests/signed/sapling-pq.bin");
    let envelope = Envelope::read(&bytes[..]).unwrap();
    let read = Transaction::from_v7_envelope_with_pq_shielded;
    let tx = read(envelope.clone()).unwrap();
    tx.check_v7_transaction_rules().unwrap();
    assert_eq!(
        hex::encode(tx.txid().as_ref()),
        "b2478877d360bed05d4e27715a1775cde81ae18593b697acb3fa3645085f70de"
    );
    assert_eq!(
        hex::encode(tx.auth_commitment().as_bytes()),
        "f383f00ac20678baa740b2d9de41a1e0eeddeba85788b2d02e64a663d95d1e85"
    );
    let sapling = SaplingRecoveryKey::compile().unwrap();
    let withdrawal = tx.sapling_withdrawal().unwrap();
    let statement = withdrawal.statement();
    let root = hex::decode("97f5175ad26a24e0a847be53efd2abe3feff78db2fa74950ed296dfd384b281b")
        .unwrap()
        .try_into()
        .unwrap();
    // Half of what the withdrawal takes, so its proof derives the spending key.
    let limit = PreQuantumSpendLimit::from_zatoshis(100_000).unwrap();
    let verify_under = |tx: &Transaction, frozen_root, pre_quantum_spend_limit| {
        tx.verify_pq_shielded(Verifier::SaplingWithdrawal {
            sapling: &sapling,
            frozen_root,
            pre_quantum_spend_limit,
        })
    };
    let verify_at = |tx: &Transaction, frozen_root| verify_under(tx, frozen_root, limit);
    assert!(verify_at(&tx, root));
    for other in [0, 99_999, 200_000] {
        let other = PreQuantumSpendLimit::from_zatoshis(other).unwrap();
        assert!(!verify_under(&tx, root, other));
    }
    // The node still uses the original reader, import and method together.
    use zcash_primitives::transaction::v7::ironwood_joinsplit::RecoveryVerifier;
    let node_tx = Transaction::from_v7_envelope_with_recovery(envelope.clone()).unwrap();
    for (frozen_root, holds) in [(root, true), ([0; 32], false)] {
        let keys = RecoveryVerifier::SaplingWithdrawal {
            sapling: &sapling,
            frozen_root,
            pre_quantum_spend_limit: limit,
        };
        assert_eq!(node_tx.verify_recovery(keys), holds);
    }
    assert!(!verify_at(&tx, [0; 32]));
    assert!(!tx.verify_pq_shielded(Verifier::IronwoodPayment {
        two: None,
        five: None
    }));
    assert_eq!(statement.balance, 200_000);
    let output = tx.pq_parts().unwrap().outputs()[0];
    let fee = Zatoshis::const_from_u64(10_000);
    // This signed withdrawal still verifies below the Regtest relay quote.
    let quote = tx
        .pq_shielded()
        .unwrap()
        .fee_inputs()
        .unwrap()
        .minimum_fee()
        .unwrap();
    assert!(fee < quote);
    let header = *envelope.header();
    let effects = Effects::new(header, statement, output, fee).unwrap();
    assert_eq!(
        hex::encode(effects.sighash()),
        "f7d36a3c24ea85d5276cabe987f9d37f088741c1da15227131e75d1feda62d93"
    );

    // Keep each transaction balanced and well-formed. Even a node that accepts
    // the changed root must reject the original proof against the new effects.
    let redirect = PqTxOut::new(output.value(), output.parameters(), [9; 32]);
    let reduced = PqTxOut::new(
        Zatoshis::const_from_u64(189_999),
        output.parameters(),
        *output.commitment(),
    );
    let mut later = header;
    later.expiry_height += 1;
    let mut moved = statement;
    moved.root[0] ^= 1;
    let mut changed = statement;
    changed.nullifiers[1][0] ^= 1;
    for modified in [
        Effects::new(header, statement, redirect, fee),
        Effects::new(header, statement, reduced, Zatoshis::const_from_u64(10_001)),
        Effects::new(later, statement, output, fee),
        Effects::new(header, moved, output, fee),
        Effects::new(header, changed, output, fee),
    ] {
        let other = modified
            .unwrap()
            .authorize(withdrawal.proof().to_vec())
            .unwrap();
        other.check_v7_transaction_rules().unwrap();
        assert_ne!(tx.txid(), other.txid());
        let named_root = other.sapling_withdrawal().unwrap().statement().root;
        assert!(!verify_at(&other, named_root));
    }

    let mut corrupted = withdrawal.proof().to_vec();
    *corrupted.last_mut().unwrap() ^= 1;
    let other = effects.authorize(corrupted).unwrap();
    assert_eq!(tx.txid(), other.txid());
    assert_ne!(tx.auth_commitment(), other.auth_commitment());
    assert!(!verify_at(&other, root));
}

#[test]
fn retired_pq_shielded_transactions_are_not_payments() {
    for bytes in [
        include_bytes!("../src/transaction/v7/tests/signed/ironwood-joinsplit-2x2.bin").as_slice(),
        include_bytes!("../src/transaction/v7/tests/signed/ironwood-joinsplit-5x5.bin").as_slice(),
        include_bytes!("../src/transaction/v7/tests/signed/sapling-recovery.bin").as_slice(),
        include_bytes!("../src/transaction/v7/tests/signed/orchard-recovery.bin").as_slice(),
    ] {
        let envelope = Envelope::read(bytes).unwrap();
        assert!(Transaction::from_v7_envelope_with_pq_shielded(envelope).is_err());
    }
}
