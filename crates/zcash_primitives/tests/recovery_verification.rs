//! Exercise the public verifier with frozen transactions and no wallet or prover APIs.
use orchard::circuit::ironwood_joinsplit::SpendingKeyJoinSplitKey;
use zcash_primitives::transaction::{
    Transaction,
    v7::{Envelope, ironwood_joinsplit::RecoveryVerifier},
};

#[test]
fn standalone_payments_require_the_matching_verifier_and_intact_proof() {
    let two = SpendingKeyJoinSplitKey::<2>::new().unwrap();
    let five = SpendingKeyJoinSplitKey::<5>::new().unwrap();
    let small = include_bytes!("../src/transaction/v7/tests/signed/ironwood-joinsplit-2x2.bin");
    let large = include_bytes!("../src/transaction/v7/tests/signed/ironwood-joinsplit-5x5.bin");
    let read = Transaction::from_v7_envelope_with_recovery;
    for (bytes, matching, wrong) in [
        (
            &small[..],
            RecoveryVerifier::Two(&two),
            RecoveryVerifier::Five(&five),
        ),
        (
            &large[..],
            RecoveryVerifier::Five(&five),
            RecoveryVerifier::Two(&two),
        ),
    ] {
        let envelope = Envelope::read(bytes).unwrap();
        let tx = read(envelope.clone()).unwrap();
        assert!(tx.verify_recovery(matching));
        assert!(!tx.verify_recovery(wrong));

        let (header, deltas, effects, mut auth) = envelope.into_parts();
        let payment = tx.recovery_bundles().unwrap().joinsplit();
        assert_eq!(payment.proof(), auth[0].data);
        auth[0].data[0] ^= 1;
        let changed = read(Envelope::new(header, deltas, effects, auth).unwrap()).unwrap();
        assert!(!changed.verify_recovery(RecoveryVerifier::Two(&two)));
        assert!(!changed.verify_recovery(RecoveryVerifier::Five(&five)));
    }

    let ordinary = include_bytes!("../src/transaction/v7/tests/nu8/ironwood.bin");
    let tx = read(Envelope::read(&ordinary[..]).unwrap()).unwrap();
    assert!(tx.ironwood_bundle().is_some());
    assert!(!tx.verify_recovery(RecoveryVerifier::Two(&two)));
    assert!(!tx.verify_recovery(RecoveryVerifier::Five(&five)));
}
