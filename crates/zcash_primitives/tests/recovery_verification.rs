//! Exercise the node's public verifier without constructing a wallet or proving a spend.
use zcash_primitives::transaction::{Transaction, v7::Envelope};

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
