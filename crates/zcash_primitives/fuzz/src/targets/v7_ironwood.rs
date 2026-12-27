//! `v7_ironwood`: fuzz `ironwood_joinsplit::Transaction::parse`,
//! `closed::Transfer::parse`, and `Envelope::recovery_bundles`.

use zcash_primitives::transaction::v7::{
    Envelope,
    ironwood_joinsplit::{self, closed},
};
use zcash_protocol::consensus::BranchId;

use super::v7_envelope::apply_edits;

const FIXTURES: &[&[u8]] = &[
    include_bytes!("../../../src/transaction/v7/tests/signed/ironwood-joinsplit-2x2.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/ironwood-joinsplit-5x5.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/sapling-recovery.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/orchard-recovery.bin"),
];

fn assert_unique_nullifiers(pairs: impl Iterator<Item = ironwood_joinsplit::Pair>) -> usize {
    let mut seen = Vec::new();
    for pair in pairs {
        assert!(
            !seen.contains(&pair.nullifier),
            "duplicate nullifier accepted"
        );
        seen.push(pair.nullifier);
    }
    seen.len()
}

fn check_ironwood(raw: &[u8]) {
    let mut reader = raw;
    let Ok(envelope) = Envelope::read(&mut reader) else {
        return;
    };

    // Exercise borrowed recovery-bundle parsing on every valid envelope.
    if let Ok(Some(bundles)) = envelope.recovery_bundles() {
        let js = bundles.joinsplit();
        let _ = js.value_balance();
        let _ = js.anchor();
        let _ = js.opaque_payloads().count();
        let count = assert_unique_nullifiers(js.pairs());
        assert!(matches!(count, 2 | 5), "unexpected pair count {count}");
        if let Some(w) = bundles.withdrawal() {
            assert!(
                w.bundle() == closed::SAPLING || w.bundle() == closed::ORCHARD,
                "unexpected withdrawal bundle"
            );
            let _ = w.statement();
            let _ = w.effects();
        }
    }

    // Standalone NU9 Ironwood JoinSplit parsing + round-trip invariants.
    if let Ok(tx) = ironwood_joinsplit::Transaction::parse(envelope.clone()) {
        assert_eq!(
            tx.envelope().header().consensus_branch_id,
            u32::from(BranchId::Nu9)
        );
        assert!(!tx.proof().is_empty(), "accepted empty Ironwood proof");
        let count = assert_unique_nullifiers(tx.pairs());
        assert!(matches!(count, 2 | 5), "unexpected pair count {count}");
        let txid = tx.txid();
        let auth = tx.auth_digest();
        let anchor = tx.anchor();
        let proof = tx.proof().to_vec();

        let mut encoded = Vec::new();
        tx.envelope().write(&mut encoded).expect("write failed");
        let reenv = Envelope::read(&mut encoded.as_slice()).expect("re-read failed");
        let retx = ironwood_joinsplit::Transaction::parse(reenv).expect("re-parse failed");
        assert_eq!(retx.txid(), txid);
        assert_eq!(retx.auth_digest(), auth);
        assert_eq!(retx.anchor(), anchor);
        assert_eq!(retx.proof(), proof.as_slice());
    }

    // Closed-pool (Sapling / Orchard) withdrawal parsing + round-trip invariants.
    if let Ok(transfer) = closed::Transfer::parse(envelope) {
        assert_eq!(
            transfer.envelope().header().consensus_branch_id,
            u32::from(BranchId::Nu9)
        );
        let pool = transfer.pool();
        assert!(pool == closed::SAPLING || pool == closed::ORCHARD);
        let count = assert_unique_nullifiers(transfer.pairs());
        assert_eq!(count, 2, "withdrawal must have exactly two pairs");
        let txid = transfer.txid();
        let auth = transfer.auth_digest();
        let anchor = transfer.anchor();
        let source = transfer.source();

        let mut encoded = Vec::new();
        transfer
            .envelope()
            .write(&mut encoded)
            .expect("write failed");
        let reenv = Envelope::read(&mut encoded.as_slice()).expect("re-read failed");
        let retransfer = closed::Transfer::parse(reenv).expect("re-parse failed");
        assert_eq!(retransfer.txid(), txid);
        assert_eq!(retransfer.auth_digest(), auth);
        assert_eq!(retransfer.anchor(), anchor);
        assert_eq!(retransfer.pool(), pool);
        assert_eq!(retransfer.source(), source);
    }
}

pub fn run(data: &[u8]) {
    let (&selector, rest) = data.split_first().unwrap_or((&0, &[]));
    if selector & 1 == 0 {
        check_ironwood(rest);
    } else {
        let fixture = FIXTURES[usize::from(selector >> 1) % FIXTURES.len()];
        let mut mutated = fixture.to_vec();
        apply_edits(&mut mutated, rest);
        check_ironwood(&mutated);
    }
}
