//! `v7_ironwood`: fuzz `Transaction::from_v7_envelope_with_pq_shielded` and
//! `Transaction::pq_shielded` across raw wire bytes and mutated signed fixtures.

use zcash_primitives::transaction::{
    Transaction,
    v7::{Envelope, pq_shielded::Operation},
};

use super::v7_envelope::apply_edits;

const FIXTURES: &[&[u8]] = &[
    include_bytes!("../../../src/transaction/v7/tests/signed/ironwood-joinsplit-2x2.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/ironwood-joinsplit-5x5.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/sapling-recovery.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/orchard-recovery.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/sapling-pq.bin"),
];

fn assert_unique_nullifiers<'a>(nullifiers: impl Iterator<Item = &'a orchard::note::Nullifier>) {
    let mut seen = Vec::new();
    for nf in nullifiers {
        assert!(!seen.contains(&nf), "duplicate nullifier accepted");
        seen.push(nf);
    }
}

fn check_ironwood(raw: &[u8]) {
    let mut reader = raw;
    let Ok(envelope) = Envelope::read(&mut reader) else {
        return;
    };

    let Ok(tx) = Transaction::from_v7_envelope_with_pq_shielded(envelope) else {
        return;
    };

    if let Some(op) = tx.pq_shielded() {
        assert!(
            tx.pq_shielded_heap_bytes().is_some(),
            "pq_shielded transaction missing heap size accounting"
        );
        match op {
            Operation::Payment { ironwood, .. } => {
                assert!(
                    !ironwood.joinsplits().is_empty(),
                    "accepted payment with no JoinSplits"
                );
                let _ = ironwood.anchor();
                let _ = ironwood.payloads().len();
                let _ = ironwood.outputs().count();
                assert_unique_nullifiers(ironwood.nullifiers());
            }
            Operation::KeySwitch { ironwood, orchard } => {
                assert!(
                    !ironwood.joinsplits().is_empty(),
                    "accepted key switch with no JoinSplits"
                );
                let _ = ironwood.anchor();
                let _ = ironwood.payloads().len();
                let _ = ironwood.outputs().count();
                assert_unique_nullifiers(ironwood.nullifiers());
                if let Some(orchard) = orchard {
                    let _ = orchard.spends();
                    let _ = orchard.anchor();
                    let _ = orchard.effects_digest();
                    let _ = orchard.auth_digest();
                }
            }
            Operation::SaplingWithdrawal { withdrawal, output } => {
                assert!(
                    !withdrawal.proof().is_empty(),
                    "accepted Sapling withdrawal with empty proof"
                );
                let _ = withdrawal.statement();
                let _ = withdrawal.effects();
                let _ = output;
            }
        }

        let mut encoded = Vec::new();
        tx.write(&mut encoded).expect("tx.write failed");
        let reenv = Envelope::read(&mut encoded.as_slice()).expect("re-read envelope failed");
        let retx = Transaction::from_v7_envelope_with_pq_shielded(reenv)
            .expect("re-parse pq_shielded transaction failed");
        assert_eq!(retx.txid(), tx.txid());
        assert_eq!(retx.auth_commitment(), tx.auth_commitment());
        assert!(retx.pq_shielded().is_some());
    }
}

/// Checks whether `raw` decodes as a recognized PQ shielded transaction.
pub fn parses_pq_shielded(raw: &[u8]) -> bool {
    let mut reader = raw;
    let Ok(envelope) = Envelope::read(&mut reader) else {
        return false;
    };
    Transaction::from_v7_envelope_with_pq_shielded(envelope)
        .is_ok_and(|tx| tx.pq_shielded().is_some())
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
