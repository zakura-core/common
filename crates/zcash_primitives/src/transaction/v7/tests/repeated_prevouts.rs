//! The v7 repeated previous output rule: no previous output appears twice among a
//! transaction's legacy and post-quantum inputs, within either list or across the two.
//! Both kinds of input spend from one set of coins, so a repeat spends one coin twice.

use alloc::vec;
use alloc::vec::Vec;

use ::transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::ParameterSet,
};
use zcash_protocol::{consensus::BranchId, value::Zatoshis};
use zcash_script::script::Code;

use crate::transaction::{
    Authorized as AuthorizedTransaction, TransactionData,
    v7::{PqParts, PqTxIn, PqTxOut, TransactionRuleError, V7Fields},
};

/// A v7 transaction whose legacy inputs spend `legacy` and whose PQ inputs spend `pq`,
/// with one zero-value output of each kind. Its transparent and fee deltas are zero.
fn spending(legacy: &[OutPoint], pq: &[OutPoint]) -> TransactionData<AuthorizedTransaction> {
    let script = || Script(Code(vec![0x51]));
    let legacy = Bundle {
        vin: legacy
            .iter()
            .map(|prevout| TxIn::from_parts(prevout.clone(), script(), 0))
            .collect(),
        vout: vec![TxOut::new(Zatoshis::ZERO, script())],
        authorization: Authorized,
    };
    let pq = PqParts::from_parts(
        pq.iter()
            .map(|prevout| PqTxIn::from_parts(prevout.clone(), script(), 0))
            .collect(),
        vec![PqTxOut::new(
            Zatoshis::ZERO,
            ParameterSet::Bonsai,
            [0x11; 32],
        )],
    );
    TransactionData::from_parts_v7_with_pq(
        BranchId::Nu8,
        0,
        100u32.into(),
        Some(legacy),
        None,
        None,
        None,
        V7Fields::default(),
        Some(pq),
    )
    .expect("construction checks only the bundle-local rules")
}

fn outpoint(txid: u8, index: u32) -> OutPoint {
    OutPoint::new([txid; 32], index)
}

/// Distinct previous outputs pass, including ones that share a transaction identifier or
/// an output index with another input in either list.
#[test]
fn distinct_previous_outputs_pass() {
    let a0 = outpoint(1, 0);
    let a1 = outpoint(1, 1);
    let b0 = outpoint(2, 0);
    let b1 = outpoint(2, 1);
    let cases: [(Vec<OutPoint>, Vec<OutPoint>); 5] = [
        (vec![a0.clone()], vec![]),
        (vec![], vec![a0.clone()]),
        (vec![a0.clone(), a1.clone()], vec![b0.clone(), b1.clone()]),
        (vec![a0.clone(), b0.clone()], vec![a1.clone(), b1.clone()]),
        (vec![a0, b1], vec![a1, b0]),
    ];
    for (legacy, pq) in cases {
        assert_eq!(
            spending(&legacy, &pq).check_v7_transaction_rules(),
            Ok(()),
            "legacy {legacy:?}, PQ {pq:?}"
        );
    }
}

/// A previous output repeated within the legacy list, within the PQ list, or across the
/// two fails, wherever the repeat sits in the lists.
#[test]
fn a_repeated_previous_output_fails() {
    let a = outpoint(1, 0);
    let b = outpoint(2, 0);
    let c = outpoint(3, 0);
    let cases: [(Vec<OutPoint>, Vec<OutPoint>); 7] = [
        // Within the legacy list.
        (vec![a.clone(), a.clone()], vec![b.clone()]),
        (vec![a.clone(), b.clone(), a.clone()], vec![c.clone()]),
        // Within the PQ list.
        (vec![b.clone()], vec![a.clone(), a.clone()]),
        (vec![c.clone()], vec![a.clone(), b.clone(), a.clone()]),
        // Across the two lists.
        (vec![a.clone()], vec![a.clone()]),
        (vec![b.clone(), a.clone()], vec![c.clone(), a.clone()]),
        // Three times, in both lists.
        (vec![a.clone(), b], vec![a.clone(), c, a]),
    ];
    for (legacy, pq) in cases {
        assert_eq!(
            spending(&legacy, &pq).check_v7_transaction_rules(),
            Err(TransactionRuleError::DuplicatePrevout),
            "legacy {legacy:?}, PQ {pq:?}"
        );
    }
}
