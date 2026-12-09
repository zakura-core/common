//! The v7 input count rule: each of the transparent bundle's two input lists, legacy
//! (`tx_in_count`) and post-quantum (`pq_in_count`), holds at most 65,536 entries, so
//! every zero-based input position fits the two-byte index of its signature digest
//! whatever the input's script does.

use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;

use ::transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::{ParameterSet, output::PqOutput},
};
use zcash_protocol::{
    consensus::{BranchId, NetworkType},
    value::Zatoshis,
};
use zcash_script::script::Code;

use crate::transaction::{
    Authorized as AuthorizedTransaction, Transaction, TransactionData,
    pq::pq_sighash,
    v7::{Envelope, MAX_V7_INPUT_COUNT, PqParts, PqTxIn, PqTxOut, TransactionRuleError, V7Fields},
};

/// The most entries each input list may hold: a two-byte index reaches positions 0 to
/// 65,535. The tests use this number, not the implementation's constant, so that a wrong
/// constant fails them.
const MAX: usize = 65_536;

/// The implementation's cap is exactly the number of positions a two-byte index names.
#[test]
fn the_cap_is_the_number_of_two_byte_positions() {
    assert_eq!(MAX_V7_INPUT_COUNT, MAX);
    assert_eq!(MAX - 1, usize::from(u16::MAX));
}

/// The body `OP_1`, which checks no signature, pushed by the input script `01 51`.
fn check_free_body() -> Code {
    Code(vec![0x51])
}

/// A v7 transaction with `legacy` legacy inputs and `pq` PQ inputs, each spending its own
/// outpoint with the input script `01 51`, and one zero-value output of each kind. Its
/// transparent and fee deltas are zero, which the transaction rules accept whatever the
/// spent coins are worth.
fn with_inputs(legacy: usize, pq: usize) -> TransactionData<AuthorizedTransaction> {
    let outpoint = |list: u8, i: usize| OutPoint::new([list; 32], u32::try_from(i).unwrap());
    let script = || Script(Code(vec![0x01, 0x51]));
    let legacy = Bundle {
        vin: (0..legacy)
            .map(|i| TxIn::from_parts(outpoint(1, i), script(), u32::MAX))
            .collect(),
        vout: vec![TxOut::new(Zatoshis::ZERO, Script(check_free_body()))],
        authorization: Authorized,
    };
    let pq = PqParts::from_parts(
        (0..pq)
            .map(|i| PqTxIn::from_parts(outpoint(2, i), script(), u32::MAX))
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
    .expect("construction checks the bundle-local rules, which do not count inputs")
}

/// The wire encoding of `data`. Writing checks no input count.
fn encode(data: TransactionData<AuthorizedTransaction>) -> Vec<u8> {
    let mut wire = Vec::new();
    data.freeze()
        .expect("a v7 transaction under NU8 can be identified")
        .write(&mut wire)
        .unwrap();
    wire
}

/// The coins that `pq` PQ inputs spend: each commits to the check-free body.
fn check_free_coins(pq: usize) -> Vec<PqTxOut> {
    let output = PqOutput::committing_to(ParameterSet::Bonsai, &check_free_body()).unwrap();
    vec![PqTxOut::new(Zatoshis::ZERO, output.parameters(), *output.commitment()); pq]
}

/// Lists of exactly 65,536 entries decode, each list on its own and both together.
/// One entry more in either list does not. The envelope digests decode the transparent
/// bundle with the same reader, so they agree: the envelope of a longer list still
/// parses, but computing its transaction identifier or authorizing data commitment fails.
#[test]
fn decoding_rejects_an_input_list_longer_than_65_536_entries() {
    for (legacy, pq) in [(MAX, 1), (1, MAX), (MAX, MAX)] {
        let wire = encode(with_inputs(legacy, pq));
        let read = Transaction::read(&wire[..], BranchId::Nu8);
        assert!(read.is_ok(), "{legacy} legacy and {pq} PQ inputs");
        let envelope = Envelope::read(&wire[..]).unwrap();
        assert!(envelope.txid(|_| None).is_ok());
        assert!(envelope.auth_digest(|_| None).is_ok());
    }
    for (legacy, pq) in [(MAX + 1, 1), (1, MAX + 1)] {
        let wire = encode(with_inputs(legacy, pq));
        let read = Transaction::read(&wire[..], BranchId::Nu8);
        assert_eq!(
            read.map(|_| ()).map_err(|e| e.to_string()),
            Err("a v7 transparent input list has more than 65,536 entries".into()),
            "{legacy} legacy and {pq} PQ inputs"
        );
        let envelope = Envelope::read(&wire[..]).unwrap();
        assert!(envelope.txid(|_| None).is_err());
        assert!(envelope.auth_digest(|_| None).is_err());
    }
}

/// The transaction rules hold data built in code to the same cap. Each list has its own
/// cap: 65,536 entries in both lists pass.
#[test]
fn the_transaction_rules_cap_each_input_list_at_65_536_entries() {
    for (legacy, pq) in [(MAX, 1), (1, MAX), (MAX, MAX)] {
        assert_eq!(
            with_inputs(legacy, pq).check_v7_transaction_rules(),
            Ok(()),
            "{legacy} legacy and {pq} PQ inputs"
        );
    }
    for (legacy, pq) in [(MAX + 1, 1), (1, MAX + 1), (MAX + 1, MAX + 1)] {
        assert_eq!(
            with_inputs(legacy, pq).check_v7_transaction_rules(),
            Err(TransactionRuleError::TooManyInputs),
            "{legacy} legacy and {pq} PQ inputs"
        );
    }
}

/// The cap is exact: in a list of 65,536 PQ inputs the last one, at position 65,535, has
/// a signature digest of its own, and a check-free body spends at the first and the last
/// position. A 65,537th input has no digest, so a body that checks a signature would fail
/// there while the check-free body would pass; the cap keeps that input out of every
/// valid transaction.
#[test]
fn every_position_of_a_full_list_has_a_digest() {
    let legacy_spent = [TxOut::new(Zatoshis::ZERO, Script(check_free_body()))];
    let over = with_inputs(1, MAX + 1);
    assert_eq!(
        pq_sighash(&over, MAX, &legacy_spent, &check_free_coins(MAX + 1)),
        None
    );

    let tx = with_inputs(1, MAX).freeze().unwrap();
    let coins = check_free_coins(MAX);
    assert!(pq_sighash(&tx, MAX - 1, &legacy_spent, &coins).is_some());
    assert_ne!(
        pq_sighash(&tx, MAX - 1, &legacy_spent, &coins).unwrap(),
        pq_sighash(&tx, 0, &legacy_spent, &coins).unwrap(),
    );
    let prepared = tx
        .prepare_pq_inputs(&legacy_spent, &tx.paired_with_prevouts(&coins))
        .unwrap();
    for index in [0, MAX - 1] {
        assert_eq!(
            prepared.verify(NetworkType::Main, index),
            Ok(()),
            "position {index}"
        );
    }
}
