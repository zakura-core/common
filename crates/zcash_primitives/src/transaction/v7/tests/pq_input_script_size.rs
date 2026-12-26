//! The v7 post-quantum input script size rule (ZIP 273): the script of each post-quantum
//! input, counting its push encodings but not its length prefix, is at most
//! `MAX_INPUT_SCRIPT_BYTES` bytes. Verifying the spend checks it too; the transaction
//! rule check rejects an oversize script without the spent coins.

use alloc::vec;
use alloc::vec::Vec;

use ::transparent::{address::Script, bundle::OutPoint, pq::ParameterSet};
use zcash_protocol::{consensus::BranchId, value::Zatoshis};
use zcash_script::{pq::MAX_INPUT_SCRIPT_BYTES, script::Code};

use crate::transaction::{
    Authorized, Transaction, TransactionData,
    v7::{PqParts, PqTxIn, PqTxOut, TransactionRuleError, V7Fields},
};

/// A v7 transaction with two post-quantum inputs whose scripts are `first` and `second`
/// bytes long, and one zero-value post-quantum output. Its transparent and fee deltas
/// are zero, so it breaks no other transaction rule.
fn spending_with_scripts(first: usize, second: usize) -> TransactionData<Authorized> {
    let script = |len: usize| Script(Code(vec![0x51; len]));
    let pq = PqParts::from_parts(
        vec![
            PqTxIn::from_parts(OutPoint::new([1; 32], 0), script(first), 0),
            PqTxIn::from_parts(OutPoint::new([2; 32], 0), script(second), 0),
        ],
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
        None::<::transparent::bundle::Bundle<_>>,
        None,
        None,
        None,
        V7Fields::default(),
        Some(pq),
    )
    .expect("construction checks only the bundle-local rules")
}

/// Scripts of exactly the largest allowed size pass.
#[test]
fn scripts_at_the_size_limit_pass() {
    let tx = spending_with_scripts(MAX_INPUT_SCRIPT_BYTES, MAX_INPUT_SCRIPT_BYTES);
    assert_eq!(tx.check_v7_transaction_rules(), Ok(()));
}

/// A script one byte over the limit fails, and the error names the input that carries
/// it: the second one here, after a first input of the largest allowed size.
#[test]
fn a_script_one_byte_over_the_limit_fails_with_its_input_position() {
    let tx = spending_with_scripts(MAX_INPUT_SCRIPT_BYTES, MAX_INPUT_SCRIPT_BYTES + 1);
    assert_eq!(
        tx.check_v7_transaction_rules(),
        Err(TransactionRuleError::PqInputScriptTooLarge(1))
    );

    let tx = spending_with_scripts(MAX_INPUT_SCRIPT_BYTES + 1, 1);
    assert_eq!(
        tx.check_v7_transaction_rules(),
        Err(TransactionRuleError::PqInputScriptTooLarge(0))
    );
}

/// Decoding still accepts a transaction with an oversize script, as the node's own
/// decoder does, and the rule check rejects the decoded transaction.
#[test]
fn a_decoded_transaction_with_an_oversize_script_fails_the_rule_check() {
    let mut bytes = Vec::new();
    spending_with_scripts(1, MAX_INPUT_SCRIPT_BYTES + 1)
        .freeze()
        .expect("the transaction encodes")
        .write(&mut bytes)
        .expect("the transaction encodes");
    let tx = Transaction::read(&bytes[..], BranchId::Nu8)
        .expect("decoding does not bound the size of a post-quantum input script");
    assert_eq!(
        tx.pq_parts().unwrap().inputs()[1].script_sig().0.0.len(),
        MAX_INPUT_SCRIPT_BYTES + 1
    );
    assert_eq!(
        tx.check_v7_transaction_rules(),
        Err(TransactionRuleError::PqInputScriptTooLarge(1))
    );
}

/// A transparent authorization state whose inputs carry no scripts, as while a
/// transaction is built.
#[derive(Debug)]
struct NoScripts;

impl ::transparent::bundle::Authorization for NoScripts {
    type ScriptSig = ();
}

struct Unsigned;

impl crate::transaction::Authorization for Unsigned {
    type TransparentAuth = NoScripts;
    type SaplingAuth = sapling::bundle::Authorized;
    type OrchardAuth = orchard::bundle::Authorized;
}

/// The rule can only check scripts that the transaction carries. A transaction without
/// them, such as one being built, passes it, and the signed transaction is checked.
#[test]
fn a_transaction_without_scripts_passes() {
    let unsigned: TransactionData<Unsigned> = spending_with_scripts(1, MAX_INPUT_SCRIPT_BYTES + 1)
        .map_bundles(
            |_| None,
            |sapling| sapling,
            |orchard| orchard,
            |pq| pq.map(|parts| parts.map_script_sigs(|_| ())),
        );
    assert_eq!(unsigned.check_v7_transaction_rules(), Ok(()));
}
