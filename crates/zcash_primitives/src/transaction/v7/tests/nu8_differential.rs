//! Compare Common with the pre-refactor node without linking either repository
//! to the other. Keep nu8.rs and nu8/ identical to zakura-test/src/vectors/ in
//! zakura-core/zakura#3148. The node independently checks proofs and signatures.

use alloc::{vec, vec::Vec};
use transparent::{
    address::Script,
    pq::ParameterSet,
    sighash::{SighashType, SignableInput as TransparentInput},
};
use zcash_protocol::{
    consensus::BranchId,
    value::{BalanceError, Zatoshis},
};

use super::{
    nu8::{COMMITMENT, SCRIPT, VECTORS, Vector},
    transaction::{SpentOutputs, all_signature_digests, with_spent_outputs},
};
use crate::transaction::{
    Transaction, TxIdDigester, TxVersion,
    sighash::{SignableInput, signature_hash},
    v7::{Envelope, PqTxOut},
};

fn check_signature_digests(tx: &Transaction, v: &Vector) {
    let script = Script(zcash_script::script::Code(SCRIPT.to_vec()));
    let spent = SpentOutputs {
        reads: Default::default(),
        amounts: v
            .amounts
            .iter()
            .copied()
            .map(Zatoshis::const_from_u64)
            .collect(),
        script_pubkeys: vec![script.clone(); v.amounts.len()],
    };
    let verifying = with_spent_outputs(tx, spent);
    let parts = verifying.digest(TxIdDigester);
    let digests = if tx.version() == TxVersion::V7 {
        let pq: Vec<_> = v
            .pq_amounts
            .iter()
            .map(|&amount| {
                PqTxOut::new(
                    Zatoshis::const_from_u64(amount),
                    ParameterSet::Bonsai,
                    COMMITMENT,
                )
            })
            .collect();
        all_signature_digests(&verifying, &parts, &pq)
    } else {
        let input = TransparentInput::from_parts(
            verifying.transparent_bundle().unwrap(),
            SighashType::ALL,
            0,
            &script,
            &script,
            Zatoshis::const_from_u64(v.amounts[0]),
        )
        .unwrap();
        let digest =
            signature_hash(&verifying, &SignableInput::Transparent(input), &parts).unwrap();
        vec![("t 0".into(), *digest.as_ref())]
    };
    assert_eq!(digests.len(), v.sighashes.len(), "{}", v.name);
    for ((label, digest), &(expected_label, expected)) in digests.iter().zip(v.sighashes) {
        assert_eq!(label, expected_label, "{}", v.name);
        assert_eq!(hex::encode(digest), expected, "{} {label}", v.name);
    }
}

fn check_transaction(tx: &Transaction, v: &Vector) {
    let name = v.name;
    assert_eq!(tx.consensus_branch_id(), BranchId::Nu8, "{name}");
    assert_eq!(tx.is_coinbase(), v.fee.is_none(), "{name}");
    assert!(tx.ironwood_joinsplits().is_none(), "{name}");
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    assert_eq!(bytes, v.bytes, "{name}");
    assert_eq!(hex::encode(tx.txid().as_ref()), v.txid, "{name}");
    assert_eq!(
        hex::encode(tx.auth_commitment().as_bytes()),
        v.auth,
        "{name}"
    );

    if tx.version() == TxVersion::V7 {
        tx.check_v7_transaction_rules().unwrap();
        let deltas: Vec<_> = tx
            .value_pool_deltas()
            .unwrap()
            .iter()
            .map(|d| {
                (
                    (d.bundle.bundle_type.id(), d.bundle.variant.id()),
                    d.value.get(),
                )
            })
            .collect();
        assert_eq!(deltas, v.deltas, "{name}");
    }
    let mut legacy = v.amounts.iter();
    let fee = tx
        .fee_paid::<BalanceError, _>(|_| Ok(legacy.next().copied().map(Zatoshis::const_from_u64)))
        .unwrap()
        .unwrap();
    // Common reports zero for coinbase. The node reports no miner fee.
    assert_eq!(u64::from(fee), v.fee.unwrap_or(0), "{name}");
    check_signature_digests(tx, v);
}

#[test]
fn nu8_readers_match_zakura() {
    for v in VECTORS {
        let tx = Transaction::read(v.bytes, BranchId::Nu8).unwrap();
        check_transaction(&tx, v);
        assert!(
            Transaction::read(&v.bytes[..v.bytes.len() - 1], BranchId::Nu8).is_err(),
            "{}",
            v.name
        );
        if tx.version() == TxVersion::V7 {
            let envelope = Envelope::read(v.bytes).unwrap();
            assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid(), "{}", v.name);
            assert_eq!(
                envelope.auth_digest(|_| None).unwrap(),
                tx.auth_commitment(),
                "{}",
                v.name
            );
            check_transaction(
                &Transaction::from_v7_envelope_with_pq_shielded(envelope).unwrap(),
                v,
            );
        }
    }
}

/// A missing authorization can leave a readable envelope. Neither typed
/// reader may turn it back into a payment, even with PQ shielded enabled.
#[test]
fn nu8_readers_require_the_same_authorizations() {
    for v in VECTORS
        .iter()
        .filter(|v| !v.deltas.is_empty() && v.fee.is_some())
    {
        let (header, deltas, effects, mut auth) = Envelope::read(v.bytes).unwrap().into_parts();
        auth.pop().unwrap();
        let envelope = Envelope::new(header, deltas, effects, auth).unwrap();
        let mut bytes = Vec::new();
        envelope.write(&mut bytes).unwrap();
        assert!(
            Transaction::read(&bytes[..], BranchId::Nu8).is_err(),
            "{}",
            v.name
        );
        assert!(
            Transaction::from_v7_envelope_with_pq_shielded(envelope).is_err(),
            "{}",
            v.name
        );
    }
}
