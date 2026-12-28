use crate::transaction::{
    Transaction,
    v7::{BundleData, Envelope, Header, ValuePoolDelta},
};
use alloc::{vec, vec::Vec};
use zcash_protocol::consensus::BranchId;

pub(in crate::transaction::v7) fn header() -> Header {
    Header {
        consensus_branch_id: BranchId::Nu9.into(),
        expiry_height: 123,
    }
}

pub(in crate::transaction::v7) fn encode(tx: &Transaction) -> Vec<u8> {
    let mut bytes = vec![];
    tx.write(&mut bytes).unwrap();
    bytes
}

/// `tx` as a node reads it, which must be the same transaction. Only the reader that opts in
/// to recovery reads it, and only on NU9.
pub(in crate::transaction::v7) fn sent(tx: &Transaction) -> Transaction {
    let mut bytes = encode(tx);
    let envelope = Envelope::read(&bytes[..]).unwrap();
    assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
    let auth_digest = envelope.auth_digest(|_| None).unwrap();
    assert_eq!(auth_digest, tx.auth_commitment());
    let read = Transaction::from_v7_envelope_with_recovery(envelope).unwrap();
    assert_eq!(read.txid(), tx.txid());
    assert_eq!(read.auth_commitment(), auth_digest);
    assert_eq!(encode(&read), bytes);
    read.check_v7_transaction_rules().unwrap();

    for branch in [BranchId::Nu9, BranchId::Nu8] {
        bytes[8..12].copy_from_slice(&u32::from(branch).to_le_bytes());
        let error = Transaction::read(&bytes[..], branch).unwrap_err();
        assert_eq!(
            alloc::format!("{error}"),
            "recovery requires explicit opt-in"
        );
    }
    let other = Envelope::read(&bytes[..]).unwrap();
    assert!(Transaction::from_v7_envelope_with_recovery(other).is_err());
    read
}

type Parts = (
    Header,
    Vec<ValuePoolDelta>,
    Vec<BundleData>,
    Vec<BundleData>,
);
pub(in crate::transaction::v7) type Edit = fn(&mut Parts);

/// The envelope of `tx` after a change that the envelope's own rules still allow.
pub(in crate::transaction::v7) fn edited(tx: &Transaction, edit: Edit) -> Envelope {
    let mut parts = Envelope::read(&encode(tx)[..]).unwrap().into_parts();
    edit(&mut parts);
    let (header, deltas, effects, auth) = parts;
    Envelope::new(header, deltas, effects, auth).unwrap()
}
