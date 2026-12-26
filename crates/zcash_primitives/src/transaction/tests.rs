use proptest::prelude::*;

#[cfg(test)]
mod pq;

#[cfg(test)]
use {
    crate::transaction::{
        Authorization, Transaction, TransactionData, TxDigests, TxIn, TxVersion,
        sighash::SignableInput, sighash_v4::v4_signature_hash, sighash_v5::v5_signature_hash,
        testing::arb_tx, transparent, txid::TxIdDigester,
    },
    ::transparent::{
        address::Script, sighash::SighashType, sighash::TransparentAuthorizingContext,
    },
    alloc::vec::Vec,
    blake2b_simd::Hash as Blake2bHash,
    core::ops::Deref,
    zcash_protocol::{consensus::BranchId, value::Zatoshis},
    zcash_script::script,
};

#[cfg(test)]
use crate::transaction::{
    TransactionDigest,
    txid::{BlockTxCommitmentDigester, hash_sapling_spends},
};

#[cfg(test)]
use crate::transaction::sighash_v6::v6_signature_hash;

#[cfg(test)]
use blake2b_simd::Params;

#[cfg(test)]
use ff::PrimeField;

#[cfg(test)]
use zcash_protocol::value::ZatBalance;

#[cfg(any(test, feature = "test-dependencies"))]
pub mod data;

#[test]
fn authorization_is_dyn_compatible() {
    let _: &dyn Authorization<
        TransparentAuth = transparent::Authorized,
        SaplingAuth = sapling::bundle::Authorized,
        OrchardAuth = orchard::bundle::Authorized,
    > = &super::Authorized;
}

#[test]
fn tx_read_write() {
    let data = &self::data::tx_read_write::TX_READ_WRITE;
    let tx = Transaction::read(&data[..], BranchId::Canopy).unwrap();
    assert_eq!(
        format!("{}", tx.txid()),
        "64f0bd7fe30ce23753358fe3a2dc835b8fba9c0274c4e2c54a6f73114cb55639"
    );

    let mut encoded = Vec::with_capacity(data.len());
    tx.write(&mut encoded).unwrap();
    assert_eq!(&data[..], &encoded[..]);
}

/// Reading only the data parses the same transaction as a full read: freezing it gives the
/// same ID and writes the same bytes.
#[test]
fn reading_data_without_the_txid_parses_the_same_transaction() {
    let mut cases: Vec<(Vec<u8>, BranchId)> = vec![(
        self::data::tx_read_write::TX_READ_WRITE.to_vec(),
        BranchId::Canopy,
    )];
    cases.extend(
        self::data::zip_0243::make_test_vectors()
            .into_iter()
            .map(|tv| (tv.tx, tv.consensus_branch_id)),
    );
    cases.extend(
        self::data::zip_0244::make_test_vectors()
            .into_iter()
            .map(|tv| (tv.tx, BranchId::Nu5)),
    );

    for (bytes, branch_id) in cases {
        let full = Transaction::read(&bytes[..], branch_id).unwrap();
        let from_data = TransactionData::read(&bytes[..], branch_id)
            .unwrap()
            .freeze()
            .unwrap();

        assert_eq!(from_data.txid(), full.txid());
        let mut encoded = Vec::with_capacity(bytes.len());
        from_data.write(&mut encoded).unwrap();
        assert_eq!(encoded, bytes);
    }
}

#[test]
fn v6_encoding_hashes_and_fee_are_independent_of_nu7_cfg() {
    // Synthetic transparent transaction with a 20-byte ZIP 229 header.
    // Expected hashes were computed independently with Python hashlib.blake2b,
    // using the ZIP 244 digest tree and the V6 shielded personalizations.
    let bytes = hex::decode("0600008098b684d85b16a53701000000020000000100000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0150c3000000000000015100000000").unwrap();
    let tx = Transaction::read(&bytes[..], BranchId::Nu6_3).unwrap();

    let mut header = Vec::new();
    tx.write_v6_header(&mut header).unwrap();
    assert_eq!(header, bytes[..20]);
    assert_eq!(tx.lock_time(), 1);
    assert_eq!(u32::from(tx.expiry_height()), 2);
    assert_eq!(tx.transparent_bundle().unwrap().vin.len(), 1);
    assert_eq!(tx.transparent_bundle().unwrap().vout.len(), 1);

    let mut encoded = Vec::new();
    tx.write(&mut encoded).unwrap();
    assert_eq!(encoded, bytes);
    assert_eq!(
        hex::encode(tx.txid().as_ref()),
        "e11e16887d9aea199fc4eaa3b371c6868ded3e9a2b1c3393a7b0c15f79e73179"
    );
    assert_eq!(
        hex::encode(tx.auth_commitment().as_bytes()),
        "454423cf6de9acb289a60852144679176cea3bd5e5ec51526d483ced2533e73a"
    );
    assert_eq!(
        hex::encode(tx.digest(TxIdDigester).header_digest.as_bytes()),
        "434bc31eb5d67ac6b935ab85cb0aabc06b079c39f8f4e1b50a6048372b3bfa2d"
    );
    assert_eq!(
        tx.fee_paid(|_| Ok::<_, zcash_protocol::value::BalanceError>(Some(
            Zatoshis::const_from_u64(65_000)
        )))
        .unwrap(),
        Some(Zatoshis::const_from_u64(15_000))
    );
}

#[test]
fn suggested_version_for_v5_branches_is_not_v6() {
    assert_eq!(
        TxVersion::suggested_for_branch(BranchId::Nu5),
        TxVersion::V5
    );
    assert_eq!(
        TxVersion::suggested_for_branch(BranchId::Nu6),
        TxVersion::V5
    );
    assert_eq!(
        TxVersion::suggested_for_branch(BranchId::Nu6_1),
        TxVersion::V5
    );
}

#[cfg(test)]
#[test]
fn v4_transactions_remain_valid_in_nu6_3() {
    assert!(TxVersion::V4.valid_in_branch(BranchId::Nu6_3));
}

#[cfg(test)]
#[test]
fn v5_auth_commitment_in_nu6_3_does_not_include_ironwood_digest() {
    fn empty_hash(personal: &[u8; 16]) -> Blake2bHash {
        Params::new().hash_length(32).personal(personal).hash(&[])
    }

    let mut personal = [0; 16];
    personal[..12].copy_from_slice(b"ZTxAuthHash_");
    personal[12..].copy_from_slice(&u32::from(BranchId::Nu6_3).to_le_bytes());

    let mut expected = Params::new().hash_length(32).personal(&personal).to_state();
    expected.update(empty_hash(b"ZTxAuthTransHash").as_bytes());
    expected.update(empty_hash(b"ZTxAuthSapliHash").as_bytes());
    expected.update(empty_hash(b"ZTxAuthOrchaHash").as_bytes());

    let tx = TransactionData::from_parts(
        TxVersion::V5,
        BranchId::Nu6_3,
        0,
        0u32.into(),
        None,
        None,
        None,
        None,
    )
    .freeze()
    .unwrap();

    assert_eq!(tx.auth_commitment(), expected.finalize());
}

#[cfg(test)]
#[test]
fn v6_empty_auth_commitment_uses_v6_shielded_personalizations() {
    fn empty_hash(personal: &[u8; 16]) -> Blake2bHash {
        Params::new().hash_length(32).personal(personal).hash(&[])
    }

    let mut personal = [0; 16];
    personal[..12].copy_from_slice(b"ZTxAuthHash_");
    personal[12..].copy_from_slice(&u32::from(BranchId::Nu6_3).to_le_bytes());

    let mut expected = Params::new().hash_length(32).personal(&personal).to_state();
    expected.update(empty_hash(b"ZTxAuthTransHash").as_bytes());
    expected.update(empty_hash(b"ZTxAuthSapliH_v6").as_bytes());
    expected.update(empty_hash(b"ZTxAuthOrchaH_v6").as_bytes());
    expected.update(empty_hash(b"ZTxAuthIrnwdH_v6").as_bytes());

    let tx =
        TransactionData::from_parts_v6(BranchId::Nu6_3, 0, 0u32.into(), None, None, None, None)
            .unwrap()
            .freeze()
            .unwrap();

    assert_eq!(tx.auth_commitment(), expected.finalize());
}

#[cfg(test)]
#[test]
fn v6_empty_orchard_txid_uses_v6_orchard_personalization() {
    fn empty_hash(personal: &[u8; 16]) -> Blake2bHash {
        Params::new().hash_length(32).personal(personal).hash(&[])
    }

    let tx_data =
        TransactionData::from_parts_v6(BranchId::Nu6_3, 0, 0u32.into(), None, None, None, None)
            .unwrap();
    let txid_parts = tx_data.digest(TxIdDigester);
    let tx = tx_data.freeze().unwrap();

    assert!(txid_parts.orchard_digest.is_none());
    assert!(txid_parts.ironwood_digest.is_none());

    let mut personal = [0; 16];
    personal[..12].copy_from_slice(b"ZcashTxHash_");
    personal[12..].copy_from_slice(&u32::from(BranchId::Nu6_3).to_le_bytes());

    let mut expected = Params::new().hash_length(32).personal(&personal).to_state();
    expected.update(txid_parts.header_digest.as_bytes());
    expected.update(empty_hash(b"ZTxIdTranspaHash").as_bytes());
    expected.update(empty_hash(b"ZTxIdSaplingHash").as_bytes());
    expected.update(empty_hash(b"ZTxIdOrchardH_v6").as_bytes());
    expected.update(empty_hash(b"ZTxIdIronwd_H_v6").as_bytes());

    let expected = expected.finalize();
    assert_eq!(&tx.txid().as_ref()[..], expected.as_bytes());
}

#[cfg(test)]
#[test]
fn v6_branch_reconstruction_preserves_ironwood_bundle() {
    use proptest::test_runner::TestRunner;

    let mut runner = TestRunner::default();
    let ironwood_bundle = test_ironwood_bundle(&mut runner);
    let tx = TransactionData::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(ironwood_bundle),
    )
    .unwrap()
    .freeze()
    .unwrap();

    let original_txid = tx.txid();
    let mut tx_bytes = vec![];
    tx.write(&mut tx_bytes).unwrap();

    let tx_data = Transaction::read(&tx_bytes[..], BranchId::Sprout)
        .unwrap()
        .into_data();

    let legacy_rebuilt = TransactionData::from_parts(
        tx_data.version(),
        tx_data.consensus_branch_id(),
        tx_data.lock_time(),
        tx_data.expiry_height(),
        tx_data.transparent_bundle().cloned(),
        tx_data.sprout_bundle().cloned(),
        tx_data.sapling_bundle().cloned(),
        tx_data.orchard_bundle().cloned(),
    )
    .freeze()
    .unwrap();
    assert!(legacy_rebuilt.ironwood_bundle().is_none());
    assert_ne!(legacy_rebuilt.txid(), original_txid);

    let rebuilt = TransactionData::from_parts_v6(
        tx_data.consensus_branch_id(),
        tx_data.lock_time(),
        tx_data.expiry_height(),
        tx_data.transparent_bundle().cloned(),
        tx_data.sapling_bundle().cloned(),
        tx_data.orchard_bundle().cloned(),
        tx_data.ironwood_bundle().cloned(),
    )
    .unwrap()
    .freeze()
    .unwrap();

    assert!(rebuilt.ironwood_bundle().is_some());
    assert_eq!(rebuilt.txid(), original_txid);
}

#[cfg(test)]
fn test_anchor(byte: u8) -> orchard::Anchor {
    let mut bytes = [0u8; 32];
    bytes[0] = byte;
    orchard::Anchor::from_bytes(bytes).unwrap()
}

#[cfg(test)]
fn test_orchard_bundle(
    runner: &mut proptest::test_runner::TestRunner,
) -> orchard::Bundle<orchard::bundle::Authorized, ZatBalance> {
    use proptest::strategy::ValueTree;

    let bundle = crate::transaction::components::orchard::testing::arb_bundle(1)
        .new_tree(runner)
        .unwrap()
        .current();
    crate::transaction::components::orchard::testing::rebuild_with_version(
        bundle,
        orchard::bundle::BundleVersion::orchard_v3(),
    )
}

#[cfg(test)]
fn test_ironwood_bundle(
    runner: &mut proptest::test_runner::TestRunner,
) -> orchard::Bundle<orchard::bundle::Authorized, ZatBalance> {
    use proptest::strategy::ValueTree;

    let bundle = crate::transaction::components::orchard::testing::arb_bundle(1)
        .new_tree(runner)
        .unwrap()
        .current();
    crate::transaction::components::orchard::testing::rebuild_with_version(
        bundle,
        orchard::bundle::BundleVersion::ironwood_v3(),
    )
}

#[cfg(test)]
fn bundle_with_anchor(
    bundle: &orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
    anchor: orchard::Anchor,
) -> orchard::Bundle<orchard::bundle::Authorized, ZatBalance> {
    orchard::Bundle::try_from_parts(
        bundle.actions().clone(),
        *bundle.flags(),
        *bundle.value_balance(),
        anchor,
        bundle.authorization().clone(),
        bundle.bundle_version(),
    )
    .unwrap()
}

#[cfg(test)]
fn test_sapling_anchor(byte: u8) -> bls12_381::Scalar {
    bls12_381::Scalar::from(u64::from(byte))
}

#[cfg(test)]
fn test_sapling_bundle(
    runner: &mut proptest::test_runner::TestRunner,
) -> sapling::Bundle<sapling::bundle::Authorized, ZatBalance> {
    use proptest::strategy::ValueTree;

    let bundle_strategy =
        crate::transaction::components::sapling::testing::arb_bundle_for_version(TxVersion::V6);

    for _ in 0..100 {
        if let Some(bundle) = bundle_strategy.new_tree(runner).unwrap().current()
            && !bundle.shielded_spends().is_empty()
        {
            return bundle;
        }
    }

    panic!("Sapling bundle strategy should generate a bundle with spends");
}

#[cfg(test)]
fn test_sapling_output_only_bundle(
    runner: &mut proptest::test_runner::TestRunner,
) -> sapling::Bundle<sapling::bundle::Authorized, ZatBalance> {
    use proptest::strategy::ValueTree;

    let bundle_strategy =
        crate::transaction::components::sapling::testing::arb_bundle_for_version(TxVersion::V6);

    for _ in 0..1000 {
        if let Some(bundle) = bundle_strategy.new_tree(runner).unwrap().current()
            && bundle.shielded_spends().is_empty()
            && !bundle.shielded_outputs().is_empty()
        {
            return bundle;
        }
    }

    panic!("Sapling bundle strategy should generate an output-only bundle");
}

#[cfg(test)]
fn sapling_bundle_with_anchor(
    bundle: &sapling::Bundle<sapling::bundle::Authorized, ZatBalance>,
    anchor: bls12_381::Scalar,
) -> sapling::Bundle<sapling::bundle::Authorized, ZatBalance> {
    let spends = bundle
        .shielded_spends()
        .iter()
        .map(|spend| {
            sapling::bundle::SpendDescription::from_parts(
                spend.cv().clone(),
                anchor,
                *spend.nullifier(),
                *spend.rk(),
                *spend.zkproof(),
                *spend.spend_auth_sig(),
            )
        })
        .collect();

    sapling::Bundle::from_parts(
        spends,
        bundle.shielded_outputs().to_vec(),
        *bundle.value_balance(),
        *bundle.authorization(),
    )
    .expect("test bundle has Sapling spends")
}

#[cfg(test)]
fn tx_bytes(tx: &Transaction) -> Vec<u8> {
    let mut encoded = Vec::new();
    tx.write(&mut encoded).unwrap();
    encoded
}

#[cfg(test)]
fn v5_tx_with_orchard_bundle(
    orchard_bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> Transaction {
    TransactionData::<crate::transaction::Authorized>::from_parts(
        TxVersion::V5,
        BranchId::Nu5,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(orchard_bundle),
    )
    .freeze()
    .unwrap()
}

#[cfg(test)]
fn v5_tx_data_with_orchard_bundle(
    orchard_bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> TransactionData<TestUnauthorized> {
    TransactionData::from_parts(
        TxVersion::V5,
        BranchId::Nu5,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(orchard_bundle),
    )
}

#[cfg(test)]
fn v5_tx_with_sapling_bundle(
    sapling_bundle: sapling::Bundle<sapling::bundle::Authorized, ZatBalance>,
) -> Transaction {
    TransactionData::<crate::transaction::Authorized>::from_parts(
        TxVersion::V5,
        BranchId::Nu5,
        0,
        1u32.into(),
        None,
        None,
        Some(sapling_bundle),
        None,
    )
    .freeze()
    .unwrap()
}

#[cfg(test)]
fn v5_tx_data_with_sapling_bundle(
    sapling_bundle: sapling::Bundle<sapling::bundle::Authorized, ZatBalance>,
) -> TransactionData<TestUnauthorized> {
    TransactionData::from_parts(
        TxVersion::V5,
        BranchId::Nu5,
        0,
        1u32.into(),
        None,
        None,
        Some(sapling_bundle),
        None,
    )
}

/// Clears the cross-address flag on an Orchard bundle (preserving spends/outputs)
/// so it is representable in a v6 Orchard slot ([`orchard::bundle::BundleVersion::orchard_v3`],
/// which forbids cross-address transfers; cross-address is Ironwood-only).
#[cfg(test)]
fn disable_cross_address(
    bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> orchard::Bundle<orchard::bundle::Authorized, ZatBalance> {
    let byte = u8::from(bundle.flags().spends_enabled())
        | (u8::from(bundle.flags().outputs_enabled()) << 1);
    let flags =
        orchard::bundle::Flags::from_byte(byte, orchard::bundle::BundleVersion::orchard_v3())
            .unwrap();
    orchard::Bundle::try_from_parts(
        bundle.actions().clone(),
        flags,
        *bundle.value_balance(),
        *bundle.anchor(),
        bundle.authorization().clone(),
        orchard::bundle::BundleVersion::orchard_v3(),
    )
    .unwrap()
}

#[cfg(test)]
fn v6_tx_with_orchard_bundle(
    orchard_bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> Transaction {
    TransactionData::<crate::transaction::Authorized>::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        Some(disable_cross_address(orchard_bundle)),
        None,
    )
    .unwrap()
    .freeze()
    .unwrap()
}

#[cfg(test)]
fn v6_tx_with_sapling_bundle(
    sapling_bundle: sapling::Bundle<sapling::bundle::Authorized, ZatBalance>,
) -> Transaction {
    TransactionData::<crate::transaction::Authorized>::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        Some(sapling_bundle),
        None,
        None,
    )
    .unwrap()
    .freeze()
    .unwrap()
}

#[cfg(test)]
fn v6_tx_data_with_sapling_bundle(
    sapling_bundle: sapling::Bundle<sapling::bundle::Authorized, ZatBalance>,
) -> TransactionData<TestUnauthorized> {
    TransactionData::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        Some(sapling_bundle),
        None,
        None,
    )
    .unwrap()
}

#[cfg(test)]
fn v6_tx_data_with_orchard_bundle(
    orchard_bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> TransactionData<TestUnauthorized> {
    TransactionData::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        Some(disable_cross_address(orchard_bundle)),
        None,
    )
    .unwrap()
}

#[cfg(test)]
fn v6_tx_with_ironwood_bundle(
    ironwood_bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> Transaction {
    TransactionData::<crate::transaction::Authorized>::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(ironwood_bundle),
    )
    .unwrap()
    .freeze()
    .unwrap()
}

#[cfg(test)]
fn v6_tx_data_with_ironwood_bundle(
    ironwood_bundle: orchard::Bundle<orchard::bundle::Authorized, ZatBalance>,
) -> TransactionData<TestUnauthorized> {
    TransactionData::from_parts_v6(
        BranchId::Nu6_3,
        0,
        1u32.into(),
        None,
        None,
        None,
        Some(ironwood_bundle),
    )
    .unwrap()
}

#[cfg(test)]
fn v5_shielded_sighash(tx_data: &TransactionData<TestUnauthorized>) -> Blake2bHash {
    let txid_parts = tx_data.digest(TxIdDigester);
    v5_signature_hash(tx_data, &SignableInput::Shielded, &txid_parts)
}

#[cfg(test)]
fn v6_shielded_sighash(tx_data: &TransactionData<TestUnauthorized>) -> Blake2bHash {
    let txid_parts = tx_data.digest(TxIdDigester);
    v6_signature_hash(tx_data, &SignableInput::Shielded, &txid_parts)
}

#[cfg(test)]
#[test]
fn v6_orchard_anchor_changes_auth_commitment_not_txid_or_sighash() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_orchard_bundle(&mut runner);

    let bundle_a = bundle_with_anchor(&bundle, test_anchor(1));
    let bundle_b = bundle_with_anchor(&bundle, test_anchor(2));
    let tx_data_a = v6_tx_data_with_orchard_bundle(bundle_a.clone());
    let tx_data_b = v6_tx_data_with_orchard_bundle(bundle_b.clone());
    let tx_a = v6_tx_with_orchard_bundle(bundle_a);
    let tx_b = v6_tx_with_orchard_bundle(bundle_b);

    assert_ne!(tx_bytes(&tx_a), tx_bytes(&tx_b));
    assert_eq!(tx_a.txid(), tx_b.txid());
    assert_eq!(
        v6_shielded_sighash(&tx_data_a),
        v6_shielded_sighash(&tx_data_b)
    );
    assert_ne!(tx_a.auth_commitment(), tx_b.auth_commitment());
}

#[cfg(test)]
#[test]
fn v6_ironwood_anchor_changes_auth_commitment_not_txid_or_sighash() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_ironwood_bundle(&mut runner);

    let bundle_a = bundle_with_anchor(&bundle, test_anchor(1));
    let bundle_b = bundle_with_anchor(&bundle, test_anchor(2));
    let tx_data_a = v6_tx_data_with_ironwood_bundle(bundle_a.clone());
    let tx_data_b = v6_tx_data_with_ironwood_bundle(bundle_b.clone());
    let tx_a = v6_tx_with_ironwood_bundle(bundle_a);
    let tx_b = v6_tx_with_ironwood_bundle(bundle_b);

    assert_ne!(tx_bytes(&tx_a), tx_bytes(&tx_b));
    assert_eq!(tx_a.txid(), tx_b.txid());
    assert_eq!(
        v6_shielded_sighash(&tx_data_a),
        v6_shielded_sighash(&tx_data_b)
    );
    assert_ne!(tx_a.auth_commitment(), tx_b.auth_commitment());
}

#[cfg(test)]
#[test]
fn v5_orchard_anchor_still_changes_txid_and_sighash() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_orchard_bundle(&mut runner);

    let bundle_a = bundle_with_anchor(&bundle, test_anchor(1));
    let bundle_b = bundle_with_anchor(&bundle, test_anchor(2));
    let tx_data_a = v5_tx_data_with_orchard_bundle(bundle_a.clone());
    let tx_data_b = v5_tx_data_with_orchard_bundle(bundle_b.clone());
    let tx_a = v5_tx_with_orchard_bundle(bundle_a);
    let tx_b = v5_tx_with_orchard_bundle(bundle_b);

    assert_ne!(tx_a.txid(), tx_b.txid());
    assert_ne!(
        v5_shielded_sighash(&tx_data_a),
        v5_shielded_sighash(&tx_data_b)
    );
    assert_eq!(tx_a.auth_commitment(), tx_b.auth_commitment());
}

#[cfg(test)]
#[test]
fn v6_sapling_anchor_changes_auth_commitment_not_txid_or_sighash() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_sapling_bundle(&mut runner);

    let bundle_a = sapling_bundle_with_anchor(&bundle, test_sapling_anchor(1));
    let bundle_b = sapling_bundle_with_anchor(&bundle, test_sapling_anchor(2));
    let tx_data_a = v6_tx_data_with_sapling_bundle(bundle_a.clone());
    let tx_data_b = v6_tx_data_with_sapling_bundle(bundle_b.clone());
    let tx_a = v6_tx_with_sapling_bundle(bundle_a);
    let tx_b = v6_tx_with_sapling_bundle(bundle_b);

    assert_ne!(tx_bytes(&tx_a), tx_bytes(&tx_b));
    assert_eq!(tx_a.txid(), tx_b.txid());
    assert_eq!(
        v6_shielded_sighash(&tx_data_a),
        v6_shielded_sighash(&tx_data_b)
    );
    assert_ne!(tx_a.auth_commitment(), tx_b.auth_commitment());
}

#[cfg(test)]
#[test]
fn v5_sapling_anchor_still_changes_txid_and_sighash() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_sapling_bundle(&mut runner);

    let bundle_a = sapling_bundle_with_anchor(&bundle, test_sapling_anchor(1));
    let bundle_b = sapling_bundle_with_anchor(&bundle, test_sapling_anchor(2));
    let tx_data_a = v5_tx_data_with_sapling_bundle(bundle_a.clone());
    let tx_data_b = v5_tx_data_with_sapling_bundle(bundle_b.clone());
    let tx_a = v5_tx_with_sapling_bundle(bundle_a);
    let tx_b = v5_tx_with_sapling_bundle(bundle_b);

    assert_ne!(tx_a.txid(), tx_b.txid());
    assert_ne!(
        v5_shielded_sighash(&tx_data_a),
        v5_shielded_sighash(&tx_data_b)
    );
    assert_eq!(tx_a.auth_commitment(), tx_b.auth_commitment());
}

#[cfg(test)]
#[test]
fn v6_sapling_spends_digest_uses_v6_noncompact_domain_without_anchor() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_sapling_bundle(&mut runner);

    let mut h = Params::new()
        .hash_length(32)
        .personal(b"ZTxIdSSpendsHash")
        .to_state();
    let mut ch = Params::new()
        .hash_length(32)
        .personal(b"ZTxIdSSpendCHash")
        .to_state();
    let mut nh = Params::new()
        .hash_length(32)
        .personal(b"ZTxIdSSpendNH_v6")
        .to_state();

    for spend in bundle.shielded_spends() {
        ch.update(spend.nullifier().as_ref());
        nh.update(&spend.cv().to_bytes());
        nh.update(&<[u8; 32]>::from(*spend.rk()));
    }

    h.update(ch.finalize().as_bytes());
    h.update(nh.finalize().as_bytes());

    assert_eq!(
        hash_sapling_spends(TxVersion::V6, bundle.shielded_spends()),
        h.finalize()
    );

    let bundle_a = sapling_bundle_with_anchor(&bundle, test_sapling_anchor(1));
    let bundle_b = sapling_bundle_with_anchor(&bundle, test_sapling_anchor(2));
    assert_eq!(
        hash_sapling_spends(TxVersion::V6, bundle_a.shielded_spends()),
        hash_sapling_spends(TxVersion::V6, bundle_b.shielded_spends())
    );
}

#[cfg(test)]
#[test]
fn v6_sapling_auth_digest_uses_v6_domain_and_appends_anchor() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_sapling_bundle(&mut runner);

    let mut h = Params::new()
        .hash_length(32)
        .personal(b"ZTxAuthSapliH_v6")
        .to_state();
    for spend in bundle.shielded_spends() {
        h.update(spend.zkproof());
    }
    for spend in bundle.shielded_spends() {
        h.update(&<[u8; 64]>::from(*spend.spend_auth_sig()));
    }
    for output in bundle.shielded_outputs() {
        h.update(output.zkproof());
    }
    h.update(&<[u8; 64]>::from(bundle.authorization().binding_sig));
    h.update(bundle.shielded_spends()[0].anchor().to_repr().as_ref());

    let actual = TransactionDigest::<crate::transaction::Authorized>::digest_sapling(
        &BlockTxCommitmentDigester,
        TxVersion::V6,
        Some(&bundle),
    );

    assert_eq!(actual, Some(h.finalize()));
}

#[cfg(test)]
#[test]
fn v6_sapling_output_only_auth_digest_uses_v6_domain_without_anchor() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let bundle = test_sapling_output_only_bundle(&mut runner);

    let mut h = Params::new()
        .hash_length(32)
        .personal(b"ZTxAuthSapliH_v6")
        .to_state();
    for output in bundle.shielded_outputs() {
        h.update(output.zkproof());
    }
    h.update(&<[u8; 64]>::from(bundle.authorization().binding_sig));

    let actual = TransactionDigest::<crate::transaction::Authorized>::digest_sapling(
        &BlockTxCommitmentDigester,
        TxVersion::V6,
        Some(&bundle),
    );

    assert_eq!(actual, Some(h.finalize()));
}

#[cfg(test)]
#[test]
fn v6_orchard_non_anchor_bundle_data_still_changes_txid_and_sighash() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let anchor = test_anchor(1);

    let bundle_a = bundle_with_anchor(&test_orchard_bundle(&mut runner), anchor);
    let bundle_b = bundle_with_anchor(&test_orchard_bundle(&mut runner), anchor);
    let tx_data_a = v6_tx_data_with_orchard_bundle(bundle_a.clone());
    let tx_data_b = v6_tx_data_with_orchard_bundle(bundle_b.clone());
    let tx_a = v6_tx_with_orchard_bundle(bundle_a);
    let tx_b = v6_tx_with_orchard_bundle(bundle_b);

    assert_ne!(tx_a.txid(), tx_b.txid());
    assert_ne!(
        v6_shielded_sighash(&tx_data_a),
        v6_shielded_sighash(&tx_data_b)
    );
    assert_ne!(tx_a.auth_commitment(), tx_b.auth_commitment());
}

/// The v6 format writes an Orchard or Ironwood bundle only under its NU6.3 bundle version.
/// Decoding refuses a non-empty bundle under a consensus branch before NU6.3, so every v6
/// transaction that decodes also encodes.
///
/// The test patches the consensus branch of each transaction to every branch. A v6
/// transaction without an Orchard-protocol bundle decodes under every branch, a v5
/// transaction with an Orchard bundle under every branch from NU5, and a v7 transaction
/// with Orchard and Ironwood bundles under NU8 alone. Each transaction that decodes
/// encodes to the bytes it was decoded from.
#[cfg(test)]
#[test]
fn v6_shielded_bundle_under_a_branch_before_nu6_3_is_refused_at_decode() {
    use zcash_protocol::consensus::OrchardProtocolRevision;

    let mut runner = proptest::test_runner::TestRunner::default();
    let orchard = disable_cross_address(test_orchard_bundle(&mut runner));
    let ironwood = test_ironwood_bundle(&mut runner);
    let v6 = |orchard, ironwood| {
        TransactionData::<crate::transaction::Authorized>::from_parts_v6(
            BranchId::Nu6_3,
            0,
            1u32.into(),
            None,
            None,
            orchard,
            ironwood,
        )
        .unwrap()
        .freeze()
        .unwrap()
    };
    let v7 = TransactionData::<crate::transaction::Authorized>::from_parts_v7(
        BranchId::Nu8,
        0,
        1u32.into(),
        None,
        None,
        Some(orchard.clone()),
        Some(ironwood.clone()),
        Default::default(),
    )
    .unwrap()
    .freeze()
    .unwrap();
    // The branches under which each transaction decodes.
    fn from_nu5(branch: BranchId) -> bool {
        branch.orchard_protocol_revision().is_some()
    }
    fn from_nu6_3(branch: BranchId) -> bool {
        branch.orchard_protocol_revision() == Some(OrchardProtocolRevision::V3)
    }
    fn always(_: BranchId) -> bool {
        true
    }
    fn from_nu8(branch: BranchId) -> bool {
        matches!(branch, BranchId::Nu8 | BranchId::Nu9)
    }
    let cases = [
        (
            "v6 Orchard",
            v6(Some(orchard.clone()), None),
            from_nu6_3 as fn(BranchId) -> bool,
        ),
        ("v6 Ironwood", v6(None, Some(ironwood.clone())), from_nu6_3),
        (
            "v6 Orchard and Ironwood",
            v6(Some(orchard.clone()), Some(ironwood)),
            from_nu6_3,
        ),
        ("v6 without either", v6(None, None), always),
        ("v5 Orchard", v5_tx_with_orchard_bundle(orchard), from_nu5),
        ("v7 Orchard and Ironwood", v7, from_nu8),
    ];
    for (name, tx, decodes) in cases {
        let bytes = tx_bytes(&tx);
        // The consensus branch ID follows the 4-byte header and the version group ID.
        for branch in [
            BranchId::Sprout,
            BranchId::Overwinter,
            BranchId::Sapling,
            BranchId::Blossom,
            BranchId::Heartwood,
            BranchId::Canopy,
            BranchId::Nu5,
            BranchId::Nu6,
            BranchId::Nu6_1,
            BranchId::Nu6_2,
            BranchId::Nu6_3,
            BranchId::Nu7,
            BranchId::Nu8,
            BranchId::Nu9,
        ] {
            let mut patched = bytes.clone();
            patched[8..12].copy_from_slice(&u32::from(branch).to_le_bytes());
            match Transaction::read(&patched[..], branch) {
                Ok(decoded) => {
                    let mut encoded = Vec::new();
                    let written = decoded.write(&mut encoded);
                    assert!(
                        decodes(branch),
                        "decoded a {name} transaction under {branch:?}, and encoding it gives \
                         {written:?}"
                    );
                    written.unwrap();
                    assert_eq!(encoded, patched, "{name} under {branch:?}");
                }
                Err(e) => {
                    assert!(
                        !decodes(branch),
                        "refused a {name} transaction under {branch:?}: {e}"
                    );
                    assert_eq!(e.kind(), corez::io::ErrorKind::InvalidData);
                }
            }
        }
    }
}

#[cfg(test)]
fn check_roundtrip(tx: Transaction) -> Result<(), TestCaseError> {
    let mut txn_bytes = vec![];
    tx.write(&mut txn_bytes).unwrap();
    let txo = Transaction::read(&txn_bytes[..], tx.consensus_branch_id()).unwrap();

    prop_assert_eq!(tx.v7_fields(), txo.v7_fields());
    prop_assert_eq!(
        tx.ironwood_bundle().and_then(|b| b.opaque_payloads()),
        txo.ironwood_bundle().and_then(|b| b.opaque_payloads())
    );
    // The v5 generator may give spends different anchors even though the wire format
    // encodes one shared anchor. From v6 onward the anchor is authorizing data.
    if matches!(tx.version, TxVersion::V6 | TxVersion::V7) {
        prop_assert_eq!(tx.txid(), txo.txid());
        prop_assert_eq!(tx.auth_commitment(), txo.auth_commitment());
        let mut rewritten = vec![];
        txo.write(&mut rewritten).unwrap();
        prop_assert_eq!(&txn_bytes, &rewritten);
    }
    // The envelope digests decode each payload on its own, and reach the digest functions
    // the typed digesters use from those payloads, so they must agree.
    if tx.version == TxVersion::V7 {
        if let Some(bundle) = tx.sapling_bundle() {
            let decoded = txo.sapling_bundle().unwrap();
            prop_assert!(
                bundle
                    .shielded_spends()
                    .iter()
                    .map(|s| s.anchor())
                    .eq(decoded.shielded_spends().iter().map(|s| s.anchor()))
            );
        }
        let envelope = super::v7::Envelope::read(&txn_bytes[..]).unwrap();
        prop_assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
        prop_assert_eq!(
            envelope.auth_digest(|_| None).unwrap(),
            tx.auth_commitment()
        );
    }

    prop_assert_eq!(tx.version, txo.version);
    prop_assert_eq!(tx.lock_time, txo.lock_time);
    prop_assert_eq!(
        tx.transparent_bundle.as_ref(),
        txo.transparent_bundle.as_ref()
    );
    prop_assert_eq!(tx.sapling_value_balance(), txo.sapling_value_balance());
    prop_assert_eq!(
        tx.orchard_bundle.as_ref().map(|v| *v.value_balance()),
        txo.orchard_bundle.as_ref().map(|v| *v.value_balance())
    );
    #[cfg(test)]
    prop_assert_eq!(
        tx.ironwood_bundle.as_ref().map(|v| *v.value_balance()),
        txo.ironwood_bundle.as_ref().map(|v| *v.value_balance())
    );
    Ok(())
}

proptest! {
    #[test]
    #[cfg(all(feature = "expensive-tests", not(feature = "no-expensive-tests")))]
    fn tx_serialization_roundtrip_sprout(tx in arb_tx(BranchId::Sprout)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #[test]
    #[cfg(all(feature = "expensive-tests", not(feature = "no-expensive-tests")))]
    fn tx_serialization_roundtrip_overwinter(tx in arb_tx(BranchId::Overwinter)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #[test]
    #[cfg(all(feature = "expensive-tests", not(feature = "no-expensive-tests")))]
    fn tx_serialization_roundtrip_sapling(tx in arb_tx(BranchId::Sapling)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #[test]
    #[cfg(all(feature = "expensive-tests", not(feature = "no-expensive-tests")))]
    fn tx_serialization_roundtrip_blossom(tx in arb_tx(BranchId::Blossom)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #[test]
    #[cfg(all(feature = "expensive-tests", not(feature = "no-expensive-tests")))]
    fn tx_serialization_roundtrip_heartwood(tx in arb_tx(BranchId::Heartwood)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(10))]
    #[test]
    fn tx_serialization_roundtrip_nu8(tx in arb_tx(BranchId::Nu8)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(10))]
    #[test]
    fn tx_serialization_roundtrip_canopy(tx in arb_tx(BranchId::Canopy)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(10))]
    #[test]
    fn tx_serialization_roundtrip_nu5(tx in arb_tx(BranchId::Nu5)) {
        check_roundtrip(tx)?;
    }
}

#[cfg(test)]
proptest! {
    #![proptest_config(ProptestConfig::with_cases(10))]
    #[test]
    fn tx_serialization_roundtrip_nu6_3(tx in arb_tx(BranchId::Nu6_3)) {
        check_roundtrip(tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(10))]
    /// NU9 transactions include v7 Ironwood bundles with opaque payloads.
    #[test]
    fn tx_serialization_roundtrip_nu9(tx in arb_tx(BranchId::Nu9)) {
        check_roundtrip(tx)?;
    }

    /// Every case here has an Ironwood bundle with opaque payloads, so the opaque payload variant
    /// is covered however rarely the general strategy produces it.
    #[test]
    fn tx_serialization_roundtrip_nu9_opaque_payloads(
        tx in arb_tx(BranchId::Nu9).prop_filter(
            "an Ironwood bundle with opaque payloads",
            |tx| tx.ironwood_bundle().is_some_and(|b| b.opaque_payloads().is_some()),
        )
    ) {
        check_roundtrip(tx)?;
    }
}

#[cfg(test)]
proptest! {
    #![proptest_config(ProptestConfig::with_cases(10))]
    #[test]
    fn tx_serialization_roundtrip_nu7(tx in arb_tx(BranchId::Nu7)) {
        check_roundtrip(tx)?;
    }
}

#[test]
fn zip_0143() {
    for tv in self::data::zip_0143::make_test_vectors() {
        let tx = Transaction::read(&tv.tx[..], tv.consensus_branch_id).unwrap();
        let signable_input = match tv.transparent_input {
            Some(n) => SignableInput::Transparent(
                ::transparent::sighash::SignableInput::from_parts(
                    tx.transparent_bundle().unwrap(),
                    SighashType::parse(tv.hash_type as u8).unwrap(),
                    n as usize,
                    &tv.script_code,
                    &tv.script_code,
                    Zatoshis::from_nonnegative_i64(tv.amount).unwrap(),
                )
                .unwrap(),
            ),
            _ => SignableInput::Shielded,
        };

        assert_eq!(
            v4_signature_hash(tx.deref(), &signable_input).as_ref(),
            tv.sighash
        );
    }
}

#[test]
fn zip_0243() {
    for tv in self::data::zip_0243::make_test_vectors() {
        let tx = Transaction::read(&tv.tx[..], tv.consensus_branch_id).unwrap();
        let signable_input = match tv.transparent_input {
            Some(n) => SignableInput::Transparent(
                ::transparent::sighash::SignableInput::from_parts(
                    tx.transparent_bundle().unwrap(),
                    SighashType::parse(tv.hash_type as u8).unwrap(),
                    n as usize,
                    &tv.script_code,
                    &tv.script_code,
                    Zatoshis::from_nonnegative_i64(tv.amount).unwrap(),
                )
                .unwrap(),
            ),
            _ => SignableInput::Shielded,
        };

        assert_eq!(
            v4_signature_hash(tx.deref(), &signable_input).as_ref(),
            tv.sighash
        );
    }
}

#[cfg(test)]
#[derive(Debug)]
struct TestTransparentAuth {
    input_amounts: Vec<Zatoshis>,
    input_scriptpubkeys: Vec<Script>,
}

#[cfg(test)]
impl transparent::Authorization for TestTransparentAuth {
    type ScriptSig = Script;
}

#[cfg(test)]
impl TransparentAuthorizingContext for TestTransparentAuth {
    fn input_amounts(&self) -> Vec<Zatoshis> {
        self.input_amounts.clone()
    }

    fn input_scriptpubkeys(&self) -> Vec<Script> {
        self.input_scriptpubkeys.clone()
    }
}

#[cfg(test)]
struct TestUnauthorized;

#[cfg(test)]
impl Authorization for TestUnauthorized {
    type TransparentAuth = TestTransparentAuth;
    type SaplingAuth = sapling::bundle::Authorized;
    type OrchardAuth = orchard::bundle::Authorized;
}

#[test]
fn zip_0244() {
    fn to_test_txdata(
        tv: &self::data::zip_0244::TestVector,
    ) -> (TransactionData<TestUnauthorized>, TxDigests<Blake2bHash>) {
        let tx = Transaction::read(&tv.tx[..], BranchId::Nu5).unwrap();

        assert_eq!(tx.txid.as_ref(), &tv.txid);
        assert_eq!(tx.auth_commitment().as_ref(), &tv.auth_digest);

        let txdata = tx.deref();

        let input_amounts = tv
            .amounts
            .iter()
            .map(|amount| Zatoshis::from_nonnegative_i64(*amount).unwrap())
            .collect();
        let input_scriptpubkeys = tv
            .script_pubkeys
            .iter()
            .cloned()
            .map(script::Code)
            .map(Script)
            .collect();

        let test_bundle = txdata
            .transparent_bundle
            .as_ref()
            .map(|b| transparent::Bundle {
                // we have to do this map/clone to make the types line up, since the
                // Authorization::ScriptSig type is bound to transparent::Authorized, and we need
                // it to be bound to TestTransparentAuth.
                vin: b
                    .vin
                    .iter()
                    .map(|vin| {
                        TxIn::from_parts(
                            vin.prevout().clone(),
                            vin.script_sig().clone(),
                            vin.sequence(),
                        )
                    })
                    .collect(),
                vout: b.vout.clone(),
                authorization: TestTransparentAuth {
                    input_amounts,
                    input_scriptpubkeys,
                },
            });

        let tdata = TransactionData::from_parts(
            txdata.version(),
            txdata.consensus_branch_id(),
            txdata.lock_time(),
            txdata.expiry_height(),
            test_bundle,
            txdata.sprout_bundle().cloned(),
            txdata.sapling_bundle().cloned(),
            txdata.orchard_bundle().cloned(),
        );
        (tdata, txdata.digest(TxIdDigester))
    }

    for tv in self::data::zip_0244::make_test_vectors() {
        let (txdata, txid_parts) = to_test_txdata(&tv);

        if let Some(index) = tv.transparent_input {
            // nIn is a u32, but to actually use it we need a usize.
            let index = index as usize;
            let bundle = txdata.transparent_bundle().unwrap();
            let value = bundle.authorization.input_amounts[index];
            let script_pubkey = &bundle.authorization.input_scriptpubkeys[index];
            let signable_input = |hash_type| {
                SignableInput::Transparent(
                    ::transparent::sighash::SignableInput::from_parts(
                        bundle,
                        hash_type,
                        index,
                        script_pubkey,
                        script_pubkey,
                        value,
                    )
                    .unwrap(),
                )
            };

            assert_eq!(
                v5_signature_hash(&txdata, &signable_input(SighashType::ALL), &txid_parts).as_ref(),
                &tv.sighash_all.unwrap()
            );

            assert_eq!(
                v5_signature_hash(&txdata, &signable_input(SighashType::NONE), &txid_parts)
                    .as_ref(),
                &tv.sighash_none.unwrap()
            );

            if index < bundle.vout.len() {
                assert_eq!(
                    v5_signature_hash(&txdata, &signable_input(SighashType::SINGLE), &txid_parts)
                        .as_ref(),
                    &tv.sighash_single.unwrap()
                );
            } else {
                assert_eq!(tv.sighash_single, None);
            }

            assert_eq!(
                v5_signature_hash(
                    &txdata,
                    &signable_input(SighashType::ALL_ANYONECANPAY),
                    &txid_parts,
                )
                .as_ref(),
                &tv.sighash_all_anyone.unwrap()
            );

            assert_eq!(
                v5_signature_hash(
                    &txdata,
                    &signable_input(SighashType::NONE_ANYONECANPAY),
                    &txid_parts,
                )
                .as_ref(),
                &tv.sighash_none_anyone.unwrap()
            );

            if index < bundle.vout.len() {
                assert_eq!(
                    v5_signature_hash(
                        &txdata,
                        &signable_input(SighashType::SINGLE_ANYONECANPAY),
                        &txid_parts,
                    )
                    .as_ref(),
                    &tv.sighash_single_anyone.unwrap()
                );
            } else {
                assert_eq!(tv.sighash_single_anyone, None);
            }
        };

        assert_eq!(
            v5_signature_hash(&txdata, &SignableInput::Shielded, &txid_parts).as_ref(),
            tv.sighash_shielded
        );
    }
}

/// Replaces the single occurrence of `old` in `data` with `new`.
#[cfg(test)]
fn replace_once(data: &[u8], old: &[u8; 32], new: &[u8; 32]) -> Vec<u8> {
    let positions = data
        .windows(32)
        .enumerate()
        .filter(|(_, w)| w == old)
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    assert_eq!(positions.len(), 1, "the 32 bytes occur exactly once");
    let mut out = data.to_vec();
    out[positions[0]..positions[0] + 32].copy_from_slice(new);
    out
}

/// A Sapling `cv` that is not a valid, non-small-order point no longer fails to parse.
/// Parsing keeps the bytes, and verification rejects them, without panicking anywhere.
#[test]
fn invalid_sapling_value_commitments_parse_and_fail_verification() {
    use bellman::groth16::Proof;
    use sapling::{
        BatchValidator, SaplingVerificationContext, circuit::pinned_verifying_keys,
        value::CommitmentSum,
    };

    use crate::transaction::sighash_v4::v4_signature_hash;

    let (spend_vk, output_vk) = pinned_verifying_keys();
    let spend_pvk = spend_vk.prepare();
    let output_pvk = output_vk.prepare();

    // Reads a Canopy transaction and checks it round-trips, returning it and its sighash.
    let read = |data: &[u8]| {
        let tx = Transaction::read(data, BranchId::Canopy).unwrap();
        let mut encoded = Vec::with_capacity(data.len());
        tx.write(&mut encoded).unwrap();
        assert_eq!(data, &encoded[..]);
        let sighash: [u8; 32] = v4_signature_hash(tx.deref(), &SignableInput::Shielded)
            .as_ref()
            .try_into()
            .unwrap();
        (tx, sighash)
    };
    // Runs every Sapling check reachable for the bundle: the batch validator, the single
    // verifier for each spend and output, and `try_sum` over all the commitments.
    let verify = |tx: &Transaction, sighash: [u8; 32]| {
        let bundle = tx.sapling_bundle().unwrap();

        let mut batch = BatchValidator::new();
        let batch_ok = batch.check_bundle(bundle.clone(), sighash)
            && batch.validate(spend_vk, output_vk, rand::rng());

        let mut ctx = SaplingVerificationContext::new();
        let spends_ok = bundle
            .shielded_spends()
            .iter()
            .map(|spend| {
                ctx.check_spend(
                    spend.cv(),
                    *spend.anchor(),
                    &spend.nullifier().0,
                    *spend.rk(),
                    &sighash,
                    *spend.spend_auth_sig(),
                    Proof::read(&spend.zkproof()[..]).unwrap(),
                    &spend_pvk,
                )
            })
            .collect::<Vec<_>>();
        let outputs_ok = bundle
            .shielded_outputs()
            .iter()
            .map(|output| {
                ctx.check_output(
                    output.cv(),
                    *output.cmu(),
                    jubjub::AffinePoint::from_bytes(output.ephemeral_key().0)
                        .unwrap()
                        .into(),
                    Proof::read(&output.zkproof()[..]).unwrap(),
                    &output_pvk,
                )
            })
            .collect::<Vec<_>>();

        let cvs = bundle
            .shielded_spends()
            .iter()
            .map(|spend| spend.cv())
            .chain(bundle.shielded_outputs().iter().map(|output| output.cv()));
        let sum_ok = CommitmentSum::try_sum(cvs).is_some();

        (batch_ok, spends_ok, outputs_ok, sum_ok)
    };

    let data = &hex::decode(self::data::sapling_spend_output::TX_HEX.concat()).unwrap()[..];
    let (tx, sighash) = read(data);
    assert_eq!(
        format!("{}", tx.txid()),
        self::data::sapling_spend_output::TXID
    );
    let bundle = tx.sapling_bundle().unwrap();
    assert!(!bundle.shielded_spends().is_empty());
    assert!(!bundle.shielded_outputs().is_empty());

    // The unmodified transaction passes every check, so a failure below is the `cv`'s.
    let (batch_ok, spends_ok, outputs_ok, sum_ok) = verify(&tx, sighash);
    assert!(batch_ok);
    assert!(spends_ok.iter().all(|ok| *ok));
    assert!(outputs_ok.iter().all(|ok| *ok));
    assert!(sum_ok);

    // The identity, which is of small order, and bytes that decode to no curve point.
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let mut off_curve = [0u8; 32];
    off_curve[0] = 2;
    assert!(bool::from(
        jubjub::AffinePoint::from_bytes(off_curve).is_none()
    ));

    let spend_cv = bundle.shielded_spends()[0].cv().to_bytes();
    let output_cv = bundle.shielded_outputs()[0].cv().to_bytes();
    for bad in [identity, off_curve] {
        // A bad spend `cv`.
        let (tx, sighash) = read(&replace_once(data, &spend_cv, &bad));
        assert_eq!(
            tx.sapling_bundle().unwrap().shielded_spends()[0]
                .cv()
                .to_bytes(),
            bad
        );
        let (batch_ok, spends_ok, _, sum_ok) = verify(&tx, sighash);
        assert!(!batch_ok);
        assert!(!spends_ok[0]);
        assert!(!sum_ok);

        // A bad output `cv`.
        let (tx, sighash) = read(&replace_once(data, &output_cv, &bad));
        assert_eq!(
            tx.sapling_bundle().unwrap().shielded_outputs()[0]
                .cv()
                .to_bytes(),
            bad
        );
        let (batch_ok, _, outputs_ok, sum_ok) = verify(&tx, sighash);
        assert!(!batch_ok);
        assert!(!outputs_ok[0]);
        assert!(!sum_ok);
    }
}

#[test]
fn wallet_branches_preserve_the_wire_id_without_relaxing_normal_reads() {
    use super::TransactionBranch;

    for version in [TxVersion::V5, TxVersion::V6] {
        let tx = TransactionData::from_parts(
            version,
            BranchId::Nu8,
            0,
            25.into(),
            None,
            None,
            None,
            None,
        )
        .freeze()
        .unwrap();
        let mut wire = Vec::new();
        tx.write(&mut wire).unwrap();
        let known = Transaction::read_for_branch(&wire[..], BranchId::Nu8.into()).unwrap();
        assert_eq!(known.txid(), tx.txid());
        assert_eq!(known.auth_commitment(), tx.auth_commitment());
        let future = TransactionBranch::compatible_nu8(0x12345678).unwrap();
        assert!(Transaction::read_for_branch(&wire[..], future).is_err());
        wire[8..12].copy_from_slice(&future.raw().to_le_bytes());
        assert!(Transaction::read(&wire[..], BranchId::Nu8).is_err());
        let parsed = Transaction::read_for_branch(&wire[..], future).unwrap();
        let built = TransactionData::from_parts_on_branch(
            version,
            future,
            0,
            25.into(),
            None,
            None,
            None,
            None,
        )
        .unwrap()
        .freeze()
        .unwrap();
        assert_eq!(built.txid(), parsed.txid());
        assert_eq!(built.auth_commitment(), parsed.auth_commitment());
        let mut built_bytes = Vec::new();
        built.write(&mut built_bytes).unwrap();
        assert_eq!(built_bytes, wire);
        assert_eq!(parsed.transaction_branch(), future);
        assert_ne!(parsed.txid(), tx.txid());
        assert_ne!(parsed.auth_commitment(), tx.auth_commitment());
        let mut encoded = Vec::new();
        parsed.write(&mut encoded).unwrap();
        assert_eq!(encoded, wire);
    }
}

#[test]
fn wallet_branches_require_a_supported_transaction_version() {
    let future = super::TransactionBranch::compatible_nu8(0x12345678).unwrap();
    for (version, branch) in [
        (TxVersion::V4, future),
        (TxVersion::V7, future),
        (TxVersion::V5, BranchId::Canopy.into()),
        (TxVersion::V6, BranchId::Nu5.into()),
    ] {
        assert!(
            TransactionData::<super::Authorized>::from_parts_on_branch(
                version,
                branch,
                0,
                25.into(),
                None,
                None,
                None,
                None,
            )
            .is_none()
        );
    }
}
