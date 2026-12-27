use zcash_transaction_wire::TransactionView;

#[test]
fn standalone_recovery_preserves_every_position() {
    for (count, data, id) in [
        (
            2,
            &include_bytes!("fixtures/v7/recovery-2.bin")[..],
            "b40767079704b207931e37f009a4657ffc695d6bd45f8d0e46d5b5e4a8249f2e",
        ),
        (
            5,
            &include_bytes!("fixtures/v7/recovery-5.bin")[..],
            "596e02340c4d838ffd4f8691ddf76e02af120682cb2437cd4d749abe6f23e037",
        ),
    ] {
        assert!(TransactionView::parse_exact(data).is_err());
        let (tx, rest) = TransactionView::parse_prefix_with_recovery(data).unwrap();
        assert!(rest.is_empty());
        assert!(tx.has_shielded_components());
        assert_eq!(hex::encode(tx.txid()), id);
        let bundle = tx.v7().unwrap().recovery().unwrap();
        assert_eq!(bundle.pairs.len(), count);
        assert_eq!(bundle.anchor, &[7; 32]);
        for (i, pair) in bundle.pairs.iter().enumerate() {
            let b = 10 * i as u8;
            assert_eq!(pair.nullifier, &[b + 1; 32]);
            assert_eq!(pair.cmx, &[b + 2; 32]);
            assert_eq!(pair.ephemeral_key, &[b + 3; 32]);
            assert_eq!(pair.enc_ciphertext, &[b + 4; 580]);
            assert_eq!(pair.out_ciphertext, &[b + 5; 80]);
            assert_eq!(pair.payload, &[b + 6; 1600]);
        }
        for index in [18, 39, data.len() - 5, 43, 29] {
            let mut changed = data.to_vec();
            changed[index] ^= 3;
            assert!(TransactionView::parse_prefix_with_recovery(&changed).is_err());
        }
    }
}
