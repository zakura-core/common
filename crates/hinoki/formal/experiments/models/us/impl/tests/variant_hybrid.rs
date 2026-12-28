
/// Hybrid build: the unsalted leaf is BLAKE2s-256[HinokiB1](u64_le(position)
/// || 24 zero bytes || row), and differs from the salted leaf of the same
/// bytes and from the leaf of the same row at any other position tried.
fn us_variant_checks(row: &[F], _salt: &Seed, input: &[u8]) {
    for position in [0usize, 1, 2, 255, 256, 65_535, 65_536, (1 << 18) - 1, 1 << 18, usize::MAX >> 1] {
        let mut bytes = (position as u64).to_le_bytes().to_vec();
        bytes.extend_from_slice(&[0u8; 24]);
        bytes.extend_from_slice(&input[32..]);
        assert_eq!(bytes.len(), 32 + 16 * row.len());
        let leaf = hash_bound_leaf(row, position);
        assert_eq!(leaf, digest(b"HinokiB1", &bytes));
        assert_eq!(position_tag(position)[..], bytes[..32]);
        assert_ne!(leaf, hash_salted_leaf(row, &position_tag(position)));
        assert_ne!(leaf, hash_bound_leaf(row, position ^ 1));
        assert_ne!(leaf, hash_bound_leaf(row, position ^ (1 << 17)));
    }
}

/// (c) A committer that hashes each row with the tag of ANOTHER position:
/// the verifier recomputes the leaf with the queried position, so no opened
/// row is accepted at a position other than the one hashed with it.
#[test]
fn us_bound_leaf_rejects_a_row_at_another_position() {
    let mut state = 11u64;
    let n = 64usize;
    let lanes = 16usize;
    let rows: Vec<Vec<F>> = (0..n)
        .map(|_| (0..lanes).map(|_| F::from_bits(u128::from(rnd(&mut state)))).collect())
        .collect();
    // cheating tree: the leaf at position p commits to rows[p] tagged p ^ 1
    let leaves: Vec<Hash> = (0..n).map(|p| hash_bound_leaf(&rows[p], p ^ 1)).collect();
    let levels = tree(&leaves);
    let root = levels.last().unwrap()[0];
    let mut accepted = 0;
    for p in 0..n {
        let siblings = open(&levels, &[p]);
        // the verifier's leaf for the opened row rows[p] at queried position p
        accepted += usize::from(verify(root, n, &[p], &[hash_bound_leaf(&rows[p], p)], &siblings));
        // ... and for the row the neighbour's tag belongs to
        accepted += usize::from(verify(root, n, &[p], &[hash_bound_leaf(&rows[p ^ 1], p)], &siblings));
        // control: the committed leaf itself does verify
        assert!(verify(root, n, &[p], &[leaves[p]], &siblings));
    }
    eprintln!("USATT bound leaf at another position: accepted={accepted} of {}", 2 * n);
    assert_eq!(accepted, 0);
}
