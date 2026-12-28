//! US-IMPL: the Merkle multiproof verifier and the hash domains, on their own.
use super::*;

fn rnd(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn tree(leaves: &[Hash]) -> Vec<Vec<Hash>> {
    let mut levels = vec![leaves.to_vec()];
    while levels.last().unwrap().len() > 1 {
        levels.push(hash_parents(levels.last().unwrap()));
    }
    levels
}

fn open(levels: &[Vec<Hash>], positions: &[usize]) -> Vec<Hash> {
    let mut siblings = Vec::new();
    walk(positions, levels.len() - 1, |level, position, paired| {
        if !paired {
            siblings.push(levels[level][position ^ 1]);
        }
    });
    siblings
}

/// Every nonempty set of positions of every tree with 2, 4, 8 and 16 leaves:
/// the honest multiproof verifies; changing any one opened leaf, any one
/// sibling, the sibling count, or the claimed position set is rejected. So no
/// queried position is skipped, whichever positions coincide in a subtree.
#[test]
fn us_multiproof_exhaustive() {
    let mut state = 7u64;
    let (mut sets, mut accepted_bad, mut bad) = (0u64, 0u64, 0u64);
    for height in 1..=4usize {
        let n = 1usize << height;
        let leaves: Vec<Hash> = (0..n)
            .map(|_| {
                let mut h = [0u8; 32];
                for c in h.chunks_mut(8) {
                    c.copy_from_slice(&rnd(&mut state).to_le_bytes());
                }
                h
            })
            .collect();
        let levels = tree(&leaves);
        let root = levels.last().unwrap()[0];
        for mask in 1u32..(1 << n) {
            let positions: Vec<usize> = (0..n).filter(|i| mask >> i & 1 == 1).collect();
            let hashes: Vec<Hash> = positions.iter().map(|&p| leaves[p]).collect();
            let siblings = open(&levels, &positions);
            assert_eq!(siblings.len(), sibling_count(&positions, n));
            let (lo, hi) = sibling_bounds(positions.len(), n);
            assert!((lo..=hi).contains(&siblings.len()) || n == 2);
            assert!(verify(root, n, &positions, &hashes, &siblings));
            sets += 1;
            let mut reject = |ok: bool| {
                bad += 1;
                accepted_bad += u64::from(ok);
            };
            for j in 0..hashes.len() {
                let mut h = hashes.clone();
                h[j][(j * 5) % 32] ^= 1 << (j % 8);
                reject(verify(root, n, &positions, &h, &siblings));
                // another leaf of the tree presented at this position
                let other = leaves[(positions[j] + 1) % n];
                let mut h = hashes.clone();
                h[j] = other;
                reject(verify(root, n, &positions, &h, &siblings));
            }
            for j in 0..siblings.len() {
                let mut s = siblings.clone();
                s[j][(j * 3) % 32] ^= 0x80 >> (j % 8);
                reject(verify(root, n, &positions, &hashes, &s));
            }
            if !siblings.is_empty() {
                reject(verify(root, n, &positions, &hashes, &siblings[1..]));
                reject(verify(root, n, &positions, &hashes, &siblings[..siblings.len() - 1]));
            }
            let mut s = siblings.clone();
            s.push(root);
            reject(verify(root, n, &positions, &hashes, &s));
            // the same hashes claimed at another position set of the same size
            let shifted: Vec<usize> = positions.iter().map(|&p| (p + 1) % n).collect();
            let mut sorted = shifted.clone();
            sorted.sort_unstable();
            if sorted != positions {
                reject(verify(root, n, &sorted, &hashes, &open(&levels, &sorted)));
                reject(verify(root, n, &sorted, &hashes, &siblings));
            }
            // duplicate, unsorted and out-of-range positions
            if positions.len() >= 2 {
                let mut p = positions.clone();
                p[1] = p[0];
                reject(verify(root, n, &p, &hashes, &siblings));
                let mut p = positions.clone();
                p.swap(0, 1);
                let mut h = hashes.clone();
                h.swap(0, 1);
                reject(verify(root, n, &p, &h, &siblings));
            }
            let mut p = positions.clone();
            *p.last_mut().unwrap() += n;
            reject(verify(root, n, &p, &hashes, &siblings));
            // a tree of another height
            reject(verify(root, 2 * n, &positions, &hashes, &siblings));
            if n > 2 && *positions.last().unwrap() < n / 2 {
                reject(verify(root, n / 2, &positions, &hashes, &siblings));
            }
        }
        // An internal node presented as a leaf one level up: a proof for the
        // tree of half the height against the same root.
        if height >= 2 {
            for p in 0..n / 2 {
                let positions = [p];
                let hashes = [levels[1][p]];
                let siblings = open(&levels[1..], &positions);
                // It verifies against a tree declared to have n/2 leaves ...
                assert!(verify(root, n / 2, &positions, &hashes, &siblings));
                // ... and never against the n leaves the verifier's parameters fix.
                bad += 1;
                accepted_bad += u64::from(verify(root, n, &positions, &hashes, &siblings));
            }
        }
    }
    eprintln!("USATT multiproof exhaustive: position sets={sets} bad inputs={bad} accepted bad={accepted_bad}");
    assert_eq!(accepted_bad, 0);
}

/// Random larger trees with dense position sets (many paired leaves).
#[test]
fn us_multiproof_random() {
    let mut state = 99u64;
    let (mut bad, mut accepted_bad, mut pairs) = (0u64, 0u64, 0u64);
    for round in 0..400 {
        let height = 5 + round % 8;
        let n = 1usize << height;
        let leaves: Vec<Hash> = (0..n)
            .map(|_| {
                let mut h = [0u8; 32];
                h[..8].copy_from_slice(&rnd(&mut state).to_le_bytes());
                h
            })
            .collect();
        let levels = tree(&leaves);
        let root = levels.last().unwrap()[0];
        let count = 1 + rnd(&mut state) as usize % (n / 2);
        let mut set = alloc::collections::BTreeSet::new();
        while set.len() < count {
            let p = rnd(&mut state) as usize % n;
            set.insert(p);
            if rnd(&mut state) % 3 == 0 {
                set.insert(p ^ 1);
            }
        }
        let positions: Vec<usize> = set.into_iter().collect();
        pairs += positions.windows(2).filter(|w| w[0] ^ 1 == w[1] && w[0] & 1 == 0).count() as u64;
        let hashes: Vec<Hash> = positions.iter().map(|&p| leaves[p]).collect();
        let siblings = open(&levels, &positions);
        assert!(verify(root, n, &positions, &hashes, &siblings));
        for j in 0..hashes.len() {
            let mut h = hashes.clone();
            h[j][31] ^= 1;
            bad += 1;
            accepted_bad += u64::from(verify(root, n, &positions, &h, &siblings));
        }
        for j in 0..siblings.len() {
            let mut s = siblings.clone();
            s[j][0] ^= 1;
            bad += 1;
            accepted_bad += u64::from(verify(root, n, &positions, &hashes, &s));
        }
    }
    eprintln!("USATT multiproof random: bad inputs={bad} accepted bad={accepted_bad} leaf pairs={pairs}");
    assert_eq!(accepted_bad, 0);
}

fn digest(personal: &[u8; 8], input: &[u8]) -> Hash {
    *blake2s_simd::Params::new().personal(personal).hash(input).as_array()
}

/// What each tree hash is, as bytes: checked against plain BLAKE2s-256 with
/// the personalisation and the input written out here.
#[test]
fn us_hash_inputs_and_domains() {
    let mut state = 5u64;
    for lanes in [8usize, 16] {
        let row: Vec<F> = (0..lanes)
            .map(|_| F::from_bits(u128::from(rnd(&mut state)) | (u128::from(rnd(&mut state)) << 64)))
            .collect();
        let mut salt = [0u8; 32];
        for c in salt.chunks_mut(8) {
            c.copy_from_slice(&rnd(&mut state).to_le_bytes());
        }
        let mut input = salt.to_vec();
        for f in &row {
            input.extend_from_slice(&f.to_bytes());
        }
        assert_eq!(input.len(), 32 + 16 * lanes);
        // salted leaf = BLAKE2s-256[HinokiA1](salt || row), no length prefix, no position
        assert_eq!(hash_salted_leaf(&row, &salt), digest(b"HinokiA1", &input));
        // node = BLAKE2s-256[HinokiN1](left || right)
        let left = digest(b"x.......", b"l");
        let right = digest(b"x.......", b"r");
        let mut pair = left.to_vec();
        pair.extend_from_slice(&right);
        assert_eq!(hash_node(&left, &right), digest(b"HinokiN1", &pair));
        // The three personalisations and the transcript's give four distinct
        // digests of the same bytes, for a 64-byte and a leaf-sized input.
        for bytes in [&pair[..], &input[..]] {
            let all = [
                digest(b"HinokiN1", bytes),
                digest(b"HinokiA1", bytes),
                digest(b"HinokiB1", bytes),
                digest(b"HinokiS1", bytes),
                digest(b"HinokiL1", bytes),
                *blake2s_simd::blake2s(bytes).as_array(),
            ];
            for i in 0..all.len() {
                for j in 0..i {
                    assert_ne!(all[i], all[j]);
                }
            }
        }
        us_variant_checks(&row, &salt, &input);
    }
    eprintln!("USATT hash inputs: salted leaf, node and domain checks passed (lanes 8 and 16)");
}
