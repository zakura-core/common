import pathlib,sys
B=pathlib.Path('b/crates/hinoki/src')
def rep(path, old, new, count=1):
    p=B/path; s=p.read_text()
    assert s.count(old)==count, (path, old[:60], s.count(old))
    p.write_text(s.replace(old,new))
C='pcs/commitment.rs'
rep(C, '''    /// Hash each coset as it is encoded. Keep the message and salt seed so
    /// sampled rows can be regenerated after the root is bound.
    pub(super) fn commit_salted(self, message: &[F], seed: Seed) -> Oracle {''',
'''    /// Hash each coset as it is encoded. Keep the message and salt seed so
    /// sampled rows can be regenerated after the root is bound. Without a
    /// seed each leaf binds its position in place of a salt.
    pub(super) fn commit_salted(self, message: &[F], seed: Option<Seed>) -> Oracle {''')
rep(C, '''            let mut stream = crate::suite::salts(&seed);
            stream.set_position((first_row * size_of::<Seed>()) as u64);
            stream.fill(salts.as_flattened_mut());
            hash_salted_leaves(block, salts, self.lanes(), leaves);
        };''',
'''            fill_leaf_tags(&seed, first_row, salts);
            hash_salted_leaves(block, salts, self.lanes(), seed.is_some(), leaves);
        };''')
rep(C, '''    fn commit_salted_roots(self, message: &[F], seed: Seed) -> Oracle {''',
       '''    fn commit_salted_roots(self, message: &[F], seed: Option<Seed>) -> Oracle {''')
rep(C, '''const SALTED_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiA1";
''', '''const SALTED_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiA1";
// Leaves that bind their position carry no salt and use their own domain.
const BOUND_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiB1";
''')
rep(C, '''static SALTED_LEAF_HASHER: LazyLock<blake2s_simd::State> =
    LazyLock::new(|| tree_domain(SALTED_LEAF_PERSONAL));
''', '''static SALTED_LEAF_HASHER: LazyLock<blake2s_simd::State> =
    LazyLock::new(|| tree_domain(SALTED_LEAF_PERSONAL));
static BOUND_LEAF_HASHER: LazyLock<blake2s_simd::State> =
    LazyLock::new(|| tree_domain(BOUND_LEAF_PERSONAL));

/// The 32 bytes hashed before the row at `position` of a tree without salts.
fn position_tag(position: usize) -> Seed {
    let mut tag = [0; size_of::<Seed>()];
    tag[..size_of::<u64>()].copy_from_slice(&(position as u64).to_le_bytes());
    tag
}

/// Fill the 32 bytes hashed before each row from `first_row` on: its secret
/// salt, or without a seed its position.
fn fill_leaf_tags(seed: &Option<Seed>, first_row: usize, tags: &mut [Seed]) {
    match seed {
        Some(seed) => {
            let mut stream = crate::suite::salts(seed);
            stream.set_position((first_row * size_of::<Seed>()) as u64);
            stream.fill(tags.as_flattened_mut());
        }
        None => {
            for (i, tag) in tags.iter_mut().enumerate() {
                *tag = position_tag(first_row + i);
            }
        }
    }
}
''')
rep(C, '''fn hash_salted_leaves(codeword: &[F], salts: &[Seed], lanes: usize, leaves: &mut [Hash]) {''',
'''fn hash_salted_leaves(
    codeword: &[F],
    salts: &[Seed],
    lanes: usize,
    salted: bool,
    leaves: &mut [Hash],
) {''')
rep(C, '''                return hash_salted_leaves_batched::<8, { padded_leaf_bytes(8) }>(
                    codeword, salts, leaves,
                );''', '''                return hash_salted_leaves_batched::<8, { padded_leaf_bytes(8) }>(
                    codeword, salts, salted, leaves,
                );''')
rep(C, '''                return hash_salted_leaves_batched::<16, { padded_leaf_bytes(16) }>(
                    codeword, salts, leaves,
                );''', '''                return hash_salted_leaves_batched::<16, { padded_leaf_bytes(16) }>(
                    codeword, salts, salted, leaves,
                );''')
rep(C, '''        .for_each(|((row, salt), leaf)| *leaf = hash_salted_leaf(row, salt));
}''', '''        .for_each(|((row, salt), leaf)| *leaf = hash_tagged_leaf(row, salt, salted));
}''')
rep(C, '''    codeword: &[F],
    salts: &[Seed],
    leaves: &mut [Hash],
) {
    let (rows, row_tail)''', '''    codeword: &[F],
    salts: &[Seed],
    salted: bool,
    leaves: &mut [Hash],
) {
    let personal = if salted {
        SALTED_LEAF_PERSONAL
    } else {
        BOUND_LEAF_PERSONAL
    };
    let (rows, row_tail)''')
rep(C, '''                size_of::<Seed>() + LANES * size_of::<F>(),
                SALTED_LEAF_PERSONAL,
                out,''', '''                size_of::<Seed>() + LANES * size_of::<F>(),
                personal,
                out,''')
rep(C, '''    for ((leaf, row), salt) in leaf_tail.iter_mut().zip(row_tail).zip(salt_tail) {
        *leaf = hash_salted_leaf(row, salt);
    }''', '''    for ((leaf, row), salt) in leaf_tail.iter_mut().zip(row_tail).zip(salt_tail) {
        *leaf = hash_tagged_leaf(row, salt, salted);
    }''')
rep(C, '''pub(super) fn hash_salted_leaf(row: &[F], salt: &Seed) -> Hash {
    let mut hash = SALTED_LEAF_HASHER.clone();
    hash.update(salt);
    hash_row(hash, row)
}''', '''pub(super) fn hash_salted_leaf(row: &[F], salt: &Seed) -> Hash {
    hash_tagged_leaf(row, salt, true)
}

/// The leaf of a tree without salts: the row's position, then the row.
pub(super) fn hash_bound_leaf(row: &[F], position: usize) -> Hash {
    hash_tagged_leaf(row, &position_tag(position), false)
}

fn hash_tagged_leaf(row: &[F], tag: &Seed, salted: bool) -> Hash {
    let mut hash = if salted {
        SALTED_LEAF_HASHER.clone()
    } else {
        BOUND_LEAF_HASHER.clone()
    };
    hash.update(tag);
    hash_row(hash, row)
}''')
rep(C, '''    Salted {
        message: Vec<F>,
        seed: Seed,
    },
}''', '''    Salted {
        message: Vec<F>,
        seed: Option<Seed>,
    },
}''')
rep(C, '''    let mut salts = vec![[0; size_of::<Seed>()]; rows_per_coset];
    let mut stream = crate::suite::salts(seed);
    stream.set_position((first_row * size_of::<Seed>()) as u64);
    stream.fill(salts.as_flattened_mut());
    let mut leaves = vec![[0; size_of::<Hash>()]; rows_per_coset];
    hash_salted_leaves(&block, &salts, code.lanes(), &mut leaves);''',
'''    let mut salts = vec![[0; size_of::<Seed>()]; rows_per_coset];
    fill_leaf_tags(seed, first_row, &mut salts);
    let mut leaves = vec![[0; size_of::<Hash>()]; rows_per_coset];
    hash_salted_leaves(&block, &salts, code.lanes(), seed.is_some(), &mut leaves);''')
rep(C, '''        let seed = match &self.source {
            RowSource::Salted { seed, .. } => seed,
            #[cfg(test)]
            RowSource::Encoded(_) => unreachable!("salted commitment"),
        };
        let mut stream = crate::suite::salts(seed);''', '''        let seed = match &self.source {
            RowSource::Salted {
                seed: Some(seed), ..
            } => seed,
            _ => unreachable!("salted commitment"),
        };
        let mut stream = crate::suite::salts(seed);''')
# tests in commitment.rs
rep(C, '''                hash_salted_leaves(&codeword, &salts, lanes, &mut actual);
                assert_eq!(actual, expected);
            }''', '''                hash_salted_leaves(&codeword, &salts, lanes, true, &mut actual);
                assert_eq!(actual, expected);
                // Without salts the same batches hash position tags.
                let tags: Vec<_> = (0..count).map(position_tag).collect();
                let expected: Vec<_> = codeword
                    .chunks_exact(lanes)
                    .enumerate()
                    .map(|(position, row)| hash_bound_leaf(row, position))
                    .collect();
                hash_salted_leaves(&codeword, &tags, lanes, false, &mut actual);
                assert_eq!(actual, expected);
                if count > 0 {
                    assert_ne!(expected[0], hash_salted_leaf(&codeword[..lanes], &tags[0]));
                }
            }''')
rep(C, '''            hash_salted_leaves(&fields, &salts, lanes, &mut actual);''', '''            hash_salted_leaves(&fields, &salts, lanes, true, &mut actual);''')
rep(C, '''                let streamed = code.commit_salted(&message, seed);''', '''                let streamed = code.commit_salted(&message, Some(seed));''')
M='pcs/beep/mod.rs'
rep(M, '''// The transcript frame binds both the masked and compact profile flags.
const COMPACT_MASK_FLAGS: u8 = 0b1100_0000;''', '''// The transcript frame binds both the masked and compact profile flags, and
// the flag for a first tree whose leaves bind positions and carry no salts.
const COMPACT_MASK_FLAGS: u8 = 0b1110_0000;''')
rep(M, '''        // Each queried row carries a salt. Only the multiproof sibling
        // count depends on the transcript and is checked exactly in verify.''', '''        // Each queried row after the first tree carries a salt. Only the
        // multiproof sibling count depends on the transcript and is checked
        // exactly in verify.''')
rep(M, '''            fixed += security.queries * size_of::<Seed>();''', '''            if level > 0 {
                fixed += security.queries * size_of::<Seed>();
            }''')
rep(M, '''pub(super) fn commit(params: Code, message: &[F]) -> Option<Oracle> {
    Some(params.commit_salted(message, random_seed()?))
}''', '''/// Commit to `message`. Only a tree after the first salts its leaves.
pub(super) fn commit(params: Code, message: &[F], salted: bool) -> Option<Oracle> {
    let seed = if salted { Some(random_seed()?) } else { None };
    Some(params.commit_salted(message, seed))
}''')
rep(M, '''                Some(state) => Some(commit(new_params, &state.message)?),''', '''                Some(state) => Some(commit(new_params, &state.message, true)?),''')
rep(M, '''        let salts = transcript.framed_bytes(indices.len(), || {
            witness.as_ref().unwrap().oracle().salts(&indices)
        })?;
        let leaf_hashes: Vec<_> = opened
            .chunks_exact(width)
            .zip(&salts)
            .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
            .collect();''', '''        // The first tree's leaves bind their positions and carry no salts.
        let leaf_hashes: Vec<_> = if level == 0 {
            opened
                .chunks_exact(width)
                .zip(&indices)
                .map(|(row, &position)| commitment::hash_bound_leaf(row, position))
                .collect()
        } else {
            let salts = transcript.framed_bytes(indices.len(), || {
                witness.as_ref().unwrap().oracle().salts(&indices)
            })?;
            opened
                .chunks_exact(width)
                .zip(&salts)
                .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
                .collect()
        };''')
rep(M, '''        assert_eq!(default.frame(), [0xcf, 18, 4, 6, 3, 8]);
        assert_eq!(smaller.frame(), [0xcf, 18, 4, 0x76, 3, 0x38]);''', '''        assert_eq!(default.frame(), [0xef, 18, 4, 6, 3, 8]);
        assert_eq!(smaller.frame(), [0xef, 18, 4, 0x76, 3, 0x38]);''')
rep(M, '''        // The opening carries 1,134 fields, 18 nonces, one new root and
        // 65 salts. The two trees need 15..=434 and 12..=312 siblings.
        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 65 * 32;''', '''        // The opening carries 1,134 fields, 18 nonces, one new root and
        // the 28 salts of the second tree. The two trees need 15..=434 and
        // 12..=312 siblings.
        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 28 * 32;''')
rep('pcs/mod.rs', '''        let oracle = beep::commit(policy.initial_params(), &message)?;''', '''        let oracle = beep::commit(policy.initial_params(), &message, false)?;''')
