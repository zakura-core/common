//! Byte-oriented reference using the full BLAKE2 digests before truncation.
use super::{ADDRESS, BYTES, DIGEST, HEIGHT, LOWER, POSITION, ROOTS, TREE, TREES};

pub(super) fn root(input: &[u8]) -> [u8; BYTES] {
    let (seed, rest) = input.split_at(BYTES);
    let (digest, proof) = rest.split_at(DIGEST);
    let read = |offset: usize, n: usize| {
        (offset..offset + n).fold(0u32, |a, i| {
            a * 2 + u32::from(digest[i / 8] >> (7 - i % 8) & 1)
        })
    };
    let position = read(TREES * HEIGHT, POSITION);
    let hash = |kind: u8, height: u32, index: u32, data: &[u8]| -> [u8; BYTES] {
        let mut address = [0u8; ADDRESS];
        address[1..9].copy_from_slice(&u64::from(position >> LOWER).to_be_bytes());
        address[9] = kind;
        address[10..14].copy_from_slice(&(position % (1 << LOWER)).to_be_bytes());
        address[14..18].copy_from_slice(&height.to_be_bytes());
        address[18..].copy_from_slice(&index.to_be_bytes());
        if kind == TREE {
            let mut block = [0u8; 64];
            block[..BYTES].copy_from_slice(seed);
            let result = blake2s_simd::State::new()
                .update(&block)
                .update(&address)
                .update(data)
                .finalize();
            result.as_bytes()[..BYTES].try_into().unwrap()
        } else {
            let mut block = [0u8; 128];
            block[..BYTES].copy_from_slice(seed);
            let result = blake2b_simd::State::new()
                .update(&block)
                .update(&address)
                .update(data)
                .finalize();
            result.as_bytes()[..BYTES].try_into().unwrap()
        }
    };
    let mut roots = Vec::new();
    for (tree, path) in proof.chunks_exact((HEIGHT + 1) * BYTES).enumerate() {
        let mut index = ((tree as u32) << HEIGHT) + read(tree * HEIGHT, HEIGHT);
        let mut node = hash(TREE, 0, index, &path[..BYTES]);
        for (level, sibling) in path[BYTES..].chunks_exact(BYTES).enumerate() {
            let mut pair = [node.as_slice(), sibling];
            if index & 1 != 0 {
                pair.reverse();
            }
            index >>= 1;
            node = hash(TREE, level as u32 + 1, index, &pair.concat());
        }
        roots.extend(node);
    }
    hash(ROOTS, 0, 0, &roots)
}
