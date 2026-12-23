//! Byte-oriented reference using the full BLAKE2 digests before truncation.
use super::{
    BYTES, CHAIN, CHAINS, HEIGHTS, LIST, LOWER, Layout, PARENT, POSITION, ROOTS, STEPS, TREE,
};

type Node = [u8; BYTES];

/// The seeded hashes of one layout and the position every address names.
struct Hashes<'a> {
    layout: &'a Layout,
    seed: &'a [u8],
    position: u32,
}

impl Hashes<'_> {
    fn address(&self, layer: u8, kind: u8, leaf: u32, height: u32, index: u32) -> Vec<u8> {
        let tree = if layer == 0 {
            self.position >> LOWER
        } else {
            0
        };
        let mut address = Vec::new();
        if self.layout.address == 22 {
            address.push(layer);
            address.extend(u64::from(tree).to_be_bytes());
            address.push(kind);
            address.extend(leaf.to_be_bytes());
            address.extend(height.to_be_bytes());
        } else {
            address.push(kind << 4 | layer);
            address.extend((tree as u16).to_be_bytes());
            address.extend((leaf as u16).to_be_bytes());
            address.push(height as u8);
        }
        address.extend(index.to_be_bytes());
        assert_eq!(address.len(), self.layout.address);
        address
    }

    /// The leaf field of addresses below the given layer's one-time key.
    fn leaf(&self, layer: u8) -> u32 {
        if layer == 0 {
            self.position % (1 << LOWER)
        } else {
            self.position >> LOWER
        }
    }

    fn short(&self, address: &[u8], data: &[u8]) -> Node {
        let mut block = [0u8; 64];
        block[..BYTES].copy_from_slice(self.seed);
        let result = blake2s_simd::State::new()
            .update(&block)
            .update(address)
            .update(data)
            .finalize();
        result.as_bytes()[..BYTES].try_into().unwrap()
    }

    fn list(&self, address: &[u8], data: &[u8]) -> Node {
        if self.layout.short_lists {
            return self.short(address, data);
        }
        let mut block = [0u8; 128];
        block[..BYTES].copy_from_slice(self.seed);
        let result = blake2b_simd::State::new()
            .update(&block)
            .update(address)
            .update(data)
            .finalize();
        result.as_bytes()[..BYTES].try_into().unwrap()
    }

    /// Folds a two-child path whose parents are addressed by `parent(height, index)`.
    fn path(
        &self,
        mut node: Node,
        mut index: u32,
        siblings: &[u8],
        parent: impl Fn(u32, u32) -> Vec<u8>,
    ) -> Node {
        for (level, sibling) in siblings.chunks_exact(BYTES).enumerate() {
            let mut pair = [node.as_slice(), sibling];
            if index & 1 != 0 {
                pair.reverse();
            }
            index >>= 1;
            node = self.short(&parent(level as u32 + 1, index), &pair.concat());
        }
        node
    }

    fn forest_root(&self, tree: u32, mut place: u32, opening: &[u8]) -> Node {
        let l = self.layout;
        let leaf = self.leaf(0);
        let (secret, siblings) = opening.split_at(BYTES);
        if l.children == 2 {
            let index = (tree << l.leaf_bits) + place;
            let node = self.short(&self.address(0, TREE, leaf, 0, index), secret);
            return self.path(node, index, siblings, |height, index| {
                self.address(0, TREE, leaf, height, index)
            });
        }
        let numbered = |place: u32| (tree << 12) + place;
        let mut node = self.short(&self.address(0, TREE, leaf, 0, numbered(place)), secret);
        for (level, others) in siblings.chunks_exact(2 * BYTES).enumerate() {
            let mut group = vec![&others[..BYTES], &others[BYTES..]];
            group.insert((place % 3) as usize, &node);
            place /= 3;
            let address = self.address(0, TREE, leaf, level as u32 + 1, numbered(place));
            node = self.short(&address, &group.concat());
        }
        assert_eq!(place, 0);
        node
    }
}

pub(super) fn root(layout: &Layout, input: &[u8]) -> Node {
    let (seed, rest) = input.split_at(BYTES);
    let (digest, rest) = rest.split_at(layout.digest_bytes());
    let (proof, mut rest) = rest.split_at(layout.trees * layout.opening_bytes());
    let read = |offset: usize, n: usize| {
        (offset..offset + n).fold(0u32, |a, i| {
            a * 2 + u32::from(digest[i / 8] >> (7 - i % 8) & 1)
        })
    };
    let hashes = Hashes {
        layout,
        seed,
        position: read(layout.trees * layout.leaf_bits, POSITION),
    };
    let mut roots = Vec::new();
    for (tree, opening) in proof.chunks_exact(layout.opening_bytes()).enumerate() {
        let place = read(tree * layout.leaf_bits, layout.leaf_bits);
        roots.extend(hashes.forest_root(tree as u32, place, opening));
    }
    let mut node = hashes.list(&hashes.address(0, ROOTS, hashes.leaf(0), 0, 0), &roots);
    for layer in 0..2u8 {
        let leaf = hashes.leaf(layer);
        let (values, tail) = rest.split_at(STEPS * BYTES);
        let (chains, tail) = tail.split_at(STEPS);
        let (direct, tail) = tail.split_at((CHAINS - STEPS) * BYTES);
        let (siblings, tail) = tail.split_at(HEIGHTS[layer as usize] * BYTES);
        rest = tail;
        let mut ends = Vec::new();
        for (value, chain) in values.chunks_exact(BYTES).zip(chains) {
            let address = hashes.address(layer, CHAIN, leaf, u32::from(*chain), 0);
            ends.extend(hashes.short(&address, value));
        }
        ends.extend_from_slice(direct);
        let key = hashes.list(&hashes.address(layer, LIST, leaf, 0, 0), &ends);
        let start: Node = std::array::from_fn(|i| key[i] ^ node[i]);
        node = hashes.path(start, leaf, siblings, |height, index| {
            hashes.address(layer, PARENT, 0, height, index)
        });
    }
    assert!(rest.is_empty());
    node
}
