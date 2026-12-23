//! Compare Bonsai signature layouts in the binary circuit on synthetic inputs.
//! Each layout hashes what a two-layer signature verifier hashes: the forest
//! public key, the chain steps and public key list of both one-time signatures,
//! and both tree paths. It leaves out the message digest, the digit hashes and
//! the routing of chain values by digit, which are the same in every layout.
//! It does not authenticate a signature or time a proof.
//! Run with cargo bench -p zakura-halo2-proofs --features unstable-hinoki --bench w375_fors.
use halo2_proofs::plonk::hinoki::{BinaryCircuitBuilder as Builder, BinaryWire as Wire};
use std::{array::from_fn, time::Instant};

mod blake2;
mod native;

const BYTES: usize = 18;
const NODE: usize = BYTES * 8;
/// Heights of the bottom and top trees.
const HEIGHTS: [usize; 2] = [9, 11];
const LOWER: usize = HEIGHTS[0];
const POSITION: usize = HEIGHTS[0] + HEIGHTS[1];
/// Chains in a one-time signature.
const CHAINS: usize = 144;
/// Chains whose value the verifier hashes once: those with a zero digit.
const STEPS: usize = CHAINS - 91;
const CHAIN: u8 = 0;
const LIST: u8 = 1;
const PARENT: u8 = 2;
const TREE: u8 = 3;
const ROOTS: u8 = 4;
type Bits = Vec<Wire>;
type Index = [Wire; 32];

/// What varies between the compared signature layouts.
#[derive(Clone, Copy)]
pub(crate) struct Layout {
    name: &'static str,
    /// Forest trees opened by one signature.
    trees: usize,
    /// Digest bits that select a leaf in one forest tree.
    leaf_bits: usize,
    /// Children hashed into one forest parent: two or three.
    children: usize,
    /// Parents between a forest leaf and its root.
    levels: usize,
    /// Bytes of a hash address: 22, or 10 so three children fit one block.
    address: usize,
    /// Whether public key lists use seeded BLAKE2s in place of BLAKE2b.
    short_lists: bool,
}

/// The W375 profile.
const CURRENT: Layout = Layout {
    name: "current",
    trees: 18,
    leaf_bits: 10,
    children: 2,
    levels: 10,
    address: 22,
    short_lists: false,
};
/// W375 with public key lists hashed by BLAKE2s.
const SHORT_LISTS: Layout = Layout {
    name: "short-lists",
    short_lists: true,
    ..CURRENT
};
/// Sixteen three-child trees of 3^7 leaves, of which the digest selects one
/// of the first 2^11, with a ten-byte address and BLAKE2s lists.
const THREE_CHILD: Layout = Layout {
    name: "three-child",
    trees: 16,
    leaf_bits: 11,
    children: 3,
    levels: 7,
    address: 10,
    short_lists: true,
};

impl Layout {
    fn digest_bytes(&self) -> usize {
        (self.trees * self.leaf_bits + POSITION).div_ceil(8)
    }
    /// One forest opening: the secret, then the siblings of every level.
    fn opening_bytes(&self) -> usize {
        (1 + self.levels * (self.children - 1)) * BYTES
    }
    /// One layer's one-time signature and tree path: the hashed chain values,
    /// one chain number each, the remaining chain ends, then the siblings.
    fn layer_bytes(&self, layer: usize) -> usize {
        STEPS * (BYTES + 1) + (CHAINS - STEPS) * BYTES + HEIGHTS[layer] * BYTES
    }
    fn input_bytes(&self) -> usize {
        BYTES
            + self.digest_bytes()
            + self.trees * self.opening_bytes()
            + self.layer_bytes(0)
            + self.layer_bytes(1)
    }
    /// Low bits of a forest node's address index that hold its place in its
    /// own tree. The tree number follows them.
    fn node_bits(&self) -> usize {
        match self.children {
            2 => self.leaf_bits,
            // 3^7 leaves need twelve bits.
            _ => 12,
        }
    }
}

fn number<const N: usize>(value: usize) -> [Wire; N] {
    from_fn(|bit| Wire::constant((value >> bit) & 1 == 1))
}
fn bytes(data: &[u8]) -> Bits {
    data.iter().flat_map(|b| number::<8>(*b as usize)).collect()
}
fn inputs(g: &mut Builder, count: usize) -> Bits {
    (0..8 * count).map(|_| g.input().unwrap()).collect()
}
/// The low `bytes` bytes of `x`, most significant byte first.
fn big(x: &Index, bytes: usize) -> Bits {
    x[..8 * bytes]
        .chunks_exact(8)
        .rev()
        .flatten()
        .cloned()
        .collect()
}
fn widen(bits: &[Wire]) -> Index {
    from_fn(|i| {
        bits.get(i)
            .cloned()
            .unwrap_or_else(|| Wire::constant(false))
    })
}

fn extract(data: &[Wire], start: usize, count: usize) -> Index {
    from_fn(|i| {
        if i < count {
            let bit = start + count - 1 - i;
            data[bit ^ 7].clone()
        } else {
            Wire::constant(false)
        }
    })
}

fn shift(index: &Index, k: usize) -> Index {
    from_fn(|i| {
        index
            .get(i + k)
            .cloned()
            .unwrap_or_else(|| Wire::constant(false))
    })
}

/// AND that allocates no gate when either side is a literal constant.
fn and(g: &mut Builder, a: &Wire, b: &Wire) -> Wire {
    match (a.constant_value(), b.constant_value()) {
        (Some(false), _) | (_, Some(false)) => Wire::constant(false),
        (Some(true), _) => b.clone(),
        (_, Some(true)) => a.clone(),
        _ => g.and(a, b).unwrap(),
    }
}
fn xor(a: &Wire, b: &Wire) -> Wire {
    a.clone().xor(b).unwrap()
}

/// Divides a little-endian number by three, most significant bit first.
/// Returns the quotient, as wide as the input, and whether the remainder is
/// one and whether it is two. Each step costs at most two gates.
fn divide_by_three(g: &mut Builder, value: &[Wire]) -> (Bits, [Wire; 2]) {
    let mut one = Wire::constant(false);
    let mut two = Wire::constant(false);
    let mut quotient = vec![Wire::constant(false); value.len()];
    for (i, bit) in value.iter().enumerate().rev() {
        // Twice the remainder plus the next bit, divided by three.
        let one_and_bit = and(g, &one, bit);
        let two_and_bit = and(g, &two, bit);
        quotient[i] = xor(&two, &one_and_bit);
        let next_one = xor(&xor(bit, &one_and_bit), &two);
        two = xor(&xor(&one, &one_and_bit), &two_and_bit);
        one = next_one;
    }
    (quotient, [one, two])
}

/// The tree and the leaf that a hash address names.
struct Position {
    layer: u8,
    tree: Index,
    leaf: Index,
}
impl Position {
    /// Splits the position into the bottom tree and the leaf in it.
    fn bottom(index: &Index) -> Self {
        Self {
            layer: 0,
            tree: shift(index, LOWER),
            leaf: widen(&index[..LOWER]),
        }
    }
    /// The single top tree, whose leaf is the bottom tree's number.
    fn top(index: &Index) -> Self {
        Self {
            layer: 1,
            tree: number(0),
            leaf: shift(index, LOWER),
        }
    }
}

struct Hashes {
    layout: Layout,
    shared: bool,
    short: blake2::State<32>,
    long: Option<blake2::State<64>>,
}
impl Hashes {
    fn new(g: &mut Builder, layout: Layout, shared: bool, seed: &[Wire]) -> Self {
        Self {
            layout,
            shared,
            short: blake2::seeded(g, seed),
            long: (!layout.short_lists).then(|| blake2::seeded(g, seed)),
        }
    }

    /// The 22-byte address is the layer, the tree in eight bytes, the kind,
    /// then three fields of four bytes each: the leaf, a height or a chain
    /// number, and an index. The ten-byte address is the kind and the layer
    /// in one byte, the tree and the leaf in two bytes each, the middle field
    /// in one byte, then the index in four.
    fn address(
        &self,
        pos: &Position,
        kind: u8,
        leaf: &Index,
        middle: &Index,
        last: &Index,
    ) -> Bits {
        let mut v;
        if self.layout.address == 22 {
            v = bytes(&[pos.layer, 0, 0, 0, 0]);
            v.extend(big(&pos.tree, 4));
            v.extend(bytes(&[kind]));
            v.extend(big(leaf, 4));
            v.extend(big(middle, 4));
        } else {
            v = bytes(&[kind << 4 | pos.layer]);
            v.extend(big(&pos.tree, 2));
            v.extend(big(leaf, 2));
            v.extend(big(middle, 1));
        }
        v.extend(big(last, 4));
        assert_eq!(v.len(), self.layout.address * 8);
        v
    }

    /// One final BLAKE2s block over an address and up to three nodes.
    fn short(&self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        assert!(addr.len() + data.len() <= 512);
        if self.shared {
            // Bind the height and index bits that vary between hashes of one
            // shape to slots, so their blocks can share a projection. Bits
            // within each byte run low to high. Height fits in four bits and
            // the largest forest index in 16. Both addresses end with the
            // height's low byte and the four index bytes.
            let l = &self.layout;
            assert!(l.levels < 16 && (l.trees << l.node_bits()) <= 1 << 16);
            let end = addr.len() / 8;
            let height = end - 5;
            let index = (0..16).map(|bit| (end - 1 - bit / 8) * 8 + bit % 8);
            for i in (height * 8..height * 8 + 4).chain(index) {
                addr[i] = g.assign(addr[i].clone(), None).unwrap();
            }
        }
        addr.extend_from_slice(data);
        blake2::hash_prefix(g, self.short.clone(), 64, &addr, NODE)
    }

    /// Hashes a list of public values to one node.
    fn list(&self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        addr.extend_from_slice(data);
        match &self.long {
            Some(long) => blake2::hash_prefix(g, long.clone(), 128, &addr, NODE),
            None => blake2::hash_prefix(g, self.short.clone(), 64, &addr, NODE),
        }
    }

    /// Folds a two-child path. `leaf` is the address leaf field and `index`
    /// the node's index at the height below the first sibling.
    #[allow(clippy::too_many_arguments)]
    fn path(
        &self,
        g: &mut Builder,
        pos: &Position,
        kind: u8,
        leaf: &Index,
        index: &Index,
        mut node: Bits,
        path: &[Wire],
    ) -> Bits {
        for (level, other) in path.chunks_exact(NODE).enumerate() {
            let mut pair = vec![Wire::constant(false); 2 * NODE];
            for i in 0..NODE {
                let delta = g.xor(&node[i], &other[i]).unwrap();
                let swap = g.and(&index[level], &delta).unwrap();
                pair[i] = g.xor(&node[i], &swap).unwrap();
                pair[i + NODE] = g.xor(&other[i], &swap).unwrap();
            }
            let address = self.address(
                pos,
                kind,
                leaf,
                &number(level + 1),
                &shift(index, level + 1),
            );
            node = self.short(g, address, &pair);
        }
        node
    }

    /// Root of one two-child forest tree. Nodes are numbered across all trees.
    fn two_child_tree(
        &self,
        g: &mut Builder,
        pos: &Position,
        tree: usize,
        leaf: &Index,
        opening: &[Wire],
    ) -> Bits {
        let height = self.layout.leaf_bits;
        let mut index = leaf.clone();
        index[height..].clone_from_slice(&number::<32>(tree)[..32 - height]);
        let address = self.address(pos, TREE, &pos.leaf, &number(0), &index);
        let node = self.short(g, address, &opening[..NODE]);
        self.path(g, pos, TREE, &pos.leaf, &index, node, &opening[NODE..])
    }

    /// Root of one three-child forest tree. A node's index is its place in
    /// its own tree, with the tree number above it.
    fn three_child_tree(
        &self,
        g: &mut Builder,
        pos: &Position,
        tree: usize,
        leaf: &Index,
        opening: &[Wire],
    ) -> Bits {
        let l = &self.layout;
        // Every selectable leaf must reach the root in `levels` divisions.
        assert!(1usize << l.leaf_bits <= 3usize.pow(l.levels as u32));
        let numbered = |place: &[Wire]| -> Index {
            let mut index = widen(place);
            index[l.node_bits()..].clone_from_slice(&number::<32>(tree)[..32 - l.node_bits()]);
            index
        };
        let mut place: Bits = leaf[..l.leaf_bits].to_vec();
        let address = self.address(pos, TREE, &pos.leaf, &number(0), &numbered(&place));
        let mut node = self.short(g, address, &opening[..NODE]);
        for (level, others) in opening[NODE..].chunks_exact(2 * NODE).enumerate() {
            let [is_one, is_two] = if level + 1 < l.levels {
                let (quotient, digit) = divide_by_three(g, &place);
                place = quotient;
                digit
            } else {
                // Below the root the place is already less than three.
                let digit = [place[0].clone(), place[1].clone()];
                place.clear();
                digit
            };
            let is_zero = xor(&xor(&Wire::constant(true), &is_one), &is_two);
            // The node takes the place its digit names. The two siblings
            // fill the other places in order.
            let mut group = vec![Wire::constant(false); 3 * NODE];
            for i in 0..NODE {
                let first = and(g, &is_zero, &xor(&node[i], &others[i]));
                let last = and(g, &is_two, &xor(&node[i], &others[i + NODE]));
                group[i] = xor(&others[i], &first);
                group[i + NODE] = xor(&xor(&node[i], &first), &last);
                group[i + 2 * NODE] = xor(&others[i + NODE], &last);
            }
            let address = self.address(pos, TREE, &pos.leaf, &number(level + 1), &numbered(&place));
            node = self.short(g, address, &group);
        }
        node
    }

    fn fors(&self, g: &mut Builder, pos: &Position, digest: &[Wire], proof: &[Wire]) -> Bits {
        let l = &self.layout;
        let mut roots = Vec::new();
        for (tree, opening) in proof.chunks_exact(l.opening_bytes() * 8).enumerate() {
            let leaf = extract(digest, l.leaf_bits * tree, l.leaf_bits);
            roots.extend(if l.children == 2 {
                self.two_child_tree(g, pos, tree, &leaf, opening)
            } else {
                self.three_child_tree(g, pos, tree, &leaf, opening)
            });
        }
        let address = self.address(pos, ROOTS, &pos.leaf, &number(0), &number(0));
        self.list(g, address, &roots)
    }

    /// The chain steps of one one-time signature: each hashed value with its
    /// chain number. Returns the chain ends they produce.
    fn chains(&self, g: &mut Builder, pos: &Position, values: &[Wire], chains: &[Wire]) -> Bits {
        let mut ends = Vec::new();
        for (value, chain) in values.chunks_exact(NODE).zip(chains.chunks_exact(8)) {
            let address = self.address(pos, CHAIN, &pos.leaf, &widen(chain), &number(0));
            ends.extend(self.short(g, address, value));
        }
        ends
    }

    fn public_key(&self, g: &mut Builder, pos: &Position, ends: &[Wire]) -> Bits {
        assert_eq!(ends.len(), CHAINS * NODE);
        let address = self.address(pos, LIST, &pos.leaf, &number(0), &number(0));
        self.list(g, address, ends)
    }
}

/// Committed bits by the part of the signature that allocated them.
#[derive(Default)]
struct Cost {
    inputs: usize,
    seeds: usize,
    forest: usize,
    chains: usize,
    lists: usize,
    paths: usize,
}

fn run(layout: Layout, shared: bool) -> usize {
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let seed = inputs(&mut g, BYTES);
    let digest = inputs(&mut g, layout.digest_bytes());
    let proof = inputs(&mut g, layout.trees * layout.opening_bytes());
    let layers: [[Bits; 4]; 2] = from_fn(|layer| {
        [
            inputs(&mut g, STEPS * BYTES),
            inputs(&mut g, STEPS),
            inputs(&mut g, (CHAINS - STEPS) * BYTES),
            inputs(&mut g, HEIGHTS[layer] * BYTES),
        ]
    });
    let mut cost = Cost {
        inputs: g.bit_count(),
        ..Cost::default()
    };
    let mut before = g.bit_count();
    let mut spent = |g: &Builder| {
        let delta = g.bit_count() - before;
        before = g.bit_count();
        delta
    };
    let hashes = Hashes::new(&mut g, layout, shared, &seed);
    cost.seeds = spent(&g);
    let index = extract(&digest, layout.trees * layout.leaf_bits, POSITION);
    let bottom = Position::bottom(&index);
    let mut node = hashes.fors(&mut g, &bottom, &digest, &proof);
    cost.forest = spent(&g);
    // Each layer's one-time key signs the node below it. Without the digits,
    // the signed node enters only through the tree path that follows.
    for (pos, [values, chains, direct, path]) in [bottom, Position::top(&index)].iter().zip(&layers)
    {
        let mut ends = hashes.chains(&mut g, pos, values, chains);
        cost.chains += spent(&g);
        ends.extend_from_slice(direct);
        let key = hashes.public_key(&mut g, pos, &ends);
        cost.lists += spent(&g);
        // The lower node stands in for the digits: fold it into the key so
        // every layer depends on the one below it.
        let leaf: Bits = key.iter().zip(&node).map(|(a, b)| xor(a, b)).collect();
        node = hashes.path(&mut g, pos, PARENT, &number(0), &pos.leaf, leaf, path);
        cost.paths += spent(&g);
    }
    let slots: Vec<_> = node.iter().map(|bit| g.wire_index(bit).unwrap()).collect();
    let total = g.bit_count();
    let circuit = g.build().unwrap();
    let aligned = circuit.aligned_projection().unwrap();
    let mut input: Vec<_> = (0..layout.input_bytes())
        .map(|i| (i * 73 + i / 7 + 13) as u8)
        .collect();
    let digest_end = BYTES + layout.digest_bytes();
    let proof_end = digest_end + layout.trees * layout.opening_bytes();
    for change in [
        None,
        Some(BYTES),
        Some(digest_end - 1),
        Some(digest_end),
        Some(proof_end - 1),
        Some(proof_end + STEPS * BYTES),
        Some(input.len() - 1),
    ] {
        if let Some(i) = change {
            input[i] ^= 1;
        }
        let expected = native::root(&layout, &input);
        let bits: Vec<_> = input
            .iter()
            .flat_map(|b| (0..8).map(move |i| b >> i & 1 == 1))
            .collect();
        let start = Instant::now();
        let witness = circuit.evaluate(&bits).unwrap();
        let elapsed = start.elapsed();
        for (i, &slot) in slots.iter().enumerate() {
            assert_eq!(witness[slot], expected[i / 8] >> (i % 8) & 1 == 1);
        }
        if change.is_none() {
            println!(
                "layout={} shared={shared} bits={total} inputs={} seeds={} forest={} chains={} lists={} paths={} groups={} grouped_blocks={} grouped_slots={} witness={elapsed:?}",
                layout.name,
                cost.inputs,
                cost.seeds,
                cost.forest,
                cost.chains,
                cost.lists,
                cost.paths,
                aligned.groups,
                aligned.grouped_blocks,
                aligned.grouped_slots
            );
        }
    }
    assert_eq!(total, circuit.bit_count());
    aligned.grouped_slots
}

fn main() {
    for layout in [CURRENT, SHORT_LISTS, THREE_CHILD] {
        let ordinary = run(layout, false);
        assert!(run(layout, true) > ordinary);
    }
}
