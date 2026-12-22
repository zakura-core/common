//! Compare W375 FORS circuit layouts on synthetic inputs. This computes the
//! forest public key only. It does not authenticate a signature or time a proof.
//! Run with cargo bench -p zakura-halo2-proofs --features unstable-hinoki --bench w375_fors.
use halo2_proofs::plonk::hinoki::{BinaryCircuitBuilder as Builder, BinaryWire as Wire};
use std::{array::from_fn, time::Instant};

mod blake2;
mod native;

const TREES: usize = 18;
const HEIGHT: usize = 10;
const BYTES: usize = 18;
const NODE: usize = BYTES * 8;
const LOWER: usize = 9;
const POSITION: usize = LOWER + 11;
const DIGEST: usize = (TREES * HEIGHT + POSITION).div_ceil(8);
const PROOF: usize = TREES * (HEIGHT + 1) * BYTES;
const ADDRESS: usize = 22;
const TREE: u8 = 3;
const ROOTS: u8 = 4;
type Bits = Vec<Wire>;
type Index = [Wire; 32];

fn number<const N: usize>(value: usize) -> [Wire; N] {
    from_fn(|bit| Wire::constant((value >> bit) & 1 == 1))
}
fn bytes(data: &[u8]) -> Bits {
    data.iter().flat_map(|b| number::<8>(*b as usize)).collect()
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

struct Position {
    tree: Index,
    leaf: Index,
}
impl Position {
    fn new(index: &Index, height: usize) -> Self {
        Self {
            tree: shift(index, height),
            leaf: from_fn(|i| {
                if i < height {
                    index[i].clone()
                } else {
                    Wire::constant(false)
                }
            }),
        }
    }
    fn address(&self, kind: u8, middle: usize, last: &Index) -> Bits {
        let mut v = bytes(&[0, 0, 0, 0, 0]);
        let big = |x: &Index| x.chunks_exact(8).rev().flatten().cloned().collect::<Bits>();
        v.extend(big(&self.tree));
        v.extend(bytes(&[kind]));
        v.extend(big(&self.leaf));
        v.extend(bytes(&(middle as u32).to_be_bytes()));
        v.extend(big(last));
        v
    }
}

struct Hashes {
    shared: bool,
    short: blake2::State<32>,
    long: blake2::State<64>,
}
impl Hashes {
    fn node(&self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        assert_eq!(addr.len(), ADDRESS * 8);
        if self.shared && data.len() <= 2 * NODE {
            // The last eight address bytes encode height and global index
            // as big-endian u32s. Bits within each byte run low to high.
            // Height fits in four bits and the largest leaf index in 16.
            const _: () = assert!(HEIGHT < 16 && (TREES << HEIGHT) <= 1 << 16);
            let height_byte = (ADDRESS - 5) * 8;
            for i in (height_byte..height_byte + 4).chain((ADDRESS - 2) * 8..ADDRESS * 8) {
                addr[i] = g.assign(addr[i].clone(), None).unwrap();
            }
        }
        addr.extend_from_slice(data);
        if data.len() <= 2 * NODE {
            blake2::hash_prefix(g, self.short.clone(), 64, &addr, NODE)
        } else {
            blake2::hash_prefix(g, self.long.clone(), 128, &addr, NODE)
        }
    }
    fn path(
        &self,
        g: &mut Builder,
        pos: &Position,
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
            let address = pos.address(TREE, level + 1, &shift(index, level + 1));
            node = self.node(g, address, &pair);
        }
        node
    }
    fn fors(
        &self,
        g: &mut Builder,
        pos: &Position,
        digest: &[Wire],
        signature: &[Wire],
        height: usize,
    ) -> Bits {
        let mut roots = Vec::new();
        for (tree, proof) in signature.chunks_exact((height + 1) * NODE).enumerate() {
            let mut index = extract(digest, height * tree, height);
            index[height..].clone_from_slice(&number::<32>(tree)[..32 - height]);
            let leaf = self.node(g, pos.address(TREE, 0, &index), &proof[..NODE]);
            roots.extend(self.path(g, pos, &index, leaf, &proof[NODE..]));
        }
        self.node(g, pos.address(ROOTS, 0, &number(0)), &roots)
    }
}

fn run(shared: bool) -> usize {
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let mut inputs = |n: usize| (0..8 * n).map(|_| g.input().unwrap()).collect::<Bits>();
    let seed = inputs(BYTES);
    let digest = inputs(DIGEST);
    let proof = inputs(PROOF);
    let hashes = Hashes {
        short: blake2::seeded(&mut g, &seed),
        long: blake2::seeded(&mut g, &seed),
        shared,
    };
    let index = extract(&digest, TREES * HEIGHT, POSITION);
    let pos = Position::new(&index, LOWER);
    let root = hashes.fors(&mut g, &pos, &digest, &proof, HEIGHT);
    let slots: Vec<_> = root.iter().map(|bit| g.wire_index(bit).unwrap()).collect();
    let circuit = g.build().unwrap();
    let layout = circuit.aligned_projection().unwrap();
    let mut input: Vec<_> = (0..BYTES + DIGEST + PROOF)
        .map(|i| (i * 73 + i / 7 + 13) as u8)
        .collect();
    for change in [
        None,
        Some(BYTES),
        Some(BYTES + DIGEST - 1),
        Some(input.len() - 1),
    ] {
        if let Some(i) = change {
            input[i] ^= 1;
        }
        let expected = native::root(&input);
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
                "shared={shared} bits={} groups={} grouped_blocks={} grouped_slots={} witness={elapsed:?}",
                circuit.bit_count(),
                layout.groups,
                layout.grouped_blocks,
                layout.grouped_slots
            );
        }
    }
    layout.grouped_slots
}

fn main() {
    let ordinary = run(false);
    assert!(run(true) > ordinary);
}
