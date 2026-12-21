//! The Bonsai signature check inside the proof, for the v2 profile of
//! `zpq-blake2-160` (W375).
//!
//! Ported from the v1 check, itself from Roman's ledger-bonsai-hinoki circuit, with
//! the base-2 one-time signatures of his W375 relation (`joined.rs` and
//! `w375/host/generator.patch` on `roman/mac/codex/w375-pruned` at `6c4e4fd`): the
//! chains whose digit is zero move to the front, take one hash each and move back.
//! `verify_signature` returns a wire that is set when the signature fails, and the
//! caller binds it to a constant zero.

use alloc::{string::String, vec, vec::Vec};
use core::array::from_fn;
use std::{cell::RefCell, collections::BTreeMap};

use crate::backend::halo2_proofs::plonk::hinoki::{
    BinaryCircuitBuilder as Builder, BinaryWire as Wire,
};

use blake2::{State, add, hash, initial, lit as number, seeded};

pub(crate) use crate::hardware_wallet::{
    CHAINS, CONTEXT, COUNTER, FORS_HEIGHT, FORS_TREES, HEIGHTS, NODE, PUBLIC_KEY_BYTES,
    SIGNATURE_BYTES, TOTAL_HEIGHT,
};

/// Bits of the message digest after the position that must be zero.
const GRIND_BITS: usize = 6;
/// The number of one digits a one-time signature must have.
const DIGIT_SUM: usize = 91;
/// Chains with a zero digit, each of which takes one hash.
const STEPS: usize = CHAINS - DIGIT_SUM;
type Bits = Vec<Wire>;
type Index = [Wire; 32];

std::thread_local! {
    static SHARED: RefCell<BTreeMap<String, [[Wire; 32]; 4]>> = const { RefCell::new(BTreeMap::new()) };
}

/// The bits of `data`, least significant first in each byte.
fn bytes(data: &[u8]) -> Bits {
    data.iter().flat_map(|b| number::<8>(*b as u64)).collect()
}

/// The `count` bits of `data` from bit `start`, read most significant first, as a
/// number.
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

/// `index >> k`.
fn shift(index: &Index, k: usize) -> Index {
    from_fn(|i| {
        index
            .get(i + k)
            .cloned()
            .unwrap_or_else(|| Wire::constant(false))
    })
}

/// A leaf of one hypertree tree.
struct Position {
    layer: u8,
    tree: Index,
    leaf: Index,
}
impl Position {
    /// Splits the index of a node in `layer` into its tree and its leaf.
    fn new(layer: u8, index: &Index, height: usize) -> Self {
        Self {
            layer,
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
    /// The 22-byte hash address: layer, tree, kind, then the leaf (zero for a tree
    /// node), `middle` and `last` as big-endian words.
    fn address(&self, kind: u8, middle: usize, last: &Index) -> Bits {
        let mut v = bytes(&[self.layer, 0, 0, 0, 0]);
        let big = |x: &Index| x.chunks_exact(8).rev().flatten().cloned().collect::<Bits>();
        v.extend(big(&self.tree));
        v.extend(bytes(&[kind]));
        if kind == 2 {
            v.extend(bytes(&[0; 4]));
        } else {
            v.extend(big(&self.leaf));
        }
        v.extend(bytes(&(middle as u32).to_be_bytes()));
        v.extend(big(last));
        v
    }
}

/// Swaps rows `i` and `i + distance` when `flag` is set, with no gate where the flag
/// or the difference is constant.
fn conditional_swap(g: &mut Builder, slots: &mut [Bits], i: usize, distance: usize, flag: &Wire) {
    let (left, right) = slots.split_at_mut(i + distance);
    for (a, b) in left[i].iter_mut().zip(&mut right[0]) {
        let difference = g.xor(a, b).unwrap();
        match (flag.constant_value(), difference.constant_value()) {
            (Some(false), _) | (_, Some(false)) => continue,
            (Some(true), _) => {
                core::mem::swap(a, b);
                continue;
            }
            (None, Some(true)) => {
                *a = g.derive(g.xor(a, flag).unwrap()).unwrap();
                *b = g.derive(g.xor(b, flag).unwrap()).unwrap();
                continue;
            }
            (None, None) => {}
        }
        let swap = g.and(flag, &difference).unwrap();
        *a = g.derive(g.xor(a, &swap).unwrap()).unwrap();
        *b = g.derive(g.xor(b, &swap).unwrap()).unwrap();
    }
}

/// A swap of rows `i` and `i + distance` under a flag, kept to undo it.
type Switch = (usize, usize, Wire);

/// Moves the rows of chains whose digit is zero to the front, in chain order, with
/// each chain's number appended, and checks that exactly [`DIGIT_SUM`] digits are one.
/// Replaying the returned swaps in reverse moves the rows back.
///
/// A zero digit with `x` one digits before it moves left by `x`, one bit of `x` per
/// stage, lowest first.
fn compact(g: &mut Builder, digits: &[Wire], rows: &mut [Bits], checks: &mut Bits) -> Vec<Switch> {
    let mut ones = number::<8>(0);
    for (chain, row) in rows.iter_mut().enumerate() {
        let digit = &digits[chain ^ 7];
        let zero = g.xor(digit, &Wire::constant(true)).unwrap();
        row.extend(number::<8>(chain as u64));
        // One flag per stage, the last stage's first, so that each stage pops its own.
        for bit in (0..7).rev() {
            row.push(g.and(&zero, &ones[bit]).unwrap());
        }
        let mut one = number::<8>(0);
        one[0] = digit.clone();
        ones = add(g, &ones, &one);
    }
    // Eight bits hold any count. The swaps below rely on this check: they leave out
    // the positions that no zero digit reaches when the count is right.
    for (a, b) in ones.iter().zip(number::<8>(DIGIT_SUM as u64)) {
        checks.push(g.xor(a, &b).unwrap());
    }
    let mut switches = Vec::new();
    for bit in 0..7 {
        let distance = 1 << bit;
        // Before this stage a zero digit of rank r with x ones before it is at
        // r + distance * floor(x / distance), and it moves when that quotient is odd.
        let mut sources = [false; CHAINS];
        for start in (distance..=DIGIT_SUM).step_by(2 * distance) {
            sources[start..start + STEPS].fill(true);
        }
        let flags: Vec<_> = rows.iter_mut().map(|r| r.pop().unwrap()).collect();
        for i in (0..CHAINS).filter(|&i| sources[i]) {
            conditional_swap(g, rows, i - distance, distance, &flags[i]);
            switches.push((i - distance, distance, flags[i].clone()));
        }
    }
    switches
}

/// The tree hashes, each started from the public seed padded to one block.
struct Hashes {
    short: State<32>,
    long: State<64>,
}
impl Hashes {
    /// The node that `data` hashes to at `addr`: BLAKE2s for one or two nodes, BLAKE2b
    /// for more, truncated.
    fn node(&self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        addr.extend_from_slice(data);
        let mut digest = if data.len() <= 2 * NODE {
            hash(g, self.short.clone(), 64, &addr)
        } else {
            hash(g, self.long.clone(), 128, &addr)
        };
        digest.truncate(NODE);
        digest
    }

    /// The root that `node`, at `index` in its tree, and its sibling `path` give.
    fn path(
        &self,
        g: &mut Builder,
        pos: &Position,
        index: &Index,
        mut node: Bits,
        path: &[Wire],
        kind: u8,
    ) -> Bits {
        for (level, other) in path.chunks_exact(NODE).enumerate() {
            let mut pair = vec![Wire::constant(false); 2 * NODE];
            for i in 0..NODE {
                let delta = g.xor(&node[i], &other[i]).unwrap();
                let swap = g.and(&index[level], &delta).unwrap();
                pair[i] = g.xor(&node[i], &swap).unwrap();
                pair[i + NODE] = g.xor(&other[i], &swap).unwrap();
            }
            let address = pos.address(kind, level + 1, &shift(index, level + 1));
            node = self.node(g, address, &pair);
        }
        node
    }

    /// The FORS public key that the openings in `signature` give for `digest`.
    fn fors(&self, g: &mut Builder, pos: &Position, digest: &[Wire], signature: &[Wire]) -> Bits {
        let mut roots = Vec::new();
        for (tree, proof) in signature.chunks_exact((1 + FORS_HEIGHT) * NODE).enumerate() {
            let mut index = extract(digest, FORS_HEIGHT * tree, FORS_HEIGHT);
            index[FORS_HEIGHT..].clone_from_slice(&number::<22>(tree as u64));
            let leaf = self.node(g, pos.address(3, 0, &index), &proof[..NODE]);
            roots.extend(self.path(g, pos, &index, leaf, &proof[NODE..], 3));
        }
        self.node(g, pos.address(4, 0, &number(0)), &roots)
    }

    /// The one-time public key that `signature`, a counter and one value per chain,
    /// gives for `message`. A chain whose digit is zero takes one hash and the others
    /// are their own ends.
    fn wots(
        &self,
        g: &mut Builder,
        pos: &Position,
        seed: &[Wire],
        message: &[Wire],
        signature: &[Wire],
        checks: &mut Bits,
    ) -> Bits {
        let address = pos.address(0, 0, &number(0));
        let block = [seed, &address, message, &signature[..COUNTER]].concat();
        let digits = hash(g, initial::<32>(b"ZPQWOTv1"), 0, &block);
        let mut rows: Vec<Bits> = signature[COUNTER..]
            .chunks_exact(NODE)
            .map(<[Wire]>::to_vec)
            .collect();
        let switches = compact(g, &digits, &mut rows, checks);
        for (i, row) in rows.iter_mut().enumerate() {
            let value = row[..NODE].to_vec();
            *row = if i < STEPS {
                // The chain number is the low byte of the address's middle word.
                let mut step = address.clone();
                step[17 * 8..18 * 8].clone_from_slice(&row[NODE..]);
                self.node(g, step, &value)
            } else {
                value
            };
        }
        for (i, distance, flag) in switches.into_iter().rev() {
            conditional_swap(g, &mut rows, i, distance, &flag);
        }
        self.node(g, pos.address(1, 0, &number(0)), &rows.concat())
    }
}

/// Gates that check a Bonsai signature on `tx` under the signing context
/// [`CONTEXT`], returning a bit set when it fails.
pub(super) fn verify_signature(g: &mut Builder, tx: &[Wire], pk: &[Wire], sig: &[Wire]) -> Wire {
    SHARED.with(|s| s.borrow_mut().clear());
    let (seed, root) = pk.split_at(NODE);
    let (r, rest) = sig.split_at(NODE);
    let header = bytes(&[0, CONTEXT.len() as u8]);
    let message = [r, pk, &header, &bytes(CONTEXT), tx].concat();
    let inner = hash(g, initial::<64>(b"ZPQMSGv1\0\0\0\0\0\0\0\0"), 0, &message);
    let digest = hash(
        g,
        initial::<64>(b"ZPQDGSv1\0\0\0\0\0\0\0\0"),
        0,
        &[r, seed, &inner].concat(),
    );
    let fors_bits = FORS_TREES * FORS_HEIGHT;
    let mut index = extract(&digest, fors_bits, TOTAL_HEIGHT);
    let mut checks: Bits = (0..GRIND_BITS)
        .map(|i| digest[(fors_bits + TOTAL_HEIGHT + i) ^ 7].clone())
        .collect();
    let hashes = Hashes {
        short: seeded(g, seed),
        long: seeded(g, seed),
    };
    let (fors, mut rest) = rest.split_at(FORS_TREES * (1 + FORS_HEIGHT) * NODE);
    let mut node = hashes.fors(g, &Position::new(0, &index, HEIGHTS[0]), &digest, fors);
    for (layer, height) in HEIGHTS.into_iter().enumerate() {
        let pos = Position::new(layer as u8, &index, height);
        let (wots, tail) = rest.split_at(COUNTER + CHAINS * NODE);
        let (path, remaining) = tail.split_at(height * NODE);
        rest = remaining;
        let leaf = hashes.wots(g, &pos, seed, &node, wots, &mut checks);
        node = hashes.path(g, &pos, &pos.leaf, leaf, path, 2);
        index = pos.tree;
    }
    assert!(rest.is_empty());
    for (a, b) in node.iter().zip(root) {
        checks.push(g.xor(a, b).unwrap());
    }
    // Boolean OR, not parity. Any wrong root bit, nonzero grinding bit or incorrect
    // digit sum makes the public zero limb impossible to satisfy.
    checks.into_iter().fold(Wire::constant(false), |bad, bit| {
        let delta = g.xor(&bad, &bit).unwrap();
        g.assign(delta, Some([bad, bit])).unwrap()
    })
}

/// Full-output BLAKE2s and BLAKE2b. All node truncation happens after compression.
mod blake2 {
    use super::{Builder, SHARED, Wire, from_fn};
    use alloc::{format, vec::Vec};
    const SIGMA: [[u8; 16]; 10] = [
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
        [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
        [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
        [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
        [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
        [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
        [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
        [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
        [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
        [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    ];
    const LANES: [[usize; 4]; 8] = [
        [0, 4, 8, 12],
        [1, 5, 9, 13],
        [2, 6, 10, 14],
        [3, 7, 11, 15],
        [0, 5, 10, 15],
        [1, 6, 11, 12],
        [2, 7, 8, 13],
        [3, 4, 9, 14],
    ];
    const IV_B: [u64; 8] = [
        0x6a09e667f3bcc908,
        0xbb67ae8584caa73b,
        0x3c6ef372fe94f82b,
        0xa54ff53a5f1d36f1,
        0x510e527fade682d1,
        0x9b05688c2b3e6c1f,
        0x1f83d9abfb41bd6b,
        0x5be0cd19137e2179,
    ];
    type Word<const W: usize> = [Wire; W];
    pub type State<const W: usize> = [Word<W>; 8];

    pub fn lit<const W: usize>(n: u64) -> Word<W> {
        from_fn(|i| Wire::constant((n >> i) & 1 == 1))
    }
    fn iv<const W: usize>() -> State<W> {
        assert!(W == 32 || W == 64);
        IV_B.map(|x| lit(x >> (64 - W)))
    }
    pub fn initial<const W: usize>(personal: &[u8]) -> State<W> {
        assert!(personal.is_empty() || personal.len() == W / 4);
        let mut h = iv::<W>();
        let parameter = 0x01010000 | W as u64;
        for i in 0..W {
            h[0][i] = h[0][i].clone().xor(&lit::<W>(parameter)[i]).unwrap();
        }
        for (i, b) in personal.iter().enumerate() {
            for j in 0..8 {
                let k = i * 8 + j;
                if b >> j & 1 != 0 {
                    let wire = &mut h[6 + k / W][k % W];
                    *wire = wire.clone().xor(&Wire::constant(true)).unwrap();
                }
            }
        }
        h
    }
    /// Ripple-carry addition. Carries whose inputs are all constant, or whose
    /// product has a constant factor, take no slot.
    pub fn add<const W: usize>(g: &mut Builder, a: &Word<W>, b: &Word<W>) -> Word<W> {
        let mut carry = Wire::constant(false);
        from_fn(|i| {
            let p = g.xor(&a[i], &b[i]).unwrap();
            let sum = g.xor(&p, &carry).unwrap();
            if i + 1 < W {
                let other = g.xor(&a[i], &carry).unwrap();
                carry = if p.constant_value().is_some() || other.constant_value().is_some() {
                    // maj(a, b, c) = a + (a + b)(a + c): a constant factor
                    // makes it affine, so no product slot is needed.
                    match (p.constant_value(), other.constant_value()) {
                        (Some(false), _) | (_, Some(false)) => a[i].clone(),
                        (Some(true), _) => g.derive(g.xor(&a[i], &other).unwrap()).unwrap(),
                        (_, Some(true)) => g.derive(g.xor(&a[i], &p).unwrap()).unwrap(),
                        _ => unreachable!(),
                    }
                } else {
                    g.assign(a[i].clone(), Some([p, other])).unwrap()
                };
            }
            g.derive(sum).unwrap()
        })
    }
    fn xor<const W: usize>(a: &Word<W>, b: &Word<W>, r: usize) -> Word<W> {
        from_fn(|i| {
            let j = (i + r) % W;
            a[j].clone().xor(&b[j]).unwrap()
        })
    }
    fn is_zero<const W: usize>(w: &Word<W>) -> bool {
        w.iter().all(|b| b.constant_value() == Some(false))
    }
    fn compress<const W: usize>(
        g: &mut Builder,
        h: &State<W>,
        bits: &[Wire],
        count: usize,
        last: bool,
    ) -> State<W> {
        assert!(bits.len() <= 16 * W);
        let m: [Word<W>; 16] = from_fn(|i| {
            from_fn(|j| {
                bits.get(i * W + j)
                    .cloned()
                    .unwrap_or_else(|| Wire::constant(false))
            })
        });
        let init = iv::<W>();
        let mut v: [Word<W>; 16] = from_fn(|i| {
            if i < 8 {
                h[i].clone()
            } else {
                init[i - 8].clone()
            }
        });
        v[12] = xor(&v[12], &lit(count as u64), 0);
        if last {
            v[14] = xor(&v[14], &lit(u64::MAX), 0);
        }
        let rotations = if W == 32 {
            [(16, 12), (8, 7)]
        } else {
            [(32, 24), (16, 63)]
        };
        for round in 0..if W == 32 { 10 } else { 12 } {
            let order = SIGMA[round % 10];
            for (i, [a, b, c, d]) in LANES.into_iter().enumerate() {
                // First-round column steps read only the chaining value,
                // constants and two message words: identical inputs give
                // identical outputs, so build them once.
                let key = (W == 32 && round == 0 && i < 4).then(|| {
                    format!(
                        "{count}{last}{:?}{:?}{:?}{:?}{:?}{:?}",
                        v[a],
                        v[b],
                        v[c],
                        v[d],
                        m[order[2 * i] as usize],
                        m[order[2 * i + 1] as usize]
                    )
                });
                if let Some(key) = &key {
                    if let Some(out) = SHARED.with(|s| s.borrow().get(key).cloned()) {
                        let [na, nb, nc, nd] = out;
                        v[a] = from_fn(|k| na[k].clone());
                        v[b] = from_fn(|k| nb[k].clone());
                        v[c] = from_fn(|k| nc[k].clone());
                        v[d] = from_fn(|k| nd[k].clone());
                        continue;
                    }
                }
                for (half, (s, t)) in rotations.into_iter().enumerate() {
                    let ab = add(g, &v[a], &v[b]);
                    let index = order[2 * i + half] as usize;
                    v[a] = if index * W >= bits.len() || is_zero(&m[index]) {
                        ab
                    } else {
                        add(g, &ab, &m[index])
                    };
                    v[d] = xor(&v[d], &v[a], s);
                    v[c] = add(g, &v[c], &v[d]);
                    v[b] = xor(&v[b], &v[c], t);
                }
                if let Some(key) = key {
                    let out: [[Wire; 32]; 4] = [a, b, c, d].map(|x| from_fn(|k| v[x][k].clone()));
                    SHARED.with(|s| s.borrow_mut().insert(key, out));
                }
            }
        }
        from_fn(|i| xor(&h[i], &xor(&v[i], &v[i + 8], 0), 0).map(|b| g.derive(b).unwrap()))
    }
    pub fn seeded<const W: usize>(g: &mut Builder, seed: &[Wire]) -> State<W> {
        compress(g, &initial(&[]), seed, 2 * W, false)
    }
    pub fn hash<const W: usize>(
        g: &mut Builder,
        mut h: State<W>,
        prefix: usize,
        bits: &[Wire],
    ) -> Vec<Wire> {
        assert!(!bits.is_empty() && bits.len().is_multiple_of(8));
        let blocks = bits.chunks(16 * W);
        let n = blocks.len();
        let mut count = prefix;
        for (i, block) in blocks.enumerate() {
            count += block.len() / 8;
            h = compress(g, &h, block, count, i + 1 == n);
        }
        h.into_iter().flatten().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::halo2_proofs::plonk::hinoki::BinaryCircuitBuilder;
    use zpq_blake2_160::{KeyMode, v2};

    /// Deterministic test bytes.
    fn fill(state: &mut u64, out: &mut [u8]) {
        for b in out {
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            *b = *state as u8;
        }
    }

    fn to_bits(data: &[u8]) -> Vec<bool> {
        data.iter()
            .flat_map(|b| (0..8).map(move |i| b >> i & 1 != 0))
            .collect()
    }

    /// Build the check, evaluate it on `(tx, pk, sig)` and return the failure bit.
    fn rejects(tx: &[u8; 32], pk: &[u8], sig: &[u8]) -> bool {
        let mut g = BinaryCircuitBuilder::new();
        let txw: Vec<_> = (0..256).map(|_| g.input().unwrap()).collect();
        let pkw: Vec<_> = (0..8 * PUBLIC_KEY_BYTES)
            .map(|_| g.input().unwrap())
            .collect();
        let sigw: Vec<_> = (0..8 * SIGNATURE_BYTES)
            .map(|_| g.input().unwrap())
            .collect();
        let bad = verify_signature(&mut g, &txw, &pkw, &sigw);
        let index = g.wire_index(&bad).unwrap();
        let circuit = g.build();
        let inputs: Vec<bool> = [to_bits(tx), to_bits(pk), to_bits(sig)].concat();
        circuit.evaluate(&inputs).unwrap()[index]
    }

    /// The gates accept real v2 signatures in both signing modes, and reject a
    /// one-bit change in each part of one and in the message.
    #[test]
    fn matches_the_v2_signer() {
        assert_eq!(PUBLIC_KEY_BYTES, v2::PUBLIC_KEY_BYTES);
        assert_eq!(SIGNATURE_BYTES, v2::SIGNATURE_BYTES);
        let mut rng = 0x1234_5678_9abc_def1_u64;
        for mode in [KeyMode::Regular, KeyMode::Custody] {
            let mut secret = [0u8; 36];
            let mut pk_seed = [0u8; 18];
            fill(&mut rng, &mut secret);
            fill(&mut rng, &mut pk_seed);
            let key = v2::SigningKey::from_seed(mode, &mut secret, pk_seed);
            let pk = key.public_key();
            let mut tx = [0u8; 32];
            fill(&mut rng, &mut tx);
            let sig = key.sign(&tx, CONTEXT).unwrap();
            assert!(v2::verify(&pk, &tx, CONTEXT, &sig));
            assert!(!rejects(&tx, &pk, &sig));
            if mode == KeyMode::Custody {
                continue;
            }
            // Flip one bit in R, a FORS secret, the counter and a chain value of each
            // layer, and the last path node.
            let fors = 18 + 18 * 11 * 18;
            let layer = 4 + 144 * 18;
            for at in [
                3,
                18 + 5,
                fors + 2,
                fors + 4 + 77 * 18,
                fors + layer + 9 * 18 + 1,
                fors + layer + 9 * 18 + 4 + 143 * 18 + 7,
                SIGNATURE_BYTES - 1,
            ] {
                let mut forged = sig;
                forged[at] ^= 0x10;
                assert!(!v2::verify(&pk, &tx, CONTEXT, &forged));
                assert!(rejects(&tx, &pk, &forged), "forgery accepted at {at}");
            }
            let mut other = tx;
            other[0] ^= 1;
            assert!(rejects(&other, &pk, &sig));
        }
    }
}
