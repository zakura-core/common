//! The Bonsai signature check inside the proof, for the v2 profile of
//! `zpq-blake2-160` (W375): FORS, then one-time signatures with one base-2 chain per
//! message bit under each layer of a hypertree.
//!
//! Only the chains whose digit is zero take a hash, and there is the same number of
//! those in every valid signature. So the gates move those chains to the front, hash
//! them and move them back, rather than hash every chain.

use alloc::{vec, vec::Vec};
use core::array::from_fn;

use crate::hardware_wallet::{
    CHAINS, CONTEXT, COUNTER, FORS_HEIGHT, FORS_TREES, HEIGHTS, NODE, TOTAL_HEIGHT,
};
use hinoki::{BinaryCircuitBuilder as Builder, BinaryWire as Wire};

use blake2::{Seeded, add, hash, initial, lit as number};

/// Bits of the message digest after the position that must be zero.
const GRIND_BITS: usize = 6;
/// The number of one digits a one-time signature must have.
const DIGIT_SUM: usize = 91;
/// Chains with a zero digit, each of which takes one hash.
const STEPS: usize = CHAINS - DIGIT_SUM;

type Bits = Vec<Wire>;
type Index = [Wire; 32];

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
        let big = |x: &Index| -> Bits {
            let chunks = x.as_chunks::<8>().0.iter().rev();
            chunks.flatten().cloned().collect()
        };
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

/// Swaps rows `i` and `i + distance` when `flag` is set, with no gate where their
/// difference is constant.
fn conditional_swap(g: &mut Builder, slots: &mut [Bits], i: usize, distance: usize, flag: &Wire) {
    let (left, right) = slots.split_at_mut(i + distance);
    for (a, b) in left[i].iter_mut().zip(&mut right[0]) {
        let difference = g.xor(a, b).unwrap();
        let swap = match difference.constant_value() {
            Some(false) => continue,
            Some(true) => flag.clone(),
            None => g.and(flag, &difference).unwrap(),
        };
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
    short: Seeded<32>,
    long: Seeded<64>,
}

impl Hashes {
    /// The node that `data` hashes to at `addr`: BLAKE2s for one or two nodes, BLAKE2b
    /// for more, truncated.
    fn node(&mut self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        addr.extend_from_slice(data);
        let mut digest = if data.len() <= 2 * NODE {
            self.short.hash(g, &addr)
        } else {
            self.long.hash(g, &addr)
        };
        digest.truncate(NODE);
        digest
    }

    /// The root that `node`, at `index` in its tree, and its sibling `path` give.
    fn path(
        &mut self,
        g: &mut Builder,
        pos: &Position,
        index: &Index,
        mut node: Bits,
        path: &[Wire],
        kind: u8,
    ) -> Bits {
        for (level, other) in path.as_chunks::<NODE>().0.iter().enumerate() {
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
    fn fors(
        &mut self,
        g: &mut Builder,
        pos: &Position,
        digest: &[Wire],
        signature: &[Wire],
    ) -> Bits {
        let mut roots = Vec::new();
        let (openings, _) = signature.as_chunks::<{ (1 + FORS_HEIGHT) * NODE }>();
        for (tree, proof) in openings.iter().enumerate() {
            let mut index = extract(digest, FORS_HEIGHT * tree, FORS_HEIGHT);
            index[FORS_HEIGHT..].clone_from_slice(&number::<{ 32 - FORS_HEIGHT }>(tree as u64));
            let leaf = self.node(g, pos.address(3, 0, &index), &proof[..NODE]);
            roots.extend(self.path(g, pos, &index, leaf, &proof[NODE..], 3));
        }
        self.node(g, pos.address(4, 0, &number(0)), &roots)
    }

    /// The one-time public key that `signature`, a counter and one value per chain,
    /// gives for `message`. A chain whose digit is zero takes one hash and the others
    /// are their own ends.
    fn wots(
        &mut self,
        g: &mut Builder,
        pos: &Position,
        seed: &[Wire],
        message: &[Wire],
        signature: &[Wire],
        checks: &mut Bits,
    ) -> Bits {
        let address = pos.address(0, 0, &number(0));
        let block = [seed, &address, message, &signature[..COUNTER]].concat();
        let digits = hash(g, &initial::<32>(b"ZPQWOTv1"), &block);
        let mut rows: Vec<Bits> = signature[COUNTER..]
            .as_chunks::<NODE>()
            .0
            .iter()
            .map(|node| node.to_vec())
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
    let (seed, root) = pk.split_at(NODE);
    let (r, rest) = sig.split_at(NODE);
    let header = bytes(&[0, CONTEXT.len() as u8]);
    let message = [r, pk, &header, &bytes(CONTEXT), tx].concat();
    let inner = hash(g, &initial::<64>(b"ZPQMSGv1\0\0\0\0\0\0\0\0"), &message);
    let digest = hash(
        g,
        &initial::<64>(b"ZPQDGSv1\0\0\0\0\0\0\0\0"),
        &[r, seed, &inner].concat(),
    );
    let fors_bits = FORS_TREES * FORS_HEIGHT;
    let mut index = extract(&digest, fors_bits, TOTAL_HEIGHT);
    let mut checks: Bits = (0..GRIND_BITS)
        .map(|i| digest[(fors_bits + TOTAL_HEIGHT + i) ^ 7].clone())
        .collect();
    let mut hashes = Hashes {
        short: Seeded::new(g, seed),
        long: Seeded::new(g, seed),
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
    // Boolean OR, not parity: any wrong root bit, nonzero grinding bit or incorrect
    // digit sum must set the result.
    checks.into_iter().fold(Wire::constant(false), |bad, bit| {
        let delta = g.xor(&bad, &bit).unwrap();
        g.assign(delta, Some([bad, bit])).unwrap()
    })
}

/// Full-output BLAKE2s and BLAKE2b. All node truncation happens after compression.
mod blake2 {
    use super::{Builder, Wire, from_fn};
    use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::{IV, MIX_COLUMNS, SIGMA};
    use alloc::vec::Vec;
    use std::collections::HashMap;

    type Word<const W: usize> = [Wire; W];
    type State<const W: usize> = [Word<W>; 8];
    /// The column steps of a first round, by their four state words and two message
    /// words. Those state words are the same in every hash of one length from one state,
    /// and hashes of nearby tree nodes start with the same address, so many steps repeat.
    type FirstSteps<const W: usize> = HashMap<[Word<W>; 6], [Word<W>; 4]>;

    pub fn lit<const W: usize>(n: u64) -> Word<W> {
        from_fn(|i| Wire::constant((n >> i) & 1 == 1))
    }

    /// BLAKE2s starts from the high halves of BLAKE2b's words, and uses the first ten
    /// rows of its schedule.
    fn iv<const W: usize>() -> State<W> {
        assert!(W == 32 || W == 64);
        IV.map(|x| lit(x >> (64 - W)))
    }

    pub fn initial<const W: usize>(personal: &[u8]) -> State<W> {
        assert!(personal.is_empty() || personal.len() == W / 4);
        let mut h = iv::<W>();
        h[0] = xor(&h[0], &lit(0x01010000 | W as u64), 0);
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
                // maj(a, b, c) = a + (a + b)(a + c): a constant factor makes it affine,
                // so no product slot is needed.
                carry = match (p.constant_value(), other.constant_value()) {
                    (Some(false), _) | (_, Some(false)) => a[i].clone(),
                    (Some(true), _) => g.derive(g.xor(&a[i], &other).unwrap()).unwrap(),
                    (_, Some(true)) => g.derive(g.xor(&a[i], &p).unwrap()).unwrap(),
                    (None, None) => g.assign(a[i].clone(), Some([p, other])).unwrap(),
                };
            }
            g.derive(sum).unwrap()
        })
    }

    /// maj(a, b, c), as a temporary product unless a constant makes it affine.
    fn majority(g: &mut Builder, a: &Wire, b: &Wire, c: &Wire) -> Wire {
        let p = g.xor(a, b).unwrap();
        let q = g.xor(a, c).unwrap();
        match (p.constant_value(), q.constant_value()) {
            (Some(false), _) | (_, Some(false)) => a.clone(),
            (Some(true), _) => g.derive(g.xor(a, &q).unwrap()).unwrap(),
            (_, Some(true)) => g.derive(g.xor(a, &p).unwrap()).unwrap(),
            (None, None) => g.transient(a.clone(), [p, q]).unwrap(),
        }
    }

    /// a + b + c with temporary majorities and committed sum bits.
    fn add_three_temporary<const W: usize>(
        g: &mut Builder,
        a: &Word<W>,
        b: &Word<W>,
        c: &Word<W>,
    ) -> Word<W> {
        let parity: Word<W> = xor(&xor(a, b, 0), c, 0);
        let shifted: Word<W> = from_fn(|i| {
            if i == 0 {
                Wire::constant(false)
            } else {
                majority(g, &a[i - 1], &b[i - 1], &c[i - 1])
            }
        });
        let mut carry = Wire::constant(false);
        from_fn(|i| {
            let half = g.xor(&parity[i], &shifted[i]).unwrap();
            if i == 0 {
                return g.derive(half).unwrap();
            }
            let (y, z) = (&parity[i - 1], &shifted[i - 1]);
            let p = g.xor(&carry, y).unwrap();
            let q = g.xor(&carry, z).unwrap();
            // Commit every sum bit, so no output depends on a temporary product.
            let sum = g
                .assign(g.xor(&half, &carry).unwrap(), Some([p, q]))
                .unwrap();
            carry = g.xor(&sum, &half).unwrap();
            sum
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
        first_steps: &mut FirstSteps<W>,
    ) -> State<W> {
        assert!(bits.len() <= 16 * W);
        // Only speeds up verifying. The digest and proofs stay the same.
        g.projection_boundary();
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
            for (i, [a, b, c, d]) in MIX_COLUMNS.into_iter().enumerate() {
                let step = (round == 0 && i < 4).then(|| {
                    let word = |offset: usize| m[order[2 * i + offset]].clone();
                    let [a, b, c, d] = [a, b, c, d].map(|lane| v[lane].clone());
                    [a, b, c, d, word(0), word(1)]
                });
                if let Some(built) = step.as_ref().and_then(|step| first_steps.get(step)) {
                    for (lane, word) in [a, b, c, d].into_iter().zip(built) {
                        v[lane] = word.clone();
                    }
                    continue;
                }
                for (half, (s, t)) in rotations.into_iter().enumerate() {
                    let word = &m[order[2 * i + half]];
                    v[a] = if is_zero(word) {
                        add(g, &v[a], &v[b])
                    } else if g.temporary_carries() {
                        add_three_temporary(g, &v[a], &v[b], word)
                    } else {
                        let ab = add(g, &v[a], &v[b]);
                        add(g, &ab, word)
                    };
                    v[d] = xor(&v[d], &v[a], s);
                    v[c] = add(g, &v[c], &v[d]);
                    v[b] = xor(&v[b], &v[c], t);
                }
                if let Some(step) = step {
                    first_steps.insert(step, [a, b, c, d].map(|lane| v[lane].clone()));
                }
            }
        }
        from_fn(|i| xor(&h[i], &xor(&v[i], &v[i + 8], 0), 0).map(|b| g.derive(b).unwrap()))
    }

    /// Hashes that all start with one block, the padded public seed.
    pub struct Seeded<const W: usize> {
        state: State<W>,
        first_steps: FirstSteps<W>,
    }

    impl<const W: usize> Seeded<W> {
        pub fn new(g: &mut Builder, seed: &[Wire]) -> Self {
            let mut first_steps = FirstSteps::new();
            let state = compress(g, &initial(&[]), seed, 2 * W, false, &mut first_steps);
            Self { state, first_steps }
        }

        /// The digest of the seed's block and then `bits`.
        pub fn hash(&mut self, g: &mut Builder, bits: &[Wire]) -> Vec<Wire> {
            blocks(g, &self.state, 2 * W, bits, &mut self.first_steps)
        }
    }

    /// The digest of `bits` from the state `h`.
    pub fn hash<const W: usize>(g: &mut Builder, h: &State<W>, bits: &[Wire]) -> Vec<Wire> {
        blocks(g, h, 0, bits, &mut FirstSteps::new())
    }

    /// Hashes `bits` after the `count` bytes that gave the state `h`.
    fn blocks<const W: usize>(
        g: &mut Builder,
        h: &State<W>,
        mut count: usize,
        bits: &[Wire],
        first_steps: &mut FirstSteps<W>,
    ) -> Vec<Wire> {
        assert!(!bits.is_empty() && bits.len().is_multiple_of(8));
        let blocks = bits.chunks(16 * W);
        let n = blocks.len();
        let mut h = h.clone();
        for (i, block) in blocks.enumerate() {
            count += block.len() / 8;
            h = compress(g, &h, block, count, i + 1 == n, first_steps);
        }
        h.into_iter().flatten().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        backend::halo2_gadgets::utilities::hinoki::blake2b::binary::message_bits,
        circuit::halo2::recovery::tests::wallet::{BONSAI, SIGHASH},
        hardware_wallet::{PUBLIC_KEY_BYTES, SIGNATURE_BYTES},
    };

    /// The gates accept a signature from the v2 signer, and reject a one-bit change in
    /// each part of it, in its key and in the message.
    #[test]
    fn accepts_only_the_signed_message() {
        for g in [Builder::new(), Builder::new().with_temporary_carries()] {
            accepts_only_the_signed_message_with(g);
        }
    }

    fn accepts_only_the_signed_message_with(mut g: Builder) {
        let mut input =
            |bytes: usize| -> Bits { (0..8 * bytes).map(|_| g.input().unwrap()).collect() };
        let [tx, pk, sig] = [SIGHASH.len(), PUBLIC_KEY_BYTES, SIGNATURE_BYTES].map(&mut input);
        let rejected = verify_signature(&mut g, &tx, &pk, &sig);
        let rejected = g.wire_index(&rejected).unwrap();
        let circuit = g.build().unwrap();
        let rejects = |message: &[u8]| {
            let inputs: Vec<_> = message_bits(message).collect();
            circuit.evaluate(&inputs).unwrap()[rejected]
        };

        let signed = [SIGHASH.as_slice(), BONSAI].concat();
        assert!(!rejects(&signed));
        // The message, both halves of the key, the randomizer, a FORS secret, then the
        // counter, a chain and the last path node of each layer.
        let node = NODE / 8;
        let key = SIGHASH.len();
        let randomizer = key + PUBLIC_KEY_BYTES;
        let fors = randomizer + node;
        let layer = |index: usize| {
            fors + FORS_TREES * (1 + FORS_HEIGHT) * node
                + HEIGHTS[..index]
                    .iter()
                    .map(|height| COUNTER / 8 + (CHAINS + height) * node)
                    .sum::<usize>()
        };
        let mut changes = vec![0, key, key + node, randomizer, fors];
        for index in 0..HEIGHTS.len() {
            let chains = layer(index) + COUNTER / 8;
            changes.extend([layer(index), chains + 77 * node, layer(index + 1) - 1]);
        }
        assert_eq!(layer(HEIGHTS.len()), signed.len());
        for byte in changes {
            let mut changed = signed.clone();
            changed[byte] ^= 0x10;
            assert!(rejects(&changed), "byte {byte}");
        }
    }

    /// A changed counter also changes the root, so only this isolates the digit sum.
    #[test]
    fn accepts_only_the_digit_sum() {
        for ones in [0, DIGIT_SUM - 1, DIGIT_SUM, DIGIT_SUM + 1, CHAINS] {
            let digits: Bits = (0..CHAINS).map(|i| Wire::constant(i < ones)).collect();
            let mut checks = Vec::new();
            compact(
                &mut Builder::new(),
                &digits,
                &mut vec![Vec::new(); CHAINS],
                &mut checks,
            );
            let accepted = checks.iter().all(|bit| bit.constant_value() == Some(false));
            assert_eq!(accepted, ones == DIGIT_SUM, "{ones} ones");
        }
    }
}
