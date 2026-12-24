//! Bonsai Lite signature verification in a Hinoki binary circuit.
//! Ordinary verification uses the actual width of each short hash. Aligned
//! verification groups repeated rounds by giving later single nodes the
//! same layout as parents. Both paths share the public seed block.
//! The caller must constrain the returned failure bit to zero and authenticate
//! the public key separately.

mod witness;

use super::super::super::SIGHASH_BYTES;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::temporary::{self, Prefix};
use alloc::vec::Vec;
use core::array::from_fn;
use hinoki::{BinaryCircuitBuilder as Builder, BinaryWire as Wire};

/// Number of single-node hashes in the shorter aligned group.
const SHORT_NODES: usize = 64;
const NODE: usize = 144;
/// Node width and public key (seed, root) in bytes.
const BYTES: usize = NODE / 8;
const KEY: usize = 2 * BYTES;
const CONTEXT: &[u8; 6] = b"ZcashT";
/// Bonsai Lite domain separators, padded to the BLAKE2 personalization field.
const MESSAGE_DOMAIN: &[u8; 16] = b"ZPQMSGv1\0\0\0\0\0\0\0\0";
const DIGEST_DOMAIN: &[u8; 16] = b"ZPQDGSv1\0\0\0\0\0\0\0\0";
const WOTS_DOMAIN: &[u8; 8] = b"ZPQWOTv1";
type Bits = Vec<Wire>;
type Index = [Wire; 32];

fn number<const W: usize>(n: u64) -> [Wire; W] {
    from_fn(|i| Wire::constant((n >> i) & 1 == 1))
}

fn bytes(data: &[u8]) -> Bits {
    data.iter().flat_map(|b| number::<8>(*b as u64)).collect()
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
    layer: u8,
    tree: Index,
    leaf: Index,
}
impl Position {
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
    fn address(&self, kind: u8, middle: usize, last: &Index) -> Bits {
        let mut v = bytes(&[self.layer, 0, 0, 0, 0]);
        let big = |x: &Index| {
            x.as_chunks::<8>()
                .0
                .iter()
                .rev()
                .flatten()
                .cloned()
                .collect::<Bits>()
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

fn conditional_swap(g: &mut Builder, slots: &mut [Bits], i: usize, distance: usize, flag: &Wire) {
    let (left, right) = slots.split_at_mut(i + distance);
    for (a, b) in left[i].iter_mut().zip(&mut right[0]) {
        let difference = g.xor(a, b).unwrap();
        let swap = g.and(flag, &difference).unwrap();
        *a = g.derive(g.xor(a, &swap).unwrap()).unwrap();
        *b = g.derive(g.xor(b, &swap).unwrap()).unwrap();
    }
}

/// The address plus one or two nodes fits the final BLAKE2s block.
/// Only aligned projection needs matching input widths across hashes.
fn short_node(
    g: &mut Builder,
    state: &Prefix<32>,
    message: &[Wire],
    budget: &core::cell::Cell<usize>,
) -> Bits {
    const ADDRESS_BYTES: usize = 22;
    const SINGLE: usize = ADDRESS_BYTES + BYTES;
    const PARENT: usize = SINGLE + BYTES;
    if !g.aligned_projection_enabled() {
        // Use the message's own word count and keep every literal zero constant.
        // The gadget still assigns derived inputs and counts the exact bytes.
        return state.finish(g, message, BYTES, 0, |_| true).unwrap();
    }
    let short = message.len() == SINGLE * 8 && budget.get() > 0;
    if short {
        budget.set(budget.get() - 1);
    }
    let bytes = if short { SINGLE } else { PARENT };
    // High address bytes and trailing padding are fixed across these hashes.
    state
        .finish(g, message, BYTES, bytes.div_ceil(4), |byte| {
            matches!(byte, 0..=6 | 14..=16 | 18..=19) || byte >= PARENT
        })
        .unwrap()
}

struct Hashes {
    compact_nodes: core::cell::Cell<usize>,
    short: Prefix<32>,
    long: Prefix<64>,
}
impl Hashes {
    fn node(&self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        addr.extend_from_slice(data);
        let mut digest = if data.len() <= 2 * NODE {
            short_node(g, &self.short, &addr, &self.compact_nodes)
        } else {
            self.long.finish(g, &addr).unwrap()
        };
        digest.truncate(NODE);
        digest
    }
    fn path(
        &self,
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
                let [left, right] = ordered_pair(g, &index[level], &node[i], delta);
                pair[i] = left;
                pair[i + NODE] = right;
            }
            let address = pos.address(kind, level + 1, &shift(index, level + 1));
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
            index[height..].clone_from_slice(&number::<32>(tree as u64)[..32 - height]);
            let leaf = self.node(g, pos.address(3, 0, &index), &proof[..NODE]);
            roots.extend(self.path(g, pos, &index, leaf, &proof[NODE..], 3));
        }
        self.node(g, pos.address(4, 0, &number(0)), &roots)
    }
}
fn message_digest(g: &mut Builder, tx: &[Wire], pk: &[Wire], r: &[Wire]) -> Bits {
    let seed = &pk[..NODE];
    let header = bytes(&[0, CONTEXT.len() as u8]);
    let message = [r, pk, &header, &bytes(CONTEXT), tx].concat();
    let inner = temporary::hash(g, MESSAGE_DOMAIN, &message).unwrap();
    temporary::hash(g, DIGEST_DOMAIN, &[r, seed, &inner].concat()).unwrap()
}

fn finish(g: &mut Builder, mut checks: Bits, node: &[Wire], root: &[Wire]) -> Wire {
    assert_eq!(node.len(), root.len());
    for (a, b) in node.iter().zip(root) {
        checks.push(g.xor(a, b).unwrap());
    }
    // Boolean OR, not parity. Any wrong root bit, nonzero leading bit or
    // incorrect digit sum makes the public zero limb impossible to satisfy.
    checks.into_iter().fold(Wire::constant(false), |bad, bit| {
        let delta = g.xor(&bad, &bit).unwrap();
        g.assign(delta, Some([bad, bit])).unwrap()
    })
}

const CHAINS: usize = NODE;
/// Fixed Bonsai Lite digit sum.
fn sum() -> usize {
    91
}
/// Chains with a zero digit, each of which needs one hash.
fn hashes() -> usize {
    CHAINS - sum()
}

/// Seven bits cover all possible counts of skipped chains (at most 91).
const SWITCH_BITS: usize = 7;

fn switch_sources(d: usize) -> impl Iterator<Item = usize> {
    // At this stage a zero of rank r with x ones before it is at
    // r + d * floor(x/d). Only odd multiples of d can move. There
    // are HASHES possible ranks. Use the union in ascending order.
    let mut sources = [false; CHAINS];
    for start in (d..=sum()).step_by(2 * d) {
        sources[start..start + hashes()].fill(true);
    }
    (d..CHAINS).filter(move |&i| sources[i])
}

/// Add one binary digit to the running count of skipped chains.
fn increment(g: &mut Builder, count: &[Wire; 8], digit: &Wire) -> [Wire; 8] {
    let mut carry = digit.clone();
    from_fn(|i| {
        let bit = &count[i];
        let sum = g.xor(bit, &carry).unwrap();
        if i + 1 < count.len() {
            // Preserve the carry gate and operand order of the original adder.
            let factors = if i == 0 {
                [sum.clone(), bit.clone()]
            } else {
                [bit.clone(), sum.clone()]
            };
            carry = g.assign(bit.clone(), Some(factors)).unwrap();
        }
        g.derive(sum).unwrap()
    })
}

type Switch = (usize, usize, Wire);

// The signed values travel with their original chain numbers. A zero digit
// needs an F hash. A one digit bypasses every switch unless displaced by a
// zero, and is restored by the inverse permutation after hashing.
fn compact(g: &mut Builder, digits: &[Wire], rows: &mut [Bits], checks: &mut Bits) -> Vec<Switch> {
    assert_eq!(rows.len(), CHAINS);
    let mut skipped = number::<8>(0);
    for (i, row) in rows.iter_mut().enumerate() {
        let digit = &digits[i ^ 7];
        let active = g.xor(digit, &Wire::constant(true)).unwrap();
        row.extend(number::<8>(i as u64));
        for bit in (0..SWITCH_BITS).rev() {
            row.push(g.and(&active, &skipped[bit]).unwrap());
        }
        skipped = increment(g, &skipped, digit);
    }
    // Eight bits cover even the all-ones input. Check the full sum before
    // relying on its bound to omit unreachable switches.
    for (a, b) in skipped.iter().zip(number::<8>(sum() as u64)) {
        checks.push(g.xor(a, &b).unwrap());
    }
    let mut switches = Vec::new();
    for bit in 0..SWITCH_BITS {
        let d = 1 << bit;
        let flags: Vec<_> = rows.iter_mut().map(|r| r.pop().unwrap()).collect();
        for i in switch_sources(d) {
            conditional_swap(g, rows, i - d, d, &flags[i]);
            switches.push((i - d, d, flags[i].clone()));
        }
    }
    switches
}

fn restore(g: &mut Builder, rows: &mut [Bits], switches: Vec<Switch>) {
    for (i, d, flag) in switches.into_iter().rev() {
        conditional_swap(g, rows, i, d, &flag);
    }
}

impl Hashes {
    fn compact_wots(
        &self,

        g: &mut Builder,
        pos: &Position,
        seed: &[Wire],
        message: &[Wire],
        sig: &[Wire],
        checks: &mut Bits,
    ) -> Bits {
        let addr = pos.address(0, 0, &number(0));
        let block = [seed, &addr, message, &sig[..32]].concat();
        assert_eq!(block.len(), (2 * BYTES + 4 + 22) * 8);
        let digits = temporary::hash_256s(g, WOTS_DOMAIN, &block).unwrap();
        let (chains, trailing) = sig[32..].as_chunks::<NODE>();
        assert!(trailing.is_empty());
        let mut rows: Vec<_> = chains.iter().map(|chain| chain.to_vec()).collect();
        // The private witness may supply values in slot order. Derive
        // the original chain addresses and the entire inverse permutation
        // inside the circuit. Every signature element is used exactly once.
        let mut tags = vec![vec![]; CHAINS];
        let switches = compact(g, &digits, &mut tags, checks);
        for i in 0..hashes() {
            let mut address = addr.clone();
            let start = tags[i].len() - 8;
            address[17 * 8..18 * 8].clone_from_slice(&tags[i][start..]);
            rows[i] = self.node(g, address, &rows[i]);
        }
        restore(g, &mut rows, switches);
        self.node(g, pos.address(1, 0, &number(0)), &rows.concat())
    }
}

const HEIGHTS: [usize; 2] = [9, 11];
const TREES: usize = 18;
const FORS_HEIGHT: usize = 10;
const FORS_BYTES: usize = TREES * (FORS_HEIGHT + 1) * BYTES;
const SIG_BYTES: usize =
    BYTES + FORS_BYTES + HEIGHTS.len() * (4 + CHAINS * BYTES) + (HEIGHTS[0] + HEIGHTS[1]) * BYTES;

fn signature(g: &mut Builder, tx: &[Wire], pk: &[Wire], sig: &[Wire]) -> Wire {
    let heights = HEIGHTS;
    let (seed, root) = pk.split_at(NODE);
    let (r, rest) = sig.split_at(NODE);
    let digest = message_digest(g, tx, pk, r);
    let (trees, fors_height, forced) = (TREES, FORS_HEIGHT, 6);
    let (fors_bits, total): (usize, usize) = (trees * fors_height, heights.iter().sum());
    let mut index = extract(&digest, fors_bits, total);
    let hashes = Hashes {
        compact_nodes: core::cell::Cell::new(SHORT_NODES),
        short: Prefix::blake2s(g, seed).unwrap(),
        long: Prefix::blake2b(g, seed).unwrap(),
    };
    let (fors, mut rest) = rest.split_at(8 * FORS_BYTES);
    let mut node = hashes.fors(
        g,
        &Position::new(0, &index, heights[0]),
        &digest,
        fors,
        fors_height,
    );
    // The forced bits follow the FORS indices and the position.
    let mut checks: Bits = (0..forced)
        .map(|i| digest[(fors_bits + total + i) ^ 7].clone())
        .collect();
    for (layer, &height) in heights.iter().enumerate() {
        let pos = Position::new(layer as u8, &index, height);
        let (wots, tail) = rest.split_at(32 + CHAINS * NODE);
        let (path, remaining) = tail.split_at(height * NODE);
        rest = remaining;
        let leaf = hashes.compact_wots(g, &pos, seed, &node, wots, &mut checks);
        node = hashes.path(g, &pos, &pos.leaf, leaf, path, 2);
        index = pos.tree;
    }
    assert!(rest.is_empty());
    if g.aligned_projection_enabled() {
        assert_eq!(hashes.compact_nodes.get(), 0);
    }
    finish(g, checks, &node, root)
}

#[test]
fn aligned_rounds_group_derived_nodes_and_mixed_width_parents() {
    // Hinoki groups at least eight matching blocks. After the short group,
    // neither width alone has enough members to form the second group.
    const GROUP: usize = 8;
    let mut g = Builder::new()
        .with_constant_folding()
        .with_aligned_projection();
    let seed: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let state = Prefix::blake2s(&mut g, &seed).unwrap();
    let budget = core::cell::Cell::new(GROUP);
    let [a, b] = from_fn(|_| g.input().unwrap());
    let derived = g.derive(a.xor(&b).unwrap()).unwrap();
    let position = Position::new(0, &number(0), HEIGHTS[0]);
    for i in 0..2 * GROUP {
        let mut message = position.address(0, 0, &number(i as u64));
        message.extend(core::iter::repeat_n(derived.clone(), NODE));
        if i >= GROUP && i % 2 == 1 {
            message.extend_from_slice(&seed);
        }
        short_node(&mut g, &state, &message, &budget);
    }
    let projection = g.build().unwrap().aligned_projection().unwrap();
    assert_eq!(projection.grouped_blocks, 2 * GROUP);
}

#[test]
fn node_prefix_matches_blake2s_before_and_after_the_budget_runs_out() {
    // First 18 bytes of BLAKE2s-256 over a zero-padded seed block,
    // a 22-byte zero address and one or two nodes, computed with hashlib.
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let seed: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let state = Prefix::blake2s(&mut g, &seed).unwrap();
    let budget = core::cell::Cell::new(1);
    let mut inputs: Vec<u8> = (0..18).collect();
    let mut outputs = Vec::new();
    for len in [36u8, 18, 18] {
        let mut message = vec![Wire::constant(false); 22 * 8];
        inputs.extend(0..len);
        message.extend((0..usize::from(len) * 8).map(|_| g.input().unwrap()));
        let digest = short_node(&mut g, &state, &message, &budget);
        assert_eq!(budget.get(), usize::from(len == 36));
        outputs.push(
            digest
                .iter()
                .map(|w| g.wire_index(w).unwrap())
                .collect::<Vec<_>>(),
        );
    }
    let input = inputs
        .into_iter()
        .flat_map(super::byte_bits)
        .collect::<Vec<_>>();
    let witness = g.build().unwrap().evaluate(&input).unwrap();
    for (slots, expected) in outputs.iter().zip([
        "a0ec3193154ec363174ddf0a1756757506c0",
        "8578b4b290ffb507f0e6cc78b49f651547ab",
        "8578b4b290ffb507f0e6cc78b49f651547ab",
    ]) {
        let bits: Vec<_> = slots.iter().map(|&slot| witness[slot]).collect();
        assert_eq!(
            bits,
            hex::decode(expected)
                .unwrap()
                .into_iter()
                .flat_map(super::byte_bits)
                .collect::<Vec<_>>()
        );
    }
}

fn ordered_pair(g: &mut Builder, direction: &Wire, node: &Wire, delta: Wire) -> [Wire; 2] {
    // The product toggles the left bit only when the children differ and
    // direction selects the sibling. XOR with their difference gives the other bit.
    let left = g
        .assign(node.clone(), Some([direction.clone(), delta.clone()]))
        .unwrap();
    let right = g.assign(g.xor(&left, &delta).unwrap(), None).unwrap();
    [left, right]
}

#[test]
fn path_pair_preserves_both_children_in_either_direction() {
    let mut g = Builder::new().with_constant_folding();
    let [direction, node, sibling] = core::array::from_fn(|_| g.input().unwrap());
    let delta = g.xor(&node, &sibling).unwrap();
    let slots =
        ordered_pair(&mut g, &direction, &node, delta).map(|bit| g.wire_index(&bit).unwrap());
    let circuit = g.build().unwrap();
    for i in 0..8 {
        let [swap, a, b] = [1, 2, 4].map(|mask| i & mask != 0);
        let witness = circuit.evaluate(&[swap, a, b]).unwrap();
        assert_eq!(
            slots.map(|slot| witness[slot]),
            if swap { [b, a] } else { [a, b] }
        );
    }
}

/// Compare the failure wire with the native verifier on the same fixed-width inputs.
#[test]
fn signature_binds_the_transaction_key_and_signature() {
    let ordinary = check_signature(Builder::new().with_constant_folding());
    let aligned = check_signature(
        Builder::new()
            .with_constant_folding()
            .require_aligned_projection(),
    );
    assert!(
        ordinary < aligned,
        "ordinary hashes should omit alignment padding"
    );
}

fn check_signature(mut g: Builder) -> usize {
    use bonsai_reference::lite::{self, KeyMode, SigningKey, params};

    // Start with Bonsai's public Hinoki vectors, then vary each input independently.
    const DIGEST: [u8; SIGHASH_BYTES] = [0x5a; SIGHASH_BYTES];
    let other_digest = from_fn(|i| i as u8);
    let mut records = Vec::new();
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        for alternate_key in [false, true] {
            let mut secret = from_fn(|i| if alternate_key { !(i as u8) } else { i as u8 });
            let seed = from_fn(|i| {
                let byte = (i + lite::PUBLIC_KEY_BYTES + params::N * mode as usize) as u8;
                if alternate_key { !byte } else { byte }
            });
            let key = SigningKey::from_seed(mode, &mut secret, seed);
            for digest in [DIGEST, other_digest] {
                let sig = key.sign(&digest, b"ZcashT").unwrap();
                records.push((mode, key.public_key(), digest, sig));
            }
        }
    }

    let aligned = g.aligned_projection_enabled();
    let inputs: Bits = (0..(SIGHASH_BYTES + KEY + SIG_BYTES) * 8)
        .map(|_| g.input().unwrap())
        .collect();
    let (tx, rest) = inputs.split_at(SIGHASH_BYTES * 8);
    let (pk, sig) = rest.split_at(KEY * 8);
    let invalid = signature(&mut g, tx, pk, sig);
    let slot = g.wire_index(&invalid).unwrap();
    let circuit = g.build().unwrap();
    assert_eq!(circuit.aligned_projection().is_some(), aligned);

    for (mode, public_key, tx_digest, signature) in &records {
        let check = |case: &str,
                     digest: &[u8; SIGHASH_BYTES],
                     key: &[u8; KEY],
                     sig: &[u8; SIG_BYTES],
                     expected: bool| {
            let native = lite::verify(key, digest, CONTEXT, sig);
            assert_eq!(native, expected, "native {mode:?} {case}");
            let witness: Vec<_> = digest
                .iter()
                .chain(key)
                .chain(&witness::pack(digest, key, sig))
                .copied()
                .flat_map(super::byte_bits)
                .collect();
            let accepted = !circuit.evaluate(&witness).unwrap()[slot];
            assert_eq!(accepted, native, "{mode:?} {case}");
        };
        check("valid", tx_digest, public_key, signature, true);
        let mut digest = *tx_digest;
        digest[0] ^= 1;
        check("changed transaction", &digest, public_key, signature, false);
        for (case, offset) in [("public seed", 0), ("public root", params::N)] {
            let mut changed = *public_key;
            changed[offset] ^= 1;
            check(case, tx_digest, &changed, signature, false);
        }

        // Exercise each signature component on the original digest.
        if *tx_digest != DIGEST {
            continue;
        }
        // Each case changes one byte in a different part of the signed record.
        let wots = params::N + params::FORS_TREES * params::FORS_PROOF_BYTES;
        for (case, offset) in [
            ("randomizer", 0),
            ("FORS opening", params::N),
            ("WOTS counter", wots),
            ("WOTS chain", wots + params::WOTS_COUNTER_BYTES),
            ("lower path", wots + params::WOTS_BYTES),
            ("upper path", lite::SIGNATURE_BYTES - 1),
        ] {
            let mut changed = *signature;
            changed[offset] ^= 1;
            check(case, tx_digest, public_key, &changed, false);
        }
    }
    circuit.bit_count()
}
