//! Bonsai Lite signature verification in a Hinoki binary circuit.
//! The verifier uses a shorter template for the first 64 eligible single-node
//! hashes, reuses wires, and shares path ordering work.
//! The caller must constrain the returned failure bit to zero and authenticate
//! the public key separately.

pub(in super::super) mod witness;

#[cfg(test)]
use super::super::super::SIGHASH_BYTES;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::temporary::{self, Prefix};
use crate::hardware_wallet::{
    FORS_HEIGHT, FORS_TREES as TREES, HEIGHTS, SIGNATURE_BYTES as SIG_BYTES,
};
use alloc::vec::Vec;
use core::array::from_fn;
use hinoki::{BinaryCircuitBuilder as Builder, BinaryWire as Wire, InputBits};

/// Only the first group of single-node hashes uses the shorter block layout.
const SHORT_NODES: usize = 64;
const NODE: usize = 144;
/// Node width and public key (seed, root) in bytes.
const BYTES: usize = NODE / 8;
const KEY: usize = 2 * BYTES;
/// The signing context of Bonsai's public Hinoki vectors.
#[cfg(test)]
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
        // Two literals differ or not whatever the witness is, and need no gate.
        let swap = match difference.constant_value() {
            Some(true) => flag.clone(),
            Some(false) => Wire::constant(false),
            None => g.and(flag, &difference).unwrap(),
        };
        *a = g.derive(g.xor(a, &swap).unwrap()).unwrap();
        *b = g.derive(g.xor(b, &swap).unwrap()).unwrap();
    }
}

/// The bytes of an address, of an address and a node, and of an address
/// and two nodes. Each fits the final BLAKE2s block.
const ADDRESS_BYTES: usize = 22;
const SINGLE: usize = ADDRESS_BYTES + BYTES;
const PARENT: usize = SINGLE + BYTES;

/// Whether a literal zero of a node's final block may stay a constant: the
/// high address bytes and the trailing padding are fixed across the hashes.
fn fixed_zero(byte: usize) -> bool {
    matches!(byte, 0..=6 | 14..=16 | 18..=19) || byte >= PARENT
}

/// The address plus one or two nodes fits the final BLAKE2s block.
/// Keep the first group of single nodes short, then share the parent layout.
fn short_node(
    g: &mut Builder,
    state: &Prefix<32>,
    message: &[Wire],
    budget: &core::cell::Cell<usize>,
) -> Bits {
    let short = message.len() == SINGLE * 8 && budget.get() > 0;
    if short {
        budget.set(budget.get() - 1);
    }
    let bytes = if short { SINGLE } else { PARENT };
    state
        .finish(g, message, BYTES, bytes.div_ceil(4), fixed_zero)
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
        let (state, literals) = self.short.parts();
        for (level, other) in path.as_chunks::<NODE>().0.iter().enumerate() {
            let mut address = pos.address(kind, level + 1, &shift(index, level + 1));
            // A level orders its two children and hashes them with its
            // address. The literal bits of the address are all that tell
            // one level from another, and the hash reads each from a slot
            // that every node shares. With those slots in their places a
            // level has only wires, so the levels are a run that is built
            // once and copied, for every level of every path. A level that
            // has a literal with no slot yet is built, and makes the slot.
            self.short.literal_slots(g, &mut address, fixed_zero);
            let direction = core::slice::from_ref(&index[level]);
            let inputs = [&node[..], other, direction, &address, state];
            let mut parent = vec![Wire::constant(false); NODE];
            g.repeated_run(&[literals], &inputs, &mut parent, path_level)
                .unwrap();
            node = parent;
        }
        node
    }
    fn fors(
        &self,
        g: &mut Builder,
        pos: &Position,
        digest: &[Wire],
        signature: InputBits,
        height: usize,
    ) -> Bits {
        let mut roots = Vec::new();
        let mut rest = signature;
        for tree in 0..signature.len() / ((height + 1) * NODE) {
            // The wires of a tree are made for the tree alone, in the room
            // that the tree before it left.
            let (proof, after) = rest.split_at((height + 1) * NODE);
            rest = after;
            let proof = proof.to_vec();
            let mut index = extract(digest, height * tree, height);
            index[height..].clone_from_slice(&number::<32>(tree as u64)[..32 - height]);
            let leaf = self.node(g, pos.address(3, 0, &index), &proof[..NODE]);
            roots.extend(self.path(g, pos, &index, leaf, &proof[NODE..], 3));
        }
        self.node(g, pos.address(4, 0, &number(0)), &roots)
    }
}

/// The bytes that frame a signing context: a zero, then its length. Bonsai's signer and
/// verifier refuse a context of more than 255 bytes, which doesn't fit that byte.
fn context_header(context: &[u8]) -> [u8; 2] {
    let length = u8::try_from(context.len()).expect("a Bonsai context is at most 255 bytes");
    [0, length]
}

/// A cast would wrap the length, and hash a long context as a short one and more message.
#[test]
#[should_panic(expected = "a Bonsai context is at most 255 bytes")]
fn a_context_too_long_for_its_length_byte_is_refused() {
    use zpq_blake2_144::MAX_CONTEXT_BYTES;

    assert_eq!(context_header(&[0; MAX_CONTEXT_BYTES]), [0, u8::MAX]);
    context_header(&[0; MAX_CONTEXT_BYTES + 1]);
}

fn message_digest(g: &mut Builder, context: &[u8], tx: &[Wire], pk: &[Wire], r: &[Wire]) -> Bits {
    let seed = &pk[..NODE];
    let header = bytes(&context_header(context));
    let message = [r, pk, &header, &bytes(context), tx].concat();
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

/// The switches that one stage of the routing network puts on one subsequence of
/// the chains: the positions `base`, `base + stride`, `base + 2 * stride` and so on.
///
/// A switch joins two neighbours of the subsequence. A subsequence of odd length
/// leaves its first position out, so its switches start at the second.
struct Run {
    stride: usize,
    base: usize,
    /// Whether the subsequence has an odd length.
    odd: bool,
    pairs: usize,
}

impl Run {
    /// The lower position of each switch. The upper one is `stride` above it.
    fn switches(&self) -> impl Iterator<Item = usize> + use<> {
        let (stride, start) = (self.stride, self.base + usize::from(self.odd) * self.stride);
        (0..self.pairs).map(move |pair| start + 2 * pair * stride)
    }
}

/// The routing network that moves `active` marked entries of `width` to the front,
/// in their order. It is a fixed list of switches, which depends on no value.
///
/// # What a stage does
///
/// The stages have the strides 1, 2, 4 and so on below `width`. Number the marked
/// entries 0, 1, 2 and so on in their original order, and call that number the
/// rank. Before the stage of stride `d`, the entry of rank `r` is at a position
/// congruent to `r` modulo `d`. After it, the position is congruent to `r` modulo
/// `2 * d`. The last stride is at least half of `width`, so in the end the entry of
/// rank `r` is at position `r`.
///
/// The stage of stride `d` handles each subsequence `base`, `base + d`, and so on
/// by itself. By the invariant the marked entries of the subsequence have the ranks
/// `base`, `base + d`, `base + 2 * d` and so on, and they are in that order. Count
/// places along the subsequence from zero. The stage must move the marked entries
/// that are first, third, fifth and so on to even places, and the others to odd
/// places, which makes their positions right modulo `2 * d`.
///
/// It does so with one switch for each two neighbouring places. Let `p` be the
/// parity of the number of marked entries before the pair, and `a` the mark of
/// the lower entry of the pair.
///
/// - If the lower place is even, the pair swaps unless exactly one of `p` and `a`
///   is set. A marked lower entry stays when it belongs at an even place (`p`
///   clear), and an unmarked one stays when the upper entry, if it is marked,
///   belongs at an odd place (`p` set).
/// - If the lower place is odd, the rule is the opposite: the pair swaps when
///   exactly one of `p` and `a` is set.
///
/// A pair has at most two marked entries, which have neighbouring ranks and so
/// go to different places of the pair. Marked entries therefore never leave their
/// pair, and two of them that go on to the same subsequence of the next stage
/// keep their order.
///
/// A subsequence of odd length pairs its places from the second. Its first entry
/// stays at place zero, which is right for it if it is marked, and its mark counts
/// in `p`. Every pair then has an odd lower place.
///
/// # What is left out
///
/// Positions are congruent to ranks modulo `d` and ranks are below `active`, so a
/// subsequence with `base >= active` has no marked entry and needs no switch.
/// That holds only when exactly `active` entries are marked. The circuit checks
/// that count, and separately that the first `active` entries are marked in the
/// end.
///
/// The unmarked entries end in an order that follows from the switches and has
/// no simpler description. [`witness::pack`] applies the same switches.
fn runs(width: usize, active: usize) -> impl Iterator<Item = Run> {
    core::iter::successors(Some(1), |stride| Some(2 * stride))
        .take_while(move |&stride| stride < width)
        .flat_map(move |stride| {
            (0..stride.min(active)).map(move |base| {
                let length = (width - base).div_ceil(stride);
                Run {
                    stride,
                    base,
                    odd: length % 2 == 1,
                    pairs: length / 2,
                }
            })
        })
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

// The signed values travel with their original chain numbers and a mark, which
// is set for a zero digit. A zero digit needs an F hash, and the network of
// [`runs`] moves the chains that have one to the front. The inverse permutation
// restores every chain after hashing.
//
// The gates are the same in every layer, each with its own digits, so they
// are a run that the first layer builds and the others copy.
fn compact(g: &mut Builder, digits: &[Wire], rows: &mut [Bits], checks: &mut Bits) -> Vec<Switch> {
    assert_eq!(rows.len(), CHAINS);
    let places: Vec<_> = switch_places().collect();
    let mut wires = vec![Wire::default(); CHAINS * 8 + compact_checks() + places.len()];
    g.repeated_run(&[], &[&digits[..CHAINS]], &mut wires, compact_gates)
        .unwrap();
    let (tags, rest) = wires.split_at(CHAINS * 8);
    let (failed, flags) = rest.split_at(compact_checks());
    for (row, tag) in rows.iter_mut().zip(tags.as_chunks::<8>().0) {
        row.extend_from_slice(tag);
    }
    checks.extend_from_slice(failed);
    (places.into_iter().zip(flags))
        .map(|((low, stride), flag)| (low, stride, flag.clone()))
        .collect()
}

/// The checks of [`compact`]: the bits of the digit sum, and a mark for
/// each chain that is hashed.
fn compact_checks() -> usize {
    8 + hashes()
}

/// The gates of [`compact`], as a run for [`Builder::repeated_run`]: from
/// the digits, the number of the chain in each row, then the checks, then
/// the flag of each switch in the order of [`switch_places`].
fn compact_gates(
    g: &mut Builder,
    _: &[usize],
    inputs: &[&[Wire]],
    outputs: &mut [Wire],
) -> Result<(), &'static str> {
    let &[digits] = inputs else {
        return Err("compacting takes the digits");
    };
    if digits.len() != CHAINS {
        return Err("a digit for each chain");
    }
    let mut rows = vec![Bits::new(); CHAINS];
    let mut checks = Bits::with_capacity(compact_checks());
    let mut skipped = number::<8>(0);
    for (i, row) in rows.iter_mut().enumerate() {
        let digit = &digits[i ^ 7];
        row.extend(number::<8>(i as u64));
        row.push(g.xor(digit, &Wire::constant(true))?);
        skipped = increment(g, &skipped, digit);
    }
    // Eight bits cover even the all-ones input. Check the full sum before
    // relying on its bound to omit unreachable switches.
    for (a, b) in skipped.iter().zip(number::<8>(sum() as u64)) {
        checks.push(g.xor(a, &b)?);
    }
    let mark = |rows: &[Bits], i: usize| rows[i].last().unwrap().clone();
    let mut flags = Bits::new();
    for run in runs(CHAINS, hashes()) {
        // The parity of the marks before each pair.
        let mut parity = if run.odd {
            mark(&rows, run.base)
        } else {
            Wire::constant(false)
        };
        for low in run.switches() {
            let [a, b] = [low, low + run.stride].map(|i| mark(&rows, i));
            let before = g.xor(&parity, &a)?;
            let flag = g.xor(&before, &Wire::constant(!run.odd))?;
            parity = g.derive(g.xor(&before, &b)?)?;
            conditional_swap(g, &mut rows, low, run.stride, &flag);
            flags.push(flag);
        }
    }
    // The chains at the front are hashed. Each of them must have a zero digit,
    // whatever the switches did. With the sum above, no other chain has one.
    for (i, row) in rows.iter_mut().enumerate() {
        let mark = row.pop().unwrap();
        if i < hashes() {
            checks.push(g.xor(&mark, &Wire::constant(true))?);
        }
    }
    // The gates are a block of their own, as they are with the hashes
    // that follow, which begin one.
    g.projection_boundary();
    let wires = (rows.into_iter().flatten()).chain(checks).chain(flags);
    if outputs.len() != CHAINS * 8 + compact_checks() + switch_places().count() {
        return Err("compacting gives the chain numbers, the checks and the flags");
    }
    for (output, wire) in outputs.iter_mut().zip(wires) {
        *output = wire;
    }
    Ok(())
}

/// Undo the switches of [`compact`] on `nodes`, which are the rows one
/// after another, a node each. Returns `before` and then the rows as they
/// were: the hash of the rows reads them after its address, and they are
/// too large to write in one place and move to another.
///
/// The switches are the same in every layer, each with its own flag, so
/// the gates are a block that is built once and copied.
fn restore(g: &mut Builder, nodes: &[Wire], switches: Vec<Switch>, before: Bits) -> Bits {
    assert_eq!(nodes.len(), CHAINS * NODE);
    let flags: Bits = switches.into_iter().map(|(_, _, flag)| flag).collect();
    let mut restored = before;
    let start = restored.len();
    restored.resize(start + nodes.len(), Wire::constant(false));
    g.repeated_block(&[], &[nodes, &flags], &mut restored[start..], undo_switches)
        .unwrap();
    restored
}

/// Where [`compact`] makes its switches, in its order: the first row of
/// each and how far the second is from it.
fn switch_places() -> impl Iterator<Item = (usize, usize)> {
    runs(CHAINS, hashes()).flat_map(|run| run.switches().map(move |low| (low, run.stride)))
}

/// The functions of the blocks that the signature check builds once and
/// copies, apart from its compressions.
#[cfg(feature = "multicore")]
pub(super) fn block_bodies() -> [hinoki::BlockBody; 2] {
    [undo_switches, order_children]
}

/// The gates of [`restore`]: the nodes and then the flag of each switch.
fn undo_switches(
    g: &mut Builder,
    _: &[usize],
    inputs: &[&[Wire]],
    outputs: &mut [Wire],
) -> Result<(), &'static str> {
    let &[nodes, flags] = inputs else {
        return Err("restoring takes the nodes and the flags of the switches");
    };
    let mut rows: Vec<Bits> = (nodes.as_chunks::<NODE>().0.iter())
        .map(|node| node.to_vec())
        .collect();
    let places: Vec<_> = switch_places().collect();
    if places.len() != flags.len() {
        return Err("a flag for each switch");
    }
    // A switch differs from the one before it in its wires and in little
    // else, so each kind of switch is built once and then repeated.
    let mut pair = vec![Wire::default(); 2 * NODE];
    for (&(i, d), flag) in places.iter().zip(flags).rev() {
        let inputs = [&rows[i][..], &rows[i + d][..], core::slice::from_ref(flag)];
        g.repeated_part(&[], &inputs, &mut pair, switch_nodes)?;
        // The rows keep their room, and `pair` is written anew each time.
        let (low, high) = pair.split_at(NODE);
        rows[i].clone_from_slice(low);
        rows[i + d].clone_from_slice(high);
    }
    for (output, bit) in outputs.iter_mut().zip(rows.into_iter().flatten()) {
        *output = bit;
    }
    Ok(())
}

/// The gates of one switch: two nodes and a flag, giving the two nodes as
/// they are if the flag is clear and swapped if it is set.
fn switch_nodes(
    g: &mut Builder,
    _: &[usize],
    inputs: &[&[Wire]],
    outputs: &mut [Wire],
) -> Result<(), &'static str> {
    let &[low, high, [flag]] = inputs else {
        return Err("a switch takes two nodes and a flag");
    };
    let mut rows = [low.to_vec(), high.to_vec()];
    conditional_swap(g, &mut rows, 0, 1, flag);
    for (output, bit) in outputs.iter_mut().zip(rows.into_iter().flatten()) {
        *output = bit;
    }
    Ok(())
}

/// A level of a path, as a run for [`Builder::repeated_run`]: the parent,
/// from a node, its sibling, the direction bit, the address of the parent
/// and the chaining value of the seed's prefix. `parameters` holds the
/// table of the prefix's literals.
fn path_level(
    g: &mut Builder,
    parameters: &[usize],
    inputs: &[&[Wire]],
    outputs: &mut [Wire],
) -> Result<(), &'static str> {
    let (&[literals], &[node, other, direction, address, state]) = (parameters, inputs) else {
        return Err("a level takes a node, its sibling, a direction, an address and a prefix");
    };
    if address.len() != ADDRESS_BYTES * 8 || outputs.len() != NODE {
        return Err("a level takes an address and gives a node");
    }
    // Every level of every path orders its two children with the same
    // gates, so they are a block that is built once and copied.
    let mut message = Vec::with_capacity(PARENT * 8);
    message.extend_from_slice(address);
    message.resize(PARENT * 8, Wire::constant(false));
    g.repeated_block(
        &[],
        &[node, other, direction],
        &mut message[ADDRESS_BYTES * 8..],
        order_children,
    )?;
    let prefix = Prefix::from_parts(state, literals).ok_or("a prefix has eight words")?;
    let digest = prefix.finish(g, &message, BYTES, PARENT.div_ceil(4), fixed_zero)?;
    outputs.clone_from_slice(&digest);
    Ok(())
}

/// The gates that order two children by a direction bit: the node, its
/// sibling and the bit, giving the left child and then the right.
fn order_children(
    g: &mut Builder,
    _: &[usize],
    inputs: &[&[Wire]],
    outputs: &mut [Wire],
) -> Result<(), &'static str> {
    let &[node, other, [direction]] = inputs else {
        return Err("ordering takes a node, its sibling and a direction");
    };
    for i in 0..NODE {
        let delta = g.xor(&node[i], &other[i])?;
        let [left, right] = ordered_pair(g, direction, &node[i], delta);
        outputs[i] = left;
        outputs[i + NODE] = right;
    }
    Ok(())
}

/// The gates route the chain numbers as [`witness::pack`] routes the chain values,
/// and the inverse switches put every chain back where it came from.
#[test]
fn the_gates_route_the_chains_as_the_witness_does_and_restore_them() {
    use proptest::{sample::subsequence, test_runner::TestRunner};

    /// A stand-in for a chain value has its position in every byte.
    const VALUE: usize = NODE;
    let mut g = Builder::new().with_constant_folding();
    let digits: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let mut rows: Vec<Bits> = (0..CHAINS)
        .map(|_| (0..VALUE).map(|_| g.input().unwrap()).collect())
        .collect();
    let mut tags = vec![vec![]; CHAINS];
    let mut checks = Bits::new();
    let switches = compact(&mut g, &digits, &mut tags, &mut checks);
    let restored = restore(&mut g, &rows.concat(), switches, Bits::new());
    for (row, node) in rows.iter_mut().zip(restored.as_chunks::<NODE>().0) {
        *row = node.to_vec();
    }
    let mut slots = |bits: Vec<Bits>| -> Vec<Vec<usize>> {
        bits.into_iter()
            .map(|row| {
                row.into_iter()
                    .map(|bit| {
                        let bit = g.assign(bit, None).unwrap();
                        g.wire_index(&bit).unwrap()
                    })
                    .collect()
            })
            .collect()
    };
    let (tags, rows, checks) = (slots(tags), slots(rows), slots(vec![checks]));
    let circuit = g.build().unwrap();
    let number = |witness: &[bool], slots: &[usize]| -> usize {
        slots
            .iter()
            .enumerate()
            .map(|(bit, &slot)| usize::from(witness[slot]) << bit)
            .sum()
    };
    let check = |active: &[bool]| {
        // The values come in the order of the witness, as the chains of a signature do.
        let order = witness::order(active);
        let mut input: Vec<bool> = (0..NODE).map(|wire| !active[wire ^ 7]).collect();
        for &chain in &order {
            input.extend((0..VALUE).map(|bit| chain >> (bit % 8) & 1 == 1));
        }
        let witness = circuit.evaluate(&input).unwrap();
        let marks = active.iter().filter(|&&mark| mark).count();
        assert_eq!(
            checks[0].iter().any(|&slot| witness[slot]),
            marks != hashes(),
            "{active:?}"
        );
        if marks != hashes() {
            return;
        }
        for position in 0..CHAINS {
            assert_eq!(number(&witness, &tags[position]), order[position]);
            for byte in rows[position].as_chunks::<8>().0 {
                assert_eq!(number(&witness, byte), position);
            }
        }
    };
    // Marks at either end, and one count on each side of the right one.
    for count in [hashes() - 1, hashes(), hashes() + 1] {
        check(&from_fn::<_, CHAINS, _>(|i| i < count));
        check(&from_fn::<_, CHAINS, _>(|i| i >= CHAINS - count));
    }
    check(&from_fn::<_, CHAINS, _>(|i| i % 2 == 0 && i < 2 * hashes()));
    let marks = subsequence((0..CHAINS).collect::<Vec<_>>(), hashes());
    TestRunner::default()
        .run(&marks, |marked| {
            check(&from_fn::<_, CHAINS, _>(|i| marked.contains(&i)));
            Ok(())
        })
        .unwrap();
}

/// The switches permute whole rows and the inverse puts them back, whatever the
/// flags are. Nothing here follows the rule that `compact` uses for its flags, so
/// neither property depends on that rule.
#[test]
fn switches_with_any_flags_permute_the_rows_and_restore_undoes_them() {
    use proptest::{collection::vec, prelude::any, test_runner::TestRunner};

    /// Bytes of the value of a row, which come after its literal number.
    const VALUE: usize = BYTES - 1;
    let network: Vec<(usize, usize)> = runs(CHAINS, hashes())
        .flat_map(|run| run.switches().map(move |low| (low, run.stride)))
        .collect();
    assert_eq!(network.len(), 485);

    let mut g = Builder::new().with_constant_folding();
    let flags: Bits = network.iter().map(|_| g.input().unwrap()).collect();
    // A row has literal bits, as a chain number does, and bits of the witness.
    let mut rows: Vec<Bits> = (0..CHAINS)
        .map(|i| {
            let mut row = number::<8>(i as u64).to_vec();
            row.extend((0..8 * VALUE).map(|_| g.input().unwrap()));
            row
        })
        .collect();
    let mut switches = Vec::new();
    for (&(low, stride), flag) in network.iter().zip(&flags) {
        conditional_swap(&mut g, &mut rows, low, stride, flag);
        switches.push((low, stride, flag.clone()));
    }
    let slots = |g: &mut Builder, rows: &[Bits]| -> Vec<Vec<usize>> {
        rows.iter()
            .map(|row| {
                row.iter()
                    .map(|bit| {
                        let bit = g.assign(bit.clone(), None).unwrap();
                        g.wire_index(&bit).unwrap()
                    })
                    .collect()
            })
            .collect()
    };
    let routed = slots(&mut g, &rows);
    let restored = restore(&mut g, &rows.concat(), switches, Bits::new());
    let rows: Vec<Bits> = (restored.as_chunks::<NODE>().0)
        .iter()
        .map(|node| node.to_vec())
        .collect();
    let restored = slots(&mut g, &rows);
    let circuit = g.build().unwrap();

    let read = |witness: &[bool], slots: &[usize]| -> Vec<bool> {
        slots.iter().map(|&slot| witness[slot]).collect()
    };
    let check = |flags: &[bool], values: &[u8]| {
        // A row is its number and then its value, which is one byte repeated.
        let row = |i: usize| -> Vec<bool> {
            let bytes = core::iter::once(i as u8).chain([values[i]; VALUE]);
            bytes.flat_map(super::byte_bits).collect()
        };
        let mut input = flags.to_vec();
        for i in 0..CHAINS {
            input.extend(&row(i)[8..]);
        }
        let witness = circuit.evaluate(&input).unwrap();
        let mut order: Vec<usize> = (0..CHAINS).collect();
        for (&(low, stride), &flag) in network.iter().zip(flags) {
            if flag {
                order.swap(low, low + stride);
            }
        }
        for position in 0..CHAINS {
            assert_eq!(read(&witness, &routed[position]), row(order[position]));
            assert_eq!(read(&witness, &restored[position]), row(position));
        }
    };
    let values: Vec<u8> = (0..CHAINS).map(|i| (i * 89 + 5) as u8).collect();
    check(&[false; 485], &values);
    check(&[true; 485], &values);
    // Rows that are equal in their values still keep their numbers apart.
    check(&[true; 485], &[0; CHAINS]);
    TestRunner::default()
        .run(
            &(vec(any::<bool>(), 485), vec(any::<u8>(), CHAINS)),
            |(flags, values)| {
                check(&flags, &values);
                Ok(())
            },
        )
        .unwrap();
}

/// Digits with any other sum can come with chains and paths that are all
/// consistent. Only this check rejects them, so test it by itself.
#[test]
fn only_the_fixed_digit_sum_passes_the_skipped_chain_check() {
    let mut g = Builder::new().with_constant_folding();
    let digits: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let mut checks = Bits::new();
    compact(&mut g, &digits, &mut vec![vec![]; CHAINS], &mut checks);
    let slots: Vec<_> = checks
        .into_iter()
        .map(|bit| {
            let bit = g.assign(bit, None).unwrap();
            g.wire_index(&bit).unwrap()
        })
        .collect();
    let circuit = g.build().unwrap();
    for ones in 0..=CHAINS {
        // Put the one digits first, then last. Wire `i ^ 7` holds digit `i`.
        for leading in [true, false] {
            let input: Vec<_> = (0..NODE)
                .map(|wire| {
                    let digit = wire ^ 7;
                    if leading {
                        digit < ones
                    } else {
                        digit >= CHAINS - ones
                    }
                })
                .collect();
            let witness = circuit.evaluate(&input).unwrap();
            assert_eq!(
                slots.iter().any(|&slot| witness[slot]),
                ones != sum(),
                "{ones} one digits"
            );
        }
    }
}

impl Hashes {
    fn compact_wots(
        &self,

        g: &mut Builder,
        pos: &Position,
        seed: &[Wire],
        message: &[Wire],
        sig: InputBits,
        checks: &mut Bits,
    ) -> Bits {
        let addr = pos.address(0, 0, &number(0));
        let (salt, chains) = sig.split_at(32);
        let block = [seed, &addr, message, &salt.to_vec()].concat();
        assert_eq!(block.len(), (2 * BYTES + 4 + 22) * 8);
        let digits = temporary::hash_256s(g, WOTS_DOMAIN, &block).unwrap();
        assert_eq!(chains.len(), CHAINS * NODE);
        // The rows are written here, one after another, as the gates that
        // restore them and the hash of them read them: a row is too large
        // to write in one place and move to another.
        let mut rows = chains.to_vec();
        // The private witness may supply values in slot order. Derive
        // the original chain addresses and the entire inverse permutation
        // inside the circuit. Every signature element is used exactly once.
        let mut tags = vec![vec![]; CHAINS];
        let switches = compact(g, &digits, &mut tags, checks);
        let hashed = rows.as_chunks_mut::<NODE>().0.iter_mut().take(hashes());
        for (tag, row) in tags.iter().zip(hashed) {
            let mut address = addr.clone();
            let start = tag.len() - 8;
            address[17 * 8..18 * 8].clone_from_slice(&tag[start..]);
            let mut node = self.node(g, address, row);
            row.swap_with_slice(&mut node);
        }
        let rows = restore(g, &rows, switches, pos.address(1, 0, &number(0)));
        let mut root = self.long.finish(g, &rows).unwrap();
        root.truncate(NODE);
        root
    }
}

const GRIND_BITS: usize = 5;
const FORS_BYTES: usize = TREES * (FORS_HEIGHT + 1) * BYTES;

/// Gates that check a Bonsai Lite signature on `tx` under the signing context `context`,
/// returning a bit set when it fails. The chain values of `sig` come in the order that
/// [`witness::pack`] puts them.
///
/// Panics if `context` has more than 255 bytes, which is all that Bonsai's signer takes.
pub(in super::super) fn signature(
    g: &mut Builder,
    context: &[u8],
    tx: &[Wire],
    pk: &[Wire],
    sig: InputBits,
) -> Wire {
    let heights = HEIGHTS;
    let (seed, root) = pk.split_at(NODE);
    // The wires of the signature are made a part at a time, where the part
    // is read: all of them at once are several megabytes that are used once.
    let (r, rest) = sig.split_at(NODE);
    let digest = message_digest(g, context, tx, pk, &r.to_vec());
    let (fors_bits, total): (usize, usize) = (TREES * FORS_HEIGHT, heights.iter().sum());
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
        FORS_HEIGHT,
    );
    // The forced bits follow the FORS indices and the position.
    let mut checks: Bits = (0..GRIND_BITS)
        .map(|i| digest[(fors_bits + total + i) ^ 7].clone())
        .collect();
    for (layer, &height) in heights.iter().enumerate() {
        let pos = Position::new(layer as u8, &index, height);
        let (wots, tail) = rest.split_at(32 + CHAINS * NODE);
        let (path, remaining) = tail.split_at(height * NODE);
        rest = remaining;
        let leaf = hashes.compact_wots(g, &pos, seed, &node, wots, &mut checks);
        node = hashes.path(g, &pos, &pos.leaf, leaf, &path.to_vec(), 2);
        index = pos.tree;
    }
    assert!(rest.is_empty());
    assert_eq!(hashes.compact_nodes.get(), 0);
    finish(g, checks, &node, root)
}

/// Evaluating a binary circuit does not check whether its grouped slots fit
/// the opening rows. Compile a key with the same profile as Recovery.
#[test]
fn short_nodes_compile_with_aligned_projection() {
    use super::super::PROFILE;
    use super::Fp;
    use crate::backend::halo2_proofs::{
        circuit::{Layouter, SimpleFloorPlanner},
        plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance},
    };
    use hinoki::{HinokiKey, InstanceShape, InstanceValue};

    /// A single public node is enough to exercise the binary binding.
    struct NodeClaim;

    impl Circuit<Fp> for NodeClaim {
        type Config = (Column<Advice>, Column<Instance>);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self
        }

        fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
            let node = meta.advice_column();
            let public = meta.instance_column();
            meta.enable_equality(node);
            meta.enable_equality(public);
            meta.require_binary_binding(node);
            (node, public)
        }

        fn synthesize(
            &self,
            (node, public): Self::Config,
            mut layouter: impl Layouter<Fp>,
        ) -> Result<(), Error> {
            layouter.assign_region(
                || "final node",
                |mut region| {
                    region.assign_advice_from_instance(|| "node", public, 0, node, 0)?;
                    Ok(())
                },
            )
        }
    }

    /// Hinoki needs at least eight repeated blocks to form an aligned group.
    const GROUP: usize = 8;
    /// Sixteen rows cover the public node and Halo 2's reserved rows.
    const ROW_LOG: u32 = 4;
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let seed: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let state = Prefix::blake2s(&mut g, &seed).unwrap();
    let mut node: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let pos = Position::new(0, &number(0), HEIGHTS[0]);
    let budget = core::cell::Cell::new(SHORT_NODES);
    for i in 0..GROUP {
        let mut message = pos.address(0, i, &number(0));
        message.extend(node);
        node = short_node(&mut g, &state, &message, &budget);
    }
    g.bind((0, 0), &node).unwrap();
    HinokiKey::from_circuit_with_separated_binary(
        ROW_LOG,
        &NodeClaim,
        b"Bonsai Lite short node alignment test",
        InstanceShape::new([[InstanceValue::Unsigned(NODE as u8)]]),
        g.build().unwrap(),
        PROFILE,
    )
    .expect("short Bonsai Lite nodes must pack into an aligned group");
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
    use zpq_blake2_144::{self as lite, KeyMode, SigningKey, params};

    use super::super::super::keygen_test_guard;

    assert_eq!(TREES, params::FORS_TREES);
    assert_eq!(GRIND_BITS, params::GRIND_BITS);
    assert_eq!(FORS_HEIGHT, params::FORS_HEIGHT);
    assert_eq!(HEIGHTS, params::HEIGHTS);
    assert_eq!(SIG_BYTES, lite::SIGNATURE_BYTES);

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

    let guard = keygen_test_guard();
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let inputs: Bits = (0..(SIGHASH_BYTES + KEY) * 8)
        .map(|_| g.input().unwrap())
        .collect();
    let (tx, pk) = inputs.split_at(SIGHASH_BYTES * 8);
    let sig = g.input_bits(SIG_BYTES * 8).unwrap();
    let invalid = signature(&mut g, CONTEXT, tx, pk, sig);
    let slot = g.wire_index(&invalid).unwrap();
    let circuit = g.build().unwrap();
    drop(guard);

    for (record, (mode, public_key, tx_digest, signature)) in records.iter().enumerate() {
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
                .chain(&witness::pack(CONTEXT, digest, key, sig))
                .copied()
                .flat_map(super::byte_bits)
                .collect();
            let accepted = !circuit.evaluate(&witness).unwrap()[slot];
            assert_eq!(accepted, native, "{mode:?} {case}");
        };
        check("valid", tx_digest, public_key, signature, true);
        // Bonsai's reject vector is the first record's key and digest, signed
        // with a randomizer that leaves the forced digest bits nonzero. Its
        // openings, chains and paths are consistent, so no other check rejects it.
        if record == 0 {
            let nonzero = include_bytes!("bonsai_lite/nonzero-grind.sig");
            check("nonzero forced bits", tx_digest, public_key, nonzero, false);
        }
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
}

/// A payment's context accepts a signature that the released signer made under it, and
/// not one under another context.
#[test]
fn signature_binds_the_payment_context() {
    use crate::hardware_wallet::CONTEXT as PAYMENT;
    use zpq_blake2_144::{KeyMode, SigningKey};

    use super::super::super::keygen_test_guard;

    let guard = keygen_test_guard();
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let inputs: Bits = (0..(SIGHASH_BYTES + KEY) * 8)
        .map(|_| g.input().unwrap())
        .collect();
    let (tx, pk) = inputs.split_at(SIGHASH_BYTES * 8);
    let sig = g.input_bits(SIG_BYTES * 8).unwrap();
    let invalid = signature(&mut g, PAYMENT, tx, pk, sig);
    let slot = g.wire_index(&invalid).unwrap();
    let circuit = g.build().unwrap();
    drop(guard);

    let digest: [u8; SIGHASH_BYTES] = from_fn(|i| i as u8);
    let key = SigningKey::from_seed(KeyMode::Regular, &mut [1; 36], [2; BYTES]);
    let public_key = key.public_key();
    for context in [PAYMENT, CONTEXT] {
        let sig = key.sign(&digest, context).unwrap();
        let witness: Vec<_> = digest
            .iter()
            .chain(&public_key)
            .chain(&witness::pack(PAYMENT, &digest, &public_key, &sig))
            .copied()
            .flat_map(super::byte_bits)
            .collect();
        let accepted = !circuit.evaluate(&witness).unwrap()[slot];
        assert_eq!(accepted, context == PAYMENT);
    }
}
