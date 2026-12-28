//! Prepare the private chain slots for a fixed-width Bonsai Lite signature.
//! Follow the message, FORS and WOTS computations in Bonsai's docs/lite.md.
//! Only the lower tree must be reconstructed: its root is signed by the upper
//! layer. The circuit checks validity, including the final public key root.

use super::{
    BYTES, CHAINS, DIGEST_DOMAIN, FORS_BYTES, FORS_HEIGHT, HEIGHTS, KEY, MESSAGE_DOMAIN, SIG_BYTES,
    SIGHASH_BYTES, TREES, WOTS_DOMAIN, context_header, hashes, runs,
};
use alloc::vec::Vec;
use core::array::from_fn;

/// One FORS opening: a secret and its path.
const FORS_PROOF_BYTES: usize = (1 + FORS_HEIGHT) * BYTES;
/// The counter in front of each one-time signature.
const WOTS_COUNTER_BYTES: usize = 4;
/// A one-time signature: the counter and one value per chain.
const WOTS_BYTES: usize = WOTS_COUNTER_BYTES + CHAINS * BYTES;

type Node = [u8; BYTES];

/// Bonsai consumes the most significant bit of each byte first.
fn bits(bytes: &[u8], start: usize, width: usize) -> usize {
    (start..start + width).fold(0, |value, i| {
        (value << 1) | usize::from(bytes[i / 8] >> (7 - i % 8) & 1)
    })
}

/// Apply the forward switches of compact() to `rows`, whose entry `i` is marked
/// when `active[i]` is set. `count` entries are marked. The order of the entries
/// without a mark matters too: a stable partition would give the wrong inverse
/// permutation.
///
/// Which switches there are depends on the lengths alone. `exchange` gets every
/// pair, with whether to swap it.
fn route<T>(
    active: &mut [bool],
    rows: &mut [T],
    count: usize,
    exchange: impl Fn(&mut T, &mut T, bool),
) {
    for run in runs(rows.len(), count) {
        let mut parity = run.odd & active[run.base];
        for low in run.switches() {
            let high = low + run.stride;
            let (a, b) = (active[low], active[high]);
            let swap = parity ^ a ^ !run.odd;
            parity ^= a ^ b;
            let moved = swap & (a ^ b);
            active[low] = a ^ moved;
            active[high] = b ^ moved;
            let (lower, upper) = rows.split_at_mut(high);
            exchange(&mut lower[low], &mut upper[0], swap);
        }
    }
}

/// Swap two chain values or leave them, with the same reads and writes either way.
fn exchange(a: &mut Node, b: &mut Node, swap: bool) {
    let mask = u8::from(swap).wrapping_neg();
    for (a, b) in a.iter_mut().zip(b) {
        let difference = (*a ^ *b) & mask;
        *a ^= difference;
        *b ^= difference;
    }
}

struct Tree<'a> {
    seed: &'a [u8],
    layer: usize,
    tree: usize,
    leaf: usize,
}

impl Tree<'_> {
    /// The 22-byte address encodes layer, tree, type, key pair, height and index.
    fn address(&self, kind: u8, middle: usize, index: usize) -> [u8; 22] {
        let leaf = if kind == 2 { 0 } else { self.leaf };
        let mut address = [0; 22];
        address[0] = self.layer as u8;
        address[1..9].copy_from_slice(&(self.tree as u64).to_be_bytes());
        address[9] = kind;
        address[10..14].copy_from_slice(&(leaf as u32).to_be_bytes());
        address[14..18].copy_from_slice(&(middle as u32).to_be_bytes());
        address[18..].copy_from_slice(&(index as u32).to_be_bytes());
        address
    }

    fn node(&self, kind: u8, middle: usize, index: usize, data: &[u8]) -> Node {
        let address = self.address(kind, middle, index);
        if data.len() <= 2 * BYTES {
            let mut block = [0; blake2s_simd::BLOCKBYTES];
            block[..BYTES].copy_from_slice(self.seed);
            let hash = blake2s_simd::State::new()
                .update(&block)
                .update(&address)
                .update(data)
                .finalize();
            hash.as_bytes()[..BYTES].try_into().unwrap()
        } else {
            let mut block = [0; blake2b_simd::BLOCKBYTES];
            block[..BYTES].copy_from_slice(self.seed);
            let hash = blake2b_simd::State::new()
                .update(&block)
                .update(&address)
                .update(data)
                .finalize();
            hash.as_bytes()[..BYTES].try_into().unwrap()
        }
    }

    fn climb(&self, kind: u8, mut index: usize, mut node: Node, path: &[u8]) -> Node {
        for (level, sibling) in path.as_chunks::<BYTES>().0.iter().enumerate() {
            let mut pair = [node, *sibling];
            if index & 1 != 0 {
                pair.swap(0, 1);
            }
            index >>= 1;
            node = self.node(kind, level + 1, index, pair.as_flattened());
        }
        node
    }

    fn fors(&self, digest: &[u8], proof: &[u8]) -> Node {
        let mut roots = Vec::with_capacity(TREES * BYTES);
        for (i, opening) in proof.as_chunks::<FORS_PROOF_BYTES>().0.iter().enumerate() {
            let index = (i << FORS_HEIGHT) | bits(digest, i * FORS_HEIGHT, FORS_HEIGHT);
            let (secret, path) = opening.split_at(BYTES);
            let leaf = self.node(3, 0, index, secret);
            roots.extend(self.climb(3, index, leaf, path));
        }
        self.node(4, 0, 0, &roots)
    }
}

/// Given a native signature, reorder only the chain values. There is no mode
/// selector or validity shortcut: malformed fixed-width inputs also go through
/// the circuit so the differential tests can observe its failure bit. A `context` of
/// more than 255 bytes panics, as it does in the gates.
pub(in super::super::super) fn pack(
    context: &[u8],
    tx: &[u8; SIGHASH_BYTES],
    pk: &[u8; KEY],
    sig: &[u8; SIG_BYTES],
) -> [u8; SIG_BYTES] {
    let seed = &pk[..BYTES];
    let (randomizer, rest) = sig.split_at(BYTES);
    let inner = blake2b_simd::Params::new()
        .personal(MESSAGE_DOMAIN)
        .to_state()
        .update(randomizer)
        .update(pk)
        .update(&context_header(context))
        .update(context)
        .update(tx)
        .finalize();
    let outer = blake2b_simd::Params::new()
        .personal(DIGEST_DOMAIN)
        .to_state()
        .update(randomizer)
        .update(seed)
        .update(inner.as_bytes())
        .finalize();
    let mut index = bits(outer.as_bytes(), TREES * FORS_HEIGHT, HEIGHTS.iter().sum());
    let mut packed = *sig;
    let mut offset = BYTES + FORS_BYTES;
    let mut message = None;
    for (layer, height) in HEIGHTS.into_iter().enumerate() {
        let pos = Tree {
            seed,
            layer,
            tree: index >> height,
            leaf: index & ((1 << height) - 1),
        };
        let signed = message.unwrap_or_else(|| pos.fors(outer.as_bytes(), &rest[..FORS_BYTES]));
        let (counter, values) = sig[offset..offset + WOTS_BYTES].split_at(WOTS_COUNTER_BYTES);
        let digits = blake2s_simd::Params::new()
            .personal(WOTS_DOMAIN)
            .to_state()
            .update(seed)
            .update(&pos.address(0, 0, 0))
            .update(&signed)
            .update(counter)
            .finalize();
        let chains = values.as_chunks::<BYTES>().0;
        let mut active: [bool; CHAINS] = from_fn(|i| bits(digits.as_bytes(), i, 1) == 0);
        let slots = &mut packed[offset + WOTS_COUNTER_BYTES..offset + WOTS_BYTES];
        route(
            &mut active,
            slots.as_chunks_mut::<BYTES>().0,
            hashes(),
            exchange,
        );
        offset += WOTS_BYTES;
        let path = &sig[offset..offset + height * BYTES];
        offset += path.len();
        if layer + 1 < HEIGHTS.len() {
            let mut ends = Vec::with_capacity(values.len());
            for (i, chain) in chains.iter().enumerate() {
                ends.extend(if bits(digits.as_bytes(), i, 1) == 0 {
                    pos.node(0, i, 0, chain)
                } else {
                    *chain
                });
            }
            let leaf = pos.node(1, 0, 0, &ends);
            message = Some(pos.climb(2, pos.leaf, leaf, path));
        }
        index = pos.tree;
    }
    assert_eq!(offset, SIG_BYTES);
    packed
}

/// Where [`route`] puts each entry: the original position of the entry at each
/// position afterwards.
#[cfg(test)]
pub(super) fn order(active: &[bool]) -> Vec<usize> {
    let count = active.iter().filter(|&&mark| mark).count();
    let mut order: Vec<_> = (0..active.len()).collect();
    route(&mut active.to_vec(), &mut order, count, |a, b, swap| {
        if swap {
            core::mem::swap(a, b);
        }
    });
    order
}

#[cfg(test)]
mod tests {
    use super::super::hashes;
    use super::*;
    use proptest::prelude::*;

    /// The marked positions come first and in order, and every position comes once.
    fn check(active: &[bool]) {
        let order = order(active);
        let marked: Vec<_> = (0..active.len()).filter(|&i| active[i]).collect();
        assert_eq!(order[..marked.len()], marked, "{active:?}");
        let mut sorted = order.clone();
        sorted.sort_unstable();
        assert!(sorted.into_iter().eq(0..active.len()), "{active:?}");
    }

    /// Every width up to 13 has subsequences of odd and of even length at some
    /// stride, and every count of marks leaves out other subsequences.
    #[test]
    fn every_marking_of_a_small_width_is_routed_to_the_front_in_order() {
        for width in 0..=13 {
            for marks in 0..1u32 << width {
                let active: Vec<_> = (0..width).map(|i| marks >> i & 1 == 1).collect();
                check(&active);
            }
        }
    }

    #[test]
    fn the_markings_at_the_edges_of_the_chains_are_routed() {
        let window = |start: usize, step: usize| -> Vec<bool> {
            let mut active = vec![false; CHAINS];
            for mark in 0..hashes() {
                active[(start + mark * step) % CHAINS] = true;
            }
            active
        };
        // Every run of neighbours, which includes the first and the last chains,
        // and every other spacing that keeps the marks apart.
        for start in 0..CHAINS {
            check(&window(start, 1));
            check(&window(start, 2));
        }
        // Other counts of marks need other subsequences than the circuit has, so
        // route them with their own count.
        for count in [0, 1, hashes() - 1, hashes() + 1, CHAINS - 1, CHAINS] {
            let front: Vec<_> = (0..CHAINS).map(|i| i < count).collect();
            let back: Vec<_> = (0..CHAINS).map(|i| i >= CHAINS - count).collect();
            check(&front);
            check(&back);
        }
    }

    /// The count of marks decides which subsequences have switches. With more
    /// marks than that count, the network leaves one behind.
    #[test]
    fn the_network_of_a_smaller_count_does_not_route_more_marks() {
        let mut active = vec![false; CHAINS];
        active[hashes()..=2 * hashes()].fill(true);
        let mut order: Vec<_> = (0..CHAINS).collect();
        route(&mut active.clone(), &mut order, hashes(), |a, b, swap| {
            if swap {
                core::mem::swap(a, b);
            }
        });
        let front = &order[..=hashes()];
        assert!(!front.iter().copied().eq(hashes()..=2 * hashes()));
    }

    proptest! {
        #[test]
        fn each_chain_appears_once_and_zero_digits_lead_in_order(
            active in proptest::sample::subsequence((0..CHAINS).collect::<Vec<_>>(), hashes())
        ) {
            let marks: Vec<_> = (0..CHAINS).map(|i| active.contains(&i)).collect();
            check(&marks);
        }

        /// The chain values take the masked exchange. It moves them as the
        /// plain swaps move their positions.
        #[test]
        fn chain_values_move_as_their_positions_do(
            active in proptest::sample::subsequence((0..CHAINS).collect::<Vec<_>>(), hashes())
        ) {
            let marks: Vec<_> = (0..CHAINS).map(|i| active.contains(&i)).collect();
            let value = |i: usize| -> Node { from_fn(|byte| (i * 31 + byte * 7) as u8) };
            let mut values: Vec<Node> = (0..CHAINS).map(value).collect();
            route(&mut marks.clone(), &mut values, hashes(), exchange);
            let expected: Vec<Node> = order(&marks).into_iter().map(value).collect();
            prop_assert_eq!(values, expected);
        }
    }
}
