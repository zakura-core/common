//! Prepare the private chain slots for a fixed-width Bonsai Lite signature.
//! Follow the message, FORS and WOTS computations in Bonsai's docs/lite.md.
//! Only the lower tree must be reconstructed: its root is signed by the upper
//! layer. The circuit checks validity, including the final public key root.

use super::{
    BYTES, CHAINS, DIGEST_DOMAIN, FORS_BYTES, FORS_HEIGHT, HEIGHTS, KEY, MESSAGE_DOMAIN, SIG_BYTES,
    SIGHASH_BYTES, SWITCH_BITS, TREES, WOTS_DOMAIN, context_header, switch_sources,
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

/// Reproduce the forward switches of compact(), including the order of the
/// bypassed chains. A stable partition would give the wrong inverse permutation.
fn chain_order(digits: &[u8]) -> [usize; CHAINS] {
    let mut ones = 0;
    let shifts: [usize; CHAINS] = from_fn(|i| {
        if bits(digits, i, 1) == 0 {
            ones
        } else {
            ones += 1;
            0
        }
    });
    let mut order = from_fn(|i| i);
    for bit in 0..SWITCH_BITS {
        let distance = 1 << bit;
        for src in switch_sources(distance) {
            if shifts[order[src]] & distance != 0 {
                order.swap(src - distance, src);
            }
        }
    }
    order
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
        let slots = &mut packed[offset + WOTS_COUNTER_BYTES..offset + WOTS_BYTES];
        for (slot, chain) in slots
            .as_chunks_mut::<BYTES>()
            .0
            .iter_mut()
            .zip(chain_order(digits.as_bytes()))
        {
            *slot = chains[chain];
        }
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

#[cfg(test)]
mod tests {
    use super::super::hashes;
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn each_chain_appears_once_and_zero_digits_lead_in_order(
            active in proptest::sample::subsequence((0..CHAINS).collect::<Vec<_>>(), hashes())
        ) {
            let mut digits = [u8::MAX; BYTES];
            for &i in &active {
                digits[i / 8] &= !(1 << (7 - i % 8));
            }
            let mut order = chain_order(&digits);
            prop_assert!(order[..hashes()].iter().copied().eq(active));
            order.sort_unstable();
            prop_assert_eq!(order, from_fn(|i| i));
        }
    }
}
