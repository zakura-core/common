//! Hinoki BLAKE2s suite. Fixed digests use 32-byte BLAKE2s.
//! Variable streams use BLAKE2Xs with unknown output length, as specified in
//! https://www.blake2.net/blake2x.pdf sections 2 and 3.
use blake2s_simd::{OUTBYTES, Params, State};

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
use crate::transcript::blake2s_neon::{
    BATCH_SIZE as BATCH_SIZE_4, BATCH_SIZE_8 as BATCH_SIZE, blake2xs_eight as output_batch,
    blake2xs_four as output_batch_4,
};

pub(super) const PERSONAL: &[u8; 8] = b"HinokiS1";

/// Prefix each context by its length. Personalization versions these labeled
/// digests, and with them each stream that `expand` derives from one.
pub(super) fn domain(label: &str) -> State {
    let mut state = Params::new().personal(PERSONAL).to_state();
    state
        .update(&(label.len() as u64).to_le_bytes())
        .update(label.as_bytes());
    state
}

/// Expands a state that has already absorbed the domain and inputs.
pub(super) fn expand(state: &State) -> Reader {
    Reader::new(&[], state.finalize().as_array())
}

// A keyed stream carries no personalization. Its label names the suite, so a
// new suite version changes `S1` here as well as `PERSONAL`.
pub(super) fn salts(seed: &[u8; OUTBYTES]) -> Reader {
    Reader::new(seed, b"Hinoki/S1/row-salts")
}
pub(super) fn masks(seed: &[u8; OUTBYTES]) -> Reader {
    Reader::new(seed, b"Hinoki/S1/field-masks")
}
pub(super) fn weights(seed: &[u8; OUTBYTES]) -> Reader {
    Reader::new(seed, b"Hinoki/S1/binary-weights")
}

// The high two bytes of BLAKE2s's 48-bit offset hold the XOF length.
// The low four bytes select a 32-byte output block.
pub(super) const UNKNOWN_XOF_LENGTH: u16 = u16::MAX;
const UNKNOWN: u64 = (UNKNOWN_XOF_LENGTH as u64) << 32;
const LIMIT: u64 = (1_u64 << 32) * OUTBYTES as u64;

fn output_params(index: u32) -> Params {
    let mut params = Params::new();
    params
        .fanout(0)
        .max_depth(0)
        .max_leaf_length(OUTBYTES as u32)
        .node_offset(UNKNOWN | u64::from(index))
        .inner_hash_length(OUTBYTES);
    params
}

pub(super) struct Reader {
    root: [u8; OUTBYTES],
    position: u64,
    cached: Option<u32>,
    block: [u8; OUTBYTES],
}

impl Reader {
    fn new(key: &[u8], message: &[u8]) -> Self {
        let root = Params::new().key(key).node_offset(UNKNOWN).hash(message);
        Self {
            root: *root.as_array(),
            position: 0,
            cached: None,
            block: [0; OUTBYTES],
        }
    }

    pub(super) fn set_position(&mut self, position: u64) {
        assert!(position <= LIMIT);
        self.position = position;
    }

    pub(super) fn fill(&mut self, mut out: &mut [u8]) {
        // Internal sizes come from the compiled layout. Never wrap or reuse a block.
        assert!(
            out.len() as u64 <= LIMIT - self.position,
            "BLAKE2Xs stream exhausted"
        );
        while !out.is_empty() {
            let index = (self.position / OUTBYTES as u64) as u32;
            let start = (self.position % OUTBYTES as u64) as usize;
            // On Armv9 (SVE2 XAR) and all non-NEON `std` targets (including
            // plain x86-64 builds with runtime AVX2 / AVX-512 dispatch), use
            // the portable `zakura-simd` multi-way BLAKE2Xs kernel.
            #[cfg(all(
                feature = "std",
                target_arch = "aarch64",
                target_feature = "neon",
                target_endian = "little"
            ))]
            if start == 0
                && out.len() >= 4 * OUTBYTES
                && zakura_simd::native::NativeArmV9::new().is_some()
            {
                let (blocks, tail) = out.as_chunks_mut::<OUTBYTES>();
                crate::transcript::blake2s_simd_portable::blake2xs_blocks(
                    &self.root, index, blocks,
                );
                self.position += (blocks.len() * OUTBYTES) as u64;
                out = tail;
                continue;
            }
            #[cfg(all(
                feature = "std",
                not(all(
                    target_arch = "aarch64",
                    target_feature = "neon",
                    target_endian = "little"
                ))
            ))]
            if start == 0 && out.len() >= 4 * OUTBYTES {
                let (blocks, tail) = out.as_chunks_mut::<OUTBYTES>();
                crate::transcript::blake2s_simd_portable::blake2xs_blocks(
                    &self.root, index, blocks,
                );
                self.position += (blocks.len() * OUTBYTES) as u64;
                out = tail;
                continue;
            }
            #[cfg(all(
                target_arch = "aarch64",
                target_feature = "neon",
                target_endian = "little"
            ))]
            if start == 0 && out.len() >= BATCH_SIZE * OUTBYTES {
                const BATCH_BYTES: usize = BATCH_SIZE * OUTBYTES;
                let (batches, tail) = out.as_chunks_mut::<BATCH_BYTES>();
                // The stream bound above ensures the last batch ends within the 32-bit indices.
                for (i, batch) in batches.iter_mut().enumerate() {
                    output_batch(
                        &self.root,
                        index + (i * BATCH_SIZE) as u32,
                        batch.as_chunks_mut::<OUTBYTES>().0.try_into().unwrap(),
                    );
                }
                self.position += (batches.len() * BATCH_BYTES) as u64;
                out = tail;
                continue;
            }
            #[cfg(all(
                target_arch = "aarch64",
                target_feature = "neon",
                target_endian = "little"
            ))]
            if start == 0 && out.len() >= BATCH_SIZE_4 * OUTBYTES {
                const BATCH4_BYTES: usize = BATCH_SIZE_4 * OUTBYTES;
                let (batch, tail) = out.split_at_mut(BATCH4_BYTES);
                output_batch_4(
                    &self.root,
                    index,
                    batch.as_chunks_mut::<OUTBYTES>().0.try_into().unwrap(),
                );
                self.position += BATCH4_BYTES as u64;
                out = tail;
                continue;
            }
            if self.cached != Some(index) {
                let hash = output_params(index).hash(&self.root);
                self.block = *hash.as_array();
                self.cached = Some(index);
            }
            let len = out.len().min(OUTBYTES - start);
            out[..len].copy_from_slice(&self.block[start..start + len]);
            self.position += len as u64;
            out = &mut out[len..];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seeded_streams_match_blake2xs_across_block_boundaries() {
        // Go x/crypto/blake2s.NewXOF(OutputLengthUnknown, seed), keyed by 00..1f.
        let seed = std::array::from_fn(|i| i as u8);
        for (mut stream, expected) in [
            (
                salts(&seed),
                "241d7c6e9bd9871f9914500c9b8aa7e66363f65d5b1e6fac61250c1244972ec41df366a8d65db44db0c3e61b28a8e035cb176927b53047947c8d6911ee4f7350",
            ),
            (
                masks(&seed),
                "100a7d626e59717ebd0249e39f205ced21585c7fcece889357578a7cc2a7f3d7a7ba181ff9a1f64628f4e48da86a3fc1ddf59167d90bf8175a4d9995b9256a9e",
            ),
            (
                weights(&seed),
                "d6e538eec69ab4715f111c3fdab718a94fe48dedab3dd8fa339caf66e19530ac7aedf60ba28aeae4151d85ce7eb26a1b9ccd7b0aca2e85405024700e4233c393",
            ),
        ] {
            let mut bytes = [0; 2 * OUTBYTES];
            stream.fill(&mut bytes[..1]);
            stream.fill(&mut bytes[1..]);
            for (byte, pair) in bytes.iter().zip(expected.as_bytes().as_chunks::<2>().0) {
                assert_eq!(
                    *byte,
                    u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()
                );
            }
            stream.set_position(OUTBYTES as u64 - 1);
            let mut across = [0; 3];
            stream.fill(&mut across);
            assert_eq!(across, bytes[OUTBYTES - 1..OUTBYTES + 2]);
        }
    }

    #[test]
    fn xof_batches_match_short_reads() {
        use alloc::vec;

        let seed = [21; OUTBYTES];
        let mut batched = salts(&seed);
        let mut scalar = salts(&seed);
        for position in [
            0,
            1,
            31,
            32,
            127,
            128,
            LIMIT - 513,
            LIMIT - 512,
            LIMIT - 257,
            LIMIT - 256,
            LIMIT - 193,
            LIMIT - 129,
            LIMIT - 1,
            LIMIT,
        ] {
            for len in [
                0, 1, 17, 32, 127, 128, 129, 193, 255, 256, 257, 511, 512, 513,
            ] {
                if position + len as u64 > LIMIT {
                    continue;
                }
                let mut expected = vec![0; len];
                let mut actual = vec![0; len];
                scalar.set_position(position);
                for chunk in expected.chunks_mut(OUTBYTES) {
                    scalar.fill(chunk);
                }
                batched.set_position(position);
                batched.fill(&mut actual);
                assert_eq!(actual, expected, "position {position}, length {len}");
            }
        }
    }

    proptest::proptest! {
        #[test]
        fn mixed_reads_and_seeks_match_short_reads(
            seed in proptest::arbitrary::any::<[u8; OUTBYTES]>(),
            operations in proptest::collection::vec(
                (proptest::option::of(0..LIMIT), 0usize..=1024), 1..=24
            ),
        ) {
            let mut batched = weights(&seed);
            let mut scalar = weights(&seed);
            for (seek, len) in operations {
                if let Some(position) = seek {
                    batched.set_position(position);
                    scalar.set_position(position);
                }
                let len = (len as u64).min(LIMIT - scalar.position) as usize;
                let mut expected = alloc::vec![0; len];
                let mut actual = alloc::vec![0; len];
                for chunk in expected.chunks_mut(OUTBYTES) {
                    scalar.fill(chunk);
                }
                batched.fill(&mut actual);
                proptest::prop_assert_eq!(actual, expected);
                proptest::prop_assert_eq!(batched.position, scalar.position);
            }
        }
    }

    #[test]
    fn oversized_batch_fails_before_writing() {
        let mut reader = salts(&[0; OUTBYTES]);
        let start = LIMIT - 8 * OUTBYTES as u64;
        reader.set_position(start);
        let mut out = [0xa5; 8 * OUTBYTES + 1];
        let result =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| reader.fill(&mut out)));
        assert!(result.is_err());
        assert_eq!(reader.position, start);
        assert_eq!(out, [0xa5; 8 * OUTBYTES + 1]);
    }

    #[test]
    #[should_panic(expected = "BLAKE2Xs stream exhausted")]
    fn cannot_wrap_the_last_block() {
        let mut stream = salts(&[0; OUTBYTES]);
        stream.set_position(LIMIT - 1);
        stream.fill(&mut [0]);
        stream.fill(&mut [0]);
    }
}
