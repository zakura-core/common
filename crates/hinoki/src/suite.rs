//! Hinoki BLAKE2s suite. Fixed digests use 32-byte BLAKE2s.
//! Variable streams use BLAKE2Xs with unknown output length, as specified in
//! sections 2 and 3 of the [BLAKE2X specification](https://www.blake2.net/blake2x.pdf).
use crate::LazyLock;

use blake2s_simd::{OUTBYTES, Params, State};

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
use crate::transcript::blake2s_neon::{BATCH_SIZE, blake2xs_four as output_batch};

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "xof-batches"
))]
const BATCH_SIZE: usize = 8;

pub(super) const PERSONAL: &[u8; 8] = b"HinokiS1";

static XOF_PARAMS: LazyLock<Params> = LazyLock::new(|| {
    let mut p = Params::new();
    p.fanout(0)
        .max_depth(0)
        .max_leaf_length(OUTBYTES as u32)
        .inner_hash_length(OUTBYTES);
    p
});

/// Prefix each context by its length. Personalization versions these labeled
/// digests, and with them each stream that `expand` derives from one.
pub(super) fn domain(label: &str) -> State {
    let mut state = Params::new().personal(PERSONAL).to_state();
    state
        .update(&(label.len() as u64).to_le_bytes())
        .update(label.as_bytes());
    state
}

/// The calling transcript or mixer has already absorbed the domain and inputs.
pub(super) fn expand(state: &State) -> Reader {
    expand_digest(state.finalize().as_array())
}

/// Expand a finalized 32-byte transcript digest into a BLAKE2Xs byte stream.
pub(super) fn expand_digest(digest: &[u8; OUTBYTES]) -> Reader {
    Reader::new(&[], digest)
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

// Select SIMD at build time. A runtime check would need a deployment
// that shares a single binary across CPUs with different capabilities.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    feature = "xof-batches"
))]
fn output_batch(root: &[u8; OUTBYTES], index: u32, out: &mut [[u8; OUTBYTES]; BATCH_SIZE]) {
    use blake2s_simd::many::{HashManyJob, hash_many};

    let mut jobs: [_; BATCH_SIZE] =
        core::array::from_fn(|lane| HashManyJob::new(&output_params(index + lane as u32), root));
    hash_many(&mut jobs);
    for (block, job) in out.iter_mut().zip(jobs) {
        *block = *job.to_hash().as_array();
    }
}

#[derive(Clone)]
pub(super) struct Reader {
    root: [u8; OUTBYTES],
    position: u64,
    cached: Option<u32>,
    block: [u8; OUTBYTES],
}

const BLAKE2S_IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

/// Single-block scalar BLAKE2Xs unknown-length output compression (`m[8..16] == 0`),
/// avoiding `Params` setup and SSE4.1 overhead for unaligned prefixes and 1-block tails.
#[inline]
fn blake2xs_block_scalar(root: &[u8; OUTBYTES], index: u32) -> [u8; OUTBYTES] {
    let m: [u32; 16] = core::array::from_fn(|i| {
        if i < 8 {
            u32::from_le_bytes([
                root[4 * i],
                root[4 * i + 1],
                root[4 * i + 2],
                root[4 * i + 3],
            ])
        } else {
            0
        }
    });
    let h0 = BLAKE2S_IV[0] ^ 0x0000_0020;
    let h1 = BLAKE2S_IV[1] ^ 0x0000_0020;
    let h2 = BLAKE2S_IV[2] ^ index;
    let h3 = BLAKE2S_IV[3] ^ 0x2000_FFFF;
    let h4 = BLAKE2S_IV[4];
    let h5 = BLAKE2S_IV[5];
    let h6 = BLAKE2S_IV[6];
    let h7 = BLAKE2S_IV[7];

    let mut v0 = h0;
    let mut v1 = h1;
    let mut v2 = h2;
    let mut v3 = h3;
    let mut v4 = h4;
    let mut v5 = h5;
    let mut v6 = h6;
    let mut v7 = h7;
    let mut v8 = BLAKE2S_IV[0];
    let mut v9 = BLAKE2S_IV[1];
    let mut v10 = BLAKE2S_IV[2];
    let mut v11 = BLAKE2S_IV[3];
    let mut v12 = BLAKE2S_IV[4] ^ 32;
    let mut v13 = BLAKE2S_IV[5];
    let mut v14 = !BLAKE2S_IV[6];
    let mut v15 = BLAKE2S_IV[7];

    macro_rules! g {
        ($a:ident, $b:ident, $c:ident, $d:ident, $xi:expr, $yi:expr) => {
            $a = $a.wrapping_add($b).wrapping_add(m[$xi]);
            $d = ($d ^ $a).rotate_right(16);
            $c = $c.wrapping_add($d);
            $b = ($b ^ $c).rotate_right(12);
            $a = $a.wrapping_add($b).wrapping_add(m[$yi]);
            $d = ($d ^ $a).rotate_right(8);
            $c = $c.wrapping_add($d);
            $b = ($b ^ $c).rotate_right(7);
        };
    }
    macro_rules! round {
        ($s0:expr, $s1:expr, $s2:expr, $s3:expr, $s4:expr, $s5:expr, $s6:expr, $s7:expr,
         $s8:expr, $s9:expr, $s10:expr, $s11:expr, $s12:expr, $s13:expr, $s14:expr, $s15:expr) => {
            g!(v0, v4, v8, v12, $s0, $s1);
            g!(v1, v5, v9, v13, $s2, $s3);
            g!(v2, v6, v10, v14, $s4, $s5);
            g!(v3, v7, v11, v15, $s6, $s7);
            g!(v0, v5, v10, v15, $s8, $s9);
            g!(v1, v6, v11, v12, $s10, $s11);
            g!(v2, v7, v8, v13, $s12, $s13);
            g!(v3, v4, v9, v14, $s14, $s15);
        };
    }

    round!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    round!(14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3);
    round!(11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4);
    round!(7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8);
    round!(9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13);
    round!(2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9);
    round!(12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11);
    round!(13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10);
    round!(6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5);
    round!(10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0);

    let words = [
        h0 ^ v0 ^ v8,
        h1 ^ v1 ^ v9,
        h2 ^ v2 ^ v10,
        h3 ^ v3 ^ v11,
        h4 ^ v4 ^ v12,
        h5 ^ v5 ^ v13,
        h6 ^ v6 ^ v14,
        h7 ^ v7 ^ v15,
    ];
    let mut out = [0u8; OUTBYTES];
    for (dst, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
    out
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
        if crate::hash_opt::enabled() {
            // Drain any unaligned prefix so multi-lane loops are 32-byte block aligned.
            let misalign = (self.position % OUTBYTES as u64) as usize;
            if misalign != 0 && !out.is_empty() {
                let index = (self.position / OUTBYTES as u64) as u32;
                if self.cached != Some(index) {
                    self.block = blake2xs_block_scalar(&self.root, index);
                    self.cached = Some(index);
                }
                let len = out.len().min(OUTBYTES - misalign);
                out[..len].copy_from_slice(&self.block[misalign..misalign + len]);
                self.position += len as u64;
                out = &mut out[len..];
            }

            #[cfg(all(feature = "std", target_arch = "x86_64", target_endian = "little"))]
            if out.len() > OUTBYTES {
                let base_index = (self.position / OUTBYTES as u64) as u32;
                if out.len() >= 8 * OUTBYTES {
                    let filled = crate::transcript::blake2s_avx2::blake2xs_fill_avx2(
                        &self.root, base_index, out,
                    );
                    if filled != 0 {
                        self.position += filled as u64;
                        out = &mut out[filled..];
                    }
                }
                if out.len() > OUTBYTES && out.len() < 8 * OUTBYTES {
                    let rem_index = (self.position / OUTBYTES as u64) as u32;
                    if rem_index <= u32::MAX - 7
                        && (self.cached != Some(rem_index) || out.len() > 2 * OUTBYTES)
                    {
                        let mut buf = [0u8; 8 * OUTBYTES];
                        if crate::transcript::blake2s_avx2::blake2xs_blocks_8(
                            &self.root, rem_index, &mut buf,
                        ) {
                            let len = out.len();
                            out.copy_from_slice(&buf[..len]);
                            self.position += len as u64;
                            let last_block = (len - 1) / OUTBYTES;
                            self.block.copy_from_slice(
                                &buf[last_block * OUTBYTES..(last_block + 1) * OUTBYTES],
                            );
                            self.cached = Some(rem_index + last_block as u32);
                            return;
                        }
                    }
                }
            }

            let degree = blake2s_simd::many::degree();
            if degree > 1 && out.len() >= 4 * OUTBYTES {
                let base_xof = &*XOF_PARAMS;
                if degree >= 8 {
                    while out.len() >= 8 * OUTBYTES {
                        let base_index = (self.position / OUTBYTES as u64) as u32;
                        let params: [Params; 8] = core::array::from_fn(|j| {
                            let mut p = base_xof.clone();
                            p.node_offset(UNKNOWN | u64::from(base_index + j as u32));
                            p
                        });
                        let mut jobs: [blake2s_simd::many::HashManyJob<'_>; 8] =
                            core::array::from_fn(|j| {
                                blake2s_simd::many::HashManyJob::new(&params[j], &self.root)
                            });
                        blake2s_simd::many::hash_many(jobs.iter_mut());
                        for (j, job) in jobs.iter().enumerate() {
                            out[j * OUTBYTES..(j + 1) * OUTBYTES]
                                .copy_from_slice(job.to_hash().as_array());
                        }
                        self.position += (8 * OUTBYTES) as u64;
                        out = &mut out[8 * OUTBYTES..];
                    }
                }
                if degree >= 4 {
                    while out.len() >= 4 * OUTBYTES {
                        let base_index = (self.position / OUTBYTES as u64) as u32;
                        let params: [Params; 4] = core::array::from_fn(|j| {
                            let mut p = base_xof.clone();
                            p.node_offset(UNKNOWN | u64::from(base_index + j as u32));
                            p
                        });
                        let mut jobs: [blake2s_simd::many::HashManyJob<'_>; 4] =
                            core::array::from_fn(|j| {
                                blake2s_simd::many::HashManyJob::new(&params[j], &self.root)
                            });
                        blake2s_simd::many::hash_many(jobs.iter_mut());
                        for (j, job) in jobs.iter().enumerate() {
                            out[j * OUTBYTES..(j + 1) * OUTBYTES]
                                .copy_from_slice(job.to_hash().as_array());
                        }
                        self.position += (4 * OUTBYTES) as u64;
                        out = &mut out[4 * OUTBYTES..];
                    }
                }
            }
            while !out.is_empty() {
                let index = (self.position / OUTBYTES as u64) as u32;
                if self.cached != Some(index) {
                    self.block = blake2xs_block_scalar(&self.root, index);
                    self.cached = Some(index);
                }
                let start = (self.position % OUTBYTES as u64) as usize;
                let len = out.len().min(OUTBYTES - start);
                out[..len].copy_from_slice(&self.block[start..start + len]);
                self.position += len as u64;
                out = &mut out[len..];
            }
            return;
        }
        while !out.is_empty() {
            let index = (self.position / OUTBYTES as u64) as u32;
            let start = (self.position % OUTBYTES as u64) as usize;
            #[cfg(any(
                all(
                    target_arch = "aarch64",
                    target_feature = "neon",
                    target_endian = "little"
                ),
                all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    feature = "xof-batches"
                )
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

#[cfg(feature = "std")]
impl std::io::Read for Reader {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.fill(buf);
        Ok(buf.len())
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

    #[test]
    fn batched_xof_matches_single_block_reference_across_alignments() {
        let seed: [u8; OUTBYTES] = std::array::from_fn(|i| (i * 19 + 3) as u8);
        for start_pos in [0u64, 1, 15, 31, 32, 33, 255, 256] {
            for len in [
                0, 1, 3, 16, 31, 32, 33, 64, 127, 128, 129, 255, 256, 257, 513, 4096,
            ] {
                let mut ref_stream = salts(&seed);
                ref_stream.set_position(start_pos);
                let mut expected = vec![0u8; len];
                for chunk in expected.chunks_mut(16) {
                    ref_stream.fill(chunk);
                }
                let mut actual_stream = salts(&seed);
                actual_stream.set_position(start_pos);
                let mut actual = vec![0u8; len];
                actual_stream.fill(&mut actual);
                assert_eq!(actual, expected, "start={start_pos} len={len}");
            }
        }
    }
}
