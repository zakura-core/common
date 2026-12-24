//! Hinoki BLAKE2s suite. Fixed digests use 32-byte BLAKE2s.
//! Variable streams use BLAKE2Xs with unknown output length, as specified in
//! https://www.blake2.net/blake2x.pdf sections 2 and 3.
use std::sync::LazyLock;

use blake2s_simd::{OUTBYTES, Params, State};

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
const UNKNOWN: u64 = (u16::MAX as u64) << 32;
const LIMIT: u64 = (1_u64 << 32) * OUTBYTES as u64;

#[derive(Clone)]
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
        let degree = blake2s_simd::many::degree();
        if crate::hash_opt::enabled() && degree > 1 && out.len() >= 4 * OUTBYTES {
            let base_xof = &*XOF_PARAMS;
            // Drain any unaligned prefix so the multi-lane loop is 32-byte block aligned.
            let misalign = (self.position % OUTBYTES as u64) as usize;
            if misalign != 0 {
                let index = (self.position / OUTBYTES as u64) as u32;
                if self.cached != Some(index) {
                    let mut p = base_xof.clone();
                    p.node_offset(UNKNOWN | u64::from(index));
                    self.block = *p.hash(&self.root).as_array();
                    self.cached = Some(index);
                }
                let len = out.len().min(OUTBYTES - misalign);
                out[..len].copy_from_slice(&self.block[misalign..misalign + len]);
                self.position += len as u64;
                out = &mut out[len..];
            }
            if degree >= 8 {
                while out.len() >= 8 * OUTBYTES {
                    let base_index = (self.position / OUTBYTES as u64) as u32;
                    let params: [Params; 8] = std::array::from_fn(|j| {
                        let mut p = base_xof.clone();
                        p.node_offset(UNKNOWN | u64::from(base_index + j as u32));
                        p
                    });
                    let mut jobs: [blake2s_simd::many::HashManyJob<'_>; 8] =
                        std::array::from_fn(|j| {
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
                    let params: [Params; 4] = std::array::from_fn(|j| {
                        let mut p = base_xof.clone();
                        p.node_offset(UNKNOWN | u64::from(base_index + j as u32));
                        p
                    });
                    let mut jobs: [blake2s_simd::many::HashManyJob<'_>; 4] =
                        std::array::from_fn(|j| {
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
                let hash = Params::new()
                    .fanout(0)
                    .max_depth(0)
                    .max_leaf_length(OUTBYTES as u32)
                    .node_offset(UNKNOWN | u64::from(index))
                    .inner_hash_length(OUTBYTES)
                    .hash(&self.root);
                self.block = *hash.as_array();
                self.cached = Some(index);
            }
            let start = (self.position % OUTBYTES as u64) as usize;
            let len = out.len().min(OUTBYTES - start);
            out[..len].copy_from_slice(&self.block[start..start + len]);
            self.position += len as u64;
            out = &mut out[len..];
        }
    }
}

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
