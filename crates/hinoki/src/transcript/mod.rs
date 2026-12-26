//! Domain-separated BLAKE2s transcripts for the circuit and its opening.

use super::binary_field::F128;
use alloc::vec::Vec;

#[cfg(feature = "experimental-hash")]
pub(super) struct Blake2sTranscript(FastBlake2s);

#[cfg(not(feature = "experimental-hash"))]
pub(super) struct Blake2sTranscript(blake2s_simd::State);

// Keep the staging buffer at 12.5 KiB on the default path.
#[cfg(any(not(feature = "experimental-hash"), test))]
const FIELDS_PER_BATCH: usize = 512;

// On the optimized path, 64 framed 25-byte fields equal exactly 25 BLAKE2s
// blocks (1,600 bytes), staying hot in L1d on the stack with zero heap alloc.
const STACK_FIELDS_PER_BATCH: usize = 64;

const FIELD_LEN: usize = size_of::<F128>();
const FRAME_LEN: usize = HEADER_LEN + FIELD_LEN;

const ZERO_FIELD_FRAME: [u8; FRAME_LEN] = {
    let mut frame = [0u8; FRAME_LEN];
    let len = (FIELD_LEN as u64).to_le_bytes();
    let mut i = 0;
    while i < 8 {
        frame[1 + i] = len[i];
        i += 1;
    }
    frame
};

const ZERO_FIELD_BATCH: [[u8; FRAME_LEN]; STACK_FIELDS_PER_BATCH] =
    [ZERO_FIELD_FRAME; STACK_FIELDS_PER_BATCH];

/// Pure safe-Rust single-lane BLAKE2s-256 hasher with 10 unrolled rounds.
///
/// Modern superscalar CPUs execute the 4 independent 32-bit GPR columns with
/// hardware 1-cycle `ror` more than 2x faster than `blake2s_simd`'s SSE4.1
/// single-lane loop (which bottlenecks on serial vector latency and shuffles).
#[cfg(any(feature = "experimental-hash", test))]
#[derive(Clone)]
struct FastBlake2s {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    count: u64,
}

#[cfg(any(feature = "experimental-hash", test))]
impl FastBlake2s {
    const IV: [u32; 8] = [
        0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB,
        0x5BE0CD19,
    ];

    fn with_domain(label: &str) -> Self {
        let personal = crate::suite::PERSONAL;
        let mut h = Self::IV;
        h[0] ^= 0x0101_0020;
        h[6] ^= u32::from_le_bytes([personal[0], personal[1], personal[2], personal[3]]);
        h[7] ^= u32::from_le_bytes([personal[4], personal[5], personal[6], personal[7]]);
        let mut state = Self {
            h,
            buf: [0; 64],
            buf_len: 0,
            count: 0,
        };
        state.update(&(label.len() as u64).to_le_bytes());
        state.update(label.as_bytes());
        state
    }

    #[inline(always)]
    fn compress(h: &mut [u32; 8], block: &[u8; 64], count: u64, last: bool) {
        let m: [u32; 16] = core::array::from_fn(|i| {
            u32::from_le_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ])
        });
        let mut v0 = h[0];
        let mut v1 = h[1];
        let mut v2 = h[2];
        let mut v3 = h[3];
        let mut v4 = h[4];
        let mut v5 = h[5];
        let mut v6 = h[6];
        let mut v7 = h[7];
        let mut v8 = Self::IV[0];
        let mut v9 = Self::IV[1];
        let mut v10 = Self::IV[2];
        let mut v11 = Self::IV[3];
        let mut v12 = Self::IV[4] ^ (count as u32);
        let mut v13 = Self::IV[5] ^ ((count >> 32) as u32);
        let mut v14 = if last { !Self::IV[6] } else { Self::IV[6] };
        let mut v15 = Self::IV[7];

        macro_rules! g {
            ($a:ident, $b:ident, $c:ident, $d:ident, $x:expr, $y:expr) => {
                $a = $a.wrapping_add($b).wrapping_add($x);
                $d = ($d ^ $a).rotate_right(16);
                $c = $c.wrapping_add($d);
                $b = ($b ^ $c).rotate_right(12);
                $a = $a.wrapping_add($b).wrapping_add($y);
                $d = ($d ^ $a).rotate_right(8);
                $c = $c.wrapping_add($d);
                $b = ($b ^ $c).rotate_right(7);
            };
        }
        macro_rules! round {
            ($s0:expr, $s1:expr, $s2:expr, $s3:expr, $s4:expr, $s5:expr, $s6:expr, $s7:expr,
             $s8:expr, $s9:expr, $s10:expr, $s11:expr, $s12:expr, $s13:expr, $s14:expr, $s15:expr) => {
                g!(v0, v4, v8, v12, m[$s0], m[$s1]);
                g!(v1, v5, v9, v13, m[$s2], m[$s3]);
                g!(v2, v6, v10, v14, m[$s4], m[$s5]);
                g!(v3, v7, v11, v15, m[$s6], m[$s7]);
                g!(v0, v5, v10, v15, m[$s8], m[$s9]);
                g!(v1, v6, v11, v12, m[$s10], m[$s11]);
                g!(v2, v7, v8, v13, m[$s12], m[$s13]);
                g!(v3, v4, v9, v14, m[$s14], m[$s15]);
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

        h[0] ^= v0 ^ v8;
        h[1] ^= v1 ^ v9;
        h[2] ^= v2 ^ v10;
        h[3] ^= v3 ^ v11;
        h[4] ^= v4 ^ v12;
        h[5] ^= v5 ^ v13;
        h[6] ^= v6 ^ v14;
        h[7] ^= v7 ^ v15;
    }

    fn update(&mut self, mut input: &[u8]) {
        if input.is_empty() {
            return;
        }
        if self.buf_len == 64 {
            self.count += 64;
            Self::compress(&mut self.h, &self.buf, self.count, false);
            self.buf_len = 0;
        }
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(input.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&input[..take]);
            self.buf_len += take;
            input = &input[take..];
            if input.is_empty() {
                return;
            }
            self.count += 64;
            Self::compress(&mut self.h, &self.buf, self.count, false);
            self.buf_len = 0;
        }
        while input.len() > 64 {
            let (block, rest) = input.split_at(64);
            self.count += 64;
            Self::compress(&mut self.h, block.try_into().unwrap(), self.count, false);
            input = rest;
        }
        self.buf[..input.len()].copy_from_slice(input);
        self.buf_len = input.len();
    }

    fn finalize_array(&self) -> [u8; 32] {
        let mut block = [0u8; 64];
        block[..self.buf_len].copy_from_slice(&self.buf[..self.buf_len]);
        let mut h = self.h;
        Self::compress(&mut h, &block, self.count + self.buf_len as u64, true);
        let mut out = [0u8; 32];
        for (dst, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        out
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
pub(crate) mod blake2s_neon;

// AVX2 is detected at runtime, which needs `std`.
#[cfg(all(feature = "std", target_arch = "x86_64", target_endian = "little"))]
pub(crate) mod blake2s_avx2;

const WORK_DOMAIN: &str = "Halo2 BitZ opening proof of work v1";

// The sumcheck rounds grind under their own domain. The batched search
// hashes the same message, so both read the label from here.
pub(crate) const SUMCHECK_WORK_DOMAIN: &str = "zcash/halo2-blake2s-bitz/work/v1";

const HEADER_LEN: usize = 1 + size_of::<u64>();

// Each absorbed value starts with the absorb marker and its byte length.
// The batched path can reuse the same header for every field.
fn absorb_header(len: usize) -> [u8; HEADER_LEN] {
    let mut header = [0; HEADER_LEN];
    header[1..].copy_from_slice(&(len as u64).to_le_bytes());
    header
}

impl Blake2sTranscript {
    pub(super) fn new() -> Self {
        Self::with_domain("Halo2 BitZ circuit proof v1")
    }

    pub(super) fn with_domain(domain: &str) -> Self {
        #[cfg(feature = "experimental-hash")]
        {
            Self(FastBlake2s::with_domain(domain))
        }
        #[cfg(not(feature = "experimental-hash"))]
        {
            Self(crate::suite::domain(domain))
        }
    }

    #[inline]
    fn update_bytes(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    #[inline]
    fn finalize_array(&self) -> [u8; 32] {
        #[cfg(feature = "experimental-hash")]
        {
            self.0.finalize_array()
        }
        #[cfg(not(feature = "experimental-hash"))]
        {
            *self.0.finalize().as_array()
        }
    }

    pub(super) fn absorb_slice(&mut self, message: &[u8]) {
        self.update_bytes(&absorb_header(message.len()));
        self.update_bytes(message);
    }

    /// Equivalent to a separate `absorb_slice` for each field, in order.
    pub(super) fn absorb_fields(&mut self, fields: &[F128]) {
        #[cfg(feature = "experimental-hash")]
        {
            if fields.len() < STACK_FIELDS_PER_BATCH {
                for field in fields {
                    let mut frame = ZERO_FIELD_FRAME;
                    frame[HEADER_LEN..].copy_from_slice(&field.to_bytes());
                    self.update_bytes(&frame);
                }
                return;
            }
            let mut frames = ZERO_FIELD_BATCH;
            for chunk in fields.chunks(STACK_FIELDS_PER_BATCH) {
                let used = &mut frames[..chunk.len()];
                for (frame, field) in used.iter_mut().zip(chunk) {
                    frame[HEADER_LEN..].copy_from_slice(&field.to_bytes());
                }
                self.update_bytes(used.as_flattened());
            }
        }
        #[cfg(not(feature = "experimental-hash"))]
        {
            if fields.len() < FIELDS_PER_BATCH {
                for field in fields {
                    self.absorb_slice(&field.to_bytes());
                }
                return;
            }

            // Reuse each field's absorb marker and length across batches. Only the
            // payload changes. Hash just the populated frames of the final batch.
            let mut frames = alloc::vec![ZERO_FIELD_FRAME; FIELDS_PER_BATCH];
            for chunk in fields.chunks(FIELDS_PER_BATCH) {
                let used = &mut frames[..chunk.len()];
                for (frame, field) in used.iter_mut().zip(chunk) {
                    frame[HEADER_LEN..].copy_from_slice(&field.to_bytes());
                }
                self.update_bytes(used.as_flattened());
            }
        }
    }

    /// Equivalent to `absorb_fields(&vec![F128::ZERO; count])`, hashing directly
    /// from a static zero-framed batch without allocating or copying field bytes.
    #[allow(dead_code)]
    pub(crate) fn absorb_zero_fields(&mut self, mut count: usize) {
        while count >= STACK_FIELDS_PER_BATCH {
            self.update_bytes(ZERO_FIELD_BATCH.as_flattened());
            count -= STACK_FIELDS_PER_BATCH;
        }
        if count > 0 {
            self.update_bytes(ZERO_FIELD_BATCH[..count].as_flattened());
        }
    }

    pub(super) fn fill_sampling_bytes(&mut self, bytes: &mut [u8]) {
        self.update_bytes(&[1]);
        self.update_bytes(&(bytes.len() as u64).to_le_bytes());
        let digest = self.finalize_array();
        super::suite::expand_digest(&digest).fill(bytes);
        self.update_bytes(bytes);
    }

    pub(super) fn field(&mut self) -> F128 {
        let mut bytes = [0; 16];
        self.fill_sampling_bytes(&mut bytes);
        F128::from_bytes(bytes)
    }

    pub(super) fn fields(&mut self, count: usize) -> Vec<F128> {
        (0..count).map(|_| self.field()).collect()
    }

    fn work_seed(digest: &[u8; 32], bits: u32) -> blake2s_simd::State {
        let mut seed = crate::suite::domain(WORK_DOMAIN);
        seed.update(digest).update(&bits.to_le_bytes());
        seed
    }

    fn valid_work(seed: &blake2s_simd::State, nonce: u64, bits: u32) -> bool {
        let hash = seed.clone().update(&nonce.to_le_bytes()).finalize();
        u64::from_le_bytes(hash.as_bytes()[..8].try_into().unwrap()).leading_zeros() >= bits
    }

    fn first_nonce(digest: &[u8; 32], bits: u32) -> Option<u64> {
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ))]
        if (12..=32).contains(&bits) {
            return blake2s_neon::first_nonce(digest, bits);
        }
        // The AVX2 search declines when the CPU lacks AVX2.
        #[cfg(all(feature = "std", target_arch = "x86_64", target_endian = "little"))]
        if (12..=32).contains(&bits)
            && let Some(nonce) = blake2s_avx2::first_nonce(digest, bits, true)
        {
            return Some(nonce);
        }
        let seed = Self::work_seed(digest, bits);
        (0..=u64::MAX).find(|&nonce| Self::valid_work(&seed, nonce, bits))
    }

    pub(super) fn grind(&mut self, bits: u32) -> u64 {
        let digest = self.finalize_array();
        let nonce = Self::first_nonce(&digest, bits).expect("exhausted proof of work nonce space");
        debug_assert!(Self::valid_work(
            &Self::work_seed(&digest, bits),
            nonce,
            bits
        ));
        self.absorb_slice(&nonce.to_le_bytes());
        nonce
    }

    pub(super) fn check_work(&mut self, nonce: u64, bits: u32) -> Option<()> {
        let digest = self.finalize_array();
        let seed = Self::work_seed(&digest, bits);
        Self::valid_work(&seed, nonce, bits).then(|| {
            self.absorb_slice(&nonce.to_le_bytes());
        })
    }
}

/// Gathers short writes so that the hasher compresses whole blocks at a time.
/// The digest is that of the same bytes written directly.
pub(crate) struct BufferedHasher<'a> {
    hash: &'a mut blake2s_simd::State,
    pending: Vec<u8>,
    flush_bytes: usize,
}

impl<'a> BufferedHasher<'a> {
    const FLUSH_BYTES: usize = 1 << 22;
    const SMALL_FLUSH_BYTES: usize = 1 << 16;

    pub(crate) fn new(hash: &'a mut blake2s_simd::State) -> Self {
        let flush_bytes = if cfg!(feature = "experimental-circuit") {
            Self::SMALL_FLUSH_BYTES
        } else {
            Self::FLUSH_BYTES
        };
        Self {
            hash,
            pending: Vec::with_capacity(flush_bytes + 64),
            flush_bytes,
        }
    }

    #[inline]
    pub(crate) fn update(&mut self, bytes: &[u8]) -> &mut Self {
        self.pending.extend_from_slice(bytes);
        if self.pending.len() >= self.flush_bytes {
            self.flush();
        }
        self
    }

    /// Write a large block without copying it.
    pub(crate) fn update_block(&mut self, bytes: &[u8]) {
        self.flush();
        self.hash.update(bytes);
    }

    /// The hasher, with every byte written so far.
    pub(crate) fn hasher(&mut self) -> &mut blake2s_simd::State {
        self.flush();
        self.hash
    }

    fn flush(&mut self) {
        self.hash.update(&self.pending);
        self.pending.clear();
    }
}

impl Drop for BufferedHasher<'_> {
    fn drop(&mut self) {
        self.flush();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn individual_absorption_keeps_marker_and_little_endian_byte_length() {
        let mut transcript = Blake2sTranscript::with_domain("test absorption");
        let mut expected = crate::suite::domain("test absorption");
        for message in [&[][..], &[7; 16], &[9; 257]] {
            transcript.absorb_slice(message);
            expected.update(&[0]);
            expected.update(&(message.len() as u64).to_le_bytes());
            expected.update(message);
        }
        assert_eq!(transcript.finalize_array(), *expected.finalize().as_array());
    }

    #[test]
    fn opening_work_binds_the_nonce_and_difficulty() {
        // Python hashlib.blake2s with the framed transcript and work domains.
        let mut prover = Blake2sTranscript::new();
        prover.absorb_slice(b"abc");
        let mut verifier = Blake2sTranscript::new();
        verifier.absorb_slice(b"abc");
        let nonce = prover.grind(12);
        assert_eq!(nonce, 908);
        assert!(verifier.check_work(nonce - 1, 12).is_none());
        assert!(verifier.check_work(nonce, 13).is_none());
        verifier.check_work(nonce, 12).unwrap();
        assert_eq!(verifier.field(), prover.field());
    }

    // Prints the mean time of an opening grind for this build and thread count.
    // cargo test -p zakura-hinoki --release -- --ignored --nocapture time_opening_work
    #[test]
    #[ignore = "a timing harness, not a check"]
    fn time_opening_work() {
        const GRINDS: u64 = 200;
        let digests: Vec<_> = (0..GRINDS)
            .map(|i| *blake2s_simd::blake2s(&i.to_le_bytes()).as_array())
            .collect();
        for bits in [13, 18, 20] {
            let start = std::time::Instant::now();
            let scalar: Vec<_> = digests
                .iter()
                .map(|digest| {
                    let seed = Blake2sTranscript::work_seed(digest, bits);
                    (0..=u64::MAX).find(|&n| Blake2sTranscript::valid_work(&seed, n, bits))
                })
                .collect();
            let scalar_time = start.elapsed();
            let start = std::time::Instant::now();
            let batched: Vec<_> = digests
                .iter()
                .map(|digest| Blake2sTranscript::first_nonce(digest, bits))
                .collect();
            let batched_time = start.elapsed();
            assert_eq!(scalar, batched);
            println!(
                "bits={bits} threads={} scalar_us={:.1} batched_us={:.1}",
                crate::multicore::current_num_threads(),
                scalar_time.as_secs_f64() * 1e6 / GRINDS as f64,
                batched_time.as_secs_f64() * 1e6 / GRINDS as f64,
            );
        }
    }

    // Python hashlib.blake2s with Go x/crypto/blake2s.NewXOF in unknown-length mode.
    // BLAKE2s/BLAKE2Xs vector for 513 individual little-endian fields.
    #[test]
    fn batched_fields_match_pinned_challenges() {
        let mut transcript = Blake2sTranscript::new();
        let fields: Vec<_> = (0..513).map(F128::from_bits).collect();
        transcript.absorb_fields(&fields);
        assert_eq!(
            transcript.fields(4),
            [
                0x25fec0470a92680735a130244b04c994,
                0x0388a43f177b8592980d36c734299c5a,
                0x05ed47c58794b6efe76ee3c3c5f19edb,
                0x9a0e449257810b53a64ec3754c65456e,
            ]
            .map(F128::from_bits)
        );
    }

    #[test]
    fn batched_fields_preserve_individual_frames_and_challenges() {
        let batch = FIELDS_PER_BATCH;
        for len in [
            0,
            1,
            batch - 1,
            batch,
            batch + 1,
            2 * batch,
            2 * batch + 7,
            1 << 17,
        ] {
            let fields: Vec<_> = (0..len)
                .map(|i| F128::from_bits((i as u128).wrapping_mul(u128::MAX / 37)))
                .collect();
            let mut individual = Blake2sTranscript::new();
            let mut batched = Blake2sTranscript::new();
            individual.absorb_slice(b"before");
            batched.absorb_slice(b"before");
            for field in &fields {
                individual.absorb_slice(&field.to_bytes());
            }
            batched.absorb_fields(&fields);
            assert_eq!(individual.finalize_array(), batched.finalize_array());
            individual.absorb_slice(b"after");
            batched.absorb_slice(b"after");
            assert_eq!(individual.fields(4), batched.fields(4));
        }
    }

    #[test]
    fn fast_blake2s_matches_simd_across_boundaries() {
        for domain in ["", "short", "Halo2 BitZ circuit proof v1", &"x".repeat(130)] {
            let mut fast = FastBlake2s::with_domain(domain);
            let mut simd = crate::suite::domain(domain);
            assert_eq!(fast.finalize_array(), *simd.finalize().as_array());

            for step in [
                0usize, 1, 7, 31, 63, 64, 65, 127, 128, 129, 255, 256, 1600, 4097,
            ] {
                let data: Vec<u8> = (0..step).map(|i| (i * 31 + step) as u8).collect();
                fast.update(&data);
                simd.update(&data);
                assert_eq!(
                    fast.finalize_array(),
                    *simd.finalize().as_array(),
                    "domain={domain} step={step}"
                );
            }
        }
    }

    #[test]
    fn absorb_zero_fields_matches_explicit_zeros() {
        for count in [0, 1, 2, 63, 64, 65, 128, 513, 1024] {
            let mut zero = Blake2sTranscript::new();
            let mut explicit = Blake2sTranscript::new();
            zero.absorb_slice(b"prefix");
            explicit.absorb_slice(b"prefix");
            zero.absorb_zero_fields(count);
            explicit.absorb_fields(&vec![F128::ZERO; count]);
            assert_eq!(
                zero.finalize_array(),
                explicit.finalize_array(),
                "count={count}"
            );
            zero.absorb_slice(b"suffix");
            explicit.absorb_slice(b"suffix");
            assert_eq!(zero.fields(4), explicit.fields(4), "count={count}");
        }
    }
}
