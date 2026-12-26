//! Domain-separated BLAKE2s transcripts for the circuit and its opening.

use super::binary_field::F128;
use alloc::{vec, vec::Vec};

pub(super) struct Blake2sTranscript(blake2s_simd::State);

// Keep the staging buffer at 12.5 KiB even for large opening weight tables.
const FIELDS_PER_BATCH: usize = 512;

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
        Self(crate::suite::domain(domain))
    }

    pub(super) fn absorb_slice(&mut self, message: &[u8]) {
        self.0.update(&absorb_header(message.len())).update(message);
    }

    /// Equivalent to a separate `absorb_slice` for each field, in order.
    pub(super) fn absorb_fields(&mut self, fields: &[F128]) {
        if fields.len() < FIELDS_PER_BATCH {
            for field in fields {
                self.absorb_slice(&field.to_bytes());
            }
            return;
        }

        // Reuse each field's absorb marker and length across batches. Only the
        // payload changes. Hash just the populated frames of the final batch.
        const FIELD_LEN: usize = size_of::<F128>();
        let mut frame = [0; HEADER_LEN + FIELD_LEN];
        frame[..HEADER_LEN].copy_from_slice(&absorb_header(FIELD_LEN));
        let mut frames = vec![frame; FIELDS_PER_BATCH];
        for chunk in fields.chunks(FIELDS_PER_BATCH) {
            let used = &mut frames[..chunk.len()];
            for (frame, field) in used.iter_mut().zip(chunk) {
                frame[HEADER_LEN..].copy_from_slice(&field.to_bytes());
            }
            self.0.update(used.as_flattened());
        }
    }

    pub(super) fn fill_sampling_bytes(&mut self, bytes: &mut [u8]) {
        self.0
            .update(&[1])
            .update(&(bytes.len() as u64).to_le_bytes());
        super::suite::expand(&self.0).fill(bytes);
        self.0.update(bytes);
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
        let digest = self.0.finalize();
        let nonce = Self::first_nonce(digest.as_array(), bits)
            .expect("exhausted proof of work nonce space");
        debug_assert!(Self::valid_work(
            &Self::work_seed(digest.as_array(), bits),
            nonce,
            bits
        ));
        self.absorb_slice(&nonce.to_le_bytes());
        nonce
    }

    pub(super) fn check_work(&mut self, nonce: u64, bits: u32) -> Option<()> {
        let seed = Self::work_seed(self.0.finalize().as_array(), bits);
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
}

impl<'a> BufferedHasher<'a> {
    const FLUSH_BYTES: usize = 1 << 22;

    pub(crate) fn new(hash: &'a mut blake2s_simd::State) -> Self {
        Self {
            hash,
            pending: Vec::with_capacity(Self::FLUSH_BYTES + 64),
        }
    }

    #[inline]
    pub(crate) fn update(&mut self, bytes: &[u8]) -> &mut Self {
        self.pending.extend_from_slice(bytes);
        if self.pending.len() >= Self::FLUSH_BYTES {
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
        assert_eq!(transcript.0.finalize(), expected.finalize());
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
            assert_eq!(individual.0.finalize(), batched.0.finalize());
            individual.absorb_slice(b"after");
            batched.absorb_slice(b"after");
            assert_eq!(individual.fields(4), batched.fields(4));
        }
    }
}
