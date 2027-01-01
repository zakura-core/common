//! Domain-separated BLAKE2s transcripts for the circuit and its opening.

use super::binary_field::F128;
use alloc::vec::Vec;

#[cfg(feature = "verifier-fingerprint")]
use crate::fingerprint::capture;

pub(super) struct Blake2sTranscript(
    blake2s_simd::State,
    #[cfg(feature = "std")] Option<std::time::Duration>,
    #[cfg(feature = "verifier-fingerprint")] Option<usize>,
);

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
        #[cfg(feature = "hinoki-trace")]
        crate::trace::record("run/events", &[2]);
        #[cfg(feature = "hinoki-trace")]
        {
            crate::trace::numbers("run/events", &[domain.len()]);
            crate::trace::record("run/events", domain.as_bytes());
        }
        Self(
            crate::suite::domain(domain),
            #[cfg(feature = "std")]
            None,
            #[cfg(feature = "verifier-fingerprint")]
            capture::transcript(domain),
        )
    }

    fn feed(&mut self, bytes: &[u8]) {
        #[cfg(feature = "verifier-fingerprint")]
        capture::feed(self.2, bytes);
        self.0.update(bytes);
    }

    pub(super) fn absorb_slice(&mut self, message: &[u8]) {
        #[cfg(feature = "verifier-fingerprint")]
        capture::absorb(self.2, message.len());
        let header = absorb_header(message.len());
        #[cfg(feature = "hinoki-trace")]
        {
            crate::trace::record("run/events", &header);
            crate::trace::record("run/events", message);
        }
        self.feed(&header);
        self.feed(message);
    }

    #[cfg(feature = "verifier-fingerprint")]
    pub(super) fn capture_handle(&self) -> Option<usize> {
        self.2
    }

    /// The digest of the absorbed messages and sampling steps so far.
    pub(super) fn digest(&self) -> [u8; 32] {
        *self.0.finalize().as_array()
    }

    /// Absorb the canonical field encodings in a single byte-length frame.
    pub(super) fn absorb_field_vector(&mut self, fields: &[F128]) {
        const FIELDS_PER_CHUNK: usize = 32;
        let len = core::mem::size_of_val(fields);
        #[cfg(feature = "verifier-fingerprint")]
        capture::absorb(self.2, len);
        let header = absorb_header(len);
        #[cfg(feature = "hinoki-trace")]
        crate::trace::record("run/events", &header);
        self.feed(&header);
        let mut encoded = [[0; size_of::<F128>()]; FIELDS_PER_CHUNK];
        for chunk in fields.chunks(FIELDS_PER_CHUNK) {
            let used = &mut encoded[..chunk.len()];
            for (bytes, field) in used.iter_mut().zip(chunk) {
                *bytes = field.to_bytes();
            }
            #[cfg(feature = "hinoki-trace")]
            crate::trace::record("run/events", used.as_flattened());
            self.feed(used.as_flattened());
        }
    }

    pub(super) fn fill_sampling_bytes(&mut self, bytes: &mut [u8]) {
        #[cfg(feature = "verifier-fingerprint")]
        capture::sample(self.2, bytes.len());
        self.feed(&[1]);
        self.feed(&(bytes.len() as u64).to_le_bytes());
        super::suite::expand(&self.0).fill(bytes);
        #[cfg(feature = "hinoki-trace")]
        {
            crate::trace::record("run/events", &[1]);
            crate::trace::numbers("run/events", &[bytes.len()]);
            crate::trace::record("run/events", bytes);
        }
        self.feed(bytes);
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
        if (4..=32).contains(&bits) {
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

    #[cfg(feature = "std")]
    pub(super) fn track_nonce_search(&mut self, enabled: bool) {
        self.1 = enabled.then_some(std::time::Duration::ZERO);
    }

    /// Report and reset the search time before reusing this transcript.
    #[cfg(feature = "std")]
    pub(super) fn report_nonce_search(&mut self, phase: &str) {
        if let Some(elapsed) = &mut self.1 {
            let ns = core::mem::take(elapsed).as_nanos();
            eprintln!("full_bitz nonce_search phase={phase} ns={ns}");
        }
    }

    pub(super) fn time_nonce_search<T>(&mut self, search: impl FnOnce() -> T) -> T {
        #[cfg(feature = "std")]
        if let Some(elapsed) = &mut self.1 {
            let start = std::time::Instant::now();
            let result = search();
            *elapsed += start.elapsed();
            return result;
        }
        search()
    }

    pub(super) fn grind(&mut self, bits: u32) -> u64 {
        let digest = self.0.finalize();
        let nonce = self.time_nonce_search(|| {
            Self::first_nonce(digest.as_array(), bits).expect("exhausted proof of work nonce space")
        });
        debug_assert!(Self::valid_work(
            &Self::work_seed(digest.as_array(), bits),
            nonce,
            bits
        ));
        self.absorb_slice(&nonce.to_le_bytes());
        nonce
    }

    pub(super) fn check_work(&mut self, nonce: u64, bits: u32) -> Option<()> {
        let digest = self.0.finalize();
        let seed = Self::work_seed(digest.as_array(), bits);
        let accepted = Self::valid_work(&seed, nonce, bits);
        #[cfg(feature = "verifier-fingerprint")]
        let _event = capture::work(
            self.2,
            bits,
            nonce,
            digest.as_array(),
            || {
                *seed
                    .clone()
                    .update(&nonce.to_le_bytes())
                    .finalize()
                    .as_array()
            },
            accepted,
        );
        accepted.then(|| {
            self.absorb_slice(&nonce.to_le_bytes());
        })
    }
}

/// Gathers short writes so that the hasher compresses whole blocks at a time.
/// The digest is that of the same bytes written directly.
///
/// One made with [`Self::recording`] has no hasher and keeps the bytes. A
/// section of a digest is written to one on another thread, and its bytes
/// are then given to the hasher where the section belongs.
pub(crate) struct BufferedHasher<'a> {
    hash: Option<&'a mut blake2s_simd::State>,
    pending: Vec<u8>,
    // What a recording was given whole, in order, each after the bytes
    // that were written before it. `pending` follows the last.
    pieces: Vec<Vec<u8>>,
    // What each chunked section written to a recording took, in the order of the
    // sections, if the recording keeps that. The recording itself has only the
    // digests of those chunks.
    #[cfg(feature = "verifier-fingerprint")]
    nested: Option<Vec<Vec<u8>>>,
}

impl<'a> BufferedHasher<'a> {
    const FLUSH_BYTES: usize = 1 << 22;

    pub(crate) fn new(hash: &'a mut blake2s_simd::State) -> Self {
        Self {
            hash: Some(hash),
            pending: Vec::with_capacity(Self::FLUSH_BYTES + 64),
            pieces: Vec::new(),
            #[cfg(feature = "verifier-fingerprint")]
            nested: None,
        }
    }

    /// A writer that keeps its bytes for [`Self::into_bytes`].
    pub(crate) fn recording() -> BufferedHasher<'static> {
        BufferedHasher {
            hash: None,
            pending: Vec::new(),
            pieces: Vec::new(),
            #[cfg(feature = "verifier-fingerprint")]
            nested: None,
        }
    }

    /// [`Self::recording`], which also keeps what each chunked section written to it took.
    /// A recording has the digests of a section's chunks where the section was written, so
    /// the bytes that those digests stand for are nowhere else.
    #[cfg(feature = "verifier-fingerprint")]
    pub(crate) fn recording_sections() -> BufferedHasher<'static> {
        let mut recording = Self::recording();
        recording.nested = Some(Vec::new());
        recording
    }

    /// The pieces of a recording made with [`Self::recording_sections`], and what each of
    /// its chunked sections took, in the order in which they were written.
    #[cfg(feature = "verifier-fingerprint")]
    pub(crate) fn into_pieces_and_sections(mut self) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let sections = self.nested.take().unwrap_or_default();
        (self.into_pieces(), sections)
    }

    /// The bytes written to a recording writer.
    pub(crate) fn into_bytes(self) -> Vec<u8> {
        let mut pieces = self.into_pieces();
        match pieces.len() {
            0 => Vec::new(),
            1 => pieces.swap_remove(0),
            _ => pieces.concat(),
        }
    }

    /// The bytes written to a recording writer, as pieces that follow one
    /// another. Where one ends says nothing of the bytes.
    pub(crate) fn into_pieces(mut self) -> Vec<Vec<u8>> {
        assert!(self.hash.is_none(), "only a recording keeps its bytes");
        let mut pieces = core::mem::take(&mut self.pieces);
        if !self.pending.is_empty() {
            pieces.push(core::mem::take(&mut self.pending));
        }
        pieces
    }

    /// [`Self::update`] with bytes that the writer may keep. A recording
    /// keeps them as they are, where `update` would copy them.
    pub(crate) fn update_owned(&mut self, bytes: Vec<u8>) -> &mut Self {
        if self.hash.is_some() {
            return self.update(&bytes);
        }
        if !self.pending.is_empty() {
            self.pieces.push(core::mem::take(&mut self.pending));
        }
        self.pieces.push(bytes);
        self
    }

    #[inline]
    pub(crate) fn update(&mut self, bytes: &[u8]) -> &mut Self {
        self.pending.extend_from_slice(bytes);
        if self.pending.len() >= Self::FLUSH_BYTES && self.hash.is_some() {
            self.flush();
        }
        self
    }

    fn flush(&mut self) {
        if let Some(hash) = &mut self.hash {
            hash.update(&self.pending);
            self.pending.clear();
        }
    }
}

impl Drop for BufferedHasher<'_> {
    fn drop(&mut self) {
        self.flush();
    }
}

/// A long section of a key digest, hashed in chunks on all workers.
///
/// In place of the section's bytes, the digest absorbs, for each
/// [`ChunkedSection::CHUNK`] bytes of them in order and then for the bytes
/// left over if there are any, a byte of one and the digest of those bytes.
/// Then it absorbs a byte of zero and the number of bytes. The byte before
/// each digest says that another follows, so what the digest absorbs for a
/// section can be read in one way only, whatever comes after it. Two
/// sections give the same bytes to the digest only if every chunk has the
/// same digest. The result does not depend on the pieces the bytes come in.
///
/// A chunk's digest is BLAKE2s-256 of its bytes alone, personalized with
/// [`ChunkedSection::PERSONAL`]. Whole chunks have one length, so a worker
/// hashes several at a time, one in each lane of a vector.
pub(crate) struct ChunkedSection<'a, 'b> {
    #[cfg(feature = "hinoki-trace")]
    pub(crate) capture: Option<&'static str>,
    // What the section has taken, if the recording that it is written to keeps that.
    #[cfg(feature = "verifier-fingerprint")]
    taken: Option<Vec<u8>>,
    hash: &'a mut BufferedHasher<'b>,
    // Bytes after the last whole chunk, fewer than a chunk.
    rest: Vec<u8>,
    len: u64,
}

impl<'a, 'b> ChunkedSection<'a, 'b> {
    // A call to `update` has to bring several chunks for each worker, or
    // the lanes of a few workers do the work while the rest wait. A section
    // of a megabyte is sixteen chunks.
    pub(crate) const CHUNK: usize = 1 << 16;
    pub(crate) const PERSONAL: &'static [u8; 8] = b"HinokiKC";

    // The chunks a worker hashes at a time.
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    const LANES: usize = blake2s_neon::BATCH_SIZE_8;
    #[cfg(target_arch = "x86_64")]
    const LANES: usize = blake2s_simd::many::MAX_DEGREE;
    #[cfg(not(any(
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ),
        target_arch = "x86_64"
    )))]
    const LANES: usize = 1;

    pub(crate) fn new(hash: &'a mut BufferedHasher<'b>) -> Self {
        Self {
            #[cfg(feature = "hinoki-trace")]
            capture: None,
            #[cfg(feature = "verifier-fingerprint")]
            taken: hash.nested.is_some().then(Vec::new),
            hash,
            rest: Vec::new(),
            len: 0,
        }
    }

    fn params() -> blake2s_simd::Params {
        let mut params = blake2s_simd::Params::new();
        params.personal(Self::PERSONAL);
        params
    }

    /// The digest of each of `chunks`. Whole chunks go several at a time.
    fn digests(chunks: &[&[u8]]) -> Vec<[u8; 32]> {
        let params = Self::params();
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ))]
        if chunks.iter().all(|chunk| chunk.len() == Self::CHUNK) {
            if let Ok(chunks) = <[&[u8]; blake2s_neon::BATCH_SIZE_8]>::try_from(chunks) {
                let mut out = [[0; 32]; blake2s_neon::BATCH_SIZE_8];
                blake2s_neon::hash_blocks_8(chunks, Self::PERSONAL, &mut out);
                return out.to_vec();
            }
            if chunks.len() >= blake2s_neon::BATCH_SIZE {
                let mut out = Vec::with_capacity(chunks.len());
                let mut batch = [[0; 32]; blake2s_neon::BATCH_SIZE];
                blake2s_neon::hash_blocks(
                    chunks[..blake2s_neon::BATCH_SIZE].try_into().unwrap(),
                    Self::PERSONAL,
                    &mut batch,
                );
                out.extend_from_slice(&batch);
                out.extend(
                    chunks[blake2s_neon::BATCH_SIZE..]
                        .iter()
                        .map(|chunk| *params.hash(chunk).as_array()),
                );
                return out;
            }
        }
        // The library fills the lanes of an x86-64 CPU that reports AVX2 or
        // SSE4.1, and hashes one message at a time on any other.
        #[cfg(target_arch = "x86_64")]
        {
            use blake2s_simd::many::{HashManyJob, hash_many};
            let mut jobs: Vec<_> = (chunks.iter())
                .map(|chunk| HashManyJob::new(&params, chunk))
                .collect();
            hash_many(&mut jobs);
            jobs.iter().map(|job| *job.to_hash().as_array()).collect()
        }
        #[cfg(not(target_arch = "x86_64"))]
        (chunks.iter())
            .map(|chunk| *params.hash(chunk).as_array())
            .collect()
    }

    /// Append `pieces`, one after another, and hash the chunks they complete.
    pub(crate) fn update<P: AsRef<[u8]> + Sync>(&mut self, pieces: &[P]) {
        #[cfg(feature = "verifier-fingerprint")]
        if let Some(taken) = &mut self.taken {
            for piece in pieces {
                taken.extend_from_slice(piece.as_ref());
            }
        }
        #[cfg(feature = "hinoki-trace")]
        if let Some(path) = self.capture {
            for p in pieces {
                crate::trace::record(path, p.as_ref());
            }
        }
        use alloc::borrow::Cow;
        let parts = || core::iter::once(&self.rest[..]).chain(pieces.iter().map(P::as_ref));
        // Where each part starts in the bytes not yet hashed.
        let mut total = 0;
        let starts: Vec<usize> = parts()
            .map(|part| {
                total += part.len();
                total - part.len()
            })
            .collect();
        let parts: Vec<&[u8]> = parts().collect();
        // The bytes in `from..until`: where they lie if they are in one
        // part, and else a copy.
        let read = |from: usize, until: usize| -> Cow<'_, [u8]> {
            let mut part = starts.partition_point(|&start| start <= from) - 1;
            let first = from - starts[part];
            if until - starts[part] <= parts[part].len() {
                return Cow::Borrowed(&parts[part][first..until - starts[part]]);
            }
            let mut bytes = Vec::with_capacity(until - from);
            while part < parts.len() && starts[part] < until {
                let first = from.saturating_sub(starts[part]);
                bytes.extend_from_slice(
                    &parts[part][first..parts[part].len().min(until - starts[part])],
                );
                part += 1;
            }
            Cow::Owned(bytes)
        };
        let whole = total / Self::CHUNK;
        let group = |first: usize| {
            let chunks: Vec<Cow<'_, [u8]>> = (first..whole.min(first + Self::LANES))
                .map(|chunk| read(chunk * Self::CHUNK, (chunk + 1) * Self::CHUNK))
                .collect();
            let chunks: Vec<&[u8]> = chunks.iter().map(|chunk| &chunk[..]).collect();
            Self::digests(&chunks)
        };
        #[cfg(feature = "multicore")]
        let digests: Vec<Vec<[u8; 32]>> = {
            use crate::multicore::prelude::*;
            (0..whole.div_ceil(Self::LANES))
                .into_par_iter()
                .map(|at| group(at * Self::LANES))
                .collect()
        };
        #[cfg(not(feature = "multicore"))]
        let digests: Vec<Vec<[u8; 32]>> = (0..whole).step_by(Self::LANES).map(group).collect();
        for digest in digests.iter().flatten() {
            self.hash.update(&[1]).update(digest);
        }
        let rest = read(whole * Self::CHUNK, total).into_owned();
        self.len += (total - self.rest.len()) as u64;
        self.rest = rest;
    }

    /// End the section.
    pub(crate) fn finish(self) {
        if !self.rest.is_empty() {
            let digest = Self::params().hash(&self.rest);
            self.hash.update(&[1]).update(digest.as_array());
        }
        self.hash.update(&[0]).update(&self.len.to_le_bytes());
        #[cfg(feature = "verifier-fingerprint")]
        if let (Some(taken), Some(nested)) = (self.taken, &mut self.hash.nested) {
            nested.push(taken);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PINNED: [u8; 8] = [123, 184, 236, 217, 118, 53, 164, 67];

    /// What a digest absorbs for a section of `bytes` that comes in `pieces`.
    fn section(bytes: &[u8], pieces: &[usize]) -> Vec<u8> {
        // An unkeyed hash of everything the section writes stands for it.
        let mut state = blake2s_simd::State::new();
        {
            let mut hash = BufferedHasher::new(&mut state);
            let mut section = ChunkedSection::new(&mut hash);
            let mut rest = bytes;
            for group in pieces.chunks(3) {
                let mut cut = Vec::new();
                for &len in group {
                    let (piece, after) = rest.split_at(len.min(rest.len()));
                    cut.push(piece);
                    rest = after;
                }
                section.update(&cut);
            }
            section.update(&[rest]);
            section.finish();
        }
        state.finalize().as_bytes().to_vec()
    }

    #[test]
    fn a_chunked_section_is_its_chunk_digests_and_its_length() {
        const CHUNK: usize = ChunkedSection::CHUNK;
        // Enough chunks to fill the lanes of a vector more than once.
        let bytes: Vec<u8> = (0..19 * CHUNK + 5)
            .map(|i| (i * 31 + i / 251) as u8)
            .collect();
        // By definition: a one and a digest for each chunk, written here one
        // chunk at a time, then a zero and the length.
        let expected = |bytes: &[u8]| {
            let mut state = blake2s_simd::State::new();
            for chunk in bytes.chunks(CHUNK) {
                let mut params = blake2s_simd::Params::new();
                params.personal(b"HinokiKC");
                state.update(&[1]);
                state.update(params.hash(chunk).as_bytes());
            }
            state.update(&[0]);
            state.update(&(bytes.len() as u64).to_le_bytes());
            state.finalize().as_bytes().to_vec()
        };
        let mut seen = std::collections::BTreeSet::new();
        for len in [
            0,
            1,
            CHUNK - 1,
            CHUNK,
            CHUNK + 1,
            2 * CHUNK,
            4 * CHUNK,
            8 * CHUNK + 3,
            9 * CHUNK,
            bytes.len(),
        ] {
            let bytes = &bytes[..len];
            let whole = section(bytes, &[]);
            assert_eq!(whole, expected(bytes), "length {len}");
            // The pieces the bytes come in do not matter, empty ones included.
            for pieces in [
                &[1, 0, 7][..],
                &[CHUNK - 1, 1, 1, 0, 0, CHUNK],
                &[CHUNK, CHUNK],
                &[3, CHUNK + 1, 0, 5, 5, CHUNK - 14, 2],
                &[70_001; 40],
            ] {
                assert_eq!(section(bytes, pieces), whole, "length {len}, {pieces:?}");
            }
            assert!(seen.insert(whole), "length {len}");
        }
        // A changed byte changes the result, wherever it is.
        for at in [
            0,
            CHUNK - 1,
            CHUNK,
            6 * CHUNK + 4,
            17 * CHUNK,
            19 * CHUNK + 4,
        ] {
            let mut changed = bytes.clone();
            changed[at] ^= 1;
            assert!(
                seen.insert(section(&changed, &[CHUNK / 2, CHUNK])),
                "byte {at}"
            );
        }
        // Builds with and without `multicore` have to agree on the value.
        assert_eq!(section(b"hinoki", &[2])[..8], PINNED);
    }

    /// A writer may keep what it is given whole. What it holds is then the
    /// bytes it would hold had each been copied, for a recording and for a
    /// hasher alike.
    #[test]
    fn bytes_given_whole_are_the_bytes_written() {
        let pieces: [&[u8]; 6] = [b"", b"hinoki", b"", &[7; 300], b"key", b""];
        let all = pieces.concat();
        // Every choice of which pieces are given whole.
        for whole in 0..1u32 << pieces.len() {
            let write = |h: &mut BufferedHasher<'_>| {
                for (i, piece) in pieces.iter().enumerate() {
                    if whole >> i & 1 != 0 {
                        h.update_owned(piece.to_vec());
                    } else {
                        h.update(piece);
                    }
                }
            };
            let mut recording = BufferedHasher::recording();
            write(&mut recording);
            assert_eq!(recording.into_bytes(), all);
            let mut recording = BufferedHasher::recording();
            write(&mut recording);
            assert_eq!(recording.into_pieces().concat(), all);
            let mut state = blake2s_simd::State::new();
            write(&mut BufferedHasher::new(&mut state));
            assert_eq!(state.finalize(), blake2s_simd::blake2s(&all));
        }
    }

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

    #[cfg(feature = "std")]
    #[test]
    fn timing_a_nonce_search_preserves_the_transcript() {
        let mut reference = Blake2sTranscript::new();
        let mut timed = Blake2sTranscript::new();
        timed.track_nonce_search(true);
        assert_eq!(timed.grind(4), reference.grind(4));
        timed.report_nonce_search("test");
        assert_eq!(timed.1, Some(std::time::Duration::ZERO));
        assert_eq!(timed.field(), reference.field());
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
    fn individual_fields_match_pinned_challenges() {
        let mut transcript = Blake2sTranscript::new();
        for field in (0..513).map(F128::from_bits) {
            transcript.absorb_slice(&field.to_bytes());
        }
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
    fn field_vector_matches_one_byte_frame() {
        for len in [0, 1, 31, 32, 33, 65, 1 << 17] {
            let fields: Vec<_> = (0..len)
                .map(|i| F128::from_bits((i as u128).wrapping_mul(u128::MAX / 37)))
                .collect();
            let bytes: Vec<_> = fields.iter().flat_map(|field| field.to_bytes()).collect();
            let mut reference = Blake2sTranscript::new();
            let mut chunked = Blake2sTranscript::new();
            reference.absorb_slice(b"before");
            chunked.absorb_slice(b"before");
            reference.absorb_slice(&bytes);
            chunked.absorb_field_vector(&fields);
            assert_eq!(reference.0.finalize(), chunked.0.finalize());
            reference.absorb_slice(b"after");
            chunked.absorb_slice(b"after");
            assert_eq!(reference.fields(4), chunked.fields(4));
        }
    }
}
