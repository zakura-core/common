//! Public key material for a verifier model.
//!
//! After [`KEY_FILE_MAGIC`], the file carries five sections, each prefixed by its length
//! as a little-endian `u64`. The first two sections are the inputs of the key and circuit
//! digests, after their BLAKE2s domain prefixes. The remaining three are what the circuit
//! input holds the chunk digests of: the encodings of the compiled Pallas relation, of the
//! binary circuit and of its separated placement. Absent sections have length zero.
//!
//! The last two sections hash parts of themselves in chunks of their own: the binary circuit
//! its block shapes, or its temporary products, derived wires and gates if it has no shapes,
//! and the placement its address blocks. A section holds the digests of those chunks where
//! the bytes would be. So the file ends with those parts: for each of the last three
//! sections in turn, the number of its parts as a `u64`, and then each part behind its
//! length, in the order in which the section holds their digests.
//!
//! What stands for a part in its section, and for a section in the circuit input, is a 1
//! and the BLAKE2s digest of each of its chunks of 64 KiB, personalized `HinokiKC`, then a
//! 0 and its length as a `u64`. With the parts, the file carries every byte that the two
//! digests fix: the gates of the binary circuit and the addresses of its slots too.

use blake2s_simd::Params;

use super::{KeyCapture, check::domain};
use crate::{
    HinokiKey,
    proof::{CIRCUIT_DIGEST_DOMAIN, KEY_DIGEST_DOMAIN, export_relation},
};

/// The Common S1 key export header. It identifies the chunked relation format, with the
/// parts that the sections hash in chunks of their own.
pub const KEY_FILE_MAGIC: &[u8] = b"hinoki key v3\n";

/// What a digest takes for `bytes` that it hashes in chunks.
fn chunk_digests(bytes: &[u8]) -> Vec<u8> {
    const CHUNK: usize = 1 << 16;
    let mut held = Vec::with_capacity(33 * bytes.len().div_ceil(CHUNK) + 9);
    for chunk in bytes.chunks(CHUNK) {
        held.push(1);
        held.extend_from_slice(Params::new().personal(b"HinokiKC").hash(chunk).as_bytes());
    }
    held.push(0);
    held.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    held
}

impl HinokiKey {
    /// The domain, digests and opening parameters recorded in a fixture.
    pub fn capture_key(&self) -> KeyCapture {
        KeyCapture {
            domain: self.domain.to_vec(),
            circuit_digest: self.circuit_digest(),
            key_digest: self.key_digest(),
            log_rows: self.shape.log_rows(),
            log_bits: self.shape.log_bits(),
            beep_frame: self.beep.frame(),
            packed_words: self.packed_words(),
            data_words: self.beep.data_words(),
            compact_work: self.relation.compact_opening_work(),
            fold_raise: self.beep.fold_raise(),
        }
    }

    /// Export the inputs of both key digests, the compiled circuit sections and the parts
    /// that those hash in chunks of their own.
    ///
    /// Panics if either input fails to reproduce the corresponding digest, or if a section
    /// does not hold the digests of its parts in their order. The file can be large and is
    /// intended to be generated alongside the verifier fixtures.
    pub fn export_key(&self) -> Vec<u8> {
        let mut key_input = Vec::new();
        self.key_input(&mut key_input);
        assert_eq!(
            domain(KEY_DIGEST_DOMAIN)
                .update(&key_input)
                .finalize()
                .as_array(),
            &self.key_digest(),
            "the exported key input must reproduce the key digest",
        );
        let relation = export_relation(&self.relation);
        assert_eq!(
            domain(CIRCUIT_DIGEST_DOMAIN)
                .update(&relation.input)
                .finalize()
                .as_array(),
            &self.circuit_digest(),
            "the exported relation input must reproduce the circuit digest",
        );

        let sections = relation.sections.map(|section| section.concat());
        let lengths = |parts: &[Vec<u8>]| parts.iter().map(|part| 8 + part.len()).sum::<usize>();
        let mut file = Vec::with_capacity(
            KEY_FILE_MAGIC.len()
                + lengths(&[key_input.clone(), relation.input.clone()])
                + lengths(&sections)
                + relation
                    .nested
                    .iter()
                    .map(|parts| 8 + lengths(parts))
                    .sum::<usize>(),
        );
        file.extend_from_slice(KEY_FILE_MAGIC);
        for section in [&key_input, &relation.input].into_iter().chain(&sections) {
            file.extend_from_slice(&(section.len() as u64).to_le_bytes());
            file.extend_from_slice(section);
        }
        for (section, parts) in sections.iter().zip(&relation.nested) {
            file.extend_from_slice(&(parts.len() as u64).to_le_bytes());
            // A section holds the digests of its parts one after another, with other
            // bytes between them.
            let mut rest = &section[..];
            for part in parts {
                let held = chunk_digests(part);
                let at = rest
                    .windows(held.len())
                    .position(|bytes| bytes == held)
                    .expect("a section holds the digests of each of its parts, in order");
                rest = &rest[at + held.len()..];
                file.extend_from_slice(&(part.len() as u64).to_le_bytes());
                file.extend_from_slice(part);
            }
        }
        file
    }
}
