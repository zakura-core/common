//! Public key material for a verifier model.
//!
//! After [`KEY_FILE_MAGIC`], the file carries five sections, each prefixed by its length
//! as a little-endian `u64`. The first two sections are the inputs of the key and circuit
//! digests, after their BLAKE2s domain prefixes. The remaining three are what the circuit
//! input holds the chunk digests of: the encodings of the compiled Pallas relation, of the
//! binary circuit and of its separated placement. Absent sections have length zero.
//!
//! The last two sections are not the whole of what they name. The binary circuit hashes its
//! block shapes in chunks of its own, or its temporary products, derived wires and gates if
//! it has no shapes, and the placement does so with its address blocks. A section holds the
//! digests of those chunks where the bytes would be. So the file fixes the gates and the
//! addresses and does not carry them, and a model cannot derive the weights of the binary
//! circuit from it.

use super::check::domain;
use crate::{
    HinokiKey,
    proof::{CIRCUIT_DIGEST_DOMAIN, KEY_DIGEST_DOMAIN, export_relation},
};

/// The Common S1 key export header. It identifies the chunked relation format.
pub const KEY_FILE_MAGIC: &[u8] = b"hinoki key v2\n";

impl HinokiKey {
    /// Export the inputs of both key digests and the compiled circuit sections.
    ///
    /// Panics if either input fails to reproduce the corresponding digest. The file can
    /// be large and is intended to be generated alongside the verifier fixtures.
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

        let section_lengths = relation
            .sections
            .each_ref()
            .map(|section| section.iter().map(Vec::len).sum::<usize>());
        let mut file = Vec::with_capacity(
            KEY_FILE_MAGIC.len()
                + 5 * size_of::<u64>()
                + key_input.len()
                + relation.input.len()
                + section_lengths.iter().sum::<usize>(),
        );
        file.extend_from_slice(KEY_FILE_MAGIC);
        for input in [&key_input, &relation.input] {
            file.extend_from_slice(&(input.len() as u64).to_le_bytes());
            file.extend_from_slice(input);
        }
        for (len, section) in section_lengths.into_iter().zip(relation.sections) {
            file.extend_from_slice(&(len as u64).to_le_bytes());
            for piece in section {
                file.extend_from_slice(&piece);
            }
        }
        file
    }
}
