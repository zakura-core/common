//! Stored accepting cases of the pinned keys.
//!
//! A case is the public columns of a statement and a proof of it that the pinned key
//! accepts. A proof is randomized, so a test cannot make the same one twice. The tests of
//! a key read its case back and verify it, and the drivers of the verifier fixtures export
//! the verifier's run on it.
//!
//! A case file holds the number of columns, then each column as its length and its values
//! in 32 bytes each, and then the proof. The numbers take 4 bytes, little-endian. With
//! `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` set, the test of a case proves it again and
//! writes the file, as other tests then write the key digests.

use alloc::vec::Vec;
use std::fs;

use crate::backend::{ff::PrimeField, pasta_curves::pallas::Base as Fp};

/// One accepting case of a pinned key.
pub(super) struct Case {
    /// The public columns.
    pub(super) columns: Vec<Vec<Fp>>,
    /// The encoded proof.
    pub(super) proof: Vec<u8>,
}

impl Case {
    /// The case that `file` holds, or `None` where the test is to write the file anew.
    pub(super) fn read(file: &[u8]) -> Option<Self> {
        if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
            return None;
        }
        let mut rest = file;
        let mut take = |len: usize| {
            let (head, tail) = rest.split_at_checked(len).expect("a whole stored case");
            rest = tail;
            head
        };
        let number = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().unwrap()) as usize;
        let mut columns = Vec::new();
        for _ in 0..number(take(4)) {
            let len = number(take(4));
            let (values, _) = take(len * size_of::<<Fp as PrimeField>::Repr>()).as_chunks();
            let value = |bytes| Fp::from_repr_vartime(bytes).expect("a canonical value");
            columns.push(values.iter().copied().map(value).collect());
        }
        Some(Self {
            columns,
            proof: rest.to_vec(),
        })
    }

    /// Write the case of these columns and this proof to `path` in the crate.
    pub(super) fn write(path: &str, columns: &[Vec<Fp>], proof: &[u8]) {
        let mut file = (columns.len() as u32).to_le_bytes().to_vec();
        for column in columns {
            file.extend_from_slice(&(column.len() as u32).to_le_bytes());
            for value in column {
                file.extend_from_slice(value.to_repr().as_ref());
            }
        }
        file.extend_from_slice(proof);
        fs::write(path, file).expect("write the stored case");
    }
}
