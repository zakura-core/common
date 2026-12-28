//! Shared encoding and amount checks for the two bundles of a key switch.
use crate::{
    encoding::StateWrite,
    transaction::v7::{digest::hasher, ironwood_joinsplit::Error},
};
use alloc::{collections::BTreeSet, vec::Vec};
use blake2b_simd::Hash as Blake2bHash;
use corez::io::{self, Read, Write};
use orchard::{Proof, note::Nullifier};
use zcash_protocol::{
    encoding::{CompactSize, MAX_COMPACT_SIZE, Vector},
    value::ZatBalance,
};

/// BLAKE2b-256 of what `write` writes, under `personalization`.
pub(in crate::transaction::v7) fn hash(
    personalization: &[u8; 16],
    write: impl FnOnce(&mut StateWrite) -> io::Result<()>,
) -> Blake2bHash {
    let mut state = hasher(personalization);
    write(&mut state).expect("a hasher takes every write");
    state.finalize()
}

/// Reads `N` bytes.
pub(in crate::transaction::v7) fn array<const N: usize>(reader: &mut &[u8]) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    reader.read_exact(&mut bytes)?;
    Ok(bytes)
}

/// Reads a canonical nullifier.
pub(in crate::transaction::v7) fn read_nullifier(reader: &mut &[u8]) -> io::Result<Nullifier> {
    Option::from(Nullifier::from_bytes(&array(reader)?)).ok_or_else(|| invalid("nullifier"))
}

/// Reads a value balance within the money range.
pub(in crate::transaction::v7) fn read_balance(reader: &mut &[u8]) -> io::Result<ZatBalance> {
    ZatBalance::from_i64_le_bytes(array(reader)?).map_err(|_| invalid("value balance"))
}

/// The error for a field whose encoding stands for no value.
pub(in crate::transaction::v7) fn invalid(field: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, field)
}

/// Measure one envelope entry with its wire encoder, without copying proof bytes.
pub(in crate::transaction::v7) struct PayloadBudget(usize);

impl PayloadBudget {
    pub(in crate::transaction::v7) fn new() -> Self {
        Self(MAX_COMPACT_SIZE as usize)
    }
}

impl Write for PayloadBudget {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0 = self
            .0
            .checked_sub(bytes.len())
            .ok_or_else(|| invalid("bundle exceeds the v7 payload limit"))?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Reads `count` proofs.
pub(in crate::transaction::v7) fn read_proofs(
    reader: &mut &[u8],
    count: usize,
) -> io::Result<Vec<Proof>> {
    // Each proof corresponds to an already decoded spend or JoinSplit.
    let mut proofs = Vec::with_capacity(count);
    for _ in 0..count {
        proofs.push(Proof::new(Vector::read_bytes_from_slice(reader)?));
    }
    Ok(proofs)
}

/// Writes the authorizing data of either bundle.
pub(in crate::transaction::v7) fn write_proofs<'a>(
    mut writer: impl Write,
    anchor: &[u8; 32],
    proofs: impl IntoIterator<Item = &'a [u8]>,
) -> io::Result<()> {
    writer.write_all(anchor)?;
    for proof in proofs {
        CompactSize::write(&mut writer, proof.len())?;
        writer.write_all(proof)?;
    }
    Ok(())
}

/// The sum of `balances`, if it is an amount of money.
pub(in crate::transaction::v7) fn total(
    balances: impl Iterator<Item = ZatBalance>,
) -> Result<ZatBalance, Error> {
    // Bounded by the number of proofs times the money supply, far below an i128.
    let total: i128 = balances.map(|balance| i128::from(i64::from(balance))).sum();
    i64::try_from(total)
        .ok()
        .and_then(|total| ZatBalance::from_i64(total).ok())
        .ok_or(Error::Balance)
}

/// Whether no nullifier of `list` repeats.
pub(in crate::transaction::v7) fn distinct<'a>(
    list: impl IntoIterator<Item = &'a Nullifier>,
) -> bool {
    let mut seen = BTreeSet::new();
    list.into_iter()
        .all(|nullifier| seen.insert(nullifier.to_bytes()))
}
