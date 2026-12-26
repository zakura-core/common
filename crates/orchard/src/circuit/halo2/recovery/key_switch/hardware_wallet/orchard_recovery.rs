//! The old Orchard notes of a key switch and the public values that they give, without a
//! prover or `std`.

use core::fmt;

use super::{
    KEY_SWITCH_ORCHARD_INPUTS,
    join_split::{InputError, owned_notes},
};
#[allow(unused_imports)]
use crate::backend::prelude::*;
use crate::{
    NoteVersion,
    keys::{FullViewingKey, Scope},
    note::{Note, Nullifier},
    spec::{extract_p, mod_r_p},
    value::NoteValue,
};

/// The Orchard notes that one OrchardRecovery proof spends, all under one viewing key.
///
/// The proof makes no notes. Its value balance leaves the Orchard pool, and the key
/// switch's JoinSplits put it into new Ironwood notes.
pub struct OrchardRecoveryNotes {
    pub(crate) inputs: [(Note, Scope); KEY_SWITCH_ORCHARD_INPUTS],
    nullifiers: [Nullifier; KEY_SWITCH_ORCHARD_INPUTS],
    value_balance: i64,
}

impl fmt::Debug for OrchardRecoveryNotes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OrchardRecoveryNotes")
            .finish_non_exhaustive()
    }
}

impl OrchardRecoveryNotes {
    /// Rebuilds what an OrchardRecovery proof reveals when it spends `notes`, each an
    /// Orchard note of `fvk`, in the order of the transaction. Unused inputs hold
    /// zero-value notes. A note in two inputs is refused.
    ///
    /// A hardware wallet gets these notes from a phone that it doesn't trust. What
    /// [`JoinSplitNotes::new`](super::JoinSplitNotes::new) says it must check for a
    /// JoinSplit holds for these nullifiers and this value balance too.
    pub fn new(
        fvk: &FullViewingKey,
        notes: [Note; KEY_SWITCH_ORCHARD_INPUTS],
    ) -> Result<Self, &'static str> {
        let inputs = owned_notes(fvk, notes, NoteVersion::V2).map_err(|error| match error {
            InputError::WrongVersion(_) => "an input note is not an Orchard note",
            InputError::NotOwned(_) => "an input note is not for this viewing key",
        })?;
        let nullifiers = notes.map(|note| revealed_nullifier(&note, fvk));
        if (1..nullifiers.len()).any(|i| nullifiers[..i].contains(&nullifiers[i])) {
            return Err("a note is in two inputs");
        }
        let total: u128 = notes
            .iter()
            .map(|note| u128::from(note.value().inner()))
            .sum();
        Ok(Self {
            inputs,
            nullifiers,
            value_balance: i64::try_from(total).map_err(|_| "the value balance is out of range")?,
        })
    }

    /// What the proof reveals for each input: the note's nullifier, or a value that takes
    /// its place if the note has no value.
    pub fn nullifiers(&self) -> [Nullifier; KEY_SWITCH_ORCHARD_INPUTS] {
        self.nullifiers
    }

    /// The value that leaves the Orchard pool.
    pub fn value_balance(&self) -> i64 {
        self.value_balance
    }
}

/// What an OrchardRecovery input with `note` reveals under `fvk`: the note's nullifier, or
/// `Extract_P([psi] K^Orchard)` if the note has no value. The statement doesn't look for such
/// a note in the tree, so its fields are the prover's to choose, and this leaves out those
/// that could be chosen to give the nullifier of another's note.
pub(crate) fn revealed_nullifier(note: &Note, fvk: &FullViewingKey) -> Nullifier {
    if note.value() != NoteValue::ZERO {
        return note.nullifier(fvk);
    }
    let psi = mod_r_p(note.psi());
    #[cfg(feature = "backend-halo2")]
    let point = crate::constants::fixed_bases::nullifier_k::generator() * psi;
    #[cfg(feature = "backend-sensei")]
    let point = sensei::primitives::generators::FixedGenerator::NullifierK.multiply(&psi);
    Nullifier::from_inner(extract_p(&point))
}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::StdRng};

    use super::*;
    use crate::{
        backend::pallas,
        keys::{Diversifier, SpendingKey},
        note::Rho,
    };

    /// A wallet's viewing key and notes with `values`, zero for the rest.
    fn notes(
        values: &[u64],
        version: NoteVersion,
    ) -> (FullViewingKey, [Note; KEY_SWITCH_ORCHARD_INPUTS]) {
        let mut rng = StdRng::seed_from_u64(9);
        let fvk = FullViewingKey::from(&SpendingKey::random(&mut rng));
        let notes = core::array::from_fn(|index| {
            let scope = [Scope::External, Scope::Internal][index % 2];
            let recipient = fvk.address(Diversifier::from_bytes([1; 11]), scope);
            let value = NoteValue::from_raw(values.get(index).copied().unwrap_or(0));
            let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            Note::new(recipient, value, rho, version, &mut rng)
        });
        (fvk, notes)
    }

    #[test]
    fn only_a_note_with_a_value_reveals_its_nullifier() {
        let (fvk, notes) = notes(&[9, 5], NoteVersion::V2);
        let rebuilt = OrchardRecoveryNotes::new(&fvk, notes).unwrap();
        assert_eq!(rebuilt.value_balance(), 14);
        let k = pallas::Point::hash_to_curve("z.cash:Orchard")(b"K");
        for (index, (note, revealed)) in notes.iter().zip(rebuilt.nullifiers()).enumerate() {
            let expected = match index {
                0 | 1 => note.nullifier(&fvk),
                _ => Nullifier::from_inner(extract_p(&(k * mod_r_p(note.psi())))),
            };
            assert_eq!(revealed, expected, "input {index}");
        }
    }

    #[test]
    fn rejects_notes_that_no_proof_spends() {
        let (fvk, spent) = notes(&[9, 5], NoteVersion::V2);
        let (_, ironwood) = notes(&[9, 5], NoteVersion::V3);
        let (_, huge) = notes(&[u64::MAX], NoteVersion::V2);
        let stranger = FullViewingKey::from(&SpendingKey::from_bytes([7; 32]).unwrap());
        let mut repeated = spent;
        repeated[7] = spent[0];
        assert!(OrchardRecoveryNotes::new(&fvk, ironwood).is_err());
        assert!(OrchardRecoveryNotes::new(&fvk, huge).is_err());
        assert!(OrchardRecoveryNotes::new(&stranger, spent).is_err());
        assert!(OrchardRecoveryNotes::new(&fvk, repeated).is_err());
    }
}
