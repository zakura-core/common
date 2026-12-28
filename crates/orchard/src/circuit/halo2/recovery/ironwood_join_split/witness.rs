//! The notes of an IronwoodJoinSplit with what a wallet needs to prove it.

use alloc::string::String;
use core::fmt;

use rand::CryptoRng;

use super::{
    InputNote, Instance, OutputNote, SIGHASH_BYTES, SpendingKeyJoinSplitWitnessError,
    tree::{LegacyLeaf, RecoveryAnchor, RecoveryPath},
};
use crate::{
    Address, NoteVersion,
    backend::{group::Curve, halo2_proofs::circuit::Value},
    hardware_wallet::{InputError, JoinSplitInputs, JoinSplitNotes},
    keys::{Diversifier, FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, Note, Nullifier, Rho},
    value::{NoteValue, ValueSum},
};

/// The notes of an IronwoodJoinSplit with `N` inputs and `M` outputs, the viewing key
/// that its inputs are under, and the path of each input to one anchor.
pub struct JoinSplitWitness<const N: usize, const M: usize = N> {
    fvk: FullViewingKey,
    notes: JoinSplitNotes<N, M>,
    anchor: RecoveryAnchor,
    paths: [RecoveryPath; N],
}

impl<const N: usize, const M: usize> fmt::Debug for JoinSplitWitness<N, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JoinSplitWitness").finish_non_exhaustive()
    }
}

impl<const N: usize, const M: usize> JoinSplitWitness<N, M> {
    /// Spends `inputs`, each an Ironwood note of `fvk` with its path to `anchor`, into a
    /// new note for each recipient and value of `outputs`. Output `i` takes the
    /// nullifier of input `i` as its `rho`.
    ///
    /// Fill unused inputs with [`Self::dummy_input`], and unused outputs with
    /// zero-value ones.
    pub fn new(
        fvk: FullViewingKey,
        anchor: RecoveryAnchor,
        inputs: [(Note, RecoveryPath); N],
        outputs: [(Address, NoteValue); M],
        rng: impl CryptoRng,
    ) -> Result<Self, String> {
        Self::build(fvk, anchor, inputs, outputs, rng, |_| Ok(()))
            .map_err(|error| alloc::format!("{error}"))
    }

    /// Recovery rejects repeated spends before drawing any output randomness.
    /// Payment checks them when proving.
    pub(super) fn build(
        fvk: FullViewingKey,
        anchor: RecoveryAnchor,
        inputs: [(Note, RecoveryPath); N],
        outputs: [(Address, NoteValue); M],
        rng: impl CryptoRng,
        check: impl FnOnce(&JoinSplitInputs<N>) -> Result<(), SpendingKeyJoinSplitWitnessError>,
    ) -> Result<Self, SpendingKeyJoinSplitWitnessError> {
        use SpendingKeyJoinSplitWitnessError as Error;
        let spent = inputs.each_ref().map(|(note, _)| *note);
        let checked = JoinSplitInputs::new(&fvk, spent).map_err(|error| match error {
            InputError::WrongVersion(index) => Error::NotIronwood(index),
            InputError::NotOwned(index) => Error::NotOwned(index),
        })?;
        for (index, (note, path)) in inputs.iter().enumerate() {
            if path.leaf != LegacyLeaf::from(note).encoded()
                || (note.value() != NoteValue::ZERO && path.root() != anchor)
            {
                return Err(Error::WrongAnchor(index));
            }
        }
        check(&checked)?;
        let notes = checked
            .spend(outputs, rng)
            .map_err(|_| Error::ValueBalance)?;
        Ok(Self {
            fvk,
            notes,
            anchor,
            paths: inputs.map(|(_, path)| path),
        })
    }

    /// A zero-value note under `fvk` with a random nullifier, for an unused input.
    pub fn dummy_input(fvk: &FullViewingKey, rng: &mut impl CryptoRng) -> (Note, RecoveryPath) {
        let recipient = fvk.address(Diversifier::from_bytes([0; 11]), Scope::External);
        let rho = Rho::from_nf_old(Nullifier::dummy(rng));
        let note = Note::new(recipient, NoteValue::ZERO, rho, NoteVersion::V3, rng);
        (note, RecoveryPath::dummy(LegacyLeaf::from(&note)))
    }

    /// The notes that the JoinSplit creates, to encrypt to their recipients.
    pub fn output_notes(&self) -> &[Note; M] {
        self.notes.outputs()
    }

    /// The nullifier of each input, for the transaction that `sighash` will cover.
    pub fn nullifiers(&self) -> [Nullifier; N] {
        self.notes.nullifiers()
    }

    /// The extracted commitment of each output, for the transaction that `sighash` will
    /// cover.
    pub fn commitments(&self) -> [ExtractedNoteCommitment; M] {
        self.notes.commitments()
    }

    /// The value of the inputs minus the value of the outputs.
    pub fn value_balance(&self) -> i64 {
        self.notes.value_balance()
    }

    /// The public inputs of this JoinSplit in a transaction with digest `sighash`.
    pub fn instance(&self, sighash: [u8; SIGHASH_BYTES]) -> Instance<N, M> {
        Instance {
            anchor: self.anchor,
            nullifiers: self.nullifiers(),
            commitments: self.commitments(),
            sighash,
            value_balance: ValueSum::from_raw(self.value_balance()),
        }
    }

    /// The viewing key that the inputs are under.
    pub(crate) fn viewing_key(&self) -> &FullViewingKey {
        &self.fvk
    }

    /// The circuit's private inputs for each note.
    pub(crate) fn notes(&self) -> ([InputNote; N], [OutputNote; M]) {
        let inputs = core::array::from_fn(|index| {
            let (note, scope) = &self.notes.inputs[index];
            InputNote {
                note: Value::known(*note),
                g_d: Value::known(note.recipient().g_d().to_affine()),
                path: Some(self.paths[index].clone()),
                scope: Value::known(*scope),
            }
        });
        let outputs = self.output_notes().each_ref().map(|note| OutputNote {
            g_d: Value::known(note.recipient().g_d().to_affine()),
            pk_d: Value::known(note.recipient().pk_d().inner().to_affine()),
            value: Value::known(note.value()),
            rho: Value::known(note.rho()),
            rseed: Value::known(*note.rseed()),
        });
        (inputs, outputs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        hardware_wallet::{KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS},
        keys::SpendingKey,
        recovery::ironwood_join_split::tests::wallet::{SIGHASH, Wallet},
    };

    /// A hardware wallet that gets the witness's notes rebuilds its public inputs.
    fn rebuilds_from_the_notes<const N: usize, const M: usize>() {
        let witness = Wallet::new().witness::<N, M>();
        let notes = JoinSplitNotes::new(
            witness.viewing_key(),
            witness.notes.inputs.map(|(note, _)| note),
            witness
                .output_notes()
                .map(|note| (note.recipient(), note.value(), *note.rseed().as_bytes())),
        )
        .unwrap();
        assert_eq!(notes.outputs(), witness.output_notes());
        assert_eq!(notes.nullifiers(), witness.nullifiers());
        assert_eq!(notes.commitments(), witness.commitments());
        assert_eq!(
            ValueSum::from_raw(notes.value_balance()),
            witness.instance(SIGHASH).value_balance
        );
    }

    #[test]
    fn a_hardware_wallet_rebuilds_the_public_inputs() {
        rebuilds_from_the_notes::<2, 2>();
        rebuilds_from_the_notes::<5, 5>();
        rebuilds_from_the_notes::<KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS>();
    }

    /// A wallet that retries after a bad input makes the notes it would have made.
    #[test]
    fn a_rejected_input_uses_no_randomness() {
        let [clean, retried] = [false, true].map(|reject| {
            let mut wallet = Wallet::new();
            let inputs = [0, 1].map(|index| wallet.input(index));
            let other = FullViewingKey::from(&SpendingKey::random(&mut wallet.rng));
            let foreign = JoinSplitWitness::<2>::dummy_input(&other, &mut wallet.rng);
            if reject {
                assert!(
                    wallet
                        .spend::<2, 2>([inputs[0].clone(), foreign], 1)
                        .is_err()
                );
            }
            *wallet.spend::<2, 2>(inputs, 1).unwrap().output_notes()
        });
        assert_eq!(clean, retried);
    }

    #[test]
    fn rejects_inputs_that_make_no_witness() {
        let mut wallet = Wallet::new();
        let [first, second] = [0, 1].map(|index| wallet.input(index));
        let dummy = JoinSplitWitness::<2>::dummy_input(&wallet.fvk, &mut wallet.rng);

        // Another note's path, and a path to another anchor.
        let swapped = [(first.0, second.1.clone()), dummy.clone()];
        assert!(wallet.spend::<2, 2>(swapped, 1).is_err());
        let mut elsewhere = first.clone();
        elsewhere.1.position ^= 1;
        assert!(wallet.spend::<2, 2>([elsewhere, dummy.clone()], 1).is_err());
        // A note of another wallet.
        let other = FullViewingKey::from(&SpendingKey::random(&mut wallet.rng));
        let foreign = JoinSplitWitness::<2>::dummy_input(&other, &mut wallet.rng);
        assert!(wallet.spend::<2, 2>([first.clone(), foreign], 1).is_err());
        // A net value below the signed 64-bit range.
        assert!(
            wallet
                .spend::<2, 2>([first.clone(), dummy], u64::MAX)
                .is_err()
        );
    }
}
