//! The notes of an IronwoodJoinSplit with what a wallet needs to prove it.

use alloc::string::String;
use core::fmt;

use rand::CryptoRng;

use super::{
    InputNote, Instance, OneTimeKey, OutputNote, SIGHASH_BYTES,
    tree::{LegacyLeaf, RecoveryAnchor, RecoveryPath},
};
use crate::{
    Address, NoteVersion,
    backend::{group::Curve, halo2_proofs::circuit::Value},
    hardware_wallet::{
        InputError, JoinSplitInputs, JoinSplitNotes, ONE_TIME_SUFFIX_BYTES, one_time_viewing_key,
    },
    keys::{Diversifier, FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, Note, Nullifier, Rho},
    value::{NoteValue, ValueSum},
};

/// The notes of an IronwoodJoinSplit with `N` inputs and `M` outputs, the viewing key
/// that its inputs are under, and the path of each input to one anchor.
pub struct JoinSplitWitness<const N: usize, const M: usize = N> {
    fvk: FullViewingKey,
    one_time: OneTimeKey,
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
        Self::with_keys(fvk, None, anchor, inputs, outputs, rng)
    }

    /// Spends notes under one one-time key of the account of `fvk`, and at its external
    /// addresses, as [`Self::new`] does. It refuses a note at an internal address or under
    /// another one-time key, which needs a JoinSplit of its own.
    ///
    /// `one_time` names the key. See [`one_time_viewing_key`].
    pub fn with_one_time_key(
        fvk: FullViewingKey,
        one_time: [u8; ONE_TIME_SUFFIX_BYTES],
        anchor: RecoveryAnchor,
        inputs: [(Note, RecoveryPath); N],
        outputs: [(Address, NoteValue); M],
        rng: impl CryptoRng,
    ) -> Result<Self, String> {
        Self::with_keys(fvk, Some(one_time), anchor, inputs, outputs, rng)
    }

    /// [`Self::with_one_time_key`] if there is one, and [`Self::new`] otherwise.
    fn with_keys(
        fvk: FullViewingKey,
        one_time: OneTimeKey,
        anchor: RecoveryAnchor,
        inputs: [(Note, RecoveryPath); N],
        outputs: [(Address, NoteValue); M],
        rng: impl CryptoRng,
    ) -> Result<Self, String> {
        let spent = inputs.each_ref().map(|(note, _)| *note);
        let second = one_time
            .map(|suffix| {
                one_time_viewing_key(&fvk, &suffix).ok_or("the one-time key is not valid")
            })
            .transpose()?;
        let checked =
            JoinSplitInputs::new(&fvk, second.as_ref(), spent).map_err(|error| match error {
                InputError::WrongVersion(index) => {
                    alloc::format!("input {index} is not an Ironwood note")
                }
                InputError::NotOwned(index) => {
                    alloc::format!("input {index} does not belong to the viewing key")
                }
            })?;
        for (index, (note, path)) in inputs.iter().enumerate() {
            if path.leaf != LegacyLeaf::from(note).encoded()
                || (note.value() != NoteValue::ZERO && path.root() != anchor)
            {
                return Err(alloc::format!("input {index} has the wrong anchor"));
            }
        }
        let notes = checked
            .spend(outputs, rng)
            .map_err(|_| String::from("the net value leaving the pool is out of range"))?;
        Ok(Self {
            fvk,
            one_time,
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

    /// The one-time key that the inputs may be under, if any.
    pub(crate) fn one_time_key(&self) -> OneTimeKey {
        self.one_time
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
        pq_shielded::ironwood_joinsplit::tests::wallet::{REFUND, SIGHASH, Wallet},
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
        // A note of the internal key where a one-time key is named, and one of a one-time
        // key where another or none is.
        for (mut owner, named) in [
            (Wallet::new(), Some(REFUND)),
            (Wallet::new().with_one_time_key(REFUND), Some([1; _])),
            (Wallet::new().with_one_time_key(REFUND), None),
        ] {
            let inputs = [0, 1].map(|index| owner.input(index));
            owner.one_time = named;
            assert!(owner.spend::<2, 2>(inputs, 1).is_err());
        }
        // A net value below the signed 64-bit range.
        assert!(
            wallet
                .spend::<2, 2>([first.clone(), dummy], u64::MAX)
                .is_err()
        );
    }
}
