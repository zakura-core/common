//! The notes of an IronwoodJoinSplit and the public values that they give, without a
//! prover or `std`. A wallet makes its witness from them, and a hardware wallet rebuilds
//! them to check what it approves.

use alloc::vec::Vec;
use core::fmt;

use crate::{
    Address, NoteVersion,
    keys::{FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, Note, Nullifier, RandomSeed, Rho},
    value::NoteValue,
};

/// The notes of an IronwoodJoinSplit with `N` inputs and `M` outputs, whose inputs are
/// all under one viewing key. Each output takes its `rho` from an input of its own, so
/// more outputs than inputs fail to compile.
pub struct JoinSplitNotes<const N: usize, const M: usize = N> {
    pub(crate) inputs: [(Note, Scope); N],
    nullifiers: [Nullifier; N],
    outputs: [Note; M],
    value_balance: i64,
}

impl<const N: usize, const M: usize> fmt::Debug for JoinSplitNotes<N, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JoinSplitNotes").finish_non_exhaustive()
    }
}

impl<const N: usize, const M: usize> JoinSplitNotes<N, M> {
    /// Rebuilds the JoinSplit that spends `inputs`, each an Ironwood note of `fvk`, into
    /// a note for each recipient, value and `rseed` of `outputs`. Output `i` takes the
    /// nullifier of input `i` as its `rho`, so give both in the order of the
    /// transaction. A note in two inputs is refused, since no proof is accepted with a
    /// repeated nullifier.
    ///
    /// A hardware wallet gets these notes from a phone that it doesn't trust, and
    /// rebuilds them under its own `fvk`. They are the ones that a JoinSplit of the
    /// transaction spends and creates only if it has their nullifiers, commitments and
    /// value balance, and its ciphertexts encrypt [`Self::outputs`]. The device must
    /// check that for every JoinSplit whose inputs it signs for, as
    /// [`payment_message`](super::payment_message) describes, and that no nullifier
    /// repeats in the transaction.
    ///
    /// No proof is made or checked here. A JoinSplit with those values spends and
    /// creates these notes if its proof is valid, which a node checks and the device
    /// doesn't. A node refuses a transaction whose proof is not valid, so approving one
    /// moves nothing.
    ///
    /// This covers nothing else in the transaction. The device must also account for
    /// the total value balance of those JoinSplits, which is the fee if the transaction
    /// has no other inputs or outputs, check every other field, and compute the
    /// `SigHash` itself. It can't tell whether an input is on the chain. The JoinSplit's
    /// proof shows that for inputs with value, and the others may be padding.
    pub fn new(
        fvk: &FullViewingKey,
        inputs: [Note; N],
        outputs: [(Address, NoteValue, [u8; 32]); M],
    ) -> Result<Self, &'static str> {
        Self::build(fvk, inputs, |index, rho| {
            let (recipient, value, rseed) = outputs[index];
            Option::from(RandomSeed::from_bytes(rseed, &rho))
                .and_then(|rseed| {
                    Note::from_parts(recipient, value, rho, rseed, NoteVersion::V3).into()
                })
                .ok_or("an output's rseed gives no valid note")
        })
    }

    /// Spends `inputs` into the notes that `output` makes, once every input is checked.
    /// Output `i` must be an Ironwood note whose `rho` is the nullifier of input `i`,
    /// which `output` gets.
    fn build(
        fvk: &FullViewingKey,
        inputs: [Note; N],
        mut output: impl FnMut(usize, Rho) -> Result<Note, &'static str>,
    ) -> Result<Self, &'static str> {
        const { assert!(M <= N, "each output needs an input of its own") };
        // `None`: hardware wallet accounts never hand out one-time addresses, so a device
        // never rebuilds a JoinSplit that spends a note under one.
        let checked = JoinSplitInputs::new(fvk, None, inputs).map_err(|error| match error {
            InputError::WrongVersion(_) => "an input note is not an Ironwood note",
            InputError::NotOwned(_) => "an input note is not for this viewing key",
        })?;
        if checked.repeated_input().is_some() {
            return Err("a note is in two inputs");
        }
        let mut outputs = Vec::with_capacity(M);
        for (index, nullifier) in checked.nullifiers.into_iter().take(M).enumerate() {
            let rho = Rho::from_nf_old(nullifier);
            let note = output(index, rho)?;
            if note.version() != NoteVersion::V3 || note.rho() != rho {
                return Err("an output note is not an Ironwood note with its input's nullifier");
            }
            outputs.push(note);
        }
        let outputs: [Note; M] = outputs.try_into().expect("an input for each output");

        checked
            .finish(outputs)
            .map_err(|_| "the value balance is out of range")
    }

    /// The notes that the JoinSplit creates.
    pub fn outputs(&self) -> &[Note; M] {
        &self.outputs
    }

    /// The nullifier of each input.
    pub fn nullifiers(&self) -> [Nullifier; N] {
        self.nullifiers
    }

    /// The extracted commitment of each output.
    pub fn commitments(&self) -> [ExtractedNoteCommitment; M] {
        self.outputs.each_ref().map(|note| note.commitment().into())
    }

    /// The value of the inputs minus the value of the outputs.
    pub fn value_balance(&self) -> i64 {
        self.value_balance
    }
}

/// Ironwood inputs owned by the viewing key, in transaction order.
pub(crate) struct JoinSplitInputs<const N: usize> {
    inputs: [(Note, Scope); N],
    nullifiers: [Nullifier; N],
}

#[derive(Debug)]
pub(crate) enum InputError {
    WrongVersion(usize),
    NotOwned(usize),
}

/// Each of `notes` with the scope of its address, if all of them are notes of `version` for
/// `fvk`. With `one_time`, the internal scope stands for the addresses of that one-time key
/// and not for the internal ones.
pub(super) fn owned_notes<const N: usize>(
    fvk: &FullViewingKey,
    one_time: Option<&FullViewingKey>,
    notes: [Note; N],
    version: NoteVersion,
) -> Result<[(Note, Scope); N], InputError> {
    let (second, scope) = one_time.map_or((fvk, Scope::Internal), |one_time| {
        (one_time, Scope::External)
    });
    let ivks = [
        (Scope::External, fvk.to_ivk(Scope::External)),
        (Scope::Internal, second.to_ivk(scope)),
    ];
    let mut scoped = Vec::with_capacity(N);
    for (index, note) in notes.into_iter().enumerate() {
        if note.version() != version {
            return Err(InputError::WrongVersion(index));
        }
        let recipient = note.recipient();
        let (scope, _) = ivks
            .iter()
            .find(|(_, ivk)| ivk.address(recipient.diversifier()) == recipient)
            .ok_or(InputError::NotOwned(index))?;
        scoped.push((note, *scope));
    }
    Ok(scoped.try_into().expect("one per input"))
}

impl<const N: usize> JoinSplitInputs<N> {
    pub(crate) fn new(
        fvk: &FullViewingKey,
        one_time: Option<&FullViewingKey>,
        inputs: [Note; N],
    ) -> Result<Self, InputError> {
        let inputs = owned_notes(fvk, one_time, inputs, NoteVersion::V3)?;
        let nullifiers = inputs.map(|(note, _)| note.nullifier(fvk));
        Ok(Self { inputs, nullifiers })
    }

    pub(crate) fn repeated_input(&self) -> Option<usize> {
        (1..N).find(|&i| self.nullifiers[..i].contains(&self.nullifiers[i]))
    }

    /// Give each new output the nullifier of its corresponding input as its rho.
    #[cfg(feature = "pq-shielded-proofs")]
    pub(crate) fn spend<const M: usize>(
        self,
        outputs: [(Address, NoteValue); M],
        mut rng: impl rand::CryptoRng,
    ) -> Result<JoinSplitNotes<N, M>, core::num::TryFromIntError> {
        const { assert!(M <= N, "each output needs an input of its own") };
        let notes = core::array::from_fn(|index| {
            let (recipient, value) = outputs[index];
            let rho = Rho::from_nf_old(self.nullifiers[index]);
            Note::new(recipient, value, rho, NoteVersion::V3, &mut rng)
        });
        self.finish(notes)
    }

    fn finish<const M: usize>(
        self,
        outputs: [Note; M],
    ) -> Result<JoinSplitNotes<N, M>, core::num::TryFromIntError> {
        let Self { inputs, nullifiers } = self;
        let total = |notes: &mut dyn Iterator<Item = &Note>| -> i128 {
            notes.map(|note| i128::from(note.value().inner())).sum()
        };
        let balance = total(&mut inputs.iter().map(|(note, _)| note)) - total(&mut outputs.iter());
        Ok(JoinSplitNotes {
            inputs,
            nullifiers,
            outputs,
            value_balance: i64::try_from(balance)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::StdRng};

    use super::*;
    use crate::keys::{Diversifier, SpendingKey};

    /// The recipient, value and `rseed` of an output.
    type Output = (Address, NoteValue, [u8; 32]);

    /// A wallet's viewing key, two of its notes, worth 9 and 5, and two outputs that
    /// spend all but 1 of them.
    fn payment(version: NoteVersion) -> (FullViewingKey, [Note; 2], [Output; 2]) {
        let mut rng = StdRng::seed_from_u64(7);
        let fvk = FullViewingKey::from(&SpendingKey::random(&mut rng));
        let address = |scope| fvk.address(Diversifier::from_bytes([1; 11]), scope);
        let inputs = [(9, Scope::External), (5, Scope::Internal)].map(|(value, scope)| {
            let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            let value = NoteValue::from_raw(value);
            Note::new(address(scope), value, rho, version, &mut rng)
        });
        let outputs = [(10, [3; 32]), (3, [4; 32])]
            .map(|(value, rseed)| (address(Scope::External), NoteValue::from_raw(value), rseed));
        (fvk, inputs, outputs)
    }

    /// The public values that a device compares with the transaction.
    fn public(notes: &JoinSplitNotes<2>) -> ([[u8; 32]; 2], [[u8; 32]; 2], i64) {
        (
            notes.nullifiers().map(|nullifier| nullifier.to_bytes()),
            notes.commitments().map(|commitment| commitment.to_bytes()),
            notes.value_balance(),
        )
    }

    #[test]
    fn a_changed_note_changes_the_public_values() {
        let (fvk, inputs, outputs) = payment(NoteVersion::V3);
        let rebuild = |inputs, outputs| JoinSplitNotes::new(&fvk, inputs, outputs);
        let notes = rebuild(inputs, outputs).unwrap();
        let expected = public(&notes);
        assert_eq!(expected.2, 1);
        for (index, output) in notes.outputs().iter().enumerate() {
            assert_eq!(output.rho().to_bytes(), expected.0[index]);
        }

        // The phone shows another recipient, or moves value between the outputs.
        let mut paid = outputs;
        paid[0].0 = fvk.address(Diversifier::from_bytes([2; 11]), Scope::External);
        let mut moved = outputs;
        (moved[0].1, moved[1].1) = (outputs[1].1, outputs[0].1);
        for changed in [paid, moved] {
            let (nullifiers, commitments, balance) = public(&rebuild(inputs, changed).unwrap());
            assert_eq!((nullifiers, balance), (expected.0, expected.2));
            assert_ne!(commitments, expected.1);
        }

        // It claims that an input is worth more, and shows the rest as an output.
        let note = inputs[0];
        let richer = Note::from_parts(
            note.recipient(),
            NoteValue::from_raw(10),
            note.rho(),
            *note.rseed(),
            NoteVersion::V3,
        )
        .unwrap();
        let mut more = outputs;
        more[1].1 = NoteValue::from_raw(4);
        let (nullifiers, _, balance) = public(&rebuild([richer, inputs[1]], more).unwrap());
        assert_eq!(balance, expected.2);
        assert_ne!(nullifiers[0], expected.0[0]);
    }

    #[test]
    fn rejects_notes_that_make_no_joinsplit() {
        let (fvk, inputs, outputs) = payment(NoteVersion::V3);
        let (_, old, _) = payment(NoteVersion::V2);
        let stranger = FullViewingKey::from(&SpendingKey::from_bytes([7; 32]).unwrap());
        let mut huge = outputs;
        huge[0].1 = NoteValue::from_raw(u64::MAX);
        assert!(JoinSplitNotes::new(&stranger, inputs, outputs).is_err());
        assert!(JoinSplitNotes::new(&fvk, old, outputs).is_err());
        assert!(JoinSplitNotes::new(&fvk, inputs, huge).is_err());
        assert!(JoinSplitNotes::new(&fvk, [inputs[0]; 2], outputs).is_err());
    }

    #[test]
    fn rejects_an_output_that_is_not_its_inputs_ironwood_note() {
        let (fvk, inputs, outputs) = payment(NoteVersion::V3);
        let mut rng = StdRng::seed_from_u64(8);
        let stray = Rho::from_nf_old(Nullifier::dummy(&mut rng));
        let mut build = |version, stray: Option<Rho>| {
            JoinSplitNotes::<2>::build(&fvk, inputs, |index, rho| {
                let (recipient, value, _) = outputs[index];
                let rho = stray.unwrap_or(rho);
                Ok(Note::new(recipient, value, rho, version, &mut rng))
            })
        };
        assert!(build(NoteVersion::V3, None).is_ok());
        assert!(build(NoteVersion::V2, None).is_err());
        assert!(build(NoteVersion::V3, Some(stray)).is_err());
    }
}
