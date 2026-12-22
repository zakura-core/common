//! The notes and public values of a hardware wallet JoinSplit, for the key switch
//! demo. A device checks a request against these without a prover. The statements that
//! use them are in `circuit::hardware_wallet`.

use alloc::{string::String, vec::Vec};

use crate::{
    Address, Note, NoteVersion,
    constants::MERKLE_DEPTH_ORCHARD,
    keys::{Diversifier, FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, RandomSeed, Rho},
    value::NoteValue,
};

/// The supported JoinSplit sizes: each has this many inputs and as many outputs.
pub const JOINSPLIT_SIZES: [usize; 2] = [2, 5];

/// The path from a leaf to the root: its position and the sibling at each level,
/// from the leaf level up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreePath {
    /// The position of the leaf.
    pub position: u32,
    /// The sibling digest at each level, from the leaf level up.
    pub siblings: [[u8; 32]; MERKLE_DEPTH_ORCHARD],
}

impl TreePath {
    /// A path of empty siblings at position zero, for a zero-value input, whose
    /// root the statement does not compare with the anchor.
    pub fn dummy() -> Self {
        Self {
            position: 0,
            siblings: [[0; 32]; MERKLE_DEPTH_ORCHARD],
        }
    }
}

/// The public inputs of a hardware-wallet JoinSplit, besides `SigHash`, `C` for
/// validity and the key switch tree's root for a payment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinSplitPublic {
    /// The root of the note tree that every nonzero input is in.
    pub anchor: [u8; 32],
    /// The nullifier of each input.
    pub nullifiers: Vec<[u8; 32]>,
    /// The extracted commitment of each output.
    pub commitments: Vec<[u8; 32]>,
    /// The value of the inputs minus the value of the outputs.
    pub value_balance: i64,
}

/// The notes of a hardware-wallet JoinSplit and the viewing key they are under:
/// what the phone holds.
#[derive(Clone, Debug)]
pub struct JoinSplitWitness {
    pub(crate) fvk: FullViewingKey,
    pub(crate) anchor: [u8; 32],
    pub(crate) inputs: Vec<(Note, TreePath)>,
    pub(crate) outputs: Vec<Note>,
}

impl JoinSplitWitness {
    /// Spends `inputs`, each a note of `fvk` with its path to `anchor`, into a note
    /// for each of `outputs`: a recipient, a value and an `rseed`. Output `i` takes the
    /// nullifier of input `i` as its `rho`. A zero-value input may have any path,
    /// such as the one [`Self::dummy_input`] gives. There must be as many outputs as
    /// inputs, and that count must be one of [`JOINSPLIT_SIZES`].
    pub fn new(
        fvk: FullViewingKey,
        anchor: [u8; 32],
        inputs: Vec<(Note, TreePath)>,
        outputs: Vec<(Address, u64, [u8; 32])>,
    ) -> Result<Self, String> {
        if inputs.len() != outputs.len() {
            return Err("a JoinSplit has as many outputs as inputs".into());
        }
        if !JOINSPLIT_SIZES.contains(&inputs.len()) {
            return Err(alloc::format!(
                "no JoinSplit of {} notes; the sizes are {JOINSPLIT_SIZES:?}",
                inputs.len()
            ));
        }
        for (note, _) in &inputs {
            if fvk.scope_for_address(&note.recipient()).is_none() {
                return Err("an input note is not for this viewing key".into());
            }
            if note.version() != NoteVersion::V3 {
                return Err("an input note is not an Ironwood note".into());
            }
        }
        let mut notes = Vec::with_capacity(outputs.len());
        for ((input, _), (recipient, value, rseed)) in inputs.iter().zip(outputs) {
            let rho = Rho::from_nf_old(input.nullifier(&fvk));
            let rseed = Option::from(RandomSeed::from_bytes(rseed, &rho))
                .ok_or("this rseed gives no note for this rho; pick another")?;
            let note = Option::from(Note::from_parts(
                recipient,
                NoteValue::from_raw(value),
                rho,
                rseed,
                NoteVersion::V3,
            ))
            .ok_or("this rseed gives no note for this rho; pick another")?;
            notes.push(note);
        }
        Ok(Self {
            fvk,
            anchor,
            inputs,
            outputs: notes,
        })
    }

    /// The number of inputs, which is also the number of outputs.
    pub fn notes(&self) -> usize {
        self.inputs.len()
    }

    /// A zero-value note to an address of `fvk`, for an unused input. Its
    /// `rho` comes from `rho`, which must be fresh random bytes so that its nullifier
    /// is new. Returns `None` for the rare `rseed` that gives no note.
    pub fn dummy_input(
        fvk: &FullViewingKey,
        mut rho: [u8; 32],
        rseed: [u8; 32],
    ) -> Option<(Note, TreePath)> {
        // Clear the top bits, so that the bytes encode a field element.
        rho[31] &= 0x3f;
        let rho = Option::<Rho>::from(Rho::from_bytes(&rho))?;
        let rseed = Option::from(RandomSeed::from_bytes(rseed, &rho))?;
        let address = fvk.address(Diversifier::from_bytes([0; 11]), Scope::External);
        let note = Option::from(Note::from_parts(
            address,
            NoteValue::ZERO,
            rho,
            rseed,
            NoteVersion::V3,
        ))?;
        Some((note, TreePath::dummy()))
    }

    /// The notes that the JoinSplit spends.
    pub fn input_notes(&self) -> Vec<Note> {
        self.inputs.iter().map(|(note, _)| *note).collect()
    }

    /// The notes that the JoinSplit creates.
    pub fn output_notes(&self) -> Vec<Note> {
        self.outputs.clone()
    }

    /// The public inputs that a proof for this witness has, besides `SigHash` and `C`.
    pub fn public(&self) -> Result<JoinSplitPublic, String> {
        let total = |notes: &mut dyn Iterator<Item = &Note>| {
            notes
                .map(|note| i128::from(note.value().inner()))
                .sum::<i128>()
        };
        let balance =
            total(&mut self.inputs.iter().map(|(note, _)| note)) - total(&mut self.outputs.iter());
        Ok(JoinSplitPublic {
            anchor: self.anchor,
            nullifiers: self
                .inputs
                .iter()
                .map(|(note, _)| note.nullifier(&self.fvk).to_bytes())
                .collect(),
            commitments: self
                .outputs
                .iter()
                .map(|note| ExtractedNoteCommitment::from(note.commitment()).to_bytes())
                .collect(),
            value_balance: i64::try_from(balance).map_err(|_| "value balance out of range")?,
        })
    }
}

/// What the device returns for a payment: its Bonsai public key and its signature
/// over `SigHash`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PaymentAuthorization {
    /// The Bonsai public key.
    pub public_key: Vec<u8>,
    /// The Bonsai signature over `SigHash`, under the profile's context.
    pub signature: Vec<u8>,
}
