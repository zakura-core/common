//! The public interface of the IronwoodJoinSplit proof: what a wallet needs to move its
//! notes, and what a validator needs to check that it did.
//!
//! Neither side sees the circuit. A wallet builds a [`JoinSplitWitness`] from its spending
//! key, notes and Merkle paths, puts the witness's [`JoinSplitStatement`] in a
//! transaction, and proves it over the digest of that transaction. A validator reads the
//! statement back and verifies the proof with the same digest.

use alloc::{string::String, vec::Vec};
use core::fmt;

use hinoki::HinokiProof;
use rand::CryptoRng;

use super::{
    Fp, InputNote, Instance, IronwoodJoinSplit, OutputNote, SIGHASH_BYTES,
    proof::{RecoveryKey, paths},
    tree::{DEPTH, DIGEST_BYTES, LegacyLeaf, RecoveryAnchor, RecoveryPath},
};
use crate::backend::group::Curve;
use crate::backend::halo2_proofs::circuit::Value;
use crate::{
    Address, Note, NoteVersion,
    keys::{FullViewingKey, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier, Rho},
    value::{NoteValue, ValueSum},
};

/// A note to recover, with its path in the rehashed commitment tree, which
/// [`RecoveryAnchor`] describes.
///
/// Keep an input secret, its `Debug` output included: it shows which note is spent.
#[derive(Clone, Debug)]
pub struct JoinSplitInput {
    note: Note,
    path: RecoveryPath,
    root: RecoveryAnchor,
}

impl JoinSplitInput {
    /// Takes a note, its position in the pool's note commitment tree, and its siblings in
    /// the rehashed tree from the leaf up.
    ///
    /// Pass `None` for a sibling on the right that has no notes below it, never zeros or
    /// the hash of an empty tree. The sibling at index `level` is on the right if bit
    /// `level` of the position is 0, and on the left if it is 1. The tree fills from the
    /// left, so a sibling on the left always exists, and leaving one out is an error.
    ///
    /// Any other mistake in the position or the siblings leads to another root. Compare
    /// [`Self::root`] with the anchor to find it, as [`JoinSplitWitness::new`] does.
    ///
    /// The statement does not compare the root of a note without value with the anchor.
    /// For one that only fills a slot, pass position 0 and no siblings. Such a note must
    /// still be an Ironwood note at one of the wallet's own addresses, and differ from the
    /// other inputs.
    pub fn new(
        note: Note,
        position: u32,
        siblings: [Option<[u8; DIGEST_BYTES]>; DEPTH],
    ) -> Result<Self, MissingLeftSibling> {
        let path = RecoveryPath {
            leaf: LegacyLeaf::from(&note).encoded(),
            siblings,
            position,
        };
        let root = path.native_root().ok_or(MissingLeftSibling)?;
        Ok(Self {
            note,
            path,
            root: RecoveryAnchor { root },
        })
    }

    /// Returns the root that the path of the note leads to.
    pub fn root(&self) -> RecoveryAnchor {
        self.root
    }
}

/// The path of a [`JoinSplitInput`] has no sibling at a level where its position is on the
/// right, so the position or the siblings are wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MissingLeftSibling;

impl fmt::Display for MissingLeftSibling {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the path lacks a sibling on the left, which its position requires")
    }
}

impl core::error::Error for MissingLeftSibling {}

/// Why a [`JoinSplitWitness`] cannot be built. The index is that of the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JoinSplitWitnessError {
    /// The input is not an Ironwood note, whose randomness commits to its fields.
    NotIronwood(usize),
    /// The address of the input does not belong to the spending key.
    NotOwned(usize),
    /// The path of the input does not lead to the anchor: its position or a sibling is
    /// wrong, or it belongs to the tree at another time.
    WrongAnchor(usize),
    /// The input is the same note as an earlier one.
    RepeatedInput(usize),
    /// The net value leaving the pool does not fit a signed 64-bit integer.
    ValueBalance,
}

impl fmt::Display for JoinSplitWitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotIronwood(index) => write!(f, "input {index} is not an Ironwood note"),
            Self::NotOwned(index) => {
                write!(f, "input {index} does not belong to the spending key")
            }
            Self::WrongAnchor(index) => {
                write!(f, "the path of input {index} does not lead to the anchor")
            }
            Self::RepeatedInput(index) => write!(f, "input {index} repeats an earlier input"),
            Self::ValueBalance => f.write_str("the net value leaving the pool is out of range"),
        }
    }
}

impl core::error::Error for JoinSplitWitnessError {}

/// The private inputs of a JoinSplit that moves `N` Ironwood notes to `N` new ones, where
/// `N` is 2 or 5.
pub struct JoinSplitWitness<const N: usize> {
    sk: SpendingKey,
    inputs: [JoinSplitInput; N],
    outputs: [Note; N],
    statement: JoinSplitStatement<N>,
}

impl<const N: usize> fmt::Debug for JoinSplitWitness<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JoinSplitWitness")
            .field("statement", &self.statement)
            .finish_non_exhaustive()
    }
}

impl<const N: usize> JoinSplitWitness<N> {
    /// Moves `inputs`, which `sk` controls and `anchor` contains, to new notes with the
    /// given recipients and values.
    ///
    /// The inputs may be worth more or less than the outputs. The difference is the
    /// statement's value balance.
    pub fn new(
        sk: SpendingKey,
        anchor: RecoveryAnchor,
        inputs: [JoinSplitInput; N],
        outputs: [(Address, NoteValue); N],
        mut rng: impl CryptoRng,
    ) -> Result<Self, JoinSplitWitnessError> {
        let fvk = FullViewingKey::from(&sk);
        for (index, input) in inputs.iter().enumerate() {
            if input.note.version() != NoteVersion::V3 {
                return Err(JoinSplitWitnessError::NotIronwood(index));
            }
            if fvk.scope_for_address(&input.note.recipient()).is_none() {
                return Err(JoinSplitWitnessError::NotOwned(index));
            }
            if input.note.value() != NoteValue::ZERO && input.root() != anchor {
                return Err(JoinSplitWitnessError::WrongAnchor(index));
            }
        }

        let nullifiers = inputs.each_ref().map(|input| input.note.nullifier(&fvk));
        for (index, nullifier) in nullifiers.iter().enumerate() {
            if nullifiers[..index].contains(nullifier) {
                return Err(JoinSplitWitnessError::RepeatedInput(index));
            }
        }

        // An `i128` holds every partial sum, so only the total can be out of range.
        let value_balance: i64 = inputs
            .iter()
            .zip(&outputs)
            .map(|(input, (_, value))| {
                i128::from(input.note.value().inner()) - i128::from(value.inner())
            })
            .sum::<i128>()
            .try_into()
            .map_err(|_| JoinSplitWitnessError::ValueBalance)?;

        // The rho of each new note is the nullifier of the note it takes the place of.
        let outputs: [Note; N] = core::array::from_fn(|index| {
            let (recipient, value) = outputs[index];
            let rho = Rho::from_nf_old(nullifiers[index]);
            Note::new(recipient, value, rho, NoteVersion::V3, &mut rng)
        });

        let statement = JoinSplitStatement {
            anchor,
            nullifiers,
            commitments: outputs.each_ref().map(|note| note.commitment().into()),
            value_balance: value_balance.into(),
        };
        Ok(Self {
            sk,
            inputs,
            outputs,
            statement,
        })
    }

    /// Returns what the proof shows, which goes in the transaction.
    pub fn statement(&self) -> &JoinSplitStatement<N> {
        &self.statement
    }

    /// Returns the new notes, which their recipients need in order to spend them.
    pub fn outputs(&self) -> &[Note; N] {
        &self.outputs
    }

    fn circuit(&self) -> IronwoodJoinSplit<N> {
        let fvk = FullViewingKey::from(&self.sk);
        IronwoodJoinSplit {
            sk: Value::known(self.sk),
            inputs: self.inputs.each_ref().map(|input| {
                let recipient = input.note.recipient();
                InputNote {
                    note: Value::known(input.note),
                    g_d: Value::known(recipient.g_d().to_affine()),
                    path: Some(input.path.clone()),
                    scope: Value::known(
                        fvk.scope_for_address(&recipient)
                            .expect("the constructor checked that sk owns each input"),
                    ),
                }
            }),
            outputs: self.outputs.each_ref().map(|note| {
                let recipient = note.recipient();
                OutputNote {
                    g_d: Value::known(recipient.g_d().to_affine()),
                    pk_d: Value::known(recipient.pk_d().inner().to_affine()),
                    value: Value::known(note.value()),
                    rho: Value::known(note.rho()),
                    rseed: Value::known(*note.rseed()),
                }
            }),
        }
    }
}

/// What an IronwoodJoinSplit proof shows, apart from the transaction digest it is made
/// over.
///
/// A valid proof does not make a transaction valid. The validator must also:
///
/// - check that the anchor is a root it accepts. A tree without notes has none;
/// - check that no nullifier is already spent or appears anywhere else in the
///   transaction;
/// - charge the value balance to the transaction and to the total of the pool, and check
///   that it is in the range that the transaction format allows. A positive balance
///   leaves the pool, and a negative one enters it. The proof accepts any balance that
///   matches the notes, even when no input has value, so ignoring the balance would let
///   anyone create value;
/// - compute the digest from the transaction itself, never take it from the sender. The
///   digest must cover this statement and the ciphertexts of the outputs. The proof does
///   not check the ciphertexts, so anyone could replace one that the digest leaves out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinSplitStatement<const N: usize> {
    /// The root of the rehashed commitment tree that holds every input with value.
    pub anchor: RecoveryAnchor,
    /// The nullifier of each input.
    pub nullifiers: [Nullifier; N],
    /// The extracted commitment of each output.
    pub commitments: [ExtractedNoteCommitment; N],
    /// The value of the inputs minus the value of the outputs, which is the value that
    /// leaves the pool.
    pub value_balance: ValueSum,
}

impl<const N: usize> JoinSplitStatement<N> {
    fn columns(&self, sighash: &[u8; SIGHASH_BYTES]) -> Vec<Vec<Fp>> {
        Instance {
            anchor: self.anchor,
            nullifiers: self.nullifiers,
            commitments: self.commitments,
            sighash: *sighash,
            value_balance: self.value_balance,
        }
        .to_halo2_instance()
    }
}

/// An encoded IronwoodJoinSplit proof.
#[derive(Clone, PartialEq, Eq)]
pub struct JoinSplitProof(Vec<u8>);

impl fmt::Debug for JoinSplitProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Only show the proof length, as `orchard::Proof` does.
        f.debug_tuple("JoinSplitProof")
            .field(&format_args!("{} bytes", self.0.len()))
            .finish()
    }
}

impl JoinSplitProof {
    /// Wraps an encoded proof. [`JoinSplitKey::verify`] rejects one that does not decode.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// Returns the encoded proof.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// The compiled IronwoodJoinSplit statement of `N` inputs and `N` outputs, where `N` is 2
/// or 5, shared by provers and verifiers.
///
/// Experimental: the statement and its transcript domain are not final, and Hinoki's
/// complete soundness and zero-knowledge analyses are still open.
#[derive(Debug)]
pub struct JoinSplitKey<const N: usize>(RecoveryKey<N>);

impl<const N: usize> JoinSplitKey<N> {
    /// Compiles the statement and checks it against the pinned key digest, so a prover
    /// and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        RecoveryKey::from_circuit(&IronwoodJoinSplit::unknown()).map(Self)
    }

    /// Proves the statement of `witness` over the transaction digest `sighash`.
    pub fn prove(
        &self,
        witness: &JoinSplitWitness<N>,
        sighash: &[u8; SIGHASH_BYTES],
    ) -> Result<JoinSplitProof, String> {
        let circuit = witness.circuit().with_blake2b::<true>();
        let columns = witness.statement.columns(sighash);
        let columns: Vec<_> = columns.iter().map(Vec::as_slice).collect();
        let paths = paths(&circuit.inputs)?;
        self.0
            .prove_with_paths(&circuit, &columns, &paths)
            .map(|proof| JoinSplitProof(HinokiProof::to_bytes(&proof)))
    }

    /// Returns whether `proof` shows `statement` over the transaction digest `sighash`.
    ///
    /// The caller must compute `sighash` from the transaction, and make the other checks
    /// that [`JoinSplitStatement`] lists.
    pub fn verify(
        &self,
        statement: &JoinSplitStatement<N>,
        sighash: &[u8; SIGHASH_BYTES],
        proof: &JoinSplitProof,
    ) -> bool {
        let columns = statement.columns(sighash);
        self.0
            .decode_proof(&columns, proof.as_bytes())
            .is_some_and(|proof| self.0.verify_instances(&columns, &proof))
    }
}
