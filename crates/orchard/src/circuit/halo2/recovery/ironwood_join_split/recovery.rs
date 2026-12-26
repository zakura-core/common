//! The public interface of the IronwoodJoinSplit proof: what a wallet needs to move its
//! notes, and what a validator needs to check that it did.
//!
//! Neither side sees the circuit. A wallet builds a [`SpendingKeyJoinSplitWitness`] from
//! its spending key, notes and Merkle paths, puts the witness's [`SpendingKeyJoinSplitStatement`] in a
//! transaction, and proves it over the digest of that transaction. A validator reads the
//! statement back and verifies the proof with the same digest.

use alloc::{string::String, vec::Vec};
use core::fmt;

use rand::CryptoRng;

use super::{
    Instance, IronwoodJoinSplit, JoinSplitWitness, SIGHASH_BYTES,
    proof::RecoveryKey,
    tree::{RecoveryAnchor, RecoveryPath},
};
use crate::backend::halo2_proofs::circuit::Value;
use crate::{
    Address, Note,
    keys::{FullViewingKey, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier},
    value::NoteValue,
};

/// A note to recover, with its path in the rehashed commitment tree, which
/// [`RecoveryAnchor`] describes.
#[derive(Clone)]
pub struct SpendingKeyJoinSplitInput {
    note: Note,
    path: RecoveryPath,
}

impl fmt::Debug for SpendingKeyJoinSplitInput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: the note's fields show what the wallet spends.
        f.debug_struct("SpendingKeyJoinSplitInput")
            .finish_non_exhaustive()
    }
}

impl SpendingKeyJoinSplitInput {
    /// Takes a note and its path, from [`RecoveryTree::path`](super::RecoveryTree::path)
    /// or [`RecoveryPath::new`].
    ///
    /// [`SpendingKeyJoinSplitWitness::new`] checks that the path leads from this note to the
    /// anchor.
    pub fn new(note: Note, path: RecoveryPath) -> Self {
        Self { note, path }
    }

    /// Makes a new note without value at an address of `fvk`, to fill an input that no
    /// note to recover needs.
    ///
    /// Make a new filler for every unused input of every JoinSplit, and never use one twice.
    /// The transaction publishes the nullifier of a filler and the chain records it as
    /// spent, like that of any other note. A second transaction with the same filler is
    /// therefore a double spend, and shows that one wallet made both. `rng` gives each
    /// filler its own random `rho`, so that its nullifier is new.
    pub fn dummy(fvk: &FullViewingKey, mut rng: impl CryptoRng) -> Self {
        let (note, path) = JoinSplitWitness::<2>::dummy_input(fvk, &mut rng);
        Self { note, path }
    }
}

/// Why a [`SpendingKeyJoinSplitWitness`] cannot be built. The index is that of the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpendingKeyJoinSplitWitnessError {
    /// The input is not an Ironwood note, whose randomness commits to its fields.
    NotIronwood(usize),
    /// The address of the input does not belong to the spending key.
    NotOwned(usize),
    /// The path of the input does not lead from its note to the anchor: it is the path of
    /// another note, its position or a sibling is wrong, or it belongs to the tree at
    /// another time. The path of a note without value may lead to any root.
    WrongAnchor(usize),
    /// The input is the same note as an earlier one.
    RepeatedInput(usize),
    /// The net value leaving the pool does not fit a signed 64-bit integer.
    ValueBalance,
}

impl fmt::Display for SpendingKeyJoinSplitWitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotIronwood(index) => write!(f, "input {index} is not an Ironwood note"),
            Self::NotOwned(index) => {
                write!(f, "input {index} does not belong to the spending key")
            }
            Self::WrongAnchor(index) => {
                write!(
                    f,
                    "the path of input {index} does not lead from its note to the anchor"
                )
            }
            Self::RepeatedInput(index) => write!(f, "input {index} repeats an earlier input"),
            Self::ValueBalance => f.write_str("the net value leaving the pool is out of range"),
        }
    }
}

impl core::error::Error for SpendingKeyJoinSplitWitnessError {}

/// The private inputs of a JoinSplit that moves `N` Ironwood notes to `N` new ones, where
/// `N` is 2 or 5: a [`JoinSplitWitness`] with the spending key of its inputs.
pub struct SpendingKeyJoinSplitWitness<const N: usize> {
    sk: SpendingKey,
    notes: JoinSplitWitness<N>,
    statement: SpendingKeyJoinSplitStatement<N>,
}

impl<const N: usize> fmt::Debug for SpendingKeyJoinSplitWitness<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpendingKeyJoinSplitWitness")
            .field("statement", &self.statement)
            .finish_non_exhaustive()
    }
}

impl<const N: usize> SpendingKeyJoinSplitWitness<N> {
    /// Moves `inputs`, which `sk` controls and `anchor` contains, to new notes with the
    /// given recipients and values.
    ///
    /// Fill unused inputs with [`SpendingKeyJoinSplitInput::dummy`], and unused outputs with
    /// ones without value.
    ///
    /// The inputs may be worth more or less than the outputs. The difference is the
    /// statement's value balance.
    ///
    /// Only the 2×2 and 5×5 recovery circuits have keys. Other sizes fail to compile.
    ///
    /// ```compile_fail,E0080
    /// use orchard::{circuit::{ironwood_joinsplit::SpendingKeyJoinSplitWitness, RecoveryAnchor}, keys::SpendingKey};
    /// use rand::{SeedableRng, rngs::StdRng};
    /// let sk = SpendingKey::from_bytes([7; 32]).unwrap();
    /// let anchor = RecoveryAnchor::from_bytes([0; 32]);
    /// let _ = SpendingKeyJoinSplitWitness::<0>::new(sk, anchor, [], [], StdRng::seed_from_u64(1));
    /// ```
    pub fn new(
        sk: SpendingKey,
        anchor: RecoveryAnchor,
        inputs: [SpendingKeyJoinSplitInput; N],
        outputs: [(Address, NoteValue); N],
        rng: impl CryptoRng,
    ) -> Result<Self, SpendingKeyJoinSplitWitnessError> {
        const {
            super::row_log(N, N);
        }
        let fvk = FullViewingKey::from(&sk);
        let inputs = inputs.map(|input| (input.note, input.path));
        let notes = JoinSplitWitness::build(fvk, anchor, inputs, outputs, rng, |checked| {
            if let Some(index) = checked.repeated_input() {
                return Err(SpendingKeyJoinSplitWitnessError::RepeatedInput(index));
            }
            Ok(())
        })?;
        let statement = SpendingKeyJoinSplitStatement {
            anchor,
            nullifiers: notes.nullifiers(),
            commitments: notes.commitments(),
            value_balance: notes.value_balance(),
        };
        Ok(Self {
            sk,
            notes,
            statement,
        })
    }

    /// Returns what the proof shows, which goes in the transaction.
    pub fn statement(&self) -> &SpendingKeyJoinSplitStatement<N> {
        &self.statement
    }

    /// Returns the new notes, which their recipients need in order to spend them.
    pub fn outputs(&self) -> &[Note; N] {
        self.notes.output_notes()
    }

    fn circuit(&self) -> IronwoodJoinSplit<N> {
        let (inputs, outputs) = self.notes.notes();
        IronwoodJoinSplit {
            sk: Value::known(self.sk),
            inputs,
            outputs,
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
pub struct SpendingKeyJoinSplitStatement<const N: usize> {
    /// The root of the rehashed commitment tree that holds every input with value.
    pub anchor: RecoveryAnchor,
    /// The nullifier of each input.
    pub nullifiers: [Nullifier; N],
    /// The extracted commitment of each output.
    ///
    /// The proof shows that the note of output `i` has nullifier `i` as its `rho`. The two
    /// are therefore the leaf that output `i` adds to the rehashed tree, which a validator
    /// builds with [`LegacyLeaf::from_parts`](crate::circuit::LegacyLeaf::from_parts).
    pub commitments: [ExtractedNoteCommitment; N],
    /// The value of the inputs minus the value of the outputs, which is the value that
    /// leaves the pool.
    pub value_balance: i64,
}

impl<const N: usize> SpendingKeyJoinSplitStatement<N> {
    fn instance(&self, sighash: &[u8; SIGHASH_BYTES]) -> Instance<N> {
        Instance::from_parts(
            self.anchor,
            self.nullifiers,
            self.commitments,
            *sighash,
            self.value_balance,
        )
    }
}

/// An encoded IronwoodJoinSplit proof.
#[derive(Clone, PartialEq, Eq)]
pub struct SpendingKeyJoinSplitProof(Vec<u8>);

impl fmt::Debug for SpendingKeyJoinSplitProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Only show the proof length, as `orchard::Proof` does.
        f.debug_tuple("SpendingKeyJoinSplitProof")
            .field(&format_args!("{} bytes", self.0.len()))
            .finish()
    }
}

impl SpendingKeyJoinSplitProof {
    /// Wraps an encoded proof. [`SpendingKeyJoinSplitKey::verify`] rejects one that does not
    /// decode.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// Moves the encoded proof into its transaction without copying it.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }

    /// Returns the encoded proof.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// The compiled IronwoodJoinSplit recovery statement of `N` inputs and `N` outputs, where
/// `N` is 2 or 5, shared by provers and verifiers. The spending key of the inputs
/// authorizes it, unlike the payment of [`BonsaiJoinSplitKey`](super::BonsaiJoinSplitKey), which takes
/// a signature.
///
/// Experimental: the statement and its transcript domain are not final, and Hinoki's
/// complete soundness and zero-knowledge analyses are still open.
#[derive(Debug)]
pub struct SpendingKeyJoinSplitKey<const N: usize>(RecoveryKey<N>);

impl<const N: usize> SpendingKeyJoinSplitKey<N> {
    /// Compiles the statement and checks it against the pinned key digest, so a prover
    /// and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        RecoveryKey::from_circuit(&IronwoodJoinSplit::unknown()).map(Self)
    }

    /// Proves the statement of `witness` over the transaction digest `sighash`.
    pub fn prove(
        &self,
        witness: &SpendingKeyJoinSplitWitness<N>,
        sighash: &[u8; SIGHASH_BYTES],
    ) -> Result<SpendingKeyJoinSplitProof, String> {
        let circuit = witness.circuit().with_blake2b::<true>();
        self.0
            .prove(&circuit, &witness.statement.instance(sighash))
            .map(|proof| SpendingKeyJoinSplitProof(proof.to_bytes()))
    }

    /// Returns whether `proof` shows `statement` over the transaction digest `sighash`.
    ///
    /// The caller must compute `sighash` from the transaction, and make the other checks
    /// that [`SpendingKeyJoinSplitStatement`] lists.
    pub fn verify(
        &self,
        statement: &SpendingKeyJoinSplitStatement<N>,
        sighash: &[u8; SIGHASH_BYTES],
        proof: &SpendingKeyJoinSplitProof,
    ) -> bool {
        self.verify_bytes(statement, sighash, proof.as_bytes())
    }

    /// Verifies an encoded proof borrowed from a transaction. The caller must
    /// derive the statement and digest as for [`Self::verify`].
    pub fn verify_bytes(
        &self,
        statement: &SpendingKeyJoinSplitStatement<N>,
        sighash: &[u8; SIGHASH_BYTES],
        proof: &[u8],
    ) -> bool {
        let instance = statement.instance(sighash);
        self.0
            .decode_proof(&instance.to_halo2_instance(), proof)
            .is_some_and(|proof| self.0.verify(&instance, &proof))
    }
}
