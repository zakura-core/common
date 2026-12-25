//! The interface that wallets and validators use, on notes of a small rehashed tree.

use std::{format, sync::OnceLock, vec, vec::Vec};

use rand::{SeedableRng, rngs::StdRng};

use super::super::{
    api::{
        JoinSplitInput, JoinSplitKey, JoinSplitProof, JoinSplitStatement, JoinSplitWitness,
        JoinSplitWitnessError, MissingLeftSibling,
    },
    tree::{DEPTH, DIGEST_BYTES, LegacyLeaf, RecoveryAnchor, RecoveryTree},
};
use crate::{
    Address, Note, NoteVersion,
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Nullifier, Rho},
    value::{MAX_NOTE_VALUE, NoteValue, ValueSum},
};

const SIGHASH: [u8; 32] = [7; 32];
/// The values of the notes in the pool, all of which the wallet owns.
const POOL: [u64; 3] = [4, 9, 5];

/// The key, compiled once per test process.
fn key() -> &'static JoinSplitKey<2> {
    static KEY: OnceLock<JoinSplitKey<2>> = OnceLock::new();
    KEY.get_or_init(|| JoinSplitKey::new().unwrap())
}

fn rng() -> StdRng {
    StdRng::from_seed([3; 32])
}

fn address(sk: &SpendingKey, scope: Scope) -> Address {
    FullViewingKey::from(sk).address(Diversifier::from_bytes([1; 11]), scope)
}

/// The input of a note that is alone in its tree.
fn without_siblings(note: Note) -> JoinSplitInput {
    JoinSplitInput::new(note, 0, [None; DEPTH]).unwrap()
}

/// A wallet whose notes are the only ones in the pool.
struct Wallet {
    sk: SpendingKey,
    notes: Vec<Note>,
    tree: RecoveryTree,
}

impl Wallet {
    fn new() -> Self {
        Self::with_pool(&POOL)
    }

    fn with_pool(values: &[u64]) -> Self {
        let sk = SpendingKey::from_bytes([5; 32]).unwrap();
        let mut rng = rng();
        let notes: Vec<_> = values
            .iter()
            .zip([Scope::External, Scope::Internal].into_iter().cycle())
            .map(|(value, scope)| {
                let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
                let value = NoteValue::from_raw(*value);
                Note::new(address(&sk, scope), value, rho, NoteVersion::V3, &mut rng)
            })
            .collect();
        let tree = RecoveryTree::build(notes.iter().map(LegacyLeaf::from)).unwrap();
        Self { sk, notes, tree }
    }

    fn input(&self, position: usize) -> JoinSplitInput {
        let siblings = self.siblings(position);
        JoinSplitInput::new(self.notes[position], position as u32, siblings).unwrap()
    }

    fn siblings(&self, position: usize) -> [Option<[u8; DIGEST_BYTES]>; DEPTH] {
        let leaf = LegacyLeaf::from(&self.notes[position]);
        self.tree.path(position as u32, leaf).unwrap().siblings
    }

    /// A note without value, which only fills a slot.
    fn filler(&self) -> JoinSplitInput {
        let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng()));
        let recipient = address(&self.sk, Scope::External);
        let note = Note::new(recipient, NoteValue::ZERO, rho, NoteVersion::V3, rng());
        without_siblings(note)
    }

    /// Moves the notes at positions 1 and 2, worth 14, to notes worth `outputs`.
    fn spend(&self, outputs: [u64; 2]) -> Result<JoinSplitWitness<2>, JoinSplitWitnessError> {
        self.spend_inputs([self.input(1), self.input(2)], outputs)
    }

    fn spend_inputs<const N: usize>(
        &self,
        inputs: [JoinSplitInput; N],
        outputs: [u64; N],
    ) -> Result<JoinSplitWitness<N>, JoinSplitWitnessError> {
        let outputs = core::array::from_fn(|index| {
            (self.recipient(index), NoteValue::from_raw(outputs[index]))
        });
        JoinSplitWitness::new(self.sk, self.tree.anchor(), inputs, outputs, rng())
    }

    /// The recipient of the output at `index`: another wallet and this one in turn.
    fn recipient(&self, index: usize) -> Address {
        if index.is_multiple_of(2) {
            address(&SpendingKey::from_bytes([6; 32]).unwrap(), Scope::External)
        } else {
            address(&self.sk, Scope::Internal)
        }
    }
}

#[test]
fn a_validator_accepts_only_the_statement_that_a_wallet_proved() {
    let witness = Wallet::new().spend([7, 6]).unwrap();
    let statement = witness.statement().clone();
    assert_eq!(statement.value_balance, ValueSum::from(1));

    // The validator has only the encodings.
    let proof = key().prove(&witness, &SIGHASH).unwrap();
    let proof = JoinSplitProof::from_bytes(proof.as_bytes().to_vec());
    let statement = JoinSplitStatement {
        anchor: RecoveryAnchor::from_bytes(statement.anchor.to_bytes()),
        ..statement
    };
    assert!(key().verify(&statement, &SIGHASH, &proof));

    let rejects = |change: fn(&mut JoinSplitStatement<2>)| {
        let mut changed = statement.clone();
        change(&mut changed);
        assert_ne!(changed, statement);
        assert!(!key().verify(&changed, &SIGHASH, &proof));
    };
    rejects(|statement| {
        let mut root = statement.anchor.to_bytes();
        root[DIGEST_BYTES - 1] ^= 1;
        statement.anchor = RecoveryAnchor::from_bytes(root);
    });
    rejects(|statement| statement.nullifiers.swap(0, 1));
    rejects(|statement| statement.nullifiers[1] = statement.nullifiers[0]);
    rejects(|statement| statement.commitments.swap(0, 1));
    rejects(|statement| statement.value_balance = 2.into());
    rejects(|statement| statement.value_balance = (-1).into());

    for byte in 0..SIGHASH.len() {
        let mut other_sighash = SIGHASH;
        other_sighash[byte] ^= 1;
        assert!(!key().verify(&statement, &other_sighash, &proof));
    }

    let bytes = proof.as_bytes();
    let truncated = JoinSplitProof::from_bytes(bytes[..bytes.len() - 1].to_vec());
    assert!(!key().verify(&statement, &SIGHASH, &truncated));
    assert!(!key().verify(&statement, &SIGHASH, &JoinSplitProof::from_bytes(vec![])));
}

#[test]
fn new_notes_go_to_their_recipients_with_the_nullifiers_of_the_old_ones() {
    let wallet = Wallet::new();
    let witness = wallet.spend([7, 6]).unwrap();
    let statement = witness.statement();
    for (index, note) in witness.outputs().iter().enumerate() {
        assert_eq!(note.version(), NoteVersion::V3);
        assert_eq!(note.recipient(), wallet.recipient(index));
        assert_eq!(note.rho(), Rho::from_nf_old(statement.nullifiers[index]));
        assert_eq!(statement.commitments[index], note.commitment().into());
    }
    let values = witness.outputs().each_ref().map(|note| note.value());
    assert_eq!(values, [7, 6].map(NoteValue::from_raw));
}

#[test]
fn a_note_without_value_needs_no_path() {
    let wallet = Wallet::new();
    let filler = wallet.filler();

    // The filler can take either slot. The anchor is still that of the note with value.
    let witness = wallet
        .spend_inputs([wallet.input(0), filler.clone()], [4, 3])
        .unwrap();
    assert_eq!(witness.statement().anchor, wallet.tree.anchor());
    let witness = wallet
        .spend_inputs([filler, wallet.input(0)], [4, 3])
        .unwrap();
    assert_eq!(witness.statement().anchor, wallet.tree.anchor());

    // The outputs are worth more than the inputs, so value enters the pool.
    assert_eq!(witness.statement().value_balance, ValueSum::from(-3));
    let proof = key().prove(&witness, &SIGHASH).unwrap();
    assert!(key().verify(witness.statement(), &SIGHASH, &proof));
}

#[test]
fn a_proof_opens_paths_with_and_without_absent_siblings() {
    let wallet = Wallet::new();
    let note = wallet.notes[0];
    let sibling = Some([9; DIGEST_BYTES]);
    let left_siblings_only = |position: u32| {
        core::array::from_fn(|level| sibling.filter(|_| position >> level & 1 == 1))
    };
    let position = 0x8000_0005;
    let paths = [
        (position, left_siblings_only(position)),
        (position, [sibling; DEPTH]),
    ];
    let roots = paths.map(|(position, siblings)| {
        let input = JoinSplitInput::new(note, position, siblings).unwrap();
        let anchor = input.root();
        let outputs = [4, 0].map(|value| (wallet.recipient(0), NoteValue::from_raw(value)));
        let inputs = [input, wallet.filler()];
        let witness = JoinSplitWitness::new(wallet.sk, anchor, inputs, outputs, rng()).unwrap();
        let proof = key().prove(&witness, &SIGHASH).unwrap();
        assert!(key().verify(witness.statement(), &SIGHASH, &proof));
        anchor
    });
    assert_ne!(roots[0], roots[1]);
}

#[test]
fn a_path_needs_every_sibling_on_the_left() {
    let note = Wallet::new().notes[0];
    for level in 0..DEPTH {
        let mut siblings = [Some([9; DIGEST_BYTES]); DEPTH];
        siblings[level] = None;
        let on_the_right = 1 << level;
        assert_eq!(
            JoinSplitInput::new(note, on_the_right, siblings).unwrap_err(),
            MissingLeftSibling
        );
        assert!(JoinSplitInput::new(note, !on_the_right, siblings).is_ok());
    }
}

#[test]
fn a_path_leads_to_the_anchor_only_from_its_own_position() {
    let wallet = Wallet::new();
    for (index, note) in wallet.notes.iter().enumerate() {
        let siblings = wallet.siblings(index);
        // Every position in the tree, and the same place in the tree's other half.
        for position in [0, 1, 2, 3, index as u32 | 1 << 31] {
            let input = JoinSplitInput::new(*note, position, siblings);
            let leads_to_anchor = input.is_ok_and(|input| input.root() == wallet.tree.anchor());
            assert_eq!(leads_to_anchor, position == index as u32);
        }
    }
}

#[test]
fn a_wallet_cannot_build_a_witness_that_would_not_prove() {
    let wallet = Wallet::new();
    let error = |inputs, outputs| wallet.spend_inputs(inputs, outputs).unwrap_err();

    // The root recomputed from another position is not the anchor.
    assert_eq!(wallet.input(2).root(), wallet.tree.anchor());
    let moved = JoinSplitInput::new(wallet.notes[2], 0, wallet.siblings(2)).unwrap();
    assert_ne!(moved.root(), wallet.tree.anchor());
    assert_eq!(
        error([wallet.input(1), moved], [7, 6]),
        JoinSplitWitnessError::WrongAnchor(1)
    );

    assert_eq!(
        error([wallet.input(1), wallet.input(1)], [7, 6]),
        JoinSplitWitnessError::RepeatedInput(1)
    );
    // The repeated input need not follow the one that it repeats.
    assert_eq!(
        wallet
            .spend_inputs(
                [0, 1, 0, 2, 1].map(|position| wallet.input(position)),
                [0; 5]
            )
            .unwrap_err(),
        JoinSplitWitnessError::RepeatedInput(2)
    );

    let note = wallet.notes[1];
    let orchard = Note::from_parts(
        note.recipient(),
        note.value(),
        note.rho(),
        *note.rseed(),
        NoteVersion::V2,
    )
    .unwrap();
    assert_eq!(
        error([without_siblings(orchard), wallet.input(2)], [7, 6]),
        JoinSplitWitnessError::NotIronwood(0)
    );

    let stranger = SpendingKey::from_bytes([6; 32]).unwrap();
    let theirs = Note::new(
        address(&stranger, Scope::External),
        note.value(),
        note.rho(),
        NoteVersion::V3,
        rng(),
    );
    assert_eq!(
        error([wallet.input(1), without_siblings(theirs)], [7, 6]),
        JoinSplitWitnessError::NotOwned(1)
    );

    assert_eq!(
        wallet.spend([u64::MAX, 0]).unwrap_err(),
        JoinSplitWitnessError::ValueBalance
    );
}

#[test]
fn only_the_total_value_balance_has_to_fit() {
    const MAX: u64 = MAX_NOTE_VALUE;
    let wallet = Wallet::with_pool(&[MAX, MAX, 0, 0, 0]);
    let inputs = core::array::from_fn(|position| wallet.input(position));
    let witness = wallet.spend_inputs(inputs, [0, 0, MAX, MAX, 0]).unwrap();
    assert_eq!(witness.statement().value_balance, ValueSum::from(0));
}

#[test]
fn debug_output_of_a_witness_shows_only_the_statement() {
    let witness = Wallet::new().spend([7, 6]).unwrap();
    let statement = witness.statement();
    assert_eq!(
        format!("{witness:?}"),
        format!("JoinSplitWitness {{ statement: {statement:?}, .. }}")
    );
}
