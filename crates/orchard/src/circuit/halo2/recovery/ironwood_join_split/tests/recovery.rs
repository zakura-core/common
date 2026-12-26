//! The interface that wallets and validators use, on notes of a small rehashed tree.

use std::{format, sync::OnceLock, vec, vec::Vec};

use rand::{SeedableRng, rngs::StdRng};

use super::{
    super::{
        BonsaiJoinSplitKey, Instance,
        recovery::{
            SpendingKeyJoinSplitInput, SpendingKeyJoinSplitKey, SpendingKeyJoinSplitProof,
            SpendingKeyJoinSplitStatement, SpendingKeyJoinSplitWitness,
            SpendingKeyJoinSplitWitnessError,
        },
        tree::{
            DEPTH, DIGEST_BYTES, LegacyLeaf, MissingLeftSibling, RecoveryAnchor, RecoveryPath,
            RecoveryTree,
        },
    },
    wallet::{SIGHASH as PAYMENT_SIGHASH, Wallet as PaymentWallet},
};
use crate::{
    Address, Note, NoteVersion, Proof,
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Nullifier, Rho},
    value::{MAX_NOTE_VALUE, NoteValue},
};

const SIGHASH: [u8; 32] = [7; 32];
/// The values of the notes in the pool, all of which the wallet owns.
const POOL: [u64; 3] = [4, 9, 5];

/// The key, compiled once per test process.
fn key() -> &'static SpendingKeyJoinSplitKey<2> {
    static KEY: OnceLock<SpendingKeyJoinSplitKey<2>> = OnceLock::new();
    KEY.get_or_init(|| SpendingKeyJoinSplitKey::new().unwrap())
}

fn rng() -> StdRng {
    StdRng::from_seed([3; 32])
}

fn address(sk: &SpendingKey, scope: Scope) -> Address {
    FullViewingKey::from(sk).address(Diversifier::from_bytes([1; 11]), scope)
}

/// The input of a note that is alone in its tree.
fn without_siblings(note: Note) -> SpendingKeyJoinSplitInput {
    let path = RecoveryPath::new(0, LegacyLeaf::from(&note), [None; DEPTH]).unwrap();
    SpendingKeyJoinSplitInput::new(note, path)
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

    fn input(&self, position: usize) -> SpendingKeyJoinSplitInput {
        SpendingKeyJoinSplitInput::new(self.notes[position], self.path(position))
    }

    fn path(&self, position: usize) -> RecoveryPath {
        let leaf = LegacyLeaf::from(&self.notes[position]);
        self.tree.path(position as u32, leaf).unwrap()
    }

    fn filler(&self, rng: &mut StdRng) -> SpendingKeyJoinSplitInput {
        SpendingKeyJoinSplitInput::dummy(&FullViewingKey::from(&self.sk), rng)
    }

    /// Moves the notes at positions 1 and 2, worth 14, to notes worth `outputs`.
    fn spend(
        &self,
        outputs: [u64; 2],
    ) -> Result<SpendingKeyJoinSplitWitness<2>, SpendingKeyJoinSplitWitnessError> {
        self.spend_inputs([self.input(1), self.input(2)], outputs)
    }

    fn spend_inputs<const N: usize>(
        &self,
        inputs: [SpendingKeyJoinSplitInput; N],
        outputs: [u64; N],
    ) -> Result<SpendingKeyJoinSplitWitness<N>, SpendingKeyJoinSplitWitnessError> {
        let outputs = core::array::from_fn(|index| {
            (self.recipient(index), NoteValue::from_raw(outputs[index]))
        });
        SpendingKeyJoinSplitWitness::new(self.sk, self.tree.anchor(), inputs, outputs, rng())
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
    assert_eq!(statement.value_balance, 1);

    // The validator has only the encodings.
    let proof = key().prove(&witness, &SIGHASH).unwrap();
    let proof = SpendingKeyJoinSplitProof::from_bytes(proof.as_bytes().to_vec());
    let statement = SpendingKeyJoinSplitStatement {
        anchor: RecoveryAnchor::from_bytes(statement.anchor.to_bytes()),
        ..statement
    };
    assert!(key().verify(&statement, &SIGHASH, &proof));

    let rejects = |change: fn(&mut SpendingKeyJoinSplitStatement<2>)| {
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
    rejects(|statement| statement.value_balance = 2);
    rejects(|statement| statement.value_balance = -1);

    for byte in 0..SIGHASH.len() {
        let mut other_sighash = SIGHASH;
        other_sighash[byte] ^= 1;
        assert!(!key().verify(&statement, &other_sighash, &proof));
    }

    let bytes = proof.as_bytes();
    let truncated = SpendingKeyJoinSplitProof::from_bytes(bytes[..bytes.len() - 1].to_vec());
    assert!(!key().verify(&statement, &SIGHASH, &truncated));
    assert!(!key().verify(
        &statement,
        &SIGHASH,
        &SpendingKeyJoinSplitProof::from_bytes(vec![])
    ));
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
    let mut rng = rng();

    // The filler can take either slot. The anchor is still that of the note with value.
    let witness = wallet
        .spend_inputs([wallet.input(0), wallet.filler(&mut rng)], [4, 3])
        .unwrap();
    assert_eq!(witness.statement().anchor, wallet.tree.anchor());
    let witness = wallet
        .spend_inputs([wallet.filler(&mut rng), wallet.input(0)], [4, 3])
        .unwrap();
    assert_eq!(witness.statement().anchor, wallet.tree.anchor());

    // The outputs are worth more than the inputs, so value enters the pool.
    assert_eq!(witness.statement().value_balance, -3);
    let proof = key().prove(&witness, &SIGHASH).unwrap();
    assert!(key().verify(witness.statement(), &SIGHASH, &proof));
}

#[test]
fn five_inputs_recover_three_notes_and_two_new_fillers() {
    let wallet = Wallet::new();
    let mut rng = rng();
    let inputs = [
        wallet.input(0),
        wallet.filler(&mut rng),
        wallet.input(1),
        wallet.filler(&mut rng),
        wallet.input(2),
    ];
    // This fails if the fillers have the same nullifier.
    let witness = wallet.spend_inputs(inputs, [8, 0, 6, 0, 3]).unwrap();
    assert_eq!(witness.statement().value_balance, 1);

    let key = SpendingKeyJoinSplitKey::<5>::new().unwrap();
    let proof = key.prove(&witness, &SIGHASH).unwrap();
    assert!(key.verify(witness.statement(), &SIGHASH, &proof));
    let mut swapped = witness.statement().clone();
    swapped.nullifiers.swap(1, 3);
    assert!(!key.verify(&swapped, &SIGHASH, &proof));
}

/// The public values of the two statements have the same form, so only the keys tell their
/// proofs apart.
#[test]
fn a_recovery_and_a_payment_refuse_the_proofs_of_each_other() {
    let payment_key = BonsaiJoinSplitKey::<2>::new().unwrap();

    let recovery = Wallet::new().spend([7, 6]).unwrap();
    let statement = recovery.statement();
    let proof = key().prove(&recovery, &SIGHASH).unwrap();
    assert!(key().verify(statement, &SIGHASH, &proof));
    let instance = Instance::from_parts(
        statement.anchor,
        statement.nullifiers,
        statement.commitments,
        SIGHASH,
        statement.value_balance,
    );
    assert!(!payment_key.verify(&instance, &Proof::new(proof.as_bytes().to_vec())));

    let (mut wallet, authorization) = PaymentWallet::with_bonsai_key();
    let payment = wallet.witness::<2, 2>();
    let proof = payment_key
        .prove(&authorization, &payment, PAYMENT_SIGHASH)
        .unwrap();
    let instance = payment.instance(PAYMENT_SIGHASH);
    assert!(payment_key.verify(&instance, &proof));
    let statement = SpendingKeyJoinSplitStatement {
        anchor: instance.anchor,
        nullifiers: payment.nullifiers(),
        commitments: payment.commitments(),
        value_balance: payment.value_balance(),
    };
    let proof = SpendingKeyJoinSplitProof::from_bytes(proof.as_ref().to_vec());
    assert!(!key().verify(&statement, &PAYMENT_SIGHASH, &proof));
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
        let path = RecoveryPath::new(position, LegacyLeaf::from(&note), siblings).unwrap();
        let anchor = path.root();
        let outputs = [4, 0].map(|value| (wallet.recipient(0), NoteValue::from_raw(value)));
        let inputs = [
            SpendingKeyJoinSplitInput::new(note, path),
            wallet.filler(&mut rng()),
        ];
        let witness =
            SpendingKeyJoinSplitWitness::new(wallet.sk, anchor, inputs, outputs, rng()).unwrap();
        let proof = key().prove(&witness, &SIGHASH).unwrap();
        assert!(key().verify(witness.statement(), &SIGHASH, &proof));
        anchor
    });
    assert_ne!(roots[0], roots[1]);
}

#[test]
fn a_path_needs_every_sibling_on_the_left() {
    let leaf = LegacyLeaf::from(&Wallet::new().notes[0]);
    for level in 0..DEPTH {
        let mut siblings = [Some([9; DIGEST_BYTES]); DEPTH];
        siblings[level] = None;
        let on_the_right = 1 << level;
        assert_eq!(
            RecoveryPath::new(on_the_right, leaf, siblings).unwrap_err(),
            MissingLeftSibling
        );
        assert!(RecoveryPath::new(!on_the_right, leaf, siblings).is_ok());
    }
}

#[test]
fn a_path_leads_to_the_anchor_only_from_its_own_position() {
    let wallet = Wallet::new();
    for (index, note) in wallet.notes.iter().enumerate() {
        let (leaf, siblings) = (LegacyLeaf::from(note), wallet.path(index).siblings);
        // Every position in the tree, and the same place in the tree's other half.
        for position in [0, 1, 2, 3, index as u32 | 1 << 31] {
            let path = RecoveryPath::new(position, leaf, siblings);
            let leads_to_anchor = path.is_ok_and(|path| path.root() == wallet.tree.anchor());
            assert_eq!(leads_to_anchor, position == index as u32);
        }
    }
}

#[test]
fn a_wallet_cannot_build_a_witness_that_would_not_prove() {
    let wallet = Wallet::new();
    let error = |inputs, outputs| wallet.spend_inputs(inputs, outputs).unwrap_err();

    // The root recomputed from another position is not the anchor.
    let path = wallet.path(2);
    assert_eq!(path.root(), wallet.tree.anchor());
    let leaf = LegacyLeaf::from(&wallet.notes[2]);
    let moved = RecoveryPath::new(0, leaf, path.siblings).unwrap();
    assert_ne!(moved.root(), wallet.tree.anchor());
    let moved = SpendingKeyJoinSplitInput::new(wallet.notes[2], moved);
    assert_eq!(
        error([wallet.input(1), moved], [7, 6]),
        SpendingKeyJoinSplitWitnessError::WrongAnchor(1)
    );

    // The path of another note leads to the anchor, but not from this one. That also holds
    // for a note without value.
    let without_value = Note::new(
        address(&wallet.sk, Scope::External),
        NoteValue::ZERO,
        wallet.notes[2].rho(),
        NoteVersion::V3,
        rng(),
    );
    for note in [wallet.notes[2], without_value] {
        let input = SpendingKeyJoinSplitInput::new(note, wallet.path(0));
        assert_eq!(
            error([wallet.input(1), input], [7, 6]),
            SpendingKeyJoinSplitWitnessError::WrongAnchor(1)
        );
    }

    assert_eq!(
        error([wallet.input(1), wallet.input(1)], [7, 6]),
        SpendingKeyJoinSplitWitnessError::RepeatedInput(1)
    );
    // The repeated input need not follow the one that it repeats.
    assert_eq!(
        wallet
            .spend_inputs(
                [0, 1, 0, 2, 1].map(|position| wallet.input(position)),
                [0; 5]
            )
            .unwrap_err(),
        SpendingKeyJoinSplitWitnessError::RepeatedInput(2)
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
        SpendingKeyJoinSplitWitnessError::NotIronwood(0)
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
        SpendingKeyJoinSplitWitnessError::NotOwned(1)
    );

    assert_eq!(
        wallet.spend([u64::MAX, 0]).unwrap_err(),
        SpendingKeyJoinSplitWitnessError::ValueBalance
    );
}

#[test]
fn a_repeated_input_consumes_no_output_randomness() {
    let wallet = Wallet::new();
    let mut actual = rng();
    let inputs = [wallet.input(0), wallet.input(0)];
    let outputs = [(wallet.recipient(0), NoteValue::ZERO); 2];
    let result = SpendingKeyJoinSplitWitness::new(
        wallet.sk,
        wallet.tree.anchor(),
        inputs,
        outputs,
        &mut actual,
    );
    assert_eq!(
        result.unwrap_err(),
        SpendingKeyJoinSplitWitnessError::RepeatedInput(1)
    );
    assert_eq!(actual, rng());
}

#[test]
fn only_the_total_value_balance_has_to_fit() {
    const MAX: u64 = MAX_NOTE_VALUE;
    let wallet = Wallet::with_pool(&[MAX, MAX, 0, 0, 0]);
    let inputs = core::array::from_fn(|position| wallet.input(position));
    let witness = wallet.spend_inputs(inputs, [0, 0, MAX, MAX, 0]).unwrap();
    assert_eq!(witness.statement().value_balance, 0);
}

#[test]
fn debug_output_shows_nothing_secret() {
    let wallet = Wallet::new();
    assert_eq!(
        format!("{:?}", wallet.input(0)),
        "SpendingKeyJoinSplitInput { .. }"
    );
    let witness = wallet.spend([7, 6]).unwrap();
    let statement = witness.statement();
    assert_eq!(
        format!("{witness:?}"),
        format!("SpendingKeyJoinSplitWitness {{ statement: {statement:?}, .. }}")
    );
}
