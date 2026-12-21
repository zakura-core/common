use std::{
    sync::OnceLock,
    time::{Duration, Instant},
};

use zpq_blake2_160::{KeyMode, v2::SigningKey};

use super::{super::PINNED_NOTES, *};
use crate::{
    Note, NoteVersion,
    keys::{Scope, SpendingKey},
    value::NoteValue,
};

/// Compile each statement of the pinned size once for every test.
fn validity_key() -> &'static ValidityKey {
    static KEY: OnceLock<ValidityKey> = OnceLock::new();
    KEY.get_or_init(|| ValidityKey::new(PINNED_NOTES).expect("compile validity"))
}

fn payment_key() -> &'static PaymentKey {
    static KEY: OnceLock<PaymentKey> = OnceLock::new();
    KEY.get_or_init(|| PaymentKey::new(BONSAI_V2, PINNED_NOTES).expect("compile payment"))
}

/// Deterministic test bytes.
fn bytes(seed: u8) -> [u8; 32] {
    *blake2b_simd::Params::new()
        .hash_length(32)
        .hash(&[seed])
        .as_array()
        .first_chunk()
        .unwrap()
}

/// A wallet: its spending key, its Bonsai key and its key commitment.
struct Wallet {
    fvk: FullViewingKey,
    bonsai: SigningKey,
    public_key: Vec<u8>,
    trapdoor: KeyCommitmentTrapdoor,
    commitment: KeyCommitment,
}

impl Wallet {
    fn new(seed: u8) -> Self {
        let sk = SpendingKey::from_bytes(bytes(seed)).unwrap();
        let fvk = FullViewingKey::from(&sk);
        let mut secret = [seed; 36];
        let bonsai = SigningKey::from_seed(KeyMode::Regular, &mut secret, [seed; 18]);
        let public_key = bonsai.public_key().to_vec();
        let trapdoor = KeyCommitmentTrapdoor::from_bytes(bytes(seed.wrapping_add(100)));
        let extra = BONSAI_V2.key_digest(&public_key);
        let commitment = KeyCommitment::derive(&fvk, &extra, &trapdoor);
        Self {
            fvk,
            bonsai,
            public_key,
            trapdoor,
            commitment,
        }
    }

    /// A note of `value` to this wallet, with fresh `rho` and `rseed` from `seed`.
    fn note(&self, value: u64, scope: Scope, seed: u8) -> Note {
        let (note, _) = JoinSplitWitness::dummy_input(&self.fvk, bytes(seed), bytes(seed ^ 0xff))
            .expect("a valid note");
        Note::from_parts(
            self.fvk.address_at(3u32, scope),
            NoteValue::from_raw(value),
            note.rho(),
            *note.rseed(),
            NoteVersion::V3,
        )
        .unwrap()
    }

    fn sign(&self, sighash: &[u8; 32]) -> PaymentAuthorization {
        PaymentAuthorization {
            public_key: self.public_key.clone(),
            signature: self
                .bonsai
                .sign(sighash, BONSAI_V2.context)
                .unwrap()
                .to_vec(),
        }
    }
}

/// The value of Alice's first note. Each later note is worth one more.
const FIRST_VALUE: u64 = 9;
/// The fee of a payment, which Bob's output leaves out.
const FEE: u64 = 1;

/// A tree with notes of `alice`, then Alice's and Bob's registrations.
struct Chain {
    alice: Wallet,
    bob: Wallet,
    notes: Vec<Note>,
    tree: HardwareTree,
}

impl Chain {
    /// A chain where Alice has `notes` notes, under the external and internal
    /// scopes in turn.
    fn new(notes: usize) -> Self {
        let alice = Wallet::new(1);
        let bob = Wallet::new(2);
        let notes: Vec<_> = (0..notes)
            .map(|index| {
                let value = FIRST_VALUE + index as u64;
                let scope = [Scope::External, Scope::Internal][index % 2];
                alice.note(value, scope, 3 + index as u8)
            })
            .collect();
        let mut tree = HardwareTree::default();
        for note in &notes {
            tree.append(note_leaf(note));
        }
        tree.append(registration_leaf(&alice.commitment));
        tree.append(registration_leaf(&bob.commitment));
        Self {
            alice,
            bob,
            notes,
            tree,
        }
    }

    /// Spend every note of Alice: the first, less the fee, to Bob, and the rest
    /// back to her as change.
    fn payment(&self) -> JoinSplitWitness {
        let recipient = self.bob.fvk.address_at(0u32, Scope::External);
        let change = self.alice.fvk.address_at(0u32, Scope::Internal);
        let outputs = self.notes.iter().enumerate().map(|(index, note)| {
            let (address, fee) = if index == 0 {
                (recipient, FEE)
            } else {
                (change, 0)
            };
            (address, note.value().inner() - fee, bytes(20 + index as u8))
        });
        JoinSplitWitness::new(
            self.alice.fvk.clone(),
            self.tree.root(),
            self.notes
                .iter()
                .enumerate()
                .map(|(position, note)| (*note, self.tree.path(position as u32).unwrap()))
                .collect(),
            outputs.collect(),
        )
        .unwrap()
    }
}

/// Whether the statement rejects: the prover fails, or the verifier rejects its proof.
fn rejected(proof: Result<Vec<u8>, String>, verify: impl Fn(&[u8]) -> bool) -> bool {
    match proof {
        Err(error) => {
            std::eprintln!("prover refused: {error}");
            true
        }
        Ok(proof) => {
            let accepted = verify(&proof);
            std::eprintln!("verifier accepted: {accepted}");
            !accepted
        }
    }
}

#[test]
fn leaf_contexts_differ() {
    let chain = Chain::new(PINNED_NOTES);
    let commitment = chain.alice.commitment.to_bytes();
    assert_ne!(
        registration_leaf(&chain.alice.commitment),
        note_leaf_of_bytes(&commitment)
    );
    let path = chain.tree.path(2).unwrap();
    assert_eq!(
        path.root(registration_leaf(&chain.alice.commitment)),
        chain.tree.root()
    );
    assert_ne!(
        path.root(note_leaf_of_bytes(&commitment)),
        chain.tree.root()
    );
}

#[test]
fn validity_opens_the_public_commitment() {
    let chain = Chain::new(PINNED_NOTES);
    let wallet = &chain.alice;
    let dummy = JoinSplitWitness::dummy_input(&wallet.fvk, bytes(30), bytes(31)).unwrap();
    let change = wallet.fvk.address_at(0u32, Scope::Internal);
    let witness = JoinSplitWitness::new(
        wallet.fvk.clone(),
        chain.tree.root(),
        vec![(chain.notes[0], chain.tree.path(0).unwrap()), dummy],
        vec![(change, 8, bytes(32)), (change, 0, bytes(33))],
    )
    .unwrap();
    let public = witness.public().unwrap();
    assert_eq!(public.value_balance, 1);
    let sighash = bytes(34);
    let extra = BONSAI_V2.key_digest(&wallet.public_key);
    let proof = validity_key()
        .prove(&witness, &wallet.trapdoor, &extra, &sighash)
        .unwrap();
    std::eprintln!("validity proof: {} bytes", proof.len());
    assert!(validity_key().verify(&public, &wallet.commitment, &sighash, &proof));
    assert!(!validity_key().verify(&public, &chain.bob.commitment, &sighash, &proof));
    assert!(!validity_key().verify(&public, &wallet.commitment, &bytes(35), &proof));

    // A commitment to another Bonsai key does not open to the public one.
    let other = BONSAI_V2.key_digest(&chain.bob.public_key);
    assert!(rejected(
        validity_key().prove(&witness, &wallet.trapdoor, &other, &sighash),
        |proof| validity_key().verify(&public, &wallet.commitment, &sighash, proof),
    ));
}

#[test]
fn payment_needs_a_registered_key_and_its_signature() {
    let chain = Chain::new(PINNED_NOTES);
    let wallet = &chain.alice;
    let key = payment_key();
    let witness = chain.payment();
    let public = witness.public().unwrap();
    let sighash = bytes(40);
    let registration = chain.tree.path(2).unwrap();
    let authorization = wallet.sign(&sighash);

    let proof = key
        .prove(
            &witness,
            &wallet.trapdoor,
            &registration,
            &sighash,
            &authorization,
        )
        .unwrap();
    std::eprintln!("payment proof: {} bytes", proof.len());
    assert!(key.verify(&public, &sighash, &proof));
    // The transaction changed after signing.
    assert!(!key.verify(&public, &bytes(41), &proof));
    let mut changed = public.clone();
    changed.value_balance += 1;
    assert!(!key.verify(&changed, &sighash, &proof));

    let verify = |proof: &[u8]| key.verify(&public, &sighash, proof);
    // A signature over another SigHash.
    let other = wallet.sign(&bytes(41));
    assert!(rejected(
        key.prove(&witness, &wallet.trapdoor, &registration, &sighash, &other),
        verify,
    ));
    // A key that the phone made, which no registered commitment binds.
    let phone = Wallet::new(9);
    assert!(rejected(
        key.prove(
            &witness,
            &wallet.trapdoor,
            &registration,
            &sighash,
            &phone.sign(&sighash)
        ),
        verify,
    ));
    // Bob's registration, and the leaf of a note passed off as a registration.
    for position in [3, 0] {
        assert!(rejected(
            key.prove(
                &witness,
                &wallet.trapdoor,
                &chain.tree.path(position).unwrap(),
                &sighash,
                &authorization,
            ),
            verify,
        ));
    }
}

#[test]
fn software_spends_from_the_shared_tree() {
    // Registration leaves sit in the same tree, and a software wallet still spends.
    let chain = Chain::new(PINNED_NOTES);
    let alice = SpendingKey::from_bytes(bytes(1)).unwrap();
    let key = SoftwareKey::new(PINNED_NOTES).expect("the pinned Recovery key");
    let witness = chain.payment();
    let public = witness.public().unwrap();
    let sighash = bytes(40);
    let proof = key.prove(&alice, &witness, &sighash).unwrap();
    std::eprintln!("software proof: {} bytes", proof.len());
    assert!(key.verify(&public, &sighash, &proof));
    assert!(!key.verify(&public, &bytes(41), &proof));
    let bob = SpendingKey::from_bytes(bytes(2)).unwrap();
    assert!(key.prove(&bob, &witness, &sighash).is_err());
}

/// Prove and verify a payment of Alice's `notes` notes with each statement of that
/// size, and check that its keys reject a JoinSplit of another size.
fn proves_every_statement(notes: usize) {
    let chain = Chain::new(notes);
    let alice = &chain.alice;
    let witness = chain.payment();
    let public = witness.public().unwrap();
    assert_eq!(public.nullifiers.len(), notes);
    let sighash = bytes(40);
    let registration = chain.tree.path(notes as u32).unwrap();
    let authorization = alice.sign(&sighash);
    let extra = BONSAI_V2.key_digest(&alice.public_key);
    let sk = SpendingKey::from_bytes(bytes(1)).unwrap();

    let validity = ValidityKey::new(notes).unwrap();
    let payment = PaymentKey::new(BONSAI_V2, notes).unwrap();
    let software = SoftwareKey::new(notes).unwrap();
    assert_eq!(
        [validity.notes(), payment.notes(), software.notes()],
        [notes; 3]
    );
    let proofs = [
        validity
            .prove(&witness, &alice.trapdoor, &extra, &sighash)
            .unwrap(),
        payment
            .prove(
                &witness,
                &alice.trapdoor,
                &registration,
                &sighash,
                &authorization,
            )
            .unwrap(),
        software.prove(&sk, &witness, &sighash).unwrap(),
    ];
    let verify = |public: &JoinSplitPublic| {
        [
            validity.verify(public, &alice.commitment, &sighash, &proofs[0]),
            payment.verify(public, &sighash, &proofs[1]),
            software.verify(public, &sighash, &proofs[2]),
        ]
    };
    assert_eq!(verify(&public), [true; 3]);

    // A JoinSplit of another size, whose witness and public inputs are valid.
    let size = JOINSPLIT_SIZES
        .into_iter()
        .find(|&size| size != notes)
        .unwrap();
    let other_chain = Chain::new(size);
    let other = other_chain.payment();
    assert_eq!(verify(&other.public().unwrap()), [false; 3]);
    assert!(
        validity
            .prove(&other, &alice.trapdoor, &extra, &sighash)
            .is_err()
    );
    assert!(
        payment
            .prove(
                &other,
                &alice.trapdoor,
                &other_chain.tree.path(size as u32).unwrap(),
                &sighash,
                &authorization,
            )
            .is_err()
    );
    assert!(software.prove(&sk, &other, &sighash).is_err());
}

#[test]
fn proves_one_note_joinsplits() {
    proves_every_statement(JOINSPLIT_SIZES[0]);
}

#[test]
fn proves_five_note_joinsplits() {
    proves_every_statement(JOINSPLIT_SIZES[2]);
}

#[test]
fn rejects_unsupported_sizes() {
    let unsupported = PINNED_NOTES + 1;
    assert!(!JOINSPLIT_SIZES.contains(&unsupported));
    let chain = Chain::new(unsupported);
    let fvk = &chain.alice.fvk;
    let change = fvk.address_at(0u32, Scope::Internal);
    let inputs = |count: usize| {
        (0..count)
            .map(|position| {
                (
                    chain.notes[position],
                    chain.tree.path(position as u32).unwrap(),
                )
            })
            .collect()
    };
    let outputs = |count: usize| {
        (0..count)
            .map(|index| (change, 0, bytes(50 + index as u8)))
            .collect()
    };
    // Two counts that are each a size but differ, and equal counts that are not a size.
    for (ins, outs) in [
        (JOINSPLIT_SIZES[0], PINNED_NOTES),
        (unsupported, unsupported),
    ] {
        let witness =
            JoinSplitWitness::new(fvk.clone(), chain.tree.root(), inputs(ins), outputs(outs));
        assert!(witness.is_err());
    }
    assert!(ValidityKey::new(unsupported).is_err());
    assert!(PaymentKey::new(BONSAI_V2, unsupported).is_err());
    assert!(SoftwareKey::new(unsupported).is_err());
}

/// Run `f` and return its result with the time it took.
fn timed<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let start = Instant::now();
    (f(), start.elapsed())
}

/// Print a Markdown row for each JoinSplit size and statement: the times to
/// compile its key, prove and verify, the proof's bytes, the binary commitment
/// domain and the key digest. Run it in release with `--ignored --nocapture`.
#[test]
#[ignore = "slow measurement"]
fn measure_joinsplit_sizes() {
    let row = |statement: &str, times: [Duration; 3], proof: &[u8], words: usize, digest| {
        let [compile, prove, verify] = times.map(|time| time.as_secs_f64());
        let domain = (words * u128::BITS as usize).ilog2();
        std::println!(
            "| {statement} | {compile:.1} s | {prove:.2} s | {:.0} ms | {} | 2^{domain} | {} |",
            verify * 1e3,
            proof.len(),
            hex::encode::<[u8; 32]>(digest),
        );
    };
    let sk = SpendingKey::from_bytes(bytes(1)).unwrap();
    let sighash = bytes(40);
    for notes in JOINSPLIT_SIZES {
        let chain = Chain::new(notes);
        let alice = &chain.alice;
        let witness = chain.payment();
        let public = witness.public().unwrap();
        let extra = BONSAI_V2.key_digest(&alice.public_key);
        let registration = chain.tree.path(notes as u32).unwrap();
        let authorization = alice.sign(&sighash);
        std::println!("{notes} notes");

        let (key, compile) = timed(|| ValidityKey::new(notes).unwrap());
        let (proof, prove) = timed(|| {
            let proof = key.prove(&witness, &alice.trapdoor, &extra, &sighash);
            proof.unwrap()
        });
        let (valid, verify) = timed(|| key.verify(&public, &alice.commitment, &sighash, &proof));
        assert!(valid);
        let words = key.0.key.packed_words();
        row(
            "validity",
            [compile, prove, verify],
            &proof,
            words,
            key.key_digest(),
        );

        let (key, compile) = timed(|| PaymentKey::new(BONSAI_V2, notes).unwrap());
        let (proof, prove) = timed(|| {
            let proof = key.prove(
                &witness,
                &alice.trapdoor,
                &registration,
                &sighash,
                &authorization,
            );
            proof.unwrap()
        });
        let (valid, verify) = timed(|| key.verify(&public, &sighash, &proof));
        assert!(valid);
        let words = key.key.key.packed_words();
        row(
            "payment",
            [compile, prove, verify],
            &proof,
            words,
            key.key_digest(),
        );

        let (key, compile) = timed(|| SoftwareKey::new(notes).unwrap());
        let (proof, prove) = timed(|| key.prove(&sk, &witness, &sighash).unwrap());
        let (valid, verify) = timed(|| key.verify(&public, &sighash, &proof));
        assert!(valid);
        let words = key.0.packed_words();
        row(
            "software",
            [compile, prove, verify],
            &proof,
            words,
            key.key_digest(),
        );
    }
}
