//! Deterministic witnesses for the tests and the benchmark.

use alloc::string::String;
use core::fmt;

use jubjub::{ExtendedPoint, Fr, SubgroupPoint};
use rand::{SeedableRng, rngs::StdRng};
use sapling::{
    Note as SaplingNote, PaymentAddress, Rseed,
    keys::{Diversifier, ExpandedSpendingKey, FullViewingKey, OutgoingViewingKey, ViewingKey},
    note_encryption::{SaplingDomain, sapling_note_encryption},
    value::NoteValue as SaplingValue,
    zip32::ExtendedSpendingKey,
};
use zcash_note_encryption::Domain;
use zip32::ChildIndex;

#[cfg(test)]
use crate::PreQuantumSpendLimit;
use crate::backend::ff::PrimeField;
use crate::backend::group::Curve;
use crate::{hardware_wallet::KEY_BYTES, value::ValueSum};
use hinoki::HinokiProof;

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, Pool, StaticLeaf, StaticTree},
    },
    ironwood_joinsplit::{SIGHASH_BYTES, tree::RecoveryAnchor},
};
use super::native::{AFTER_ZIP_212, BEFORE_ZIP_212, DIVERSIFIER_BYTES, InputNote, SpendAuthority};
use super::{Instance, SaplingRecovery, proof::SaplingRecoveryKey};

pub(super) const FIXTURE_INPUTS: [u64; NOTES] = [9, 5];
/// The pre-quantum spend limit of the fixture, under the total of its inputs.
pub(super) const FIXTURE_LIMIT: u64 = 13;

/// The index of the child whose notes the fixture recovers.
const CHILD: u32 = 5;
const HARDENED: u32 = 1 << 31;

/// A spend authority, with the address and the nullifier deriving key of each note that
/// the fixture sends under it.
pub(super) struct Keys {
    pub(super) authority: SpendAuthority,
    pub(super) recipients: [(PaymentAddress, SubgroupPoint); NOTES],
}

/// An address of a viewing key, with its nullifier deriving key.
pub(super) fn recipient(vk: &ViewingKey) -> (PaymentAddress, SubgroupPoint) {
    // The statement takes any diversifier that hashes to a point.
    let address = (0..)
        .find_map(|byte| vk.to_payment_address(Diversifier([byte; DIVERSIFIER_BYTES])))
        .unwrap();
    (address, vk.nk.0)
}

/// The parent's extended spending key of [`child_keys`].
pub(super) fn parent() -> ExtendedSpendingKey {
    ExtendedSpendingKey::master(&[7; KEY_BYTES])
}

/// The keys of a hardened child of [`parent`], with its external and its internal
/// address. The two share `ask`, and differ in `nk`.
pub(super) fn child_keys() -> Keys {
    let parent = parent();
    let bytes = parent.to_bytes();
    let part = |start: usize| -> [u8; KEY_BYTES] {
        bytes[start..start + KEY_BYTES].try_into().expect("a part")
    };
    let child = parent.derive_child(ChildIndex::hardened(CHILD));
    Keys {
        authority: SpendAuthority::Zip32 {
            chain_code: part(9),
            ask: Fr::from_repr(part(41)).unwrap(),
            nsk: Fr::from_repr(part(73)).unwrap(),
            ovk: part(105),
            dk: part(137),
            index: HARDENED | CHILD,
        },
        recipients: [child.derive_internal(), child]
            .map(|key| recipient(&key.to_diversifiable_full_viewing_key().fvk().vk)),
    }
}

/// The keys of a spending key that ZIP 32 did not derive, with one address.
pub(super) fn spending_key_keys() -> Keys {
    let sk = [3; KEY_BYTES];
    let expsk = ExpandedSpendingKey::from_spending_key(&sk);
    let vk = FullViewingKey::from_expanded_spending_key(&expsk).vk;
    Keys {
        authority: SpendAuthority::SpendingKey(sk),
        recipients: [recipient(&vk); NOTES],
    }
}

/// A Sapling note of the fixture, and what the static tree keeps of it.
pub(super) struct Sent {
    pub(super) note: SaplingNote,
    pub(super) leaf: StaticLeaf,
    /// The key that derives the nullifier of the note.
    pub(super) nk: SubgroupPoint,
}

/// Send `value` to `recipient` as Sapling does.
fn send((address, nk): (PaymentAddress, SubgroupPoint), value: u64, rseed: Rseed) -> Sent {
    let note = SaplingNote::from_parts(address, SaplingValue::from_raw(value), rseed);
    // A note from before ZIP 212 has a random ephemeral key.
    let mut rng = StdRng::seed_from_u64(value);
    let ovk = OutgoingViewingKey([0; KEY_BYTES]);
    let encryption = sapling_note_encryption(Some(ovk), note.clone(), [0; 512], &mut rng);
    let ciphertext = encryption.encrypt_note_plaintext();
    let leaf = StaticLeaf {
        cmx: note.cmu().to_bytes(),
        rho: None,
        epk: SaplingDomain::epk_bytes(encryption.epk()).0,
        ciphertext: ciphertext[..CIPHERTEXT_BYTES].try_into().unwrap(),
    };
    Sent { note, leaf, nk }
}

/// The notes of the fixture with the given values: one from before ZIP 212, and one with a
/// derived `rcm`.
pub(super) fn sent(keys: &Keys, values: [u64; NOTES]) -> [Sent; NOTES] {
    let [first, second] = keys.recipients;
    [
        send(
            first,
            values[0],
            Rseed::BeforeZip212(Fr::from(0x21).square()),
        ),
        send(second, values[1], Rseed::AfterZip212([0x22; KEY_BYTES])),
    ]
}

/// The private inputs that spend `sent` at the leaf at `position` of `tree`.
fn input(sent: &Sent, tree: &StaticTree, position: u32) -> InputNote {
    let (lead_byte, rseed) = match sent.note.rseed() {
        Rseed::BeforeZip212(rcm) => (BEFORE_ZIP_212, rcm.to_repr()),
        Rseed::AfterZip212(rseed) => (AFTER_ZIP_212, *rseed),
    };
    // Any point whose multiple by the cofactor is the key will do.
    let eighth = Fr::from(8).invert().unwrap();
    InputNote {
        pre_nk: (ExtendedPoint::from(sent.nk) * eighth).to_affine(),
        lead_byte,
        diversifier: sent.note.recipient().diversifier().0,
        value: sent.note.value().inner(),
        rseed,
        path: tree.path(position).unwrap(),
    }
}

/// Spend two Sapling notes with the given values under the keys of a ZIP 32 child, one
/// at its internal address, from a tree with a third note before them.
pub(super) fn fixture(inputs: [u64; NOTES]) -> (SaplingRecovery, Instance) {
    fixture_with(child_keys(), inputs, |_| {}, |_| {})
}

/// A statement as [`fixture`] builds it, under `keys`. After the notes were sent,
/// `change_leaves` changes the leaves of the tree, and `change_inputs` what the prover
/// claims of the notes.
pub(super) fn fixture_with(
    keys: Keys,
    inputs: [u64; NOTES],
    change_leaves: impl FnOnce(&mut [StaticLeaf; NOTES + 1]),
    change_inputs: impl FnOnce(&mut [InputNote; NOTES]),
) -> (SaplingRecovery, Instance) {
    let notes = sent(&keys, inputs);
    let other = send(keys.recipients[0], 1, Rseed::AfterZip212([0x23; KEY_BYTES]));
    // The last leaf has no sibling, and the path of the one before it has a sibling on
    // either side.
    let mut leaves = [other.leaf, notes[0].leaf, notes[1].leaf];
    change_leaves(&mut leaves);
    let tree = StaticTree::build(Pool::Sapling, leaves.to_vec()).unwrap();
    let mut inputs: [InputNote; NOTES] =
        core::array::from_fn(|index| input(&notes[index], &tree, index as u32 + 1));
    change_inputs(&mut inputs);
    let ak = keys.authority.ak();
    let nullifiers = inputs
        .each_ref()
        .map(|input| input.open(&ak).unwrap().nullifier);
    let balance = inputs.iter().map(|input| input.value).sum::<u64>() as i64;
    let instance = Instance {
        anchor: RecoveryAnchor { root: tree.root() },
        nullifiers,
        pre_quantum_spend_limit: FIXTURE_LIMIT,
        sighash: [0x5a; SIGHASH_BYTES],
        sapling_balance: ValueSum::from_raw(balance),
    };
    let circuit =
        SaplingRecovery::new(keys.authority, inputs).expect("the statement holds for the inputs");
    (circuit, instance)
}

/// A two-input spend from Sapling and its compiled key.
pub struct SaplingRecoveryBenchmarkFixture {
    circuit: SaplingRecovery,
    instance: Instance,
    key: SaplingRecoveryKey,
}

impl fmt::Debug for SaplingRecoveryBenchmarkFixture {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SaplingRecoveryBenchmarkFixture")
            .finish_non_exhaustive()
    }
}

impl SaplingRecoveryBenchmarkFixture {
    /// Prepare the compiled key and the witness.
    pub fn build() -> Self {
        let (circuit, instance) = fixture(FIXTURE_INPUTS);
        let key = SaplingRecoveryKey::from_circuit(&circuit).expect("compile SaplingRecovery");
        Self {
            circuit,
            instance,
            key,
        }
    }

    /// Arithmetic opening columns and total columns in the commitment grid.
    pub fn opening_columns(&self) -> (usize, usize) {
        self.key.key.opening_columns()
    }

    /// Size of the masked commitment domain in packed words.
    pub fn packed_words(&self) -> usize {
        self.key.key.packed_words()
    }

    /// Synthesize the witness and generate a proof.
    pub fn prove(&self) -> Result<HinokiProof, String> {
        self.key.prove(&self.circuit, &self.instance)
    }

    /// Decode a proof and verify it against the public inputs.
    pub fn decode_and_verify(&self, bytes: &[u8]) -> bool {
        self.key
            .decode_and_verify(&self.instance.to_halo2_instance(), bytes)
    }
}

/// What a wallet passes to recover the notes of [`sent`] with the given values: the root
/// of their tree, and each note under its scope with its leaf and its path.
#[cfg(test)]
fn wallet_inputs(
    values: [u64; NOTES],
) -> (
    [u8; 32],
    [(SaplingNote, zip32::Scope, crate::circuit::ClosedPoolPath); NOTES],
) {
    let sent = sent(&child_keys(), values);
    let tree = StaticTree::build(Pool::Sapling, sent.each_ref().map(|s| s.leaf).to_vec()).unwrap();
    let notes = sent.map(|s| s.note);
    let scopes = [zip32::Scope::Internal, zip32::Scope::External];
    let inputs = core::array::from_fn(|i| {
        let path = tree.path(i as u32).unwrap();
        (
            // SQLite reconstructs both plaintext versions from rcm.
            SaplingNote::from_parts(
                notes[i].recipient(),
                notes[i].value(),
                Rseed::BeforeZip212(notes[i].rcm()),
            ),
            scopes[i],
            crate::circuit::ClosedPoolPath {
                position: path.position,
                siblings: path.siblings,
                epk: path.leaf.epk,
                ciphertext: path.leaf.ciphertext,
            },
        )
    });
    (tree.root(), inputs)
}

#[test]
fn wallet_refuses_notes_it_cannot_recover() {
    use super::super::gadget::static_tree::DEPTH;
    use crate::circuit::SaplingRecoveryWitness;
    let (root, inputs) = wallet_inputs(FIXTURE_INPUTS);
    let prepared = |account, root, inputs| {
        SaplingRecoveryWitness::new(&parent(), account, root, inputs).is_some()
    };
    assert!(prepared(CHILD, root, inputs.clone()));

    // Another account of the parent, and an index whose hardened bit is already set.
    assert!(!prepared(CHILD + 1, root, inputs.clone()));
    assert!(!prepared(HARDENED | CHILD, root, inputs.clone()));
    // A root that the paths do not lead to.
    let mut other = root;
    other[0] ^= 1;
    assert!(!prepared(CHILD, other, inputs.clone()));

    let [first, second] = inputs;
    // The same note twice.
    assert!(!prepared(CHILD, root, [first.clone(), first.clone()]));
    // A note under the other scope of its account.
    let (note, _, path) = first.clone();
    let external = (note, zip32::Scope::External, path);
    assert!(!prepared(CHILD, root, [external, second.clone()]));
    // A stored note that is worth more than the one on the chain.
    let (note, scope, path) = first.clone();
    let richer = SaplingNote::from_parts(
        note.recipient(),
        SaplingValue::from_raw(note.value().inner() + 1),
        Rseed::BeforeZip212(note.rcm()),
    );
    assert!(!prepared(
        CHILD,
        root,
        [(richer, scope, path), second.clone()]
    ));
    // A position past the last leaf that the tree can hold.
    let (note, scope, mut path) = first;
    path.position = 1 << DEPTH;
    assert!(!prepared(CHILD, root, [(note, scope, path), second]));
    // A stored note without value. Only the filler that the wallet makes for a single
    // funded note has none.
    let (root, inputs) = wallet_inputs([FIXTURE_INPUTS[0], 0]);
    assert!(!prepared(CHILD, root, inputs));
}

#[test]
fn wallet_recovers_a_single_funded_note() {
    use crate::circuit::{SaplingRecoveryKey, SaplingRecoveryWitness};
    let (root, [input, _]) = wallet_inputs(FIXTURE_INPUTS);
    let mut rng = StdRng::seed_from_u64(1);
    let single = |root, input, rng: &mut StdRng| {
        SaplingRecoveryWitness::single(&parent(), CHILD, root, input, rng)
    };
    let witness = single(root, input.clone(), &mut rng).unwrap();
    let effects = witness.effects();
    let both = SaplingRecoveryWitness::new(&parent(), CHILD, root, wallet_inputs(FIXTURE_INPUTS).1);
    let nullifier = both.unwrap().effects().nullifiers[0];
    assert_eq!(effects.balance, FIXTURE_INPUTS[0] as i64);
    assert_eq!(effects.nullifiers[0], nullifier);

    let key = SaplingRecoveryKey::compile().unwrap();
    let proof = key.prove(&witness, limit(0), [7; 32]).unwrap();
    assert!(key.verify(effects, limit(0), [7; 32], &proof));
    assert!(!key.verify(effects, limit(0), [8; 32], &proof));
    // The filler adds nothing to the withdrawal, and what it reveals is bound too.
    let mut changed = effects;
    changed.balance += 1;
    assert!(!key.verify(changed, limit(0), [7; 32], &proof));
    changed = effects;
    changed.nullifiers[1][0] ^= 1;
    assert!(!key.verify(changed, limit(0), [7; 32], &proof));

    // Another witness for the same note has another filler, so the two transfers do not
    // publish the same value in its place.
    let again = single(root, input.clone(), &mut rng).unwrap();
    assert_eq!(again.effects().nullifiers[0], nullifier);
    assert_ne!(again.effects().nullifiers[1], effects.nullifiers[1]);

    // The funded note is checked as each of two is.
    let mut other = root;
    other[0] ^= 1;
    assert!(single(other, input, &mut rng).is_none());
    let (root, [_, empty]) = wallet_inputs([FIXTURE_INPUTS[0], 0]);
    assert!(single(root, empty, &mut rng).is_none());
}

#[test]
fn wallet_proof_binds_funded_notes_and_transaction() {
    use super::super::closed::assert_proof_binds;
    use crate::circuit::{SaplingRecoveryKey, SaplingRecoveryWitness};
    let (root, inputs) = wallet_inputs(FIXTURE_INPUTS);
    let witness = SaplingRecoveryWitness::new(&parent(), CHILD, root, inputs).unwrap();
    let effects = witness.effects();
    assert_eq!(effects.balance, 14);
    let key = SaplingRecoveryKey::compile().unwrap();
    let proof = key.prove(&witness, limit(FIXTURE_LIMIT), [7; 32]).unwrap();
    assert_proof_binds(effects, [7; 32], |effects, sighash| {
        key.verify(effects, limit(FIXTURE_LIMIT), sighash, &proof)
    });
    let mut changed = effects;
    changed.nullifiers[1] = effects.nullifiers[0];
    assert!(!key.verify(changed, limit(FIXTURE_LIMIT), [7; 32], &proof));
}

/// The public type of a limit of `zatoshis`.
#[cfg(test)]
fn limit(zatoshis: u64) -> PreQuantumSpendLimit {
    PreQuantumSpendLimit::from_zatoshis(zatoshis).unwrap()
}

#[test]
fn a_limit_is_below_the_sign_bit_of_a_balance() {
    let largest = i64::MAX as u64;
    assert_eq!(limit(largest).zatoshis(), largest);
    assert!(PreQuantumSpendLimit::from_zatoshis(largest + 1).is_none());
}

#[test]
fn wallet_recovers_with_an_exported_key_up_to_the_limit() {
    use crate::circuit::{SaplingRecoveryKey, SaplingRecoveryWitness};
    let (root, inputs) = wallet_inputs(FIXTURE_INPUTS);
    let exported = |account| {
        let key = parent().derive_child(ChildIndex::hardened(account));
        ExtendedSpendingKey::from_bytes(&key.to_bytes()).unwrap()
    };
    let anchor = RecoveryAnchor::from_bytes(root);
    let new =
        |account| SaplingRecoveryWitness::new_exported(&exported(account), anchor, inputs.clone());
    assert!(new(CHILD + 1).is_none());
    let both = new(CHILD).unwrap();
    let derived = SaplingRecoveryWitness::new(&parent(), CHILD, root, inputs.clone()).unwrap();
    assert_eq!(both.effects(), derived.effects());
    let rng = StdRng::seed_from_u64(1);
    let single =
        SaplingRecoveryWitness::single_exported(&exported(CHILD), anchor, inputs[0].clone(), rng);

    let key = SaplingRecoveryKey::compile().unwrap();
    for witness in [both, single.unwrap()] {
        let effects = witness.effects();
        let balance = effects.balance as u64;
        let refused = key
            .prove(&witness, limit(balance - 1), [7; 32])
            .unwrap_err();
        assert!(refused.contains("over the pre-quantum spend limit"));
        let proof = key.prove(&witness, limit(balance), [7; 32]).unwrap();
        assert!(key.verify(effects, limit(balance), [7; 32], &proof));
        for other in [0, balance - 1, balance + 1] {
            assert!(!key.verify(effects, limit(other), [7; 32], &proof));
        }
    }
}
