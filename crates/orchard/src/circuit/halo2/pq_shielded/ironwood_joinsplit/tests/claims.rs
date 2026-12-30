//! Construct the private inputs and public claim for a generated JoinSplit.
use super::super::{
    Fp, InputNote, LegacyLeaf, OneTimeKey, OutputNote, RecoveryAnchor, RecoveryPath, RecoveryTree,
    commitment_row,
};
use super::mutations::turn;
use crate::pq_shielded::testing::{
    generators::joinsplit::{Edit, Shape},
    mutations::mixed_key,
};
use crate::{
    Note, NoteVersion,
    backend::{ff::Field, group::Curve, halo2_proofs::circuit::Value},
    hardware_wallet::one_time_viewing_key,
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Nullifier, RandomSeed, Rho},
    value::NoteValue,
};
use alloc::vec::Vec;
use rand::{SeedableRng, rngs::StdRng};

/// A JoinSplit with its private inputs.
pub(in super::super::super) struct Claim<const N: usize, const M: usize> {
    /// The keys that the circuit receives. The notes are at addresses of `Self::new`'s.
    pub(in super::super::super) fvk: FullViewingKey,
    /// The one-time key that the circuit receives.
    pub(in super::super::super) one_time: OneTimeKey,
    pub(in super::super::super) notes: ([InputNote; N], [OutputNote; M]),
    pub(in super::super::super) anchor: RecoveryAnchor,
    /// The viewing key that each input says its address is under.
    pub(in super::super::super) scopes: [Scope; N],
    /// The paths that the binary circuit is given.
    pub(in super::super::super) paths: [RecoveryPath; N],
}

impl<const N: usize, const M: usize> Claim<N, M> {
    /// A JoinSplit of `shape` under `fvk`, with `edit` applied.
    pub(in super::super::super) fn new(fvk: &FullViewingKey, shape: &Shape, edit: Edit) -> Self {
        let mut rng = StdRng::seed_from_u64(shape.seed);
        let other = FullViewingKey::from(&SpendingKey::random(&mut rng));
        let at = |index: usize, wanted: usize| index == wanted % N;

        let mut spent: [(Note, Scope); N] = core::array::from_fn(|index| {
            let scope = [Scope::External, Scope::Internal][(shape.seed as usize + index) % 2];
            let owner = if matches!(edit, Edit::InputOwner(i) if at(index, i)) {
                &other
            } else {
                fvk
            };
            let diversifier = Diversifier::from_bytes([index as u8; 11]);
            let recipient = match (scope, &shape.one_time) {
                (Scope::Internal, Some(suffix)) => one_time_viewing_key(owner, suffix)
                    .expect("a one-time key")
                    .address(diversifier, Scope::External),
                _ => owner.address(diversifier, scope),
            };
            let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            let value = NoteValue::from_raw(shape.inputs[index]);
            (
                Note::new(recipient, value, rho, NoteVersion::V3, &mut rng),
                scope,
            )
        });
        if edit == Edit::SameNote {
            spent[N - 1] = spent[0];
        }

        // Another wallet's note is first in the tree, and every note with a value follows.
        let (_, _, stranger) = Note::dummy(&mut rng, None, NoteVersion::V3);
        let leaves = core::iter::once(&stranger).chain(spent.iter().map(|(note, _)| note));
        let tree = RecoveryTree::build(leaves.map(LegacyLeaf::from)).expect("a tree of notes");
        let anchor = tree.anchor();
        let mut circuit_paths: [RecoveryPath; N] = core::array::from_fn(|index| {
            let leaf = LegacyLeaf::from(&spent[index].0);
            if spent[index].0.value() == NoteValue::ZERO {
                RecoveryPath::dummy(leaf)
            } else {
                (tree.path(index as u32 + 1, leaf)).expect("the path of a leaf")
            }
        });

        for (index, (note, scope)) in spent.iter_mut().enumerate() {
            let parts = (note.value(), note.rho(), *note.rseed());
            let (value, rho, rseed) = match edit {
                Edit::InputValue(i) if at(index, i) => {
                    (NoteValue::from_raw(parts.0.inner() ^ 1), parts.1, parts.2)
                }
                Edit::InputRho(i) if at(index, i) => {
                    let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
                    (parts.0, rho, parts.2)
                }
                Edit::InputSeed(i) if at(index, i) => {
                    let mut rseed = *parts.2.as_bytes();
                    rseed[0] ^= 1;
                    let rseed = RandomSeed::from_bytes(rseed, &parts.1).expect("a seed");
                    (parts.0, parts.1, rseed)
                }
                _ => parts,
            };
            *note = Note::from_parts(note.recipient(), value, rho, rseed, NoteVersion::V3)
                .expect("a note");
            if matches!(edit, Edit::InputScope(i) if at(index, i)) {
                *scope = match scope {
                    Scope::External => Scope::Internal,
                    Scope::Internal => Scope::External,
                };
            }
            circuit_paths[index].leaf = LegacyLeaf::from(&*note).encoded();
        }

        let mut paths = circuit_paths.clone();
        match edit {
            Edit::Position(i, bit) | Edit::ForgedPosition(i, bit) => {
                turn(&mut paths[i % N], bit);
            }
            Edit::Sibling(i, level) | Edit::ForgedSibling(i, level) => {
                let sibling = &mut paths[i % N].siblings[level];
                let mut changed = sibling.unwrap_or_default();
                changed[0] ^= 1;
                *sibling = Some(changed);
            }
            _ => {}
        }
        // A circuit does not compare the root of an input without a value with the anchor,
        // so there is nothing to forge.
        let forges = |i: usize| spent[i % N].0.value() != NoteValue::ZERO;
        if !matches!(edit, Edit::ForgedPosition(i, _) | Edit::ForgedSibling(i, _) if forges(i)) {
            circuit_paths = paths.clone();
        }

        let recipient = other.address(Diversifier::from_bytes([7; 11]), Scope::External);
        let outputs = core::array::from_fn(|index| {
            // What the input reveals under the keys that the circuit receives, which `Key`
            // changes below. The circuit then takes another `rho` for the output.
            let mut rho =
                Rho::from_nf_old(spent[index].0.nullifier(&edited_key(fvk, &other, edit)));
            if matches!(edit, Edit::OutputRho(i) if index == i % M) {
                rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            }
            let value = NoteValue::from_raw(shape.outputs[index]);
            OutputNote::known(&Note::new(recipient, value, rho, NoteVersion::V3, &mut rng))
        });
        let scopes = spent.each_ref().map(|(_, scope)| *scope);
        let mut circuit_paths = circuit_paths.into_iter();
        let inputs = spent.map(|(note, scope)| InputNote {
            note: Value::known(note),
            g_d: Value::known(note.recipient().g_d().to_affine()),
            path: circuit_paths.next(),
            scope: Value::known(scope),
        });
        let mut one_time = shape.one_time;
        match edit {
            Edit::SecondKey => one_time = one_time.is_none().then_some([0; _]),
            Edit::OneTimeKey(byte) => {
                if let Some(suffix) = &mut one_time {
                    suffix[byte] ^= 1;
                }
            }
            _ => {}
        }
        Self {
            fvk: edited_key(fvk, &other, edit),
            one_time,
            notes: (inputs, outputs),
            anchor,
            scopes,
            paths,
        }
    }

    /// The public inputs of the JoinSplit before they follow the witness: the anchor, and
    /// zeros.
    pub(in super::super::super) fn instance(&self, sighash: &[Fp]) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.resize(commitment_row(N) + M, Fp::ZERO);
        alloc::vec![primary, sighash.to_vec(), alloc::vec![Fp::ZERO]]
    }
}

fn edited_key(fvk: &FullViewingKey, other: &FullViewingKey, edit: Edit) -> FullViewingKey {
    match edit {
        Edit::Key(part) => mixed_key(fvk, other, part),
        _ => fvk.clone(),
    }
}
