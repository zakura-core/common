//! The Orchard notes that a key switch proof spends, with what a wallet needs to prove it.

use alloc::{string::String, vec::Vec};
use core::fmt;

use rand::CryptoRng;
use zcash_note_encryption::{
    Domain, EphemeralKeyBytes, ShieldedOutput, try_compact_note_decryption,
};

use super::super::super::{
    gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, StaticLeaf, StaticPath, StaticTree},
    ironwood_join_split::{
        SIGHASH_BYTES,
        tree::{Digest, RecoveryAnchor},
    },
};
use super::{InputNote, Instance, NOTES};
use crate::{
    Note, NoteVersion,
    backend::{group::GroupEncoding, halo2_proofs::circuit::Value, pasta_curves::pallas},
    hardware_wallet::OrchardRecoveryNotes,
    keys::{Diversifier, FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, Nullifier, Rho},
    note_encryption::{CompactAction, OrchardDomain, OrchardNoteEncryption},
    value::{NoteValue, ValueSum},
};

/// The rehashed note commitment tree of the closed Orchard pool, which holds what a wallet
/// needs to decrypt each note.
#[derive(Debug)]
pub struct OrchardRecoveryTree(StaticTree);

impl OrchardRecoveryTree {
    /// Builds the tree from every action of the pool, in the order of the chain. There is
    /// none without an action, or with more than its height allows.
    pub fn build<'a>(actions: impl IntoIterator<Item = &'a CompactAction>) -> Option<Self> {
        let leaves = actions.into_iter().map(leaf).collect();
        StaticTree::build(Pool::Orchard, leaves).map(Self)
    }

    /// The root of the tree.
    pub fn anchor(&self) -> RecoveryAnchor {
        RecoveryAnchor {
            root: self.0.root(),
        }
    }

    /// The path of the note that the action at `position` made.
    pub fn path(&self, position: u32) -> Option<OrchardRecoveryPath> {
        self.0.path(position).map(OrchardRecoveryPath)
    }
}

/// The path of an Orchard note in an [`OrchardRecoveryTree`], with the note's ciphertext.
#[derive(Clone)]
pub struct OrchardRecoveryPath(pub(super) StaticPath);

/// Prints nothing of the path, which says which note of the pool the wallet holds.
impl fmt::Debug for OrchardRecoveryPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OrchardRecoveryPath")
            .finish_non_exhaustive()
    }
}

impl OrchardRecoveryPath {
    /// The path of the note that `action` made at `position` in the pool, for a wallet that
    /// doesn't hold the whole tree. `siblings` are the nodes beside it in the rehashed tree,
    /// from the leaf up.
    ///
    /// Pass `None` for a sibling on the right that has no notes below it. The sibling at
    /// index `level` is on the right if bit `level` of the position is 0, and on the left if
    /// it is 1. There is no path if a sibling on the left is missing, since the tree fills
    /// from the left, or if the position is past the notes that the tree can hold.
    ///
    /// Any other mistake in the action, the position or the siblings leads to another root.
    /// Compare [`Self::root`] with the anchor to find it.
    pub fn new(
        position: u32,
        action: &CompactAction,
        siblings: [Option<Digest>; DEPTH],
    ) -> Option<Self> {
        let path = StaticPath {
            leaf: leaf(action),
            position,
            siblings,
        };
        path.root(Pool::Orchard).map(|_| Self(path))
    }

    /// The root that this path leads to.
    pub fn root(&self) -> RecoveryAnchor {
        let root = self.0.root(Pool::Orchard);
        RecoveryAnchor {
            root: root.expect("every constructor makes sure that the path has a root"),
        }
    }
}

/// The Orchard notes of a key switch proof, the viewing key that they are under, and the path
/// of each note to one anchor.
pub struct KeySwitchOrchardWitness {
    pub(super) fvk: FullViewingKey,
    notes: OrchardRecoveryNotes,
    anchor: RecoveryAnchor,
    paths: [StaticPath; NOTES],
}

impl fmt::Debug for KeySwitchOrchardWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchOrchardWitness")
            .finish_non_exhaustive()
    }
}

impl KeySwitchOrchardWitness {
    /// Spends the notes at `paths`, each of which leads to `anchor` and decrypts under
    /// `fvk`. Zero-value notes fill the inputs that are left. More than
    /// [`KEY_SWITCH_ORCHARD_INPUTS`](crate::hardware_wallet::KEY_SWITCH_ORCHARD_INPUTS)
    /// notes need another proof.
    pub fn new(
        fvk: FullViewingKey,
        anchor: RecoveryAnchor,
        paths: &[OrchardRecoveryPath],
        mut rng: impl CryptoRng,
    ) -> Result<Self, String> {
        let mut notes = Vec::with_capacity(NOTES);
        let mut inputs = Vec::with_capacity(NOTES);
        for OrchardRecoveryPath(path) in paths {
            if path.root(Pool::Orchard) != Some(anchor.root) {
                return Err("a path does not lead to the anchor".into());
            }
            notes.push(decrypt(&fvk, &path.leaf).ok_or("a note is not for this viewing key")?);
            inputs.push(path.clone());
        }
        while notes.len() < NOTES {
            let note = padding(&fvk, &mut rng);
            notes.push(note);
            inputs.push(StaticPath {
                leaf: sent(note),
                position: 0,
                siblings: [None; DEPTH],
            });
        }
        let (Ok(notes), Ok(paths)) = (notes.try_into(), inputs.try_into()) else {
            return Err("more notes than one proof spends".into());
        };
        let notes = OrchardRecoveryNotes::new(&fvk, notes)?;
        Ok(Self {
            fvk,
            notes,
            anchor,
            paths,
        })
    }

    /// The note of each input, with the zero-value ones, for a hardware wallet to check with
    /// [`OrchardRecoveryNotes::new`].
    pub fn notes(&self) -> [Note; NOTES] {
        self.notes.inputs.map(|(note, _)| note)
    }

    /// What the proof reveals for each input, for the transaction that `sighash` will cover.
    pub fn nullifiers(&self) -> [Nullifier; NOTES] {
        self.notes.nullifiers()
    }

    /// The value that leaves the Orchard pool.
    pub fn value_balance(&self) -> i64 {
        self.notes.value_balance()
    }

    /// The public inputs of the proof in a transaction with digest `sighash`.
    pub fn instance(&self, sighash: [u8; SIGHASH_BYTES]) -> Instance {
        Instance {
            anchor: self.anchor,
            nullifiers: self.nullifiers(),
            sighash,
            orchard_balance: ValueSum::from_raw(self.value_balance()),
        }
    }

    /// The circuit's private inputs for each note.
    pub(super) fn inputs(&self) -> [InputNote; NOTES] {
        core::array::from_fn(|index| {
            let (note, scope) = self.notes.inputs[index];
            let path = self.paths[index].clone();
            let epk = pallas::Affine::from_bytes(&path.leaf.epk);
            InputNote {
                note: Value::known(note),
                epk: Value::known(epk.expect("the note decrypts with this key")),
                scope: Value::known(scope),
                path: Some(path),
            }
        })
    }
}

/// What the tree keeps of the note that `action` made.
fn leaf(action: &CompactAction) -> StaticLeaf {
    let output: &dyn ShieldedOutput<OrchardDomain, CIPHERTEXT_BYTES> = action;
    StaticLeaf {
        cmx: action.cmx().to_bytes(),
        rho: Some(action.nullifier().to_bytes()),
        epk: output.ephemeral_key().0,
        ciphertext: *output.enc_ciphertext(),
    }
}

/// The note of `leaf`, if it is one that `fvk` can spend.
fn decrypt(fvk: &FullViewingKey, leaf: &StaticLeaf) -> Option<Note> {
    let action = CompactAction::from_parts(
        Option::from(Nullifier::from_bytes(&leaf.rho?))?,
        Option::from(ExtractedNoteCommitment::from_bytes(&leaf.cmx))?,
        EphemeralKeyBytes(leaf.epk),
        leaf.ciphertext,
    );
    let domain = OrchardDomain::for_compact_action(&action);
    [Scope::External, Scope::Internal]
        .into_iter()
        .find_map(|scope| {
            try_compact_note_decryption(&domain, &fvk.to_ivk(scope).prepare(), &action)
        })
        .map(|(note, _)| note)
}

/// A zero-value note under `fvk` with a random nullifier, for an unused input.
fn padding(fvk: &FullViewingKey, rng: &mut impl CryptoRng) -> Note {
    let recipient = fvk.address(Diversifier::from_bytes([0; 11]), Scope::External);
    let rho = Rho::from_nf_old(Nullifier::dummy(rng));
    Note::new(recipient, NoteValue::ZERO, rho, NoteVersion::V2, rng)
}

/// Send `note` as Orchard does, and return what the tree keeps of it.
pub(super) fn sent(note: Note) -> StaticLeaf {
    let encryption = OrchardNoteEncryption::new(None, note, [0; 512]);
    let ciphertext = encryption.encrypt_note_plaintext();
    StaticLeaf {
        cmx: ExtractedNoteCommitment::from(note.commitment()).to_bytes(),
        rho: Some(note.rho().to_bytes()),
        epk: OrchardDomain::epk_bytes(encryption.epk()).0,
        ciphertext: *ciphertext.first_chunk().expect("the note comes first"),
    }
}
