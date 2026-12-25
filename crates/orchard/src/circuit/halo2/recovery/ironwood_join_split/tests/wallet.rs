//! A wallet whose notes the tests spend through the public interface.

use alloc::{string::String, vec::Vec};

use rand::{SeedableRng, rngs::StdRng};

use super::super::{JoinSplitWitness, LegacyLeaf, RecoveryPath, RecoveryTree, SIGHASH_BYTES};
use crate::{
    NoteVersion,
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Note, Nullifier, Rho},
    value::NoteValue,
};

pub const SIGHASH: [u8; SIGHASH_BYTES] = [0x5a; SIGHASH_BYTES];
/// The values of the wallet's notes, in tree order. A key switch of all of them takes two
/// JoinSplits.
const VALUES: [u64; 12] = [9, 5, 8, 3, 7, 2, 6, 4, 11, 1, 12, 10];
/// The signed net value that every witness here leaves.
pub const FEE: u64 = 1;

/// A wallet with notes in a tree that also holds another wallet's note.
pub struct Wallet {
    pub sk: SpendingKey,
    pub fvk: FullViewingKey,
    notes: Vec<Note>,
    tree: RecoveryTree,
    pub rng: StdRng,
}

impl Wallet {
    pub fn new() -> Self {
        let mut rng = StdRng::seed_from_u64(1);
        let sk = SpendingKey::random(&mut rng);
        let fvk = FullViewingKey::from(&sk);
        let (_, _, other) = Note::dummy(&mut rng, None, NoteVersion::V3);
        let notes: Vec<_> = VALUES
            .into_iter()
            .zip([Scope::External, Scope::Internal].into_iter().cycle())
            .map(|(value, scope)| {
                let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
                Note::new(
                    fvk.address(Diversifier::from_bytes([1; 11]), scope),
                    NoteValue::from_raw(value),
                    rho,
                    NoteVersion::V3,
                    &mut rng,
                )
            })
            .collect();
        let leaves = core::iter::once(&other).chain(&notes);
        let tree = RecoveryTree::build(leaves.map(LegacyLeaf::from)).unwrap();
        Self {
            sk,
            fvk,
            notes,
            tree,
            rng,
        }
    }

    /// The note at `index` with its path. The other wallet's note is first in the tree.
    pub fn input(&self, index: usize) -> (Note, RecoveryPath) {
        let note = self.notes[index];
        let path = self.tree.path(index as u32 + 1, LegacyLeaf::from(&note));
        (note, path.unwrap())
    }

    /// Spends the first `N` notes into one output less the fee and zero-value ones.
    pub fn witness<const N: usize, const M: usize>(&mut self) -> JoinSplitWitness<N, M> {
        self.witness_from(0)
    }

    /// [`Self::witness`], from the note at `first` on. Dummies fill the inputs past the
    /// wallet's last note.
    pub fn witness_from<const N: usize, const M: usize>(
        &mut self,
        first: usize,
    ) -> JoinSplitWitness<N, M> {
        let inputs = core::array::from_fn(|index| match first + index {
            index if index < VALUES.len() => self.input(index),
            _ => JoinSplitWitness::<N, M>::dummy_input(&self.fvk, &mut self.rng),
        });
        let spent: u64 = VALUES[first..].iter().take(N).sum();
        self.spend(inputs, spent - FEE).unwrap()
    }

    pub fn spend<const N: usize, const M: usize>(
        &mut self,
        inputs: [(Note, RecoveryPath); N],
        value: u64,
    ) -> Result<JoinSplitWitness<N, M>, String> {
        let recipient = self
            .fvk
            .address(Diversifier::from_bytes([2; 11]), Scope::External);
        let outputs = core::array::from_fn(|index| {
            let value = if index == 0 { value } else { 0 };
            (recipient, NoteValue::from_raw(value))
        });
        let anchor = self.tree.anchor();
        JoinSplitWitness::new(self.fvk.clone(), anchor, inputs, outputs, &mut self.rng)
    }
}
