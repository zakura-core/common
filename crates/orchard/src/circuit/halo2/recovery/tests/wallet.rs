//! A wallet whose notes the tests spend through the public interface.

use alloc::{string::String, vec::Vec};

use rand::{SeedableRng, rngs::StdRng};

use super::super::{
    HardwareAuthorization, JoinSplitWitness, KeyCommitment, KeySwitchRoot, KeySwitchTree,
    LegacyLeaf, RecoveryPath, RecoveryTree, SIGHASH_BYTES,
};
use crate::{
    NoteVersion,
    hardware_wallet::{
        KeyCommitmentExtra, KeyCommitmentTrapdoor, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
    },
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Note, Nullifier, Rho},
    value::NoteValue,
};

/// Each byte differs, so a wrong order of bytes or words fails.
pub const SIGHASH: [u8; SIGHASH_BYTES] = *b"0123456789ABCDEFGHIJKLMNOPQRSTUV";
/// A Bonsai public key and its signature over [`SIGHASH`], from the `v2` signer of
/// `zpq-blake2-160`, which isn't released yet, for the secret key `[1; 36]` and the
/// public seed `[2; 18]`.
pub const BONSAI: &[u8; PUBLIC_KEY_BYTES + SIGNATURE_BYTES] =
    include_bytes!("../../../../circuit_data/bonsai_signature_ironwood_hardware_wallet.bin");
/// The values of the wallet's notes, in tree order.
const VALUES: [u64; 2] = [9, 5];
/// The signed net value that every witness here leaves.
pub const FEE: u64 = 1;

/// A wallet with two notes in a tree that also holds another wallet's note.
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
            .zip([Scope::External, Scope::Internal])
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
        let leaves = [other, notes[0], notes[1]];
        let tree = RecoveryTree::build(leaves.iter().map(LegacyLeaf::from)).unwrap();
        Self {
            sk,
            fvk,
            notes,
            tree,
            rng,
        }
    }

    /// What a hardware wallet with this wallet's keys gives for [`SIGHASH`], and the root
    /// of a tree that holds its key switch after another one.
    pub fn hardware(&self) -> (HardwareAuthorization, KeySwitchRoot) {
        let (public_key, signature) = BONSAI.split_at(PUBLIC_KEY_BYTES);
        let public_key: [u8; PUBLIC_KEY_BYTES] = public_key.try_into().unwrap();
        let trapdoor = KeyCommitmentTrapdoor::from_spending_key(&self.sk);
        let commitment = KeyCommitment::derive(
            &self.fvk,
            &KeyCommitmentExtra::from_bytes(public_key),
            &trapdoor,
        );
        let other = KeyCommitment::from_bytes([1; 64]);
        let tree = KeySwitchTree::build([other, commitment]).unwrap();
        let authorization = HardwareAuthorization {
            trapdoor,
            path: tree.path(1, &commitment).unwrap(),
            public_key,
            signature: signature.try_into().unwrap(),
        };
        (authorization, tree.root())
    }

    /// The note at `index` with its path. The other wallet's note is first in the tree.
    pub fn input(&self, index: usize) -> (Note, RecoveryPath) {
        let note = self.notes[index];
        let path = self.tree.path(index as u32 + 1, LegacyLeaf::from(&note));
        (note, path.unwrap())
    }

    /// Spends both notes, with dummies in the other inputs, into one output less the
    /// fee and zero-value ones.
    pub fn witness<const N: usize>(&mut self) -> JoinSplitWitness<N> {
        let inputs = core::array::from_fn(|index| match index {
            0 | 1 => self.input(index),
            _ => JoinSplitWitness::<N>::dummy_input(&self.fvk, &mut self.rng),
        });
        self.spend(inputs, VALUES.iter().sum::<u64>() - FEE)
            .unwrap()
    }

    pub fn spend<const N: usize>(
        &mut self,
        inputs: [(Note, RecoveryPath); N],
        value: u64,
    ) -> Result<JoinSplitWitness<N>, String> {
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
