//! A wallet whose notes the tests spend through the public interface.

use alloc::{string::String, vec::Vec};
use core::ops::Range;

use rand::{SeedableRng, rngs::StdRng};
use zpq_blake2_144::{KeyMode, SigningKey};

use super::super::{
    BonsaiAuthorization, JoinSplitWitness, LegacyLeaf, OneTimeKey, RecoveryPath, RecoveryTree,
    SIGHASH_BYTES,
};
use crate::{
    NoteVersion,
    hardware_wallet::{
        CONTEXT, DeviceSecrets, ONE_TIME_SUFFIX_BYTES, bonsai_viewing_key, one_time_viewing_key,
        payment_message,
    },
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Note, Nullifier, Rho},
    value::NoteValue,
};

/// Each byte differs, so a wrong order of bytes or words fails.
pub const SIGHASH: [u8; SIGHASH_BYTES] = *b"0123456789ABCDEFGHIJKLMNOPQRSTUV";
/// The values of the wallet's notes, in tree order. A key switch of all of them takes two
/// JoinSplits.
const VALUES: [u64; 12] = [9, 5, 8, 3, 7, 2, 6, 4, 11, 1, 12, 10];
/// The signed net value that every witness here leaves.
pub const FEE: u64 = 1;

/// What names a one-time key: the purpose of a refund, and an index whose bytes differ.
pub const REFUND: [u8; ONE_TIME_SUFFIX_BYTES] = [0, 1, 2, 3, 4, 5, 6, 7, 8];

/// The signature over [`SIGHASH`] and `inputs` of the Bonsai key that the device of `sk`
/// derives.
pub fn bonsai_authorization(sk: &SpendingKey, inputs: Range<u16>) -> BonsaiAuthorization {
    let mut secrets = DeviceSecrets::derive(sk);
    let key = SigningKey::from_seed(
        KeyMode::Regular,
        &mut secrets.bonsai_secret,
        secrets.bonsai_public_seed,
    );
    BonsaiAuthorization {
        public_key: key.public_key(),
        signature: key
            .sign(&payment_message(&SIGHASH, &inputs), CONTEXT)
            .unwrap(),
        inputs,
    }
}

/// A wallet with notes in a tree that also holds another wallet's note.
pub struct Wallet {
    pub sk: SpendingKey,
    pub fvk: FullViewingKey,
    /// The one-time key that has the notes at odd positions. Without one they are at
    /// internal addresses.
    pub one_time: OneTimeKey,
    notes: Vec<Note>,
    tree: RecoveryTree,
    pub rng: StdRng,
}

impl Wallet {
    pub fn new() -> Self {
        let mut rng = StdRng::seed_from_u64(1);
        let sk = SpendingKey::random(&mut rng);
        Self::with_viewing_key(sk, FullViewingKey::from(&sk), None, rng)
    }

    /// A wallet at addresses that commit to its Bonsai key, and the signature of that key
    /// over [`SIGHASH`].
    pub fn with_bonsai_key() -> (Self, BonsaiAuthorization) {
        let mut rng = StdRng::seed_from_u64(1);
        let sk = SpendingKey::random(&mut rng);
        let authorization = bonsai_authorization(&sk, 0..5);
        let fvk = bonsai_viewing_key(&FullViewingKey::from(&sk), &authorization.public_key);
        (
            Self::with_viewing_key(sk, fvk.unwrap(), None, rng),
            authorization,
        )
    }

    /// The wallet of the same keys, with `one_time` for its notes at odd positions.
    pub fn with_one_time_key(self, one_time: [u8; ONE_TIME_SUFFIX_BYTES]) -> Self {
        Self::with_viewing_key(self.sk, self.fvk, Some(one_time), self.rng)
    }

    /// A wallet whose notes are at addresses of `fvk`, and of `one_time` if there is one.
    pub fn with_viewing_key(
        sk: SpendingKey,
        fvk: FullViewingKey,
        one_time: OneTimeKey,
        mut rng: StdRng,
    ) -> Self {
        let second = one_time.map(|suffix| one_time_viewing_key(&fvk, &suffix).unwrap());
        let (_, _, other) = Note::dummy(&mut rng, None, NoteVersion::V3);
        let notes: Vec<_> = VALUES
            .into_iter()
            .zip([Scope::External, Scope::Internal].into_iter().cycle())
            .map(|(value, scope)| {
                let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
                let diversifier = Diversifier::from_bytes([1; 11]);
                let recipient = match (scope, &second) {
                    (Scope::Internal, Some(key)) => key.address(diversifier, Scope::External),
                    _ => fvk.address(diversifier, scope),
                };
                Note::new(
                    recipient,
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
            one_time,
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
        let fvk = self.fvk.clone();
        let rng = &mut self.rng;
        match self.one_time {
            None => JoinSplitWitness::new(fvk, anchor, inputs, outputs, rng),
            Some(key) => {
                JoinSplitWitness::with_one_time_key(fvk, key, anchor, inputs, outputs, rng)
            }
        }
    }
}
