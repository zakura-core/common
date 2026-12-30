//! Encrypt JoinSplit outputs and scan the serialized transaction for wallet notes.

use orchard::{
    Note,
    circuit::{LegacyLeaf, RecoveryPath, ironwood_joinsplit::JoinSplitWitness},
    keys::{FullViewingKey, OutgoingViewingKey},
    note::Rho,
    note_encryption::{IronwoodDomain, JoinSplitOutput},
    value::NoteValue,
};
use rand::rngs::StdRng;
use zcash_note_encryption::try_note_decryption;
use zcash_primitives::transaction::v7::ironwood_joinsplit::{EncryptedJoinSplit, JoinSplit};

use super::{Built, JoinSplitPlan, NoteTree, Wallet};
use crate::{
    history::{chain::Sealed, ideal::Place},
    production,
};

/// An output as a scanner gets it from a transaction.
pub struct Output {
    output: JoinSplitOutput,
    rho: Rho,
}

/// The shielded outputs of a transaction, read from its bytes.
pub fn outputs(bytes: &[u8]) -> Vec<Output> {
    let (_, tx) = production::read(bytes).expect("the transaction was accepted");
    (tx.ironwood_joinsplits().into_iter())
        .flat_map(|bundle| bundle.outputs())
        .map(|output| Output {
            output: output.output.clone(),
            rho: output.rho,
        })
        .collect()
}

impl Output {
    pub fn recover(&self, key: &OutgoingViewingKey) -> Option<(Note, [u8; 512])> {
        let (note, _, memo) = self.output.recover(key, self.rho)?;
        Some((note, memo))
    }
}

impl Wallet {
    pub fn decrypt(&self, output: &Output) -> Option<(Note, [u8; 512])> {
        let domain = IronwoodDomain::for_rho(output.rho);
        let mut found = (self.keys.incoming.iter())
            .filter_map(|key| try_note_decryption(&domain, key, &output.output));
        let (note, _, memo) = found.next()?;
        Some((note, memo))
    }
}

/// One JoinSplit with its encrypted outputs, and what its prover knows.
pub(super) struct Encrypted {
    pub(super) joinsplit: EncryptedJoinSplit,
    pub(super) first_nullifier: orchard::note::Nullifier,
    pub(super) inputs: Vec<(Note, Option<Place>)>,
    pub(super) outputs: Vec<Note>,
}

pub(super) fn encrypt(
    keys: &FullViewingKey,
    tree: &NoteTree,
    plan: &JoinSplitPlan,
    rng: &mut StdRng,
) -> Built<Encrypted> {
    match plan.size {
        (2, 2) => encrypt_sized::<2, 2>(keys, tree, plan, rng),
        (5, 5) => encrypt_sized::<5, 5>(keys, tree, plan, rng),
        (10, 2) => encrypt_sized::<10, 2>(keys, tree, plan, rng),
        _ => Err("there is no JoinSplit of this size".into()),
    }
}

fn encrypt_sized<const N: usize, const M: usize>(
    keys: &FullViewingKey,
    tree: &NoteTree,
    plan: &JoinSplitPlan,
    rng: &mut StdRng,
) -> Built<Encrypted> {
    let mut places = vec![];
    let mut inputs = vec![];
    for input in &plan.inputs {
        let place = tree.place(input.position);
        let siblings = place.siblings[..].try_into().expect("the tree's depth");
        let leaf = LegacyLeaf::from(&input.note);
        let path =
            RecoveryPath::new(input.position, leaf, siblings).map_err(|error| error.to_string())?;
        inputs.push((input.note, path));
        places.push(Some(place));
    }
    while inputs.len() < N {
        inputs.push(JoinSplitWitness::<N, M>::dummy_input(keys, rng));
        places.push(None);
    }
    let notes: Vec<_> = inputs.iter().map(|(note, _)| *note).collect();
    let inputs = <[_; N]>::try_from(inputs).map_err(|_| "more notes than inputs")?;
    let outputs = (plan.outputs.iter())
        .map(|payee| (payee.address, NoteValue::from_raw(payee.value)))
        .collect::<Vec<_>>();
    let outputs = <[_; M]>::try_from(outputs).map_err(|_| "another number of outputs")?;
    let witness =
        JoinSplitWitness::<N, M>::new(keys.clone(), None, tree.anchor, inputs, outputs, &mut *rng)?;
    let memos: Vec<_> = (plan.outputs.iter())
        .map(|payee| (payee.sender.as_ref(), payee.memo))
        .collect();
    let memos = <[_; M]>::try_from(memos).map_err(|_| "another number of outputs")?;
    let (joinsplit, witness) =
        JoinSplit::encrypt(witness, memos, rng).map_err(|error| error.to_string())?;
    Ok(Encrypted {
        joinsplit,
        first_nullifier: witness.nullifiers()[0],
        inputs: notes.into_iter().zip(places).collect(),
        outputs: witness.output_notes().to_vec(),
    })
}

pub(super) fn sealed<'a>(plans: impl IntoIterator<Item = &'a JoinSplitPlan>) -> Vec<Sealed> {
    (plans.into_iter())
        .flat_map(|plan| &plan.outputs)
        .map(|payee| Sealed {
            memo: Some(payee.memo),
            sender: payee.sender.clone(),
        })
        .collect()
}
