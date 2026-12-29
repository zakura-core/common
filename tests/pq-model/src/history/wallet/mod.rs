//! Production's wallets: their keys and notes, and the transactions that they build.
//! Nothing here decides whether a transaction is correct, but the digest and the roots that
//! production gives to its provers are compared with the model's.

mod build;
mod encryption;

pub use build::{Draft, Terms, name, pay, switch, withdraw};
pub use encryption::{Output, outputs};

use super::{
    ideal::{Place, Sent},
    ledger::{Leaf, Pool},
    tree::Tree,
};
use orchard::{
    Address, Note, NoteVersion,
    circuit::{LegacyLeaf, RecoveryAnchor, RecoveryTree},
    hardware_wallet::bonsai_viewing_key,
    keys::{FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, RandomSeed, Rho},
    note_encryption::CompactAction,
    value::NoteValue,
};
use rand::Rng;
use sapling::zip32::{DiversifiableFullViewingKey, ExtendedSpendingKey};
use zcash_note_encryption::EphemeralKeyBytes;
use zip32::ChildIndex;

type Built<T> = Result<T, String>;

/// The hardened account of every wallet.
pub const ACCOUNT: u32 = 5;

/// The keys of one person.
#[derive(Clone)]
pub struct Keys {
    pub sk: SpendingKey,
    /// The keys of the old addresses, of Orchard and Ironwood.
    pub old: FullViewingKey,
    /// The public key that signs payments. No signature is made, so it is any bytes.
    pub public_key: [u8; 36],
    /// The keys of the PQ addresses.
    pub pq: FullViewingKey,
    pub parent: ExtendedSpendingKey,
    pub account: ExtendedSpendingKey,
    pub sapling: DiversifiableFullViewingKey,
    /// The old and the PQ keys, each for payments and for change.
    incoming: [PreparedIncomingViewingKey; 4],
}

impl Keys {
    pub fn new(person: u8) -> Self {
        let sk = (person..)
            .find_map(|byte| SpendingKey::from_bytes([byte; 32]).into_option())
            .expect("some bytes are a key");
        let old = FullViewingKey::from(&sk);
        let public_key = [0x80 | person; 36];
        let pq = bonsai_viewing_key(&old, &public_key).expect("the keys are not zero");
        let parent = ExtendedSpendingKey::master(&[person; 32]);
        let account = parent.derive_child(ChildIndex::hardened(ACCOUNT));
        let incoming = [
            (&old, Scope::External),
            (&old, Scope::Internal),
            (&pq, Scope::External),
            (&pq, Scope::Internal),
        ]
        .map(|(keys, scope)| keys.to_ivk(scope).prepare());
        Self {
            sapling: account.to_diversifiable_full_viewing_key(),
            sk,
            old,
            public_key,
            pq,
            parent,
            account,
            incoming,
        }
    }

    pub fn viewing(&self, pq: bool) -> &FullViewingKey {
        if pq { &self.pq } else { &self.old }
    }
}

/// A Sapling note from before the pool closed.
#[derive(Clone, Debug)]
pub struct SaplingNote {
    pub note: sapling::Note,
    pub scope: Scope,
    pub position: u32,
    pub sent: Sent,
}

/// An Orchard note from before the pool closed.
#[derive(Clone, Debug)]
pub struct OrchardNote {
    pub note: Note,
    pub position: u32,
    pub sent: Sent,
}

impl OrchardNote {
    pub fn action(&self) -> CompactAction {
        CompactAction::from_parts(
            orchard::note::Nullifier::from_bytes(&self.note.rho().to_bytes())
                .expect("a rho is a nullifier"),
            self.note.commitment().into(),
            EphemeralKeyBytes(self.sent.0),
            self.sent.1,
        )
    }

    pub fn leaf(&self) -> Vec<u8> {
        let cmx = ExtractedNoteCommitment::from(self.note.commitment()).to_bytes();
        let mut leaf = [cmx, self.note.rho().to_bytes(), self.sent.0].concat();
        leaf.extend(self.sent.1);
        leaf
    }
}

impl SaplingNote {
    pub fn leaf(&self) -> Vec<u8> {
        let mut leaf = [self.note.cmu().to_bytes(), self.sent.0].concat();
        leaf.extend(self.sent.1);
        leaf
    }
}

/// An Ironwood note that a wallet found on the chain.
#[derive(Clone, Copy, Debug)]
pub struct Received {
    pub note: Note,
    pub position: u32,
}

#[derive(Clone)]
pub struct Wallet {
    pub keys: Keys,
    pub sapling: Vec<SaplingNote>,
    pub orchard: Vec<OrchardNote>,
    pub received: Vec<Received>,
}

impl Wallet {
    pub fn owns(&self, note: &Note) -> bool {
        self.is_pq(note).is_some()
    }

    /// Whether the note is at a PQ address of this wallet, or at an old one.
    pub fn is_pq(&self, note: &Note) -> Option<bool> {
        let owns = |keys: &FullViewingKey| keys.scope_for_address(&note.recipient()).is_some();
        [true, false]
            .into_iter()
            .find(|pq| owns(self.keys.viewing(*pq)))
    }
}

/// A new note, or a payment to make one.
#[derive(Clone, Debug)]
pub struct Payee {
    pub address: Address,
    pub value: u64,
    pub memo: [u8; 512],
    /// The key that can recover it later.
    pub sender: Option<OutgoingViewingKey>,
}

/// The notes of one JoinSplit. Padding fills its unused inputs.
#[derive(Clone, Debug)]
pub struct JoinSplitPlan {
    pub inputs: Vec<Received>,
    /// The number of inputs and outputs.
    pub size: (usize, usize),
    pub outputs: Vec<Payee>,
}

/// A JoinSplit of a payment, with whose notes it spends.
#[derive(Clone, Debug)]
pub struct PaymentPart {
    pub payer: usize,
    /// Whether the inputs are at PQ addresses. The spending key pays from old ones.
    pub pq: bool,
    pub joinsplit: JoinSplitPlan,
}

/// The Ironwood tree that a transaction's paths lead through.
pub struct NoteTree {
    model: Tree,
    anchor: RecoveryAnchor,
    notes: usize,
}

impl NoteTree {
    /// The tree of these notes, as production and the model build it.
    pub fn new(notes: &[Leaf]) -> Option<Self> {
        let parse = |(cmx, rho): &Leaf| {
            let cmx = ExtractedNoteCommitment::from_bytes(cmx).into_option()?;
            Some(LegacyLeaf::from_parts(
                cmx,
                Rho::from_bytes(rho).into_option()?,
            ))
        };
        let production = RecoveryTree::build(notes.iter().map(parse).collect::<Option<Vec<_>>>()?)?;
        let leaves: Vec<_> = notes
            .iter()
            .map(|(cmx, rho)| [*cmx, *rho].concat())
            .collect();
        let model = Tree::new(Pool::Ironwood, leaves.iter().map(Vec::as_slice))?;
        assert_eq!(
            production.anchor().to_bytes(),
            model.root(),
            "Ironwood root"
        );
        Some(Self {
            model,
            anchor: production.anchor(),
            notes: notes.len(),
        })
    }

    pub fn root(&self) -> [u8; 32] {
        self.model.root()
    }

    /// The number of notes in it.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.notes
    }

    fn place(&self, position: u32) -> Place {
        Place {
            position,
            siblings: self.model.siblings(position),
        }
    }
}

pub fn sapling_tree(wallets: &[Wallet]) -> Tree {
    let mut notes: Vec<_> = wallets.iter().flat_map(|wallet| &wallet.sapling).collect();
    notes.sort_by_key(|note| note.position);
    let leaves: Vec<_> = notes.into_iter().map(SaplingNote::leaf).collect();
    Tree::new(Pool::Sapling, leaves.iter().map(Vec::as_slice)).expect("the pool has notes")
}

pub fn orchard_notes(wallets: &[Wallet]) -> Vec<&OrchardNote> {
    let mut notes: Vec<_> = wallets.iter().flat_map(|wallet| &wallet.orchard).collect();
    notes.sort_by_key(|note| note.position);
    notes
}

pub fn orchard_tree(wallets: &[Wallet]) -> Tree {
    let notes = orchard_notes(wallets).into_iter();
    let leaves: Vec<_> = notes.map(OrchardNote::leaf).collect();
    Tree::new(Pool::Orchard, leaves.iter().map(Vec::as_slice)).expect("the pool has notes")
}

/// A note with fresh randomness.
pub fn new_note(
    address: Address,
    value: u64,
    rho: Rho,
    version: NoteVersion,
    rng: &mut impl Rng,
) -> Note {
    loop {
        let mut seed = [0; 32];
        rng.fill_bytes(&mut seed);
        let note = RandomSeed::from_bytes(seed, &rho)
            .into_option()
            .and_then(|seed| {
                Note::from_parts(address, NoteValue::from_raw(value), rho, seed, version)
                    .into_option()
            });
        if let Some(note) = note {
            return note;
        }
    }
}

/// A random `rho`, as of a note whose transaction is not in the history.
pub fn new_rho(rng: &mut impl Rng) -> Rho {
    loop {
        let mut bytes = [0; 32];
        rng.fill_bytes(&mut bytes);
        if let Some(rho) = Rho::from_bytes(&bytes).into_option() {
            return rho;
        }
    }
}
