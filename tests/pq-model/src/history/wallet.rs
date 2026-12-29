//! Production's wallets: their keys and notes, and the transactions that they build.
//! Nothing here decides whether a transaction is correct, but the digest and the roots that
//! production gives to its provers are compared with the model's.

use orchard::{
    Address, Note, NoteVersion,
    circuit::{
        ClosedPoolPath, KeyCommitment, KeyCommitmentExtra, KeySwitchOrchardWitness, LegacyLeaf,
        OrchardRecoveryPath, RecoveryAnchor, RecoveryPath, RecoveryTree, SaplingRecoveryWitness,
        ironwood_joinsplit::JoinSplitWitness,
    },
    hardware_wallet::{TrapdoorSecret, bonsai_viewing_key},
    keys::{FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, RandomSeed, Rho},
    note_encryption::{CompactAction, IronwoodDomain, JoinSplitOutput},
    value::NoteValue,
};
use rand::{Rng, rngs::StdRng};
use sapling::zip32::{DiversifiableFullViewingKey, ExtendedSpendingKey};
use zcash_note_encryption::{EphemeralKeyBytes, try_note_decryption};
use zcash_primitives::transaction::{
    Transaction as ProductionTransaction,
    v7::{
        Header,
        ironwood_joinsplit::{
            Authorization, Effects, EncryptedJoinSplit, JoinSplit, JoinSplitKind,
            KeySwitchAuthorization, OrchardSpend,
        },
        sapling_withdrawal,
    },
};
use zip32::ChildIndex;

use super::{
    chain::{Chain, Sealed},
    ideal::{self, Authority, Claim, Opening, Place, Sent, Witness},
    ledger::{Leaf, Pool},
    tree::Tree,
};
use crate::{
    production,
    reference::{self, Coins, Transaction},
};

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

    pub fn decrypt(&self, output: &Output) -> Option<(Note, [u8; 512])> {
        let domain = IronwoodDomain::for_rho(output.rho);
        let mut found = (self.keys.incoming.iter())
            .filter_map(|key| try_note_decryption(&domain, key, &output.output));
        let (note, _, memo) = found.next()?;
        Some((note, memo))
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

/// A transaction that was built and not submitted.
#[derive(Clone, Debug)]
pub struct Draft {
    pub tx: Transaction,
    pub coins: Coins,
}

impl Draft {
    pub fn bytes(&self) -> Vec<u8> {
        self.tx.encode()
    }
}

/// The parts of a transaction that are not notes.
#[derive(Clone, Copy, Debug)]
pub struct Terms {
    pub fee: i64,
    pub expiry: u32,
}

impl Terms {
    fn header(self) -> Header {
        Header {
            consensus_branch_id: reference::NU9,
            expiry_height: self.expiry,
        }
    }

    fn fee(self) -> Result<zcash_protocol::value::Zatoshis, String> {
        production::value(self.fee).ok_or_else(|| "the fee is no amount of money".into())
    }
}

type Built<T> = Result<T, String>;

/// The name of an ideal proof.
pub fn name(rng: &mut impl Rng) -> Vec<u8> {
    let mut name = vec![0; 32];
    rng.fill_bytes(&mut name);
    name
}

pub fn proof(rng: &mut impl Rng) -> orchard::Proof {
    orchard::Proof::new(name(rng))
}

/// Records what the proofs of a new transaction claim, and that its owners made it.
/// `digest` is the one that production gave to the provers.
fn finish(
    chain: &mut Chain,
    transaction: &ProductionTransaction,
    digest: [u8; 32],
    coins: Coins,
    witnesses: Vec<Witness>,
    sealed: Vec<Sealed>,
) -> Built<Draft> {
    let bytes = production::write(transaction);
    let tx = Transaction::decode(&bytes)
        .map_err(|error| format!("the model cannot read what the wallet built: {error:?}"))?;
    if digest != tx.sighash(&coins) {
        return Err("the model has another digest for the proofs to sign".into());
    }
    let statements = ideal::statements(&tx, digest);
    if statements.len() != witnesses.len() {
        return Err("the transaction does not have one proof for each witness".into());
    }
    for ((statement, proof), witness) in statements.into_iter().zip(witnesses) {
        chain.proofs.claim(proof, Claim { statement, witness });
    }
    chain.proofs.sign_coins(&tx);
    chain.owners_made(&tx, sealed);
    Ok(Draft { tx, coins })
}

/// Withdraws one or two Sapling notes of `owner` to a PQ coin.
pub fn withdraw(
    chain: &mut Chain,
    owner: usize,
    notes: &[SaplingNote],
    output: reference::PqCoin,
    terms: Terms,
    rng: &mut StdRng,
) -> Built<Draft> {
    let keys = chain.wallets[owner].keys.clone();
    let root = chain.ledger.closed[&Pool::Sapling];
    let tree = sapling_tree(&chain.wallets);
    let places: Vec<_> = (notes.iter())
        .map(|note| Place {
            position: note.position,
            siblings: tree.siblings(note.position),
        })
        .collect();
    let inputs: Vec<_> = (notes.iter().zip(&places))
        .map(|(note, place)| {
            let path = ClosedPoolPath {
                position: note.position,
                epk: note.sent.0,
                ciphertext: note.sent.1,
                siblings: place.siblings[..].try_into().expect("the tree's depth"),
            };
            (note.note.clone(), note.scope, path)
        })
        .collect();
    let witness = match <[_; 2]>::try_from(inputs) {
        Ok(inputs) => SaplingRecoveryWitness::new(&keys.parent, ACCOUNT, root, inputs),
        Err(mut inputs) => {
            let input = inputs.pop().ok_or("no note to withdraw")?;
            SaplingRecoveryWitness::single(&keys.parent, ACCOUNT, root, input, &mut *rng)
        }
    };
    let witness = witness.ok_or("the wallet cannot spend the notes")?;
    let output = production::pq_output(&output).ok_or("the coin is no amount of money")?;
    let effects =
        sapling_withdrawal::Effects::new(terms.header(), witness.effects(), output, terms.fee()?)
            .map_err(|error| error.to_string())?;
    let digest = effects.sighash();
    let transaction = (effects.authorize(name(rng))).map_err(|error| error.to_string())?;
    let inputs = (notes.iter().zip(places))
        .map(|(note, place)| (note.note.clone(), note.scope, place, note.sent))
        .collect();
    let witness = Witness::Withdrawal {
        account: Box::new(keys.account),
        inputs,
    };
    let coins = Coins::default();
    finish(chain, &transaction, digest, coins, vec![witness], vec![])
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

/// One JoinSplit with its encrypted outputs, and what its prover knows.
struct Encrypted {
    joinsplit: EncryptedJoinSplit,
    first_nullifier: orchard::note::Nullifier,
    inputs: Vec<(Note, Option<Place>)>,
    outputs: Vec<Note>,
}

fn encrypt(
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
        JoinSplitWitness::<N, M>::new(keys.clone(), tree.anchor, inputs, outputs, &mut *rng)?;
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

fn sealed<'a>(plans: impl IntoIterator<Item = &'a JoinSplitPlan>) -> Vec<Sealed> {
    (plans.into_iter())
        .flat_map(|plan| &plan.outputs)
        .map(|payee| Sealed {
            memo: Some(payee.memo),
            sender: payee.sender.clone(),
        })
        .collect()
}

/// Moves the old Ironwood notes of `joinsplits`, and the Orchard notes of each group.
pub fn switch(
    chain: &mut Chain,
    owner: usize,
    tree: &NoteTree,
    joinsplits: &[JoinSplitPlan],
    orchard: &[Vec<OrchardNote>],
    terms: Terms,
    rng: &mut StdRng,
) -> Built<Draft> {
    let keys = chain.wallets[owner].keys.clone();
    let encrypted = (joinsplits.iter())
        .map(|plan| encrypt(&keys.old, tree, plan, rng))
        .collect::<Built<Vec<_>>>()?;
    let first = encrypted.first().ok_or("no JoinSplit")?.first_nullifier;
    let extra = KeyCommitmentExtra::for_key_switch(&first);
    let trapdoor = TrapdoorSecret::from_spending_key(&keys.sk).trapdoor(&extra);
    let commitment = KeyCommitment::derive(&keys.old, &extra, &trapdoor).to_bytes();
    let opening = Opening { extra, trapdoor };

    let closed = orchard_tree(&chain.wallets);
    let anchor = RecoveryAnchor::from_bytes(chain.ledger.closed[&Pool::Orchard]);
    let (mut spends, mut orchard_witnesses) = (vec![], vec![]);
    for group in orchard {
        let places: Vec<_> = (group.iter())
            .map(|note| Place {
                position: note.position,
                siblings: closed.siblings(note.position),
            })
            .collect();
        let paths = (group.iter().zip(&places))
            .map(|(note, place)| {
                let siblings = place.siblings[..].try_into().expect("the tree's depth");
                OrchardRecoveryPath::new(note.position, &note.action(), siblings)
            })
            .collect::<Option<Vec<_>>>()
            .ok_or("a path of an Orchard note has no root")?;
        let witness = KeySwitchOrchardWitness::new(keys.old.clone(), anchor, &paths, &mut *rng)?;
        spends.push(OrchardSpend::new(&witness).map_err(|error| error.to_string())?);
        let sent = (group.iter().zip(places)).map(|(note, place)| Some((place, note.sent)));
        let inputs = (witness.notes().into_iter())
            .zip(sent.chain(std::iter::repeat(None)))
            .collect();
        orchard_witnesses.push(Witness::Orchard {
            keys: keys.old.clone(),
            inputs,
            opening: opening.clone(),
        });
    }

    let (parts, mut witnesses) = (encrypted.into_iter())
        .map(|encrypted| {
            let witness = Witness::JoinSplit {
                keys: keys.old.clone(),
                inputs: encrypted.inputs,
                outputs: encrypted.outputs,
                authority: Authority::KeySwitch(opening.clone()),
            };
            (encrypted.joinsplit, witness)
        })
        .unzip::<_, _, Vec<_>, Vec<_>>();
    witnesses.extend(orchard_witnesses);
    witnesses.push(Witness::Approval {
        key: keys.sk,
        opening,
    });
    let kind = JoinSplitKind::KeySwitch {
        commitment,
        orchard: spends,
    };
    let effects = Effects::new(terms.header(), terms.fee()?, kind, parts)
        .map_err(|error| error.to_string())?;
    let digest = effects.sighash();
    let authorization = Authorization {
        anchor: tree.root(),
        proofs: joinsplits.iter().map(|_| proof(rng)).collect(),
        key_switch: Some(KeySwitchAuthorization {
            proof: name(rng),
            orchard: (!orchard.is_empty()).then(|| {
                let proofs = orchard.iter().map(|_| proof(rng)).collect();
                (anchor.to_bytes(), proofs)
            }),
        }),
    };
    let transaction = effects
        .authorize_with_transparent(authorization, vec![])
        .map_err(|error| error.to_string())?;
    let sealed = sealed(joinsplits);
    finish(
        chain,
        &transaction,
        digest,
        Coins::default(),
        witnesses,
        sealed,
    )
}

/// Pays from the notes of `parts` and from the coins that `transparent` spends. With
/// `sign_all`, each payer signs every input of the transaction and not just its own.
#[allow(clippy::too_many_arguments)]
pub fn pay(
    chain: &mut Chain,
    tree: &NoteTree,
    parts: &[PaymentPart],
    transparent: Option<&reference::Transparent>,
    coins: Coins,
    sign_all: bool,
    terms: Terms,
    rng: &mut StdRng,
) -> Built<Draft> {
    let mut joinsplits = vec![];
    let mut witnesses = vec![];
    let all: usize = parts.iter().map(|part| part.joinsplit.size.0).sum();
    let count = |inputs: usize| u16::try_from(inputs).map_err(|_| "too many inputs");
    let mut signed = vec![];
    let mut first = 0;
    for part in parts {
        let keys = chain.wallets[part.payer].keys.clone();
        let viewing = keys.viewing(part.pq);
        let encrypted = encrypt(viewing, tree, &part.joinsplit, rng)?;
        let last = first + part.joinsplit.size.0;
        let inputs = match sign_all {
            true => 0..count(all)?,
            false => count(first)?..count(last)?,
        };
        first = last;
        let authority = match part.pq {
            true => {
                signed.push((keys.public_key, inputs.clone()));
                Authority::Signature {
                    public_key: keys.public_key,
                    inputs,
                }
            }
            false => Authority::SpendingKey(keys.sk),
        };
        joinsplits.push(encrypted.joinsplit);
        witnesses.push(Witness::JoinSplit {
            keys: viewing.clone(),
            inputs: encrypted.inputs,
            outputs: encrypted.outputs,
            authority,
        });
    }
    let mut scripts = vec![];
    let effects = match transparent {
        None => Effects::new(
            terms.header(),
            terms.fee()?,
            JoinSplitKind::Payment,
            joinsplits,
        ),
        Some(bundle) => {
            let unsigned = production::unsigned(bundle, &coins).ok_or("the coins do not fit")?;
            let inputs = bundle.inputs.iter().chain(&bundle.pq_inputs);
            scripts = inputs
                .map(|input| production::script(&input.script))
                .collect();
            Effects::with_transparent(terms.header(), terms.fee()?, joinsplits, unsigned)
        }
    };
    let effects = effects.map_err(|error| error.to_string())?;
    let digest = effects.sighash();
    for (key, inputs) in signed {
        chain.proofs.sign(key, digest, inputs);
    }
    let authorization = Authorization {
        anchor: tree.root(),
        proofs: parts.iter().map(|_| proof(rng)).collect(),
        key_switch: None,
    };
    let transaction = effects
        .authorize_with_transparent(authorization, scripts)
        .map_err(|error| error.to_string())?;
    let sealed = sealed(parts.iter().map(|part| &part.joinsplit));
    finish(chain, &transaction, digest, coins, witnesses, sealed)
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
