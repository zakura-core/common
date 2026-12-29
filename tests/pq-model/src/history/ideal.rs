//! Proofs that cannot be wrong.
//!
//! A real proof takes seconds to make. Here it is a random name for a *claim*: the public
//! fields that it is for, and the witness that a prover had. A check looks up the claim,
//! compares its public fields with those of the transaction, and checks the relation of the
//! statement on the witness. So anyone may claim anything, as anyone may try to prove
//! anything, and only what a sound proof would show is accepted.
//!
//! It calls `orchard` and `sapling` for note commitments, nullifiers and keys. Whether the
//! circuits compute the same is for the proof tests of the `orchard` crate.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use orchard::{
    Note, NoteVersion,
    hardware_wallet::{
        KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, bonsai_viewing_key,
    },
    keys::{FullViewingKey, Scope, SpendingKey},
    note::ExtractedNoteCommitment,
};

use super::{
    ledger::Pool,
    mutations::{HistoryMutation, Mistake},
    tree::{self, Siblings},
};
use crate::reference::*;

/// The public fields that one proof is for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub digest: [u8; 32],
    pub anchor: [u8; 32],
    pub nullifiers: Vec<[u8; 32]>,
    pub commitments: Vec<[u8; 32]>,
    pub balance: i64,
    pub part: Part,
}

/// The part of a transaction that has the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    Withdrawal,
    /// The Orchard notes of a key switch, whose keys have this commitment.
    Orchard {
        commitment: [u8; 64],
    },
    SwitchJoinSplit {
        commitment: [u8; 64],
    },
    /// The owner's approval of a key switch.
    Approval {
        commitment: [u8; 64],
    },
    /// A JoinSplit whose first input has this position in the transaction.
    Payment {
        first_input: usize,
    },
}

/// Where a note is in its pool's tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub position: u32,
    pub siblings: Siblings,
}

/// The two fields that a closed pool's leaf has beside a commitment: the ephemeral key, and
/// the start of the ciphertext.
pub type Sent = ([u8; 32], [u8; 52]);

/// What a prover knows.
#[derive(Clone, Debug)]
pub enum Witness {
    JoinSplit {
        keys: FullViewingKey,
        /// An input without a place is padding.
        inputs: Vec<(Note, Option<Place>)>,
        outputs: Vec<Note>,
        authority: Authority,
    },
    Orchard {
        keys: FullViewingKey,
        inputs: Vec<(Note, Option<(Place, Sent)>)>,
        opening: Opening,
    },
    Approval {
        key: SpendingKey,
        opening: Opening,
    },
    /// One or two notes of an account, and padding for the second.
    Withdrawal {
        account: Box<sapling::zip32::ExtendedSpendingKey>,
        inputs: Vec<(sapling::Note, Scope, Place, Sent)>,
    },
}

/// What opens a key switch's commitment to its keys.
#[derive(Clone, Debug)]
pub struct Opening {
    pub extra: KeyCommitmentExtra,
    pub trapdoor: KeyCommitmentTrapdoor,
}

/// What lets the prover of a JoinSplit spend its inputs.
#[derive(Clone, Debug)]
pub enum Authority {
    SpendingKey(SpendingKey),
    /// A signature of these inputs by the key that the addresses commit to.
    Signature {
        public_key: [u8; 36],
        inputs: Range<u16>,
    },
    /// The keys behind the commitment, which the owner approves apart.
    KeySwitch(Opening),
}

#[derive(Clone, Debug)]
pub struct Claim {
    pub statement: Statement,
    pub witness: Witness,
}

/// What the proofs of a transaction show, which its public fields hide.
#[derive(Clone, Debug, Default)]
pub struct Moves {
    /// The notes with value that it spends, by position in their pool's tree.
    pub spent: Vec<(Pool, u32, u64)>,
    /// The notes that it makes.
    pub made: Vec<Note>,
    /// What it reveals for inputs of a closed pool that have no value.
    pub fillers: Vec<(Pool, [u8; 32])>,
}

/// Every claim, and everything that the owner of a key has signed.
#[derive(Clone, Debug)]
pub struct Proofs {
    mistake: Mistake,
    claims: BTreeMap<Vec<u8>, Claim>,
    /// The key, the digest and the range of inputs of each payment signature.
    signatures: BTreeSet<([u8; 36], [u8; 32], u16, u16)>,
    /// The transaction, the input and the script of each signed transparent input.
    scripts: BTreeSet<([u8; 32], Outpoint, Vec<u8>)>,
}

type Outpoint = [u8; 36];
type Checked = Result<(), String>;

fn require(holds: bool, what: &str) -> Checked {
    holds.then_some(()).ok_or_else(|| what.to_string())
}

/// The public fields of each proof of `tx`, in the order of the transaction, with the proof.
pub fn statements(tx: &Transaction, digest: [u8; 32]) -> Vec<(Statement, &[u8])> {
    let mut all = vec![];
    let statement = |part| Statement {
        digest,
        anchor: [0; 32],
        nullifiers: vec![],
        commitments: vec![],
        balance: 0,
        part,
    };
    if let Some(bundle) = &tx.sapling {
        let statement = Statement {
            anchor: bundle.root,
            nullifiers: bundle.nullifiers.to_vec(),
            balance: tx.delta(SAPLING.0),
            ..statement(Part::Withdrawal)
        };
        all.push((statement, bundle.proof.as_slice()));
    }
    let Some(ironwood) = &tx.ironwood else {
        return all;
    };
    let mut first_input = 0;
    for (joinsplit, proof) in ironwood.joinsplits.iter().zip(&ironwood.proofs) {
        let part = match ironwood.commitment {
            Some(commitment) => Part::SwitchJoinSplit { commitment },
            None => Part::Payment { first_input },
        };
        first_input += joinsplit.nullifiers.len();
        let statement = Statement {
            anchor: ironwood.anchor,
            nullifiers: joinsplit.nullifiers.clone(),
            commitments: joinsplit.outputs.iter().map(|output| output.cmx).collect(),
            balance: joinsplit.balance,
            ..statement(part)
        };
        all.push((statement, proof.as_slice()));
    }
    if let Some(commitment) = ironwood.commitment {
        if let Some(bundle) = &tx.orchard {
            for (spend, proof) in bundle.spends.iter().zip(&bundle.proofs) {
                let statement = Statement {
                    anchor: bundle.anchor,
                    nullifiers: spend.nullifiers.to_vec(),
                    balance: spend.balance,
                    ..statement(Part::Orchard { commitment })
                };
                all.push((statement, proof.as_slice()));
            }
        }
        let approval = ironwood.approval.as_deref().unwrap_or_default();
        all.push((statement(Part::Approval { commitment }), approval));
    }
    all
}

impl Proofs {
    pub fn new(mistake: Mistake) -> Self {
        Self {
            mistake,
            claims: BTreeMap::new(),
            signatures: BTreeSet::new(),
            scripts: BTreeSet::new(),
        }
    }

    /// Records a claim, true or not, under the bytes of its proof.
    pub fn claim(&mut self, proof: &[u8], claim: Claim) {
        self.claims.insert(proof.to_vec(), claim);
    }

    pub fn find(&self, proof: &[u8]) -> Option<&Claim> {
        self.claims.get(proof)
    }

    /// Records that the owner of `key` signed these inputs. Only the owner's wallet calls it.
    pub fn sign(&mut self, key: [u8; 36], digest: [u8; 32], inputs: Range<u16>) {
        self.signatures
            .insert((key, digest, inputs.start, inputs.end));
    }

    /// Records that the owners of the coins that `tx` spends signed it with its scripts.
    pub fn sign_coins(&mut self, tx: &Transaction) {
        let id = tx.txid();
        let bundle = tx.transparent.clone().unwrap_or_default();
        for input in bundle.inputs.into_iter().chain(bundle.pq_inputs) {
            self.scripts.insert((id, input.prevout, input.script));
        }
    }

    /// Whether the owner of each coin signed this transaction.
    pub fn signs_coins(&self, tx: &Transaction) -> bool {
        let id = tx.txid();
        let bundle = tx.transparent.clone().unwrap_or_default();
        (bundle.inputs.into_iter().chain(bundle.pq_inputs))
            .all(|input| (self.scripts).contains(&(id, input.prevout, input.script)))
    }

    /// Checks every proof of `tx` against its own public fields.
    pub fn verify(&self, tx: &Transaction, digest: [u8; 32]) -> Result<Moves, String> {
        let mut moves = Moves::default();
        for (statement, proof) in statements(tx, digest) {
            let claim = self.find(proof).ok_or("the proof proves nothing")?;
            let mut signed = claim.statement.clone();
            if self.mistake.is(HistoryMutation::ProofsOmitDigest) {
                signed.digest = statement.digest;
            }
            if signed != statement {
                return Err("the proof is for other public fields".into());
            }
            self.check(claim, &mut moves)?;
        }
        Ok(moves)
    }

    fn check(&self, claim: &Claim, moves: &mut Moves) -> Checked {
        let statement = &claim.statement;
        match (&claim.witness, &statement.part) {
            (
                Witness::JoinSplit {
                    keys,
                    inputs,
                    outputs,
                    authority,
                },
                Part::Payment { .. } | Part::SwitchJoinSplit { .. },
            ) => {
                self.authorizes(authority, keys, statement)?;
                self.joinsplit(statement, keys, inputs, outputs, moves)
            }
            (
                Witness::Orchard {
                    keys,
                    inputs,
                    opening,
                },
                Part::Orchard { commitment },
            ) => {
                self.opens(opening, keys, commitment)?;
                self.orchard(statement, keys, inputs, moves)
            }
            (Witness::Approval { key, opening }, Part::Approval { commitment }) => {
                self.opens(opening, &FullViewingKey::from(key), commitment)
            }
            (Witness::Withdrawal { account, inputs }, Part::Withdrawal) => {
                self.withdrawal(statement, account, inputs, moves)
            }
            _ => Err("the proof is of another statement".into()),
        }
    }

    fn authorizes(
        &self,
        authority: &Authority,
        keys: &FullViewingKey,
        statement: &Statement,
    ) -> Checked {
        match (authority, &statement.part) {
            (Authority::SpendingKey(key), Part::Payment { .. }) => require(
                FullViewingKey::from(key) == *keys
                    || self.mistake.is(HistoryMutation::AnySpendingKey),
                "the spending key is not that of the inputs",
            ),
            (Authority::Signature { public_key, inputs }, Part::Payment { first_input }) => {
                let signature = (*public_key, statement.digest, inputs.start, inputs.end);
                let last = first_input + statement.nullifiers.len();
                let covered =
                    usize::from(inputs.start) <= *first_input && last <= usize::from(inputs.end);
                require(
                    self.signatures.contains(&signature)
                        || self.mistake.is(HistoryMutation::AnySignature),
                    "the key did not sign this",
                )?;
                require(
                    covered || self.mistake.is(HistoryMutation::SignatureCoversAnyInput),
                    "the signature is for other inputs",
                )?;
                require(
                    bonsai_viewing_key(keys, public_key).as_ref() == Some(keys),
                    "the inputs' addresses do not commit to the signing key",
                )
            }
            (Authority::KeySwitch(opening), Part::SwitchJoinSplit { commitment }) => {
                self.opens(opening, keys, commitment)
            }
            _ => Err("the proof has another kind of authority".into()),
        }
    }

    fn opens(&self, opening: &Opening, keys: &FullViewingKey, commitment: &[u8; 64]) -> Checked {
        let derived = KeyCommitment::derive(keys, &opening.extra, &opening.trapdoor);
        require(
            derived.to_bytes() == *commitment
                || self.mistake.is(HistoryMutation::SwitchMovesOtherKeys),
            "the key switch is for other keys",
        )
    }

    /// Whether `total`, inputs less outputs, is the balance that the statement shows.
    fn balances(&self, statement: &Statement, total: i128) -> Checked {
        require(
            total == i128::from(statement.balance)
                || self.mistake.is(HistoryMutation::UnprovedBalance),
            "the notes are not worth the balance",
        )
    }

    fn joinsplit(
        &self,
        statement: &Statement,
        keys: &FullViewingKey,
        inputs: &[(Note, Option<Place>)],
        outputs: &[Note],
        moves: &mut Moves,
    ) -> Checked {
        require(
            inputs.len() == statement.nullifiers.len()
                && outputs.len() == statement.commitments.len(),
            "the JoinSplit has another size",
        )?;
        let mut total = 0;
        for ((note, place), nullifier) in inputs.iter().zip(&statement.nullifiers) {
            require(
                note.version() == NoteVersion::V3,
                "an input is no Ironwood note",
            )?;
            require(owns(keys, note), "an input is another's note")?;
            require(
                note.nullifier(keys).to_bytes() == *nullifier,
                "an input has another nullifier",
            )?;
            let value = note.value().inner();
            total += i128::from(value);
            if value == 0 {
                continue;
            }
            let leaf = [commitment(note), note.rho().to_bytes()].concat();
            let root = (place.as_ref())
                .and_then(|at| tree::root_above(Pool::Ironwood, &leaf, at.position, &at.siblings));
            require(
                root == Some(statement.anchor) || self.mistake.is(HistoryMutation::InputsAnywhere),
                "an input is not in the tree",
            )?;
            let position = place.as_ref().map_or(u32::MAX, |at| at.position);
            moves.spent.push((Pool::Ironwood, position, value));
        }
        for (index, (note, cmx)) in outputs.iter().zip(&statement.commitments).enumerate() {
            require(
                note.version() == NoteVersion::V3,
                "an output is no Ironwood note",
            )?;
            require(commitment(note) == *cmx, "an output has another commitment")?;
            require(
                note.rho().to_bytes() == statement.nullifiers[index]
                    || self.mistake.is(HistoryMutation::OutputsAnyRho),
                "an output does not take its input's nullifier",
            )?;
            total -= i128::from(note.value().inner());
            moves.made.push(*note);
        }
        self.balances(statement, total)
    }

    fn orchard(
        &self,
        statement: &Statement,
        keys: &FullViewingKey,
        inputs: &[(Note, Option<(Place, Sent)>)],
        moves: &mut Moves,
    ) -> Checked {
        require(
            inputs.len() == statement.nullifiers.len(),
            "the proof has another number of inputs",
        )?;
        let mut total = 0;
        for ((note, place), nullifier) in inputs.iter().zip(&statement.nullifiers) {
            require(
                note.version() == NoteVersion::V2,
                "an input is no Orchard note",
            )?;
            require(owns(keys, note), "an input is another's note")?;
            let value = note.value().inner();
            total += i128::from(value);
            if value == 0 {
                moves.fillers.push((Pool::Orchard, *nullifier));
                continue;
            }
            require(
                note.nullifier(keys).to_bytes() == *nullifier,
                "an input has another nullifier",
            )?;
            let (at, (epk, ciphertext)) = place.as_ref().ok_or("a note with value has no place")?;
            let mut leaf = [commitment(note), note.rho().to_bytes(), *epk].concat();
            leaf.extend(ciphertext);
            require(
                tree::root_above(Pool::Orchard, &leaf, at.position, &at.siblings)
                    == Some(statement.anchor),
                "an input is not in the tree",
            )?;
            moves.spent.push((Pool::Orchard, at.position, value));
        }
        self.balances(statement, total)
    }

    fn withdrawal(
        &self,
        statement: &Statement,
        account: &sapling::zip32::ExtendedSpendingKey,
        inputs: &[(sapling::Note, Scope, Place, Sent)],
        moves: &mut Moves,
    ) -> Checked {
        let keys = account.to_diversifiable_full_viewing_key();
        let (funded, fillers) = (statement.nullifiers.split_at_checked(inputs.len()))
            .ok_or("the withdrawal has more notes than nullifiers")?;
        let mut total = 0;
        for ((note, scope, at, (epk, ciphertext)), nullifier) in inputs.iter().zip(funded) {
            let recipient = note.recipient();
            let address = keys
                .to_ivk(*scope)
                .to_payment_address(*recipient.diversifier());
            require(address == Some(recipient), "an input is another's note")?;
            let derived = note.nf(&keys.to_nk(*scope), at.position.into());
            require(derived.0 == *nullifier, "an input has another nullifier")?;
            let mut leaf = [note.cmu().to_bytes(), *epk].concat();
            leaf.extend(ciphertext);
            require(
                tree::root_above(Pool::Sapling, &leaf, at.position, &at.siblings)
                    == Some(statement.anchor),
                "an input is not in the tree",
            )?;
            let value = note.value().inner();
            total += i128::from(value);
            moves.spent.push((Pool::Sapling, at.position, value));
        }
        (moves.fillers).extend(fillers.iter().map(|nullifier| (Pool::Sapling, *nullifier)));
        self.balances(statement, total)
    }
}

fn commitment(note: &Note) -> [u8; 32] {
    ExtractedNoteCommitment::from(note.commitment()).to_bytes()
}

fn owns(keys: &FullViewingKey, note: &Note) -> bool {
    keys.scope_for_address(&note.recipient()).is_some()
}
