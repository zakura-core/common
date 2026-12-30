//! Build and authorize transactions, then record the witnesses behind their ideal proofs.

use orchard::{
    circuit::{
        ClosedPoolPath, KeyCommitment, KeyCommitmentExtra, KeySwitchOrchardWitness,
        OrchardRecoveryPath, RecoveryAnchor, SaplingRecoveryWitness,
    },
    hardware_wallet::TrapdoorSecret,
};
use rand::{Rng, rngs::StdRng};
use zcash_primitives::transaction::{
    Transaction as ProductionTransaction,
    v7::{
        Header,
        ironwood_joinsplit::{
            Authorization, Effects, JoinSplitKind, KeySwitchAuthorization, OrchardSpend,
        },
        sapling_withdrawal,
    },
};

use super::{
    ACCOUNT, Built, JoinSplitPlan, NoteTree, OrchardNote, PaymentPart, SaplingNote,
    encryption::{encrypt, sealed},
    orchard_tree, sapling_tree,
};
use crate::{
    history::{
        chain::{Chain, Sealed},
        ideal::{self, Authority, Claim, Opening, Place, Witness},
        ledger::Pool,
    },
    production,
    reference::{self, Coins, Transaction},
};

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
