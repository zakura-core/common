//! What someone tries who can build any transaction, and claim anything in a proof.

use orchard::{
    NoteVersion,
    hardware_wallet::{KeyCommitment, TrapdoorSecret},
    keys::{Diversifier, Scope},
    note::ExtractedNoteCommitment,
};

use super::*;
use crate::{
    cases::{EncodingChange, InputChange, TransactionCase, settle},
    history::{
        chain::Sealed,
        coverage::{Attack, only},
        ideal::{Authority, Claim, Opening, Witness, statements},
        ledger::Refusal,
        wallet::{OrchardNote, SaplingNote},
    },
    reference::{FEE, SAPLING, TRANSPARENT},
};

/// A note of any pool.
#[derive(Clone)]
enum Spendable {
    Sapling(SaplingNote),
    Orchard(OrchardNote),
    Ironwood { note: Received, pq: bool },
}

impl Spendable {
    fn pool(&self) -> Pool {
        match self {
            Self::Sapling(_) => Pool::Sapling,
            Self::Orchard(_) => Pool::Orchard,
            Self::Ironwood { .. } => Pool::Ironwood,
        }
    }

    fn position(&self) -> u32 {
        match self {
            Self::Sapling(note) => note.position,
            Self::Orchard(note) => note.position,
            Self::Ironwood { note, .. } => note.position,
        }
    }
}

fn refused(what: &str, refusals: &BTreeSet<Refusal>) -> Disagreement {
    Disagreement::new(
        Check::History,
        format!("{what} is not refused as it should be: {refusals:?}"),
    )
}

impl History {
    /// The tree of the last block.
    fn last_tree(&self) -> NoteTree {
        let length = self.chain.lengths().last().expect("the start has notes");
        NoteTree::new(&self.chain.ledger.state.notes[..length]).expect("it has notes")
    }

    /// Outputs to a wallet's own PQ address that are worth `total`.
    fn to_self(&self, owner: usize, total: u64, count: usize) -> Vec<Payee> {
        (0..count)
            .map(|index| {
                let value = if index == 0 { total } else { 0 };
                self.payee_at(owner, true, false, owner, value)
            })
            .collect()
    }

    /// A transaction that spends one note of `owner`, spent or not.
    fn spend_one(
        &mut self,
        owner: usize,
        note: &Spendable,
        by_payment: bool,
        tree: &NoteTree,
        terms: Terms,
    ) -> Result<Draft, Disagreement> {
        let plan = |history: &Self, inputs: Vec<Received>, total: u64, size: (usize, usize)| {
            JoinSplitPlan {
                inputs,
                size,
                outputs: history.to_self(owner, total - terms.fee as u64, size.1),
            }
        };
        match note {
            Spendable::Sapling(note) => {
                let output = PqCoin {
                    value: note.note.value().inner() as i64 - terms.fee,
                    commitment: start::LOCKS[1],
                };
                let notes = std::slice::from_ref(note);
                wallet::withdraw(&mut self.chain, owner, notes, output, terms, &mut self.rng)
            }
            Spendable::Orchard(note) => {
                let plans = [plan(self, vec![], note.note.value().inner(), (10, 2))];
                let spends = [vec![note.clone()]];
                let (chain, rng) = (&mut self.chain, &mut self.rng);
                wallet::switch(chain, owner, tree, &plans, &spends, terms, rng)
            }
            Spendable::Ironwood { note, pq } if by_payment => {
                let part = PaymentPart {
                    payer: owner,
                    pq: *pq,
                    joinsplit: plan(self, vec![*note], value(note), (2, 2)),
                };
                let (chain, rng) = (&mut self.chain, &mut self.rng);
                let coins = Coins::default();
                wallet::pay(chain, tree, &[part], None, coins, false, terms, rng)
            }
            Spendable::Ironwood { note, .. } => {
                let plans = [plan(self, vec![*note], value(note), (10, 2))];
                let (chain, rng) = (&mut self.chain, &mut self.rng);
                wallet::switch(chain, owner, tree, &plans, &[], terms, rng)
            }
        }
        .map_err(failed("a spend of one note"))
    }

    /// Spends a note that is spent, by any kind of transaction that can.
    pub(super) fn spend_again(&mut self, bytes: &mut Bytes<'_>) -> Step {
        let tree = self.last_tree();
        let spent = &self.chain.truth.spent;
        let mut candidates = vec![];
        for (owner, wallet) in self.chain.wallets.iter().enumerate() {
            let sapling = wallet.sapling.iter().cloned().map(Spendable::Sapling);
            let orchard = wallet.orchard.iter().cloned().map(Spendable::Orchard);
            let ironwood = (wallet.received.iter())
                .filter(|note| (note.position as usize) < tree.len())
                .map(|note| Spendable::Ironwood {
                    note: *note,
                    pq: wallet.is_pq(&note.note) == Some(true),
                });
            let all = sapling.chain(orchard).chain(ironwood);
            candidates.extend(all.filter_map(|note| {
                let first = *spent.get(&(note.pool(), note.position()))?;
                Some((owner, note, first))
            }));
        }
        // Choose the pool first, since most notes are of one.
        let pool = Pool::ALL[bytes.below(3)];
        candidates.retain(|(_, note, _)| note.pool() == pool);
        if candidates.is_empty() {
            return Ok(());
        }
        let index = bytes.below(candidates.len());
        let (owner, note, first) = candidates.swap_remove(index);
        let by_payment = match note {
            Spendable::Ironwood { pq, .. } => pq || bytes.bool(),
            _ => false,
        };
        let fee = u64::from(pool == Pool::Sapling);
        if let Spendable::Sapling(note) = &note
            && note.note.value().inner() < 2
        {
            return Ok(());
        }
        let terms = Terms {
            fee: fee as i64,
            expiry: 0,
        };
        let draft = self.spend_one(owner, &note, by_payment, &tree, terms)?;
        let refusals = self.submit(&draft)?;
        let then = Route::from(draft.tx.kind());
        if !only(&refusals, Refusal::Nullifier(pool)) {
            let what = format!("a {then:?} of a note of {pool:?} that a {first:?} spent");
            return Err(refused(&what, &refusals));
        }
        self.reached.push(Reached::SpendAgain { pool, first, then });
        Ok(())
    }

    /// Changes a good transaction in one field or in its bytes, with the same proofs.
    pub(super) fn change(&mut self, bytes: &mut Bytes<'_>) -> Step {
        let draft = self.plan(bytes)?.draft;
        let good = draft.bytes();
        let mut case = TransactionCase {
            tx: draft.tx.clone(),
            coins: draft.coins.clone(),
            edit: None,
        };
        match bytes.bool() {
            true => {
                let change = InputChange::ALL[bytes.below(InputChange::ALL.len())];
                change.apply(&mut case, bytes);
            }
            false => case.edit = Some(EncodingChange::ALL[bytes.below(EncodingChange::ALL.len())]),
        }
        let changed = case.encode();
        if changed == good {
            return Ok(());
        }
        let refusals = self.chain.submit(&changed)?;
        if refusals.is_empty() {
            return Err(refused("a changed transaction", &refusals));
        }
        self.reached.push(Reached::Changed);
        Ok(())
    }

    /// The transaction that `edit` makes of a good one, with proofs that claim exactly what
    /// it says. With `sign`, the payers sign it again.
    fn forge(
        &mut self,
        draft: &Draft,
        sign: bool,
        edit: impl FnOnce(&mut Transaction, &mut [Witness], &mut StdRng) -> Option<()>,
    ) -> Option<Draft> {
        let mut tx = draft.tx.clone();
        let digest = tx.sighash(&draft.coins);
        let mut witnesses: Vec<_> = (statements(&tx, digest).into_iter())
            .map(|(_, proof)| {
                let claim = self.chain.proofs.find(proof);
                claim.expect("the wallet made it").witness.clone()
            })
            .collect();
        edit(&mut tx, &mut witnesses, &mut self.rng)?;
        if !tx.broken_rules().is_empty() {
            return None;
        }
        // The old names stand for the old claims.
        let rng = &mut self.rng;
        if let Some(bundle) = &mut tx.sapling {
            bundle.proof = wallet::name(rng);
        }
        if let Some(bundle) = &mut tx.orchard {
            bundle
                .proofs
                .iter_mut()
                .for_each(|proof| *proof = wallet::name(rng));
        }
        if let Some(bundle) = &mut tx.ironwood {
            let proofs = bundle.proofs.iter_mut().chain(&mut bundle.approval);
            proofs.for_each(|proof| *proof = wallet::name(rng));
        }
        let digest = tx.sighash(&draft.coins);
        for ((statement, proof), witness) in statements(&tx, digest).into_iter().zip(witnesses) {
            if let Witness::JoinSplit {
                authority: Authority::Signature { public_key, inputs },
                ..
            } = &witness
                && sign
            {
                self.chain.proofs.sign(*public_key, digest, inputs.clone());
            }
            self.chain.proofs.claim(proof, Claim { statement, witness });
        }
        self.chain.proofs.sign_coins(&tx);
        Some(Draft {
            tx,
            coins: draft.coins.clone(),
        })
    }

    /// An output that its maker did not encrypt. The chain takes it, and nobody finds it.
    pub(super) fn unreadable(&mut self, bytes: &mut Bytes<'_>) -> Step {
        let plan = self.plan_payment(bytes)?;
        let forged = self.forge(&plan.draft, true, |tx, _, _| {
            for joinsplit in &mut tx.ironwood.as_mut()?.joinsplits {
                for output in &mut joinsplit.outputs {
                    output.enc[100] ^= 1;
                }
            }
            Some(())
        });
        let Some(draft) = forged else {
            return Ok(());
        };
        let outputs = draft
            .tx
            .ironwood
            .iter()
            .flat_map(|bundle| &bundle.joinsplits);
        let count = outputs.map(|joinsplit| joinsplit.outputs.len()).sum();
        let unreadable = Sealed {
            memo: None,
            sender: None,
        };
        self.chain.owners_made(&draft.tx, vec![unreadable; count]);
        self.offer(Plan {
            draft,
            reached: vec![Reached::UnreadableOutput],
        })
    }

    pub(super) fn attack(&mut self, bytes: &mut Bytes<'_>) -> Step {
        let attack = Attack::ALL[bytes.below(Attack::ALL.len())];
        let Some(draft) = self.attempt(attack, bytes)? else {
            return Ok(());
        };
        let refusals = self.submit(&draft)?;
        if !attack.is_refused(&refusals) {
            return Err(refused(&format!("{attack:?}"), &refusals));
        }
        self.reached.push(Reached::Attack(attack));
        Ok(())
    }

    /// A transaction for the attack, or `None` if there is no place for it now.
    fn attempt(
        &mut self,
        attack: Attack,
        bytes: &mut Bytes<'_>,
    ) -> Result<Option<Draft>, Disagreement> {
        let people = self.chain.wallets.len();
        let attacker = bytes.below(people);
        Ok(match attack {
            Attack::Replay => self.replay(bytes),
            Attack::SpendCoinAgain => {
                let coins = self.spent_coins();
                if coins.is_empty() {
                    return Ok(None);
                }
                let coin = coins[bytes.below(coins.len())].clone();
                Some(self.payment(bytes, (vec![coin], false))?.draft)
            }
            Attack::ForgedTree => Some(self.forged_tree(attacker, bytes)?),
            Attack::NoteNotInTree => {
                let draft = self.forged_tree(attacker, bytes)?;
                let real = self.last_tree().root();
                self.forge(&draft, true, |tx, _, _| {
                    tx.ironwood.as_mut()?.anchor = real;
                    Some(())
                })
            }
            Attack::OrphanAnchor => self.orphan_anchor(bytes)?,
            Attack::Expired => {
                let expiry = self.chain.ledger.state.height;
                let draft = self.plan(bytes)?.draft;
                self.forge(&draft, true, |tx, _, _| {
                    tx.expiry = expiry;
                    Some(())
                })
            }
            Attack::MoreValue => {
                let draft = self.plan(bytes)?.draft;
                let more = 1 + i64::from(bytes.u8());
                let from_orchard = bytes.bool();
                self.forge(&draft, true, |tx, _, _| more_value(tx, more, from_orchard))
            }
            Attack::OtherSpendingKey => {
                let draft = self.plan_payment(bytes)?.draft;
                let person = bytes.below(people);
                let key = self.chain.wallets[person].keys.sk;
                let own = self.chain.wallets[person].keys.old.clone();
                self.forge(&draft, true, |_, witnesses, _| {
                    let (keys, authority) = witnesses.iter_mut().find_map(joinsplit)?;
                    *authority = Authority::SpendingKey(key);
                    (*keys != own).then_some(())
                })
            }
            Attack::StaleSignature => {
                let draft = self.plan_payment(bytes)?.draft;
                let expiry = self.chain.ledger.state.height + 100;
                self.forge(&draft, false, |tx, witnesses, _| {
                    tx.expiry = expiry;
                    witnesses.iter_mut().find_map(signature).map(|_| ())
                })
            }
            Attack::PartialSignature => {
                let draft = self.plan_payment(bytes)?.draft;
                let later = bytes.bool();
                self.forge(&draft, true, |_, witnesses, _| {
                    let inputs = witnesses.iter_mut().find_map(signature)?;
                    // It leaves out the first or the last input that this JoinSplit has.
                    *inputs = match later {
                        true => inputs.end - 1..inputs.end,
                        false => inputs.start..inputs.start + 1,
                    };
                    Some(())
                })
            }
            Attack::OtherOwner => {
                let Some(plan) = self.plan_switch(bytes)? else {
                    return Ok(None);
                };
                self.other_owner(&plan.draft, attacker)
            }
            Attack::OtherRho => {
                let draft = self.plan_payment(bytes)?.draft;
                self.forge(&draft, true, |tx, witnesses, rng| {
                    let Witness::JoinSplit { outputs, .. } = &mut witnesses[0] else {
                        return None;
                    };
                    let (note, rho) = (outputs[0], wallet::new_rho(rng));
                    let (to, value) = (note.recipient(), note.value().inner());
                    outputs[0] = wallet::new_note(to, value, rho, NoteVersion::V3, rng);
                    let cmx = ExtractedNoteCommitment::from(outputs[0].commitment());
                    let joinsplits = &mut tx.ironwood.as_mut()?.joinsplits;
                    joinsplits[0].outputs[0].cmx = cmx.to_bytes();
                    Some(())
                })
            }
            Attack::SwappedProof => {
                let mut draft = self.plan(bytes)?.draft;
                let other = self.accepted.last().and_then(first_proof);
                let Some(bundle) = &mut draft.tx.ironwood else {
                    return Ok(None);
                };
                if bundle.proofs.len() > 1 && bytes.bool() {
                    bundle.proofs.swap(0, 1);
                } else if let Some(other) = other {
                    bundle.proofs[0] = other;
                } else {
                    return Ok(None);
                }
                Some(draft)
            }
            Attack::ChangedScript => {
                let mut draft = self.plan_payment(bytes)?.draft;
                let Some(bundle) = &mut draft.tx.transparent else {
                    return Ok(None);
                };
                let mut inputs = bundle.inputs.iter_mut().chain(&mut bundle.pq_inputs);
                let Some(input) = inputs.next() else {
                    return Ok(None);
                };
                input.script = vec![2, 0x52, 0x52];
                Some(draft)
            }
        })
    }

    /// A transaction that is in the chain. One that a reorganization undid may be good again.
    fn replay(&mut self, bytes: &mut Bytes<'_>) -> Option<Draft> {
        let known = self.chain.in_chain();
        let there: Vec<_> = (self.accepted.iter())
            .filter(|draft| known.contains(&draft.bytes()))
            .collect();
        (!there.is_empty()).then(|| there[bytes.below(there.len())].clone())
    }

    /// The coins that existed and do not any more.
    fn spent_coins(&self) -> Vec<(Outpoint, Coin)> {
        let mut spent = vec![];
        for draft in &self.accepted {
            let Some(bundle) = &draft.tx.transparent else {
                continue;
            };
            let legacy = draft.coins.legacy.iter().cloned().map(Coin::Legacy);
            let pq = draft.coins.pq.iter().copied().map(Coin::Pq);
            let inputs = bundle.inputs.iter().chain(&bundle.pq_inputs);
            spent.extend(inputs.map(|input| input.prevout).zip(legacy.chain(pq)));
        }
        spent.retain(|(outpoint, _)| !self.chain.ledger.state.coins.contains_key(outpoint));
        spent
    }

    /// Spends a note that only the attacker's own tree has.
    fn forged_tree(
        &mut self,
        attacker: usize,
        bytes: &mut Bytes<'_>,
    ) -> Result<Draft, Disagreement> {
        let pq = bytes.bool();
        let keys = self.chain.wallets[attacker].keys.viewing(pq);
        let address = keys.address(Diversifier::from_bytes([6; 11]), Scope::External);
        let rho = wallet::new_rho(&mut self.rng);
        let note = wallet::new_note(address, 1_000, rho, NoteVersion::V3, &mut self.rng);
        let cmx = ExtractedNoteCommitment::from(note.commitment()).to_bytes();
        let tree = NoteTree::new(&[(cmx, rho.to_bytes())]).expect("it has a note");
        let note = Received { note, position: 0 };
        let note = Spendable::Ironwood { note, pq };
        let terms = self.terms(bytes, 7);
        self.spend_one(attacker, &note, pq || bytes.bool(), &tree, terms)
    }

    /// Spends a note of a chain that a reorganization left, under its last anchor.
    fn orphan_anchor(&mut self, bytes: &mut Bytes<'_>) -> Result<Option<Draft>, Disagreement> {
        let Some(Orphan { notes, found }) = self.orphans.last().cloned() else {
            return Ok(None);
        };
        let tree = NoteTree::new(&notes).expect("the start has notes");
        if (self.chain.ledger.state.anchors).contains(&tree.root()) {
            return Ok(None);
        }
        let revealed = &self.chain.ledger.state.nullifiers[&Pool::Ironwood];
        // The newest notes are those that this chain may not have.
        let mut notes: Vec<_> = (found.into_iter())
            .filter_map(|(owner, note)| {
                let wallet = &self.chain.wallets[owner];
                let pq = wallet.is_pq(&note.note)?;
                let nullifier = note.note.nullifier(wallet.keys.viewing(pq)).to_bytes();
                (!revealed.contains(&nullifier)).then_some((owner, note, pq))
            })
            .collect();
        notes.sort_by_key(|(_, note, _)| note.position);
        let Some((owner, note, pq)) = notes.pop() else {
            return Ok(None);
        };
        let note = Spendable::Ironwood { note, pq };
        let terms = self.terms(bytes, 0);
        self.spend_one(owner, &note, pq || bytes.bool(), &tree, terms)
            .map(Some)
    }

    /// A key switch of somebody's notes that `attacker` commits to and approves.
    fn other_owner(&mut self, draft: &Draft, attacker: usize) -> Option<Draft> {
        let keys = self.chain.wallets[attacker].keys.clone();
        self.forge(draft, true, |tx, witnesses, _| {
            let Some(Witness::Approval { key, opening }) = witnesses.last_mut() else {
                return None;
            };
            let extra = opening.extra;
            let trapdoor = TrapdoorSecret::from_spending_key(&keys.sk).trapdoor(&extra);
            let commitment = KeyCommitment::derive(&keys.old, &extra, &trapdoor).to_bytes();
            let mine = Opening { extra, trapdoor };
            if key.to_bytes() == keys.sk.to_bytes() {
                return None;
            }
            *key = keys.sk;
            *opening = mine.clone();
            for witness in witnesses {
                match witness {
                    Witness::JoinSplit { authority, .. } => {
                        *authority = Authority::KeySwitch(mine.clone());
                    }
                    Witness::Orchard { opening, .. } => *opening = mine.clone(),
                    _ => {}
                }
            }
            tx.ironwood.as_mut()?.commitment = Some(commitment);
            Some(())
        })
    }
}

fn joinsplit(witness: &mut Witness) -> Option<(&orchard::keys::FullViewingKey, &mut Authority)> {
    match witness {
        Witness::JoinSplit {
            keys, authority, ..
        } => Some((keys, authority)),
        _ => None,
    }
}

fn signature(witness: &mut Witness) -> Option<&mut std::ops::Range<u16>> {
    match joinsplit(witness)?.1 {
        Authority::Signature { inputs, .. } => Some(inputs),
        _ => None,
    }
}

fn first_proof(draft: &Draft) -> Option<Vec<u8>> {
    draft.tx.ironwood.as_ref()?.proofs.first().cloned()
}

/// Takes `more` from a pool than the notes have, for the fee.
fn more_value(tx: &mut Transaction, more: i64, from_orchard: bool) -> Option<()> {
    let fee = tx.delta(FEE.0).checked_neg()?.checked_add(more)?;
    if tx.sapling.is_some() {
        for (id, delta) in &mut tx.deltas {
            match *id {
                SAPLING => *delta += more,
                FEE => *delta -= more,
                _ => {}
            }
        }
        return Some(());
    }
    if let (Some(bundle), true) = (&mut tx.orchard, from_orchard) {
        bundle.spends[0].balance += more;
    }
    settle(tx, tx.delta(TRANSPARENT.0), fee);
    Some(())
}
