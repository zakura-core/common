//! The choices in a history: who does what, with which amounts, and what an attacker tries.

mod attacks;
mod start;

use std::collections::{BTreeMap, BTreeSet};

use rand::{SeedableRng, rngs::StdRng};

use super::{
    chain::{Chain, Event, Route},
    coverage::Reached,
    ledger::{Coin, Leaf, Outpoint, Pool, Refusal},
    mutations::Mistake,
    wallet::{self, Draft, JoinSplitPlan, NoteTree, Payee, PaymentPart, Received, Terms},
};
use crate::{
    cases::Spends,
    comparison::{Check, Disagreement},
    input::Input as Bytes,
    reference::{Coins, Input, Kind, LegacyOutput, PqCoin, Transaction, Transparent},
};

/// The most steps of one history.
const STEPS: usize = 24;

type Step = Result<(), Disagreement>;

/// A history as it goes on.
pub struct History {
    pub chain: Chain,
    pub reached: Vec<Reached>,
    rng: StdRng,
    /// The chains that a reorganization left.
    orphans: Vec<Orphan>,
    /// The transactions that a reorganization undid.
    undone: Vec<Vec<u8>>,
    /// Every accepted transaction.
    accepted: Vec<Draft>,
    withdrawn: BTreeSet<Outpoint>,
    /// The kind of transaction that made each Ironwood note.
    makers: BTreeMap<u32, Route>,
}

/// The end of a chain that a reorganization left.
#[derive(Clone)]
struct Orphan {
    /// Its Ironwood notes.
    notes: Vec<Leaf>,
    /// The notes that each wallet had found there.
    found: Vec<(usize, Received)>,
}

/// A transaction from an honest wallet, with what it stands for.
struct Plan {
    draft: Draft,
    reached: Vec<Reached>,
}

fn failed(what: &str) -> impl Fn(String) -> Disagreement {
    move |error| {
        Disagreement::new(
            Check::History,
            format!("the wallet cannot build {what}: {error}"),
        )
    }
}

/// Any amount up to `most`, often at an edge.
fn amount(bytes: &mut Bytes<'_>, most: u64) -> u64 {
    match bytes.below(8) {
        0 => 0,
        1 => most.min(1),
        2 => most,
        3 => most / 2,
        _ => bytes.u64() % (most + 1),
    }
}

/// Divides `total` into `parts`. The last takes what is left.
fn divide(bytes: &mut Bytes<'_>, total: u64, parts: usize) -> Vec<u64> {
    let mut left = total;
    (1..=parts)
        .map(|part| {
            let share = if part == parts {
                left
            } else {
                amount(bytes, left)
            };
            left -= share;
            share
        })
        .collect()
}

fn value(note: &Received) -> u64 {
    note.note.value().inner()
}

impl History {
    /// The history that these bytes choose.
    pub fn run(bytes: &mut Bytes<'_>, mistake: Mistake) -> Result<Self, Disagreement> {
        let mut rng = StdRng::from_seed({
            let mut seed = [0; 32];
            seed[..8].copy_from_slice(&bytes.array::<8>());
            seed
        });
        let chain = start::chain(bytes, &mut rng, mistake)?;
        let mut history = Self {
            chain,
            reached: vec![],
            rng,
            orphans: vec![],
            undone: vec![],
            accepted: vec![],
            withdrawn: BTreeSet::new(),
            makers: BTreeMap::new(),
        };
        for _ in 0..STEPS {
            if bytes.is_empty() {
                break;
            }
            history.step(bytes)?;
        }
        Ok(history)
    }

    fn step(&mut self, bytes: &mut Bytes<'_>) -> Step {
        match bytes.below(16) {
            0..=2 => {
                self.chain.mine();
                Ok(())
            }
            3 => self.reorganize(bytes),
            4 => self.resubmit(),
            5..=9 => {
                let plan = self.plan(bytes)?;
                self.offer(plan)
            }
            10 => self.unreadable(bytes),
            11 | 12 => self.spend_again(bytes),
            13 => self.change(bytes),
            _ => self.attack(bytes),
        }
    }

    /// A transaction that an honest wallet can make now.
    fn plan(&mut self, bytes: &mut Bytes<'_>) -> Result<Plan, Disagreement> {
        let plan = match bytes.below(6) {
            0 => self.plan_withdrawal(bytes)?,
            1 | 2 => self.plan_switch(bytes)?,
            _ => None,
        };
        match plan {
            Some(plan) => Ok(plan),
            None => self.plan_payment(bytes),
        }
    }

    /// Submits what an honest wallet made, which must be accepted.
    fn offer(&mut self, plan: Plan) -> Step {
        let refusals = self.submit(&plan.draft)?;
        if !refusals.is_empty() {
            let kind = plan.draft.tx.kind();
            return Err(Disagreement::new(
                Check::History,
                format!("an honest {kind:?} is refused: {refusals:?}"),
            ));
        }
        self.reached.extend(plan.reached);
        Ok(())
    }

    fn submit(&mut self, draft: &Draft) -> Result<BTreeSet<Refusal>, Disagreement> {
        let first = self.chain.ledger.state.notes.len();
        let refusals = self.chain.submit(&draft.bytes())?;
        if refusals.is_empty() {
            let made = first..self.chain.ledger.state.notes.len();
            let route = Route::from(draft.tx.kind());
            (self.makers).extend(made.map(|position| (position as u32, route)));
            if draft.tx.kind() == Kind::Withdrawal {
                let mut outpoint = [0; 36];
                outpoint[..32].copy_from_slice(&draft.tx.txid());
                self.withdrawn.insert(outpoint);
            }
            self.accepted.push(draft.clone());
        }
        Ok(refusals)
    }

    fn terms(&self, bytes: &mut Bytes<'_>, fee: u64) -> Terms {
        let next = self.chain.ledger.state.height + 1;
        Terms {
            fee: fee as i64,
            expiry: [0, next, next + 2, next + 40][bytes.below(4)],
        }
    }

    /// The Ironwood tree of the last block, or of one before it.
    fn tree(&mut self, bytes: &mut Bytes<'_>) -> NoteTree {
        let mut lengths: Vec<_> = self.chain.lengths().collect();
        let last = lengths.pop().expect("the start has notes");
        let length = match bytes.one_in(4) && !lengths.is_empty() {
            true => lengths[bytes.below(lengths.len())],
            false => last,
        };
        if length < last {
            self.reached.push(Reached::OlderAnchor);
        }
        NoteTree::new(&self.chain.ledger.state.notes[..length]).expect("it has notes")
    }

    /// The notes of `owner` that a transaction with this tree can spend.
    fn spendable(&self, owner: usize, pq: bool, tree: &NoteTree) -> Vec<Received> {
        let wallet = &self.chain.wallets[owner];
        let revealed = &self.chain.ledger.state.nullifiers[&Pool::Ironwood];
        (wallet.received.iter())
            .filter(|note| (note.position as usize) < tree.len())
            .filter(|note| wallet.is_pq(&note.note) == Some(pq))
            .filter(|note| match value(note) {
                0 => {
                    let nullifier = note.note.nullifier(wallet.keys.viewing(pq));
                    !revealed.contains(&nullifier.to_bytes())
                }
                _ => {
                    let id = (Pool::Ironwood, note.position);
                    self.chain.truth.unspent.contains_key(&id)
                }
            })
            .copied()
            .collect()
    }

    fn payee(&mut self, bytes: &mut Bytes<'_>, sender: usize, value: u64) -> Payee {
        let choice = bytes.u8();
        let person = usize::from(choice) % self.chain.wallets.len();
        // Few payments still go to an old address.
        let pq = choice & 0x70 != 0;
        self.payee_at(person, pq, choice & 0x80 != 0, sender, value)
    }

    fn payee_at(&self, to: usize, pq: bool, change: bool, sender: usize, value: u64) -> Payee {
        use orchard::keys::{Diversifier, Scope};
        let scope = if change {
            Scope::Internal
        } else {
            Scope::External
        };
        let keys = &self.chain.wallets[to].keys;
        let sender = &self.chain.wallets[sender].keys.old;
        Payee {
            address: (keys.viewing(pq)).address(Diversifier::from_bytes([to as u8; 11]), scope),
            value,
            memo: [value as u8; 512],
            sender: (!value.is_multiple_of(3)).then(|| sender.to_ovk(scope)),
        }
    }

    fn plan_withdrawal(&mut self, bytes: &mut Bytes<'_>) -> Result<Option<Plan>, Disagreement> {
        let owner = bytes.below(self.chain.wallets.len());
        let unspent = &self.chain.truth.unspent;
        let mut notes: Vec<_> = (self.chain.wallets[owner].sapling.iter())
            .filter(|note| unspent.contains_key(&(Pool::Sapling, note.position)))
            .cloned()
            .collect();
        notes.truncate(1 + bytes.below(2));
        let total: u64 = notes.iter().map(|note| note.note.value().inner()).sum();
        if total < 2 {
            return Ok(None);
        }
        let fee = 1 + amount(bytes, total - 2);
        let output = PqCoin {
            value: (total - fee) as i64,
            commitment: start::LOCKS[bytes.below(2)],
        };
        let terms = self.terms(bytes, fee);
        let draft = wallet::withdraw(&mut self.chain, owner, &notes, output, terms, &mut self.rng)
            .map_err(failed("a withdrawal"))?;
        Ok(Some(Plan {
            draft,
            reached: vec![Reached::Withdrawal(notes.len())],
        }))
    }

    fn plan_switch(&mut self, bytes: &mut Bytes<'_>) -> Result<Option<Plan>, Disagreement> {
        let owner = bytes.below(self.chain.wallets.len());
        let tree = self.tree(bytes);
        let mut old = self.spendable(owner, false, &tree);
        let unspent = &self.chain.truth.unspent;
        let mut orchard: Vec<_> = (self.chain.wallets[owner].orchard.iter())
            .filter(|note| unspent.contains_key(&(Pool::Orchard, note.position)))
            .cloned()
            .collect();
        if old.is_empty() && orchard.is_empty() {
            return Ok(None);
        }
        let (joinsplits, groups) = (1 + bytes.below(3), bytes.below(4));
        let mut total = 0;
        let mut inputs = vec![vec![]; joinsplits];
        for index in 0..old.len().min(10) {
            // Leave some notes for a later transaction.
            if index == 0 || !bytes.one_in(4) {
                let note = old.pop().expect("the range ends with the notes");
                total += value(&note);
                inputs[index % joinsplits].push(note);
            }
        }
        let mut spends = vec![vec![]; groups];
        for index in 0..orchard.len() * groups.min(1) {
            let note = orchard.pop().expect("the range ends with the notes");
            total += note.note.value().inner();
            spends[index % groups].push(note);
        }
        let fee = self.fee(bytes, total);
        let shares = divide(bytes, total - fee, 2 * joinsplits);
        let plans: Vec<_> = (inputs.into_iter().zip(shares.chunks(2)))
            .map(|(inputs, shares)| JoinSplitPlan {
                inputs,
                size: (10, 2),
                outputs: (shares.iter())
                    .map(|share| self.payee_at(owner, true, bytes.bool(), owner, *share))
                    .collect(),
            })
            .collect();
        let terms = self.terms(bytes, fee);
        let draft = wallet::switch(
            &mut self.chain,
            owner,
            &tree,
            &plans,
            &spends,
            terms,
            &mut self.rng,
        )
        .map_err(failed("a key switch"))?;
        let mut reached = self.spends_of(plans.iter().flat_map(|plan| &plan.inputs));
        reached.push(Reached::Switch {
            joinsplits,
            orchard: groups,
        });
        Ok(Some(Plan { draft, reached }))
    }

    fn fee(&self, bytes: &mut Bytes<'_>, total: u64) -> u64 {
        [0, 1, 40_000, total / 4][bytes.below(4)].min(total)
    }

    fn spends_of<'a>(&self, notes: impl Iterator<Item = &'a Received>) -> Vec<Reached> {
        notes
            .filter(|note| value(note) != 0)
            .filter_map(|note| self.makers.get(&note.position))
            .map(|route| Reached::SpendsNoteOf(*route))
            .collect()
    }

    fn plan_payment(&mut self, bytes: &mut Bytes<'_>) -> Result<Plan, Disagreement> {
        let coins = self.pick_coins(bytes);
        self.payment(bytes, coins)
    }

    /// Coins for the inputs of a payment, and whether they share an authorization.
    fn pick_coins(&self, bytes: &mut Bytes<'_>) -> (Vec<(Outpoint, Coin)>, bool) {
        let choice = bytes.below(8);
        let all = || self.chain.ledger.state.coins.iter();
        let some = |count: usize, kind: fn(&Coin) -> bool| -> Vec<_> {
            // The newest ones are often those that a withdrawal made.
            let coins = all().filter(|(_, coin)| kind(coin));
            let (mut old, new): (Vec<_>, Vec<_>) =
                coins.partition(|(outpoint, _)| !self.withdrawn.contains(*outpoint));
            let mut coins = new;
            coins.append(&mut old);
            (coins.into_iter().take(count))
                .map(|(outpoint, coin)| (*outpoint, coin.clone()))
                .collect()
        };
        let legacy: fn(&Coin) -> bool = |coin| matches!(coin, Coin::Legacy(_));
        let pq: fn(&Coin) -> bool = |coin| matches!(coin, Coin::Pq(_));
        let one_lock: fn(&Coin) -> bool =
            |coin| matches!(coin, Coin::Pq(coin) if coin.commitment == start::LOCKS[0]);
        let count = 1 + bytes.below(2);
        match choice {
            0..=2 => (vec![], false),
            3 => (some(count, legacy), false),
            4 | 5 => (some(count, pq), false),
            6 => match some(count + 1, one_lock) {
                coins if coins.len() < 2 => (vec![], false),
                coins => (coins, true),
            },
            _ => ([some(count, legacy), some(count, pq)].concat(), false),
        }
    }

    fn payment(
        &mut self,
        bytes: &mut Bytes<'_>,
        (coins, shared): (Vec<(Outpoint, Coin)>, bool),
    ) -> Result<Plan, Disagreement> {
        let tree = self.tree(bytes);
        let mut parts = vec![];
        let mut taken = BTreeSet::new();
        let mut total: u64 = coins.iter().map(|(_, coin)| coin.value() as u64).sum();
        for _ in 0..[1, 1, 2, 3][bytes.below(4)] {
            let payer = bytes.below(self.chain.wallets.len());
            let size = if bytes.bool() { 5 } else { 2 };
            let pq = !bytes.one_in(4);
            let most = bytes.below(size + 1);
            let inputs: Vec<_> = (self.spendable(payer, pq, &tree).into_iter())
                .filter(|note| !taken.contains(&note.position))
                .take(most)
                .collect();
            taken.extend(inputs.iter().map(|note| note.position));
            total += inputs.iter().map(value).sum::<u64>();
            let joinsplit = JoinSplitPlan {
                inputs,
                size: (size, size),
                outputs: vec![],
            };
            parts.push(PaymentPart {
                payer,
                pq,
                joinsplit,
            });
        }
        let fee = self.fee(bytes, total);
        let mut left = total - fee;
        let (bundle, spent, spends) = transparent(bytes, &coins, shared, &mut left);
        let outputs = parts.iter().map(|part| part.joinsplit.size.1).sum();
        let mut shares = divide(bytes, left, outputs).into_iter();
        for part in &mut parts {
            for share in shares.by_ref().take(part.joinsplit.size.1) {
                let payee = self.payee(bytes, part.payer, share);
                part.joinsplit.outputs.push(payee);
            }
        }
        let sign_all = bytes.one_in(3);
        let terms = self.terms(bytes, fee);
        let draft = wallet::pay(
            &mut self.chain,
            &tree,
            &parts,
            bundle.as_ref(),
            spent,
            sign_all,
            terms,
            &mut self.rng,
        )
        .map_err(failed("a payment"))?;

        let mut reached = self.spends_of(parts.iter().flat_map(|part| &part.joinsplit.inputs));
        let has = |size| parts.iter().any(|part| part.joinsplit.size.0 == size);
        reached.push(Reached::Payment {
            two: has(2),
            five: has(5),
            spends,
        });
        let payers: BTreeSet<_> = (parts.iter())
            .filter(|part| part.pq && !part.joinsplit.inputs.is_empty())
            .map(|part| part.payer)
            .collect();
        if payers.len() > 1 && !sign_all {
            reached.push(Reached::SeveralPayers);
        }
        if (parts.iter()).any(|part| !part.pq && part.joinsplit.inputs.iter().any(|n| value(n) > 0))
        {
            reached.push(Reached::PaysOldNotes);
        }
        if (coins.iter()).any(|(outpoint, _)| self.withdrawn.contains(outpoint)) {
            reached.push(Reached::ShieldsWithdrawal);
        }
        Ok(Plan { draft, reached })
    }

    fn reorganize(&mut self, bytes: &mut Bytes<'_>) -> Step {
        let depth = self.chain.ledger.depth();
        let notes = self.chain.ledger.state.notes.clone();
        // Only the notes of finished blocks had an anchor.
        let anchored = self.chain.lengths().last().expect("the start has notes");
        let found = (self.chain.wallets.iter().enumerate())
            .flat_map(|(owner, wallet)| wallet.received.iter().map(move |note| (owner, *note)))
            .filter(|(_, note)| (note.position as usize) < anchored)
            .collect();
        self.orphans.push(Orphan {
            notes: notes[..anchored].to_vec(),
            found,
        });
        let undone = self.chain.roll_back(1 + bytes.below(depth.clamp(1, 4)))?;
        self.undone.extend(undone);
        let kept = self.chain.ledger.state.notes.len() as u32;
        self.makers.retain(|position, _| *position < kept);
        self.reached.push(Reached::Reorganized);
        // The other chain is longer.
        self.chain.mine();
        Ok(())
    }

    /// Offers a transaction that a reorganization undid. Its anchor or its coins may be gone.
    fn resubmit(&mut self) -> Step {
        if self.undone.is_empty() {
            return Ok(());
        }
        let bytes = self.undone.remove(0);
        let tx = Transaction::decode(&bytes).expect("it was accepted");
        let coins = self.chain.ledger.coins(&tx).unwrap_or_default();
        let refusals = self.submit(&Draft { tx, coins })?;
        let accepted = refusals.is_empty();
        self.reached.push(Reached::Resubmitted { accepted });
        Ok(())
    }

    /// The transactions that were accepted and are still in the chain or were undone.
    pub fn accepted(&self) -> &[Draft] {
        &self.accepted
    }

    /// The number of transactions that the chain refused.
    pub fn refused(&self) -> usize {
        let refused = |event: &&Event| matches!(event, Event::Submitted { refusals, .. } if !refusals.is_empty());
        self.chain.events.iter().filter(refused).count()
    }
}

/// A transparent bundle that spends `coins`, and makes some from `left`.
fn transparent(
    bytes: &mut Bytes<'_>,
    coins: &[(Outpoint, Coin)],
    shared: bool,
    left: &mut u64,
) -> (Option<Transparent>, Coins, Spends) {
    let mut bundle = Transparent {
        shared,
        ..Transparent::default()
    };
    let mut spent = Coins::default();
    for (prevout, coin) in coins {
        let mut input = Input {
            prevout: *prevout,
            sequence: u32::MAX,
            // One push of two bytes, which the script interpreter reads.
            script: vec![2, 0x51, 0x51],
        };
        match coin {
            Coin::Legacy(coin) => {
                bundle.inputs.push(input);
                spent.legacy.push(coin.clone());
            }
            Coin::Pq(coin) => {
                if shared && !bundle.pq_inputs.is_empty() {
                    input.script.clear();
                }
                bundle.pq_inputs.push(input);
                spent.pq.push(*coin);
            }
        }
    }
    let spends = match (bundle.inputs.is_empty(), bundle.pq_inputs.is_empty()) {
        (true, true) => Spends::None,
        (false, true) => Spends::Legacy,
        (true, false) if shared => Spends::Shared,
        (true, false) => Spends::Pq,
        (false, false) => Spends::LegacyAndPq,
    };
    let choice = bytes.below(8);
    let mut take = |bytes: &mut Bytes<'_>| {
        let value = amount(bytes, *left);
        *left -= value;
        value as i64
    };
    if choice & 1 == 1 && choice > 2 {
        bundle.outputs.push(LegacyOutput {
            value: take(bytes),
            script: vec![0x76; 25],
        });
    }
    if choice & 2 == 2 && choice > 2 {
        bundle.pq_outputs.push(PqCoin {
            value: take(bytes),
            commitment: start::LOCKS[bytes.below(2)],
        });
    }
    let empty = !bundle.has_inputs() && bundle.outputs.is_empty() && bundle.pq_outputs.is_empty();
    ((!empty).then_some(bundle), spent, spends)
}
