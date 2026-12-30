//! Choose payment inputs, recipients and transparent outputs.
use super::*;

impl Generator<'_> {
    pub(super) fn plan_payment(&mut self, bytes: &mut Bytes<'_>) -> Result<Draft, Disagreement> {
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

    pub(super) fn payment(
        &mut self,
        bytes: &mut Bytes<'_>,
        (coins, shared): (Vec<(Outpoint, Coin)>, bool),
    ) -> Result<Draft, Disagreement> {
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
        let (bundle, spent) = transparent(bytes, &coins, shared, &mut left);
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
            self.chain,
            &tree,
            &parts,
            bundle.as_ref(),
            spent,
            sign_all,
            terms,
            self.rng,
        )
        .map_err(failed("a payment"))?;
        Ok(draft)
    }
}

/// A transparent bundle that spends `coins`, and makes some from `left`.
fn transparent(
    bytes: &mut Bytes<'_>,
    coins: &[(Outpoint, Coin)],
    shared: bool,
    left: &mut u64,
) -> (Option<Transparent>, Coins) {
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
    ((!empty).then_some(bundle), spent)
}
