//! Choose notes for withdrawals and key switches.
use super::*;

impl Generator<'_> {
    pub(super) fn plan_withdrawal(
        &mut self,
        bytes: &mut Bytes<'_>,
    ) -> Result<Option<Draft>, Disagreement> {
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
        let draft = wallet::withdraw(self.chain, owner, &notes, output, terms, self.rng)
            .map_err(failed("a withdrawal"))?;
        Ok(Some(draft))
    }

    pub(super) fn plan_switch(
        &mut self,
        bytes: &mut Bytes<'_>,
    ) -> Result<Option<Draft>, Disagreement> {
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
        let draft = wallet::switch(self.chain, owner, &tree, &plans, &spends, terms, self.rng)
            .map_err(failed("a key switch"))?;
        Ok(Some(draft))
    }
}
