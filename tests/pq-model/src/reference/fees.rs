//! The fee that a node asks for before it relays a transaction. ZIP 317 gives the part of
//! the transparent bundle; the rest is a price for each proof.

use super::*;

/// The fee in zatoshis for one action.
pub(crate) const PER_ACTION: u64 = 400;

fn compact_len(n: usize) -> u128 {
    match n {
        0..=0xfc => 1,
        0xfd..=0xffff => 3,
        _ => 5,
    }
}

impl Transparent {
    /// Input weights in fifths of a byte, after discounts, and actions for outputs.
    pub(crate) fn fee_weights(&self) -> (u128, u128, u128) {
        // An outpoint, a sequence number and the byte that selects a digest, with its length.
        let size = |input: &Input| {
            36 + 4 + 2 + compact_len(input.script.len()) + input.script.len() as u128
        };
        let legacy: u128 = self.inputs.iter().map(size).sum();
        let shared = |index: usize| self.shared && index > 0;
        // Bytes in fifths of a legacy byte. A PQ input that carries no signature of its own
        // counts like a legacy one.
        let pq: u128 = (self.pq_inputs.iter().enumerate())
            .map(|(index, input)| size(input) * if shared(index) { 5 } else { 1 })
            .sum();
        let (coins, outputs) = (
            self.pq_inputs.len() as u128,
            (self.outputs.len() + self.pq_outputs.len()) as u128,
        );
        // Half the price of the PQ coins that it removes from the set, net of its outputs.
        let discount = match coins >= 2 && coins > outputs {
            true => pq * (coins - outputs) / (2 * coins),
            false => 0,
        };

        let legacy_outputs = (self.outputs.iter())
            .map(|out| 8 + compact_len(out.script.len()) + out.script.len() as u128);
        let created = legacy_outputs.sum::<u128>() + 42 * self.pq_outputs.len() as u128;
        (5 * legacy, pq - discount, created.div_ceil(34))
    }

    pub(crate) fn actions(&self) -> u128 {
        let (legacy, pq, outputs) = self.fee_weights();
        (legacy + pq).div_ceil(800).max(outputs)
    }
}

impl Transaction {
    /// The least fee for a valid transaction.
    pub fn minimum_fee(&self) -> u64 {
        let spends = (self.orchard.as_ref()).map_or(0, |bundle| bundle.spends.len() as u64);
        let joinsplits = self.ironwood.iter().flat_map(|bundle| &bundle.joinsplits);
        let proofs: u64 = match self.kind() {
            Kind::Withdrawal => 140,
            Kind::KeySwitch => 120 + 180 * joinsplits.count() as u64 + 170 * spends,
            Kind::Payment => joinsplits
                .map(|js| if js.nullifiers.len() == 2 { 160 } else { 200 })
                .sum(),
        };
        let coins = match (self.kind(), &self.transparent) {
            (Kind::Payment, Some(bundle)) => bundle.actions() as u64,
            _ => 0,
        };
        PER_ACTION * (proofs + coins)
    }
}
