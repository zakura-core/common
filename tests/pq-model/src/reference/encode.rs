//! The wire encoding.

use super::*;

pub fn compact(out: &mut Vec<u8>, n: usize) {
    match n {
        0..=0xfc => out.push(n as u8),
        0xfd..=0xffff => {
            out.push(0xfd);
            out.extend((n as u16).to_le_bytes());
        }
        _ => {
            out.push(0xfe);
            out.extend((n as u32).to_le_bytes());
        }
    }
}

pub fn prefixed(out: &mut Vec<u8>, bytes: &[u8]) {
    compact(out, bytes.len());
    out.extend(bytes);
}

pub fn id(out: &mut Vec<u8>, (kind, variant): Id) {
    compact(out, kind as usize);
    compact(out, variant as usize);
}

pub fn coin(out: &mut Vec<u8>, coin: &PqCoin) {
    out.extend(coin.value.to_le_bytes());
    // Format 0 and the scheme of a Bonsai key.
    out.extend([0, 1]);
    out.extend(coin.commitment);
}

/// One entry of the effecting or the authorizing map.
pub type Entry = (Id, Vec<u8>);

impl Transparent {
    pub(super) fn pq_effects(&self) -> Vec<u8> {
        let mut out = vec![];
        compact(&mut out, self.pq_inputs.len());
        for input in &self.pq_inputs {
            out.extend(input.prevout);
            out.extend(input.sequence.to_le_bytes());
        }
        compact(&mut out, self.pq_outputs.len());
        for output in &self.pq_outputs {
            coin(&mut out, output);
        }
        out
    }

    fn effects(&self) -> Vec<u8> {
        let mut out = vec![];
        compact(&mut out, self.inputs.len());
        for input in &self.inputs {
            out.extend(input.prevout);
            out.extend(input.sequence.to_le_bytes());
        }
        compact(&mut out, self.outputs.len());
        for output in &self.outputs {
            out.extend(output.value.to_le_bytes());
            prefixed(&mut out, &output.script);
        }
        out.extend(self.pq_effects());
        if self.has_inputs() {
            out.extend(self.lock_time.to_le_bytes());
        }
        out
    }

    pub(super) fn legacy_auth(&self) -> Vec<u8> {
        let mut out = vec![];
        for input in &self.inputs {
            out.extend([1, 0]);
            prefixed(&mut out, &input.script);
        }
        out
    }

    pub(super) fn pq_auth(&self) -> Vec<u8> {
        let mut out = vec![];
        for input in &self.pq_inputs {
            out.extend([1, u8::from(self.shared)]);
            prefixed(&mut out, &input.script);
        }
        out
    }
}

impl Sapling {
    pub(super) fn effects(&self) -> Vec<u8> {
        [self.root, self.nullifiers[0], self.nullifiers[1]].concat()
    }
}

impl Orchard {
    /// The spends without their number.
    pub(super) fn spends(&self) -> Vec<u8> {
        let mut out = vec![];
        for spend in &self.spends {
            out.extend(spend.nullifiers.concat());
            out.extend(spend.balance.to_le_bytes());
        }
        out
    }

    pub(crate) fn auth(&self) -> Vec<u8> {
        let mut out = self.anchor.to_vec();
        for proof in &self.proofs {
            prefixed(&mut out, proof);
        }
        out
    }
}

impl Ironwood {
    /// The byte that says what the JoinSplits do, and the commitment of a key switch.
    pub(super) fn tag(&self) -> Vec<u8> {
        match &self.commitment {
            None => vec![1],
            Some(commitment) => [&[3][..], commitment].concat(),
        }
    }

    fn effects(&self) -> Vec<u8> {
        let mut out = vec![];
        compact(&mut out, self.joinsplits.len());
        for joinsplit in &self.joinsplits {
            compact(&mut out, joinsplit.nullifiers.len());
            compact(&mut out, joinsplit.outputs.len());
            out.extend(joinsplit.nullifiers.concat());
            out.extend(joinsplit.balance.to_le_bytes());
            for output in &joinsplit.outputs {
                out.extend(output.cmx);
                out.extend(output.epk);
                out.extend(&output.enc);
                out.extend(output.out);
            }
        }
        out.extend(self.tag());
        for output in self.joinsplits.iter().flat_map(|js| &js.outputs) {
            out.extend(&output.payload);
        }
        out
    }

    pub(crate) fn auth(&self) -> Vec<u8> {
        let mut out = self.anchor.to_vec();
        for proof in self.proofs.iter().chain(&self.approval) {
            prefixed(&mut out, proof);
        }
        out
    }
}

impl Transaction {
    /// The entries of both maps, in order.
    pub fn entries(&self) -> (Vec<Entry>, Vec<Entry>) {
        let (mut effects, mut auth) = (vec![], vec![]);
        if let Some(transparent) = &self.transparent {
            effects.push((TRANSPARENT, transparent.effects()));
            if transparent.has_inputs() {
                let bytes = [transparent.legacy_auth(), transparent.pq_auth()].concat();
                auth.push((TRANSPARENT, bytes));
            }
        }
        if let Some(sapling) = &self.sapling {
            effects.push((SAPLING, sapling.effects()));
            auth.push((SAPLING, sapling.proof.clone()));
        }
        if let Some(orchard) = &self.orchard {
            let mut bytes = vec![];
            compact(&mut bytes, orchard.spends.len());
            bytes.extend(orchard.spends());
            effects.push((ORCHARD, bytes));
            auth.push((ORCHARD, orchard.auth()));
        }
        if let Some(ironwood) = &self.ironwood {
            effects.push((IRONWOOD, ironwood.effects()));
            auth.push((IRONWOOD, ironwood.auth()));
        }
        (effects, auth)
    }

    pub fn encode(&self) -> Vec<u8> {
        let (effects, auth) = self.entries();
        self.encode_entries(&effects, &auth)
    }

    /// The encoding with other maps, for transactions that no value of this type stands for.
    pub fn encode_entries(&self, effects: &[Entry], auth: &[Entry]) -> Vec<u8> {
        let mut out = self.header().to_vec();
        compact(&mut out, self.deltas.len());
        out.extend(self.delta_bytes());
        for map in [effects, auth] {
            compact(&mut out, map.len());
            for (bundle, bytes) in map {
                id(&mut out, *bundle);
                prefixed(&mut out, bytes);
            }
        }
        out
    }

    pub(super) fn header(&self) -> [u8; 16] {
        let mut out = [0; 16];
        for (word, value) in out.as_chunks_mut::<4>().0.iter_mut().zip([
            V7_HEADER,
            V7_VERSION_GROUP,
            self.branch,
            self.expiry,
        ]) {
            *word = value.to_le_bytes();
        }
        out
    }

    pub(super) fn delta_bytes(&self) -> Vec<u8> {
        let mut out = vec![];
        for (bundle, value) in &self.deltas {
            id(&mut out, *bundle);
            out.extend(value.to_le_bytes());
        }
        out
    }
}
