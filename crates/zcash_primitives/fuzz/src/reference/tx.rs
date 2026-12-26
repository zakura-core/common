//! Independent model of v7 transparent transactions and PQ signature digests.
//!
//! The model computes digests and checks spends without calling `zcash_primitives`.
//! Under variant 0 each PQ input signs its own digest. From NU9, all PQ inputs
//! can select variant 1 and share one digest. Only the first input carries a
//! script in that case.
//!
//! The model covers transactions whose bundles are the transparent bundle (0, 0) and
//! value-only bundles such as the fee bundle (5, 0). Shielded and coinbase bundles are out
//! of scope: their digests are opaque to the transparent spend rules.

use super::script::{self, Coin, Reason, SpendContext, SpendVerdict};
use crate::planted::{self, Plant};

pub const V7_HEADER: u32 = 0x8000_0007;
pub const V7_VERSION_GROUP_ID: u32 = 0x8787_a320;
pub const MAX_MONEY: i64 = 21_000_000 * 100_000_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegacyInput {
    pub prevout: [u8; 36],
    pub sequence: u32,
    pub sighash_info: Vec<u8>,
    pub script_sig: Vec<u8>,
    /// The coin it spends, from the verifier's set of unspent outputs.
    pub coin_value: i64,
    pub coin_script: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegacyOutput {
    pub value: i64,
    pub script: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqInput {
    pub prevout: [u8; 36],
    pub sequence: u32,
    pub sighash_info: Vec<u8>,
    pub script: Vec<u8>,
    /// The PQ coin it spends, from the verifier's set of unspent outputs.
    pub coin: Coin,
    /// The harness's name for this input, which follows it when inputs move. Not encoded.
    pub id: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqOutput {
    pub value: i64,
    pub format: u8,
    pub scheme: u8,
    pub commitment: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tx {
    pub header: u32,
    pub version_group_id: u32,
    pub branch_id: u32,
    pub expiry_height: u32,
    /// `mValuePoolDeltas`: (bundleType, bundleVariant, value), in encoding order.
    pub value_pool_deltas: Vec<(u64, u64, i64)>,
    pub legacy_inputs: Vec<LegacyInput>,
    pub legacy_outputs: Vec<LegacyOutput>,
    pub pq_inputs: Vec<PqInput>,
    pub pq_outputs: Vec<PqOutput>,
    pub lock_time: u32,
}

pub fn compact_size(out: &mut Vec<u8>, n: u64) {
    match n {
        0..=0xfc => out.push(n as u8),
        0xfd..=0xffff => {
            out.push(0xfd);
            out.extend_from_slice(&(n as u16).to_le_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            out.push(0xfe);
            out.extend_from_slice(&(n as u32).to_le_bytes());
        }
        _ => {
            out.push(0xff);
            out.extend_from_slice(&n.to_le_bytes());
        }
    }
}

fn with_len(out: &mut Vec<u8>, data: &[u8]) {
    compact_size(out, data.len() as u64);
    out.extend_from_slice(data);
}

fn blake(personal: &[u8; 16], data: &[u8]) -> [u8; 32] {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(personal)
        .hash(data)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn coin_bytes(out: &mut Vec<u8>, value: i64, format: u8, scheme: u8, commitment: &[u8; 32]) {
    out.extend_from_slice(&value.to_le_bytes());
    out.push(format);
    out.push(scheme);
    out.extend_from_slice(commitment);
}

impl Tx {
    pub fn has_inputs(&self) -> bool {
        !self.legacy_inputs.is_empty() || !self.pq_inputs.is_empty()
    }

    pub fn has_transparent_bundle(&self) -> bool {
        self.has_inputs() || !self.legacy_outputs.is_empty() || !self.pq_outputs.is_empty()
    }

    /// "Transparent Effecting Data".
    pub fn transparent_effects(&self) -> Vec<u8> {
        let mut out = Vec::new();
        compact_size(&mut out, self.legacy_inputs.len() as u64);
        for i in &self.legacy_inputs {
            out.extend_from_slice(&i.prevout);
            out.extend_from_slice(&i.sequence.to_le_bytes());
        }
        compact_size(&mut out, self.legacy_outputs.len() as u64);
        for o in &self.legacy_outputs {
            out.extend_from_slice(&o.value.to_le_bytes());
            with_len(&mut out, &o.script);
        }
        out.extend_from_slice(&self.pq_effects());
        if self.has_inputs() {
            out.extend_from_slice(&self.lock_time.to_le_bytes());
        }
        out
    }

    /// `pq_in_count`, `pq_in_effecting`, `pq_out_count` and `pq_out`, as serialized.
    fn pq_effects(&self) -> Vec<u8> {
        let mut out = Vec::new();
        compact_size(&mut out, self.pq_inputs.len() as u64);
        for i in &self.pq_inputs {
            out.extend_from_slice(&i.prevout);
            out.extend_from_slice(&i.sequence.to_le_bytes());
        }
        compact_size(&mut out, self.pq_outputs.len() as u64);
        for o in &self.pq_outputs {
            coin_bytes(&mut out, o.value, o.format, o.scheme, &o.commitment);
        }
        out
    }

    /// "Transparent Authorizing Data".
    pub fn transparent_auth(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for i in &self.legacy_inputs {
            with_len(&mut out, &i.sighash_info);
            with_len(&mut out, &i.script_sig);
        }
        for i in &self.pq_inputs {
            with_len(&mut out, &i.sighash_info);
            with_len(&mut out, &i.script);
        }
        out
    }

    /// The v7 encoding of the whole transaction.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.header.to_le_bytes());
        out.extend_from_slice(&self.version_group_id.to_le_bytes());
        out.extend_from_slice(&self.branch_id.to_le_bytes());
        out.extend_from_slice(&self.expiry_height.to_le_bytes());
        compact_size(&mut out, self.value_pool_deltas.len() as u64);
        for (t, v, value) in &self.value_pool_deltas {
            compact_size(&mut out, *t);
            compact_size(&mut out, *v);
            out.extend_from_slice(&value.to_le_bytes());
        }
        let bundle = |out: &mut Vec<u8>, data: &[u8]| {
            compact_size(out, 0);
            compact_size(out, 0);
            with_len(out, data);
        };
        if self.has_transparent_bundle() {
            compact_size(&mut out, 1);
            bundle(&mut out, &self.transparent_effects());
        } else {
            compact_size(&mut out, 0);
        }
        if self.has_inputs() {
            compact_size(&mut out, 1);
            bundle(&mut out, &self.transparent_auth());
        } else {
            compact_size(&mut out, 0);
        }
        out
    }

    /// T.3.0: `transparent_effects_digest`.
    fn transparent_effects_digest(&self) -> [u8; 32] {
        let mut prevouts = Vec::new();
        let mut sequences = Vec::new();
        for i in &self.legacy_inputs {
            prevouts.extend_from_slice(&i.prevout);
            sequences.extend_from_slice(&i.sequence.to_le_bytes());
        }
        let mut outputs = Vec::new();
        for o in &self.legacy_outputs {
            outputs.extend_from_slice(&o.value.to_le_bytes());
            with_len(&mut outputs, &o.script);
        }
        let mut data = Vec::new();
        data.extend_from_slice(&blake(b"ZTxIdPrevoutHash", &prevouts));
        data.extend_from_slice(&blake(b"ZTxIdSequencHash", &sequences));
        data.extend_from_slice(&blake(b"ZTxIdOutputsHash", &outputs));
        data.extend_from_slice(&blake(b"ZTxIdPqTrnspHash", &self.pq_effects()));
        if self.has_inputs() && !planted::is(Plant::DigestDropLockTime) {
            data.extend_from_slice(&self.lock_time.to_le_bytes());
        }
        blake(b"ZTxIdTranspaH_v7", &data)
    }

    /// `txid_digest`.
    pub fn txid_digest(&self) -> [u8; 32] {
        let mut header = Vec::new();
        header.extend_from_slice(&self.header.to_le_bytes());
        header.extend_from_slice(&self.version_group_id.to_le_bytes());
        header.extend_from_slice(&self.branch_id.to_le_bytes());
        header.extend_from_slice(&self.expiry_height.to_le_bytes());
        let mut deltas = Vec::new();
        for (t, v, value) in &self.value_pool_deltas {
            compact_size(&mut deltas, *t);
            compact_size(&mut deltas, *v);
            deltas.extend_from_slice(&value.to_le_bytes());
        }
        let mut bundles = Vec::new();
        if self.has_transparent_bundle() {
            compact_size(&mut bundles, 0);
            compact_size(&mut bundles, 0);
            bundles.extend_from_slice(&self.transparent_effects_digest());
        }
        let mut data = Vec::new();
        data.extend_from_slice(&blake(b"ZTxIdHeadersH_v7", &header));
        data.extend_from_slice(&blake(b"ZTxIdVPDeltaHash", &deltas));
        data.extend_from_slice(&blake(b"ZTxIdEffBnd_Hash", &bundles));
        let mut personal = *b"ZcashTxHash_\0\0\0\0";
        personal[12..].copy_from_slice(&self.branch_id.to_le_bytes());
        blake(&personal, &data)
    }

    /// Whether the PQ inputs select shared authorization (variant 1): there is at least
    /// one, and every one's `sighashInfo` is the single byte 1. The digest follows this
    /// selection alone; [`Self::check_rules`] decides whether the transaction may use it.
    pub fn shared(&self) -> bool {
        !self.pq_inputs.is_empty() && self.pq_inputs.iter().all(|i| i.sighash_info == [1])
    }

    /// Whether the signers have any digest to sign: not when the PQ inputs select shared
    /// authorization alongside a legacy input, since the shared digest leaves out the
    /// legacy inputs' coins and so exists only without legacy inputs.
    pub fn has_pq_signature_digest(&self) -> bool {
        !self.shared() || self.legacy_inputs.is_empty()
    }

    /// Returns the individual digest for input `index` or the shared digest for all inputs.
    pub fn pq_signature_digest(&self, index: usize) -> [u8; 32] {
        if self.shared() {
            return self.shared_signature_digest();
        }
        let input = &self.pq_inputs[index];
        let mut amounts = Vec::new();
        let mut scripts = Vec::new();
        for i in &self.legacy_inputs {
            amounts.extend_from_slice(&i.coin_value.to_le_bytes());
            with_len(&mut scripts, &i.coin_script);
        }
        let mut spent = Vec::new();
        if !planted::is(Plant::DigestDropSpentCoins) {
            for i in &self.pq_inputs {
                let c = &i.coin;
                coin_bytes(&mut spent, c.value, c.format, c.scheme, &c.commitment);
            }
        }
        let mut context = b"ZTxPqSigContext_".to_vec();
        context.extend_from_slice(&input.prevout);
        let c = &input.coin;
        coin_bytes(&mut context, c.value, c.format, c.scheme, &c.commitment);
        if !planted::is(Plant::DigestDropSequence) {
            context.extend_from_slice(&input.sequence.to_le_bytes());
        }
        if !planted::is(Plant::DigestDropIndex) {
            context.extend_from_slice(&(index as u16).to_le_bytes());
        }
        let mut data = vec![0x00];
        data.extend_from_slice(&self.txid_digest());
        data.extend_from_slice(&blake(b"ZTxTrAmountsHash", &amounts));
        data.extend_from_slice(&blake(b"ZTxTrScriptsHash", &scripts));
        data.extend_from_slice(&blake(b"ZTxPqSpentOutHsh", &spent));
        compact_size(&mut data, 0);
        compact_size(&mut data, 0);
        data.extend_from_slice(&context);
        blake(b"ZcashSigHash_v7_", &data)
    }

    /// The variant 1 digest that the first PQ input's signatures sign for every PQ input:
    /// The shared preimage is 67 bytes. It starts with `01`, followed by the
    /// transaction ID and the digest of spent PQ coins, then the transparent
    /// bundle ID `00 00`. It omits the legacy list hashes and per-input context.
    fn shared_signature_digest(&self) -> [u8; 32] {
        let mut spent = Vec::new();
        if !planted::is(Plant::DigestDropSpentCoins) {
            for i in &self.pq_inputs {
                let c = &i.coin;
                coin_bytes(&mut spent, c.value, c.format, c.scheme, &c.commitment);
            }
        }
        let mut data = vec![0x01];
        data.extend_from_slice(&self.txid_digest());
        data.extend_from_slice(&blake(b"ZTxPqSpentOutHsh", &spent));
        compact_size(&mut data, 0);
        compact_size(&mut data, 0);
        debug_assert_eq!(data.len(), 67);
        blake(b"ZcashSigHash_v7_", &data)
    }

    /// Collects the fields that determine the signature digest, before hashing.
    /// Both variants cover the transaction effects and spent PQ coins. Only
    /// individual signatures also cover legacy coins and the input index.
    pub fn committed_projection(&self, index: usize) -> Vec<u8> {
        let shared = self.shared();
        let mut out = vec![u8::from(shared)];
        out.extend_from_slice(&self.header.to_le_bytes());
        out.extend_from_slice(&self.version_group_id.to_le_bytes());
        out.extend_from_slice(&self.branch_id.to_le_bytes());
        out.extend_from_slice(&self.expiry_height.to_le_bytes());
        for (t, v, value) in &self.value_pool_deltas {
            compact_size(&mut out, *t);
            compact_size(&mut out, *v);
            out.extend_from_slice(&value.to_le_bytes());
        }
        out.push(0xee);
        out.extend_from_slice(&self.transparent_effects());
        if !self.has_inputs() {
            out.extend_from_slice(&self.lock_time.to_le_bytes());
        }
        if !shared {
            for i in &self.legacy_inputs {
                out.extend_from_slice(&i.coin_value.to_le_bytes());
                with_len(&mut out, &i.coin_script);
            }
        }
        for i in &self.pq_inputs {
            let c = &i.coin;
            coin_bytes(&mut out, c.value, c.format, c.scheme, &c.commitment);
        }
        if !shared {
            out.extend_from_slice(&(index as u64).to_le_bytes());
        }
        out
    }

    /// Returns the first transaction-wide failure before checking individual spends.
    pub fn check_rules(&self) -> Result<(), &'static str> {
        if self.header != V7_HEADER || self.version_group_id != V7_VERSION_GROUP_ID {
            return Err("not a v7 header");
        }
        if !KNOWN_V7_BRANCH_IDS.contains(&self.branch_id) {
            return Err("unknown consensus branch");
        }
        if self.expiry_height > 499_999_999 {
            return Err("expiry height out of range");
        }
        let mut last_type = None;
        for &(t, v, value) in &self.value_pool_deltas {
            if last_type.is_some_and(|l| t <= l) {
                return Err("value pool deltas not strictly increasing");
            }
            last_type = Some(t);
            if value == 0 {
                return Err("zero value pool delta");
            }
            if !(-MAX_MONEY..=MAX_MONEY).contains(&value) {
                return Err("value pool delta out of range");
            }
            if v != 0 {
                return Err("value pool delta for an undefined variant");
            }
            if t != 0 && t != 5 && t != 6 {
                return Err("value pool delta for a bundle this model has no data for");
            }
            if t == 0 && !self.has_transparent_bundle() {
                return Err("transparent delta without a transparent bundle");
            }
        }
        for i in &self.legacy_inputs {
            if i.sighash_info != [0] {
                return Err("legacy sighashInfo is not variant 0");
            }
        }
        // Every PQ input selects variant 0, or every one selects variant 1, each with no
        // associated data.
        let variant = self.pq_inputs.first().map(|i| i.sighash_info.clone());
        for i in &self.pq_inputs {
            if i.sighash_info != [0] && i.sighash_info != [1] {
                return Err("PQ sighashInfo is not variant 0 or 1");
            }
            if Some(&i.sighash_info) != variant.as_ref() {
                return Err("PQ inputs select different sighash variants");
            }
            if i.prevout[..32] == [0; 32] && i.prevout[32..] == [0xff; 4] {
                return Err("PQ input spends the null outpoint");
            }
        }
        if self.shared() {
            self.check_shared_rules()?;
        }
        for o in &self.legacy_outputs {
            if !(0..=MAX_MONEY).contains(&o.value) {
                return Err("legacy output value out of range");
            }
        }
        for o in &self.pq_outputs {
            if (o.format, o.scheme) != (0, 1) {
                return Err("PQ output of an undefined format and scheme");
            }
            if !(0..=MAX_MONEY).contains(&o.value) {
                return Err("PQ output value out of range");
            }
        }
        Ok(())
    }

    /// The conditions of shared authorization that the transaction and its spent coins
    /// decide, apart from the first input's evaluation.
    fn check_shared_rules(&self) -> Result<(), &'static str> {
        if !SHARED_AUTHORIZATION_BRANCH_IDS.contains(&self.branch_id) {
            return Err("shared authorization outside NU9");
        }
        if self.pq_inputs.len() < 2 {
            return Err("shared authorization needs at least two PQ inputs");
        }
        if !self.legacy_inputs.is_empty() {
            return Err("shared authorization with a legacy input");
        }
        let first = &self.pq_inputs[0];
        if first.script.is_empty() {
            return Err("shared authorization with an empty first script");
        }
        for i in &self.pq_inputs[1..] {
            if i.sequence != first.sequence {
                return Err("shared authorization with differing sequence numbers");
            }
            if !i.script.is_empty() {
                return Err("shared authorization with a script on a later input");
            }
        }
        for i in &self.pq_inputs {
            if (i.coin.format, i.coin.scheme) != (0, 1) {
                return Err("shared authorization spends a coin of another format or scheme");
            }
            if i.coin.commitment != first.coin.commitment {
                return Err("shared authorization spends coins locked differently");
            }
        }
        Ok(())
    }

    /// The transparent value pool delta the spent coins and the outputs require.
    pub fn expected_transparent_delta(&self) -> i128 {
        let spent: i128 = self
            .legacy_inputs
            .iter()
            .map(|i| i128::from(i.coin_value))
            .chain(self.pq_inputs.iter().map(|i| i128::from(i.coin.value)))
            .sum();
        let created: i128 = self
            .legacy_outputs
            .iter()
            .map(|o| i128::from(o.value))
            .chain(self.pq_outputs.iter().map(|o| i128::from(o.value)))
            .sum();
        spent - created
    }

    pub fn transparent_delta(&self) -> i64 {
        self.value_pool_deltas
            .iter()
            .find(|(t, _, _)| *t == 0)
            .map_or(0, |(_, _, v)| *v)
    }

    /// Whether PQ input `index` is valid in this transaction: the transaction-wide rules,
    /// the transparent delta over every coin spent and created, and the spend rules.
    pub fn verify_pq_input(&self, index: usize) -> TxVerdict {
        if let Err(rule) = self.check_rules() {
            return TxVerdict::TxRule(rule);
        }
        if self.pq_inputs.is_empty() && self.pq_outputs.is_empty() {
            return TxVerdict::TxRule("no PQ entries");
        }
        if self.expected_transparent_delta() != i128::from(self.transparent_delta()) {
            return TxVerdict::DeltaMismatch;
        }
        if index >= self.pq_inputs.len() {
            return TxVerdict::TxRule("no PQ input at this index");
        }
        // For shared authorization, the first script determines the verdict at every index.
        let shared = self.shared();
        let input = &self.pq_inputs[if shared { 0 } else { index }];
        let digest = self.pq_signature_digest(index);
        let verdict = script::verify_spend(
            &input.script,
            &input.coin,
            &SpendContext {
                digest: &digest,
                lock_time: self.lock_time,
                sequence: input.sequence,
            },
        );
        if shared && verdict.accepted() && verdict.signature_checks == 0 {
            return TxVerdict::TxRule("shared authorization ran no signature check");
        }
        TxVerdict::Spend(verdict)
    }
}

/// The reference's verdict on one PQ input of a transaction.
#[derive(Clone, Debug)]
pub enum TxVerdict {
    TxRule(&'static str),
    DeltaMismatch,
    Spend(SpendVerdict),
}

impl TxVerdict {
    pub fn accepted(&self) -> bool {
        matches!(self, TxVerdict::Spend(v) if v.accepted())
    }

    pub fn signature_checks(&self) -> usize {
        match self {
            TxVerdict::Spend(v) => v.signature_checks,
            _ => 0,
        }
    }

    pub fn reason(&self) -> String {
        match self {
            TxVerdict::TxRule(r) => format!("tx rule: {r}"),
            TxVerdict::DeltaMismatch => "transparent delta mismatch".into(),
            TxVerdict::Spend(SpendVerdict { result: Ok(()), .. }) => "accepted".into(),
            TxVerdict::Spend(SpendVerdict { result: Err(r), .. }) => format!("spend: {r:?}"),
        }
    }

    pub fn spend_reason(&self) -> Option<&Reason> {
        match self {
            TxVerdict::Spend(SpendVerdict { result: Err(r), .. }) => Some(r),
            _ => None,
        }
    }
}

/// A reader over bytes that refuses to read past the end.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take(&mut self, n: usize) -> Option<&[u8]> {
        let (head, rest) = (self.0.get(..n)?, self.0.get(n..)?);
        self.0 = rest;
        Some(head)
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn compact(&mut self) -> Option<u64> {
        let first = *self.take(1)?.first()?;
        let (n, min) = match first {
            0xfd => (
                u64::from(u16::from_le_bytes(self.take(2)?.try_into().ok()?)),
                0xfd,
            ),
            0xfe => (u64::from(self.u32()?), 0x1_0000),
            0xff => (
                u64::from_le_bytes(self.take(8)?.try_into().ok()?),
                0x1_0000_0000,
            ),
            b => return Some(u64::from(b)),
        };
        (n >= min).then_some(n)
    }
    fn with_len(&mut self) -> Option<Vec<u8>> {
        let n = usize::try_from(self.compact()?).ok()?;
        Some(self.take(n)?.to_vec())
    }
}

impl Tx {
    /// Reads a v7 transaction whose only bundle is the transparent one, with the coins its
    /// inputs spend (legacy as value and script, then PQ), in input order. Returns `None` for
    /// anything else, including bytes left over.
    pub fn decode(bytes: &[u8], legacy_coins: &[(i64, Vec<u8>)], pq_coins: &[Coin]) -> Option<Tx> {
        let mut r = Reader(bytes);
        let mut tx = Tx {
            header: r.u32()?,
            version_group_id: r.u32()?,
            branch_id: r.u32()?,
            expiry_height: r.u32()?,
            value_pool_deltas: vec![],
            legacy_inputs: vec![],
            legacy_outputs: vec![],
            pq_inputs: vec![],
            pq_outputs: vec![],
            lock_time: 0,
        };
        for _ in 0..r.compact()? {
            tx.value_pool_deltas
                .push((r.compact()?, r.compact()?, r.i64()?));
        }
        let effects = match r.compact()? {
            0 => None,
            1 => {
                (r.compact()? == 0 && r.compact()? == 0).then_some(())?;
                Some(r.with_len()?)
            }
            _ => return None,
        };
        let auth = match r.compact()? {
            0 => None,
            1 => {
                (r.compact()? == 0 && r.compact()? == 0).then_some(())?;
                Some(r.with_len()?)
            }
            _ => return None,
        };
        if !r.0.is_empty() {
            return None;
        }
        if let Some(effects) = effects {
            let mut e = Reader(&effects);
            for i in 0..e.compact()? {
                let (coin_value, coin_script) = legacy_coins.get(i as usize)?.clone();
                tx.legacy_inputs.push(LegacyInput {
                    prevout: e.take(36)?.try_into().ok()?,
                    sequence: e.u32()?,
                    sighash_info: vec![],
                    script_sig: vec![],
                    coin_value,
                    coin_script,
                });
            }
            for _ in 0..e.compact()? {
                tx.legacy_outputs.push(LegacyOutput {
                    value: e.i64()?,
                    script: e.with_len()?,
                });
            }
            for i in 0..e.compact()? {
                tx.pq_inputs.push(PqInput {
                    prevout: e.take(36)?.try_into().ok()?,
                    sequence: e.u32()?,
                    sighash_info: vec![],
                    script: vec![],
                    coin: *pq_coins.get(i as usize)?,
                    id: i as u16,
                });
            }
            for _ in 0..e.compact()? {
                tx.pq_outputs.push(PqOutput {
                    value: e.i64()?,
                    format: *e.take(1)?.first()?,
                    scheme: *e.take(1)?.first()?,
                    commitment: e.take(32)?.try_into().ok()?,
                });
            }
            if tx.has_inputs() {
                tx.lock_time = e.u32()?;
            }
            if !e.0.is_empty() {
                return None;
            }
        }
        if let Some(auth) = auth {
            let mut a = Reader(&auth);
            for i in &mut tx.legacy_inputs {
                i.sighash_info = a.with_len()?;
                i.script_sig = a.with_len()?;
            }
            for i in &mut tx.pq_inputs {
                i.sighash_info = a.with_len()?;
                i.script = a.with_len()?;
            }
            if !a.0.is_empty() {
                return None;
            }
        }
        Some(tx)
    }
}

/// The consensus branches of the chain this model validates for: NU8, the upgrade that
/// activates v7 transactions and PQ inputs in this deployment, and NU9 after it, which
/// keeps them. NU7 is the one before NU8.
pub const NU7_BRANCH_ID: u32 = 0x77190ad9;
pub const NU8_BRANCH_ID: u32 = 0x42e13092;
/// The prototype NU9 consensus branch, whose branch ID is a placeholder. It keeps
/// NU8's v7 transactions and PQ inputs.
pub const NU9_BRANCH_ID: u32 = 0x3d9f_4c21;
pub const KNOWN_V7_BRANCH_IDS: &[u32] = &[NU8_BRANCH_ID, NU9_BRANCH_ID];
/// The branches whose transactions may share one authorization across their PQ inputs:
/// NU9 and every later upgrade, which must be added here as it is defined.
pub const SHARED_AUTHORIZATION_BRANCH_IDS: &[u32] = &[NU9_BRANCH_ID];
