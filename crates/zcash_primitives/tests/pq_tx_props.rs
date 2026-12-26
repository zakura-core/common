//! Transaction-level property tests on generated valid v7 post-quantum transactions with real
//! Bonsai signatures: canonical wire round-trip, independent digest coverage, the fixed signing
//! context, cross-input replay protection, third-party malleability, single-bit wire flips, fee/wire-size
//! parity, sigop counts, and BIP 65 CLTV behavior.
//!
//! Signatures are produced over an independent from-ZIP implementation of the ZIP 248 /
//! zcash/zips#1518 digest (`ref_pq_digest`), then verified through Common's
//! `prepare_pq_inputs` and `PreparedPqInputs::verify`.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use blake2b_simd::Params as Blake2bParams;
use proptest::prelude::*;
use transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::{
        ParameterSet,
        bonsai::{KeyMode, SEED_BYTES, SigningKey},
        output::PqOutput,
    },
};
use zcash_primitives::transaction::{
    Authorized as AuthorizedTx, Transaction, TransactionData,
    v7::{BundleRuleError, PqParts, PqTxIn, PqTxOut, V7Fields},
};
use zcash_protocol::{
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};
use zcash_script::script::Code;

const PARAMS: ParameterSet = ParameterSet::Bonsai;
/// The signing context of every PQ spend, on every network.
const SIGNING_CONTEXT: &[u8] = b"ZcashT";

// ---------------------------------------------------------------------------
// Independent helpers (ZIP 248 / zcash/zips#1518 digest, script split, BIP 65)
// ---------------------------------------------------------------------------

fn blake2b(personal: &[u8; 16], data: &[u8]) -> [u8; 32] {
    let mut h = Blake2bParams::new()
        .hash_length(32)
        .personal(personal)
        .to_state();
    h.update(data);
    let mut out = [0u8; 32];
    out.copy_from_slice(h.finalize().as_bytes());
    out
}

fn write_compact_size(out: &mut Vec<u8>, n: usize) {
    match n {
        0..=252 => out.push(n as u8),
        253..=0xffff => {
            out.push(0xfd);
            out.extend_from_slice(&(n as u16).to_le_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            out.push(0xfe);
            out.extend_from_slice(&(n as u32).to_le_bytes());
        }
        _ => {
            out.push(0xff);
            out.extend_from_slice(&(n as u64).to_le_bytes());
        }
    }
}

fn compact_size_len(n: usize) -> usize {
    match n {
        0..=252 => 1,
        253..=0xffff => 3,
        0x1_0000..=0xffff_ffff => 5,
        _ => 9,
    }
}

/// Independent from-ZIP computation of the v7 PQ signature digest (S.1..S.7 / P.1..P.9).
fn ref_pq_digest(
    txid: &[u8; 32],
    legacy_spent: &[TxOut],
    pq_spent: &[PqTxOut],
    prevout: &OutPoint,
    sequence: u32,
    index: usize,
) -> [u8; 32] {
    let mut amounts_buf = Vec::new();
    let mut scripts_buf = Vec::new();
    for o in legacy_spent {
        amounts_buf.extend_from_slice(&o.value().into_u64().to_le_bytes());
        write_compact_size(&mut scripts_buf, o.script_pubkey().0.0.len());
        scripts_buf.extend_from_slice(&o.script_pubkey().0.0);
    }
    let amounts_sig_digest = blake2b(b"ZTxTrAmountsHash", &amounts_buf);
    let scripts_sig_digest = blake2b(b"ZTxTrScriptsHash", &scripts_buf);

    let mut pq_spent_buf = Vec::with_capacity(pq_spent.len() * 42);
    for o in pq_spent {
        pq_spent_buf.extend_from_slice(&o.value().into_u64().to_le_bytes());
        pq_spent_buf.push(o.format());
        pq_spent_buf.push(o.scheme());
        pq_spent_buf.extend_from_slice(o.commitment());
    }
    let pq_spent_digest = blake2b(b"ZTxPqSpentOutHsh", &pq_spent_buf);

    let mut pre = Vec::new();
    pre.push(0x00); // S.1 sighashVariant = 0
    pre.extend_from_slice(txid); // S.2
    pre.extend_from_slice(&amounts_sig_digest); // S.3
    pre.extend_from_slice(&scripts_sig_digest); // S.4
    pre.extend_from_slice(&pq_spent_digest); // S.4b
    pre.extend_from_slice(&[0x00, 0x00]); // S.5-S.6 transparent bundle (0, 0)
    pre.extend_from_slice(b"ZTxPqSigContext_"); // P.1
    pre.extend_from_slice(prevout.hash()); // P.3
    pre.extend_from_slice(&prevout.n().to_le_bytes()); // P.4
    let coin = &pq_spent[index];
    pre.extend_from_slice(&coin.value().into_u64().to_le_bytes()); // P.5
    pre.push(coin.format()); // P.6a
    pre.push(coin.scheme()); // P.6b
    pre.extend_from_slice(coin.commitment()); // P.7
    pre.extend_from_slice(&sequence.to_le_bytes()); // P.8
    pre.extend_from_slice(&u16::try_from(index).expect("index fits u16").to_le_bytes()); // P.9
    blake2b(b"ZcashSigHash_v7_", &pre)
}

fn bip65(operand: i64, tx_lock_time: u32, input_sequence: u32) -> bool {
    const THRESHOLD: i64 = 500_000_000;
    let lock_time = i64::from(tx_lock_time);
    (lock_time < THRESHOLD) == (operand < THRESHOLD)
        && operand <= lock_time
        && input_sequence != 0xffff_ffff
}

fn check_budget(input_script_len: usize) -> usize {
    (input_script_len / 7_812).min(20)
}

fn shortest_push(item: &[u8]) -> Vec<u8> {
    let mut out = match item {
        [] => return vec![0x00],
        [b @ 1..=16] => return vec![0x50 + b],
        [0x81] => return vec![0x4f],
        _ if item.len() <= 75 => vec![item.len() as u8],
        _ if item.len() <= 255 => vec![0x4c, item.len() as u8],
        _ if item.len() <= 65_535 => {
            let mut v = vec![0x4d];
            v.extend_from_slice(&(item.len() as u16).to_le_bytes());
            v
        }
        _ => {
            let mut v = vec![0x4e];
            v.extend_from_slice(&(item.len() as u32).to_le_bytes());
            v
        }
    };
    out.extend_from_slice(item);
    out
}

fn input_script(arguments: &[Vec<u8>], body: &[u8]) -> Vec<u8> {
    let mut s: Vec<u8> = arguments.iter().flat_map(|a| shortest_push(a)).collect();
    s.extend(shortest_push(body));
    s
}

fn split_input_script(mut raw: &[u8]) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    let mut items = Vec::new();
    while !raw.is_empty() {
        let (&op, rest) = raw.split_first()?;
        let (item, after) = match op {
            0x00 => (vec![], rest),
            0x01..=0x4b => {
                let n = usize::from(op);
                if rest.len() < n {
                    return None;
                }
                (rest[..n].to_vec(), &rest[n..])
            }
            0x4c => {
                let (&n, r) = rest.split_first()?;
                let n = usize::from(n);
                if r.len() < n {
                    return None;
                }
                (r[..n].to_vec(), &r[n..])
            }
            0x4d => {
                if rest.len() < 2 {
                    return None;
                }
                let n = usize::from(u16::from_le_bytes([rest[0], rest[1]]));
                let r = &rest[2..];
                if r.len() < n {
                    return None;
                }
                (r[..n].to_vec(), &r[n..])
            }
            0x4f => (vec![0x81], rest),
            0x51..=0x60 => (vec![op - 0x50], rest),
            _ => return None,
        };
        items.push(item);
        raw = after;
    }
    let body = items.pop()?;
    Some((items, body))
}

/// The format 0 commitment: `BLAKE2b-256` over the body, personalized `ZcashIP273Script`.
fn commitment(body: &[u8]) -> [u8; 32] {
    blake2b(b"ZcashIP273Script", body)
}

fn zat(v: u64) -> Zatoshis {
    Zatoshis::from_u64(v).unwrap()
}

fn coin(value: u64, body: &[u8]) -> PqTxOut {
    PqTxOut::new(zat(value), PARAMS, commitment(body))
}

fn write_tx(tx: &Transaction) -> Vec<u8> {
    let mut out = Vec::new();
    tx.write(&mut out).unwrap();
    out
}

fn script_num(n: i64) -> Vec<u8> {
    let mut out = Vec::new();
    let mut m = n.unsigned_abs();
    while m > 0 {
        out.push(m as u8);
        m >>= 8;
    }
    if out.last().is_some_and(|b| b & 0x80 != 0) {
        out.push(0);
    }
    out
}

// ---------------------------------------------------------------------------
// Key pool, transaction generator, and deterministic corpus
// ---------------------------------------------------------------------------

fn keys() -> &'static [SigningKey] {
    static KEYS: OnceLock<Vec<SigningKey>> = OnceLock::new();
    KEYS.get_or_init(|| {
        (1u8..=6)
            .map(|id| SigningKey::from_seed(KeyMode::Regular, &[id; SEED_BYTES]))
            .collect()
    })
}

#[derive(Clone)]
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.below(hi - lo + 1)
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

#[derive(Clone, Debug)]
enum Plan {
    Single {
        key: usize,
    },
    Threshold {
        k: usize,
        keys: Vec<usize>,
        signers: Vec<usize>,
    },
    Locked {
        lock: u32,
        key: usize,
    },
}

impl Plan {
    fn body(&self) -> Vec<u8> {
        let pk = |i: usize| shortest_push(&keys()[i].public_key());
        match self {
            Plan::Single { key } => [pk(*key), vec![0xba]].concat(),
            Plan::Threshold { k, keys: ks, .. } => {
                let mut b = Vec::new();
                for (pos, key) in ks.iter().enumerate() {
                    b.extend(pk(*key));
                    b.push(if pos == 0 { 0xba } else { 0xbc });
                }
                b.extend(shortest_push(&script_num(*k as i64)));
                b.push(0x9c);
                b
            }
            Plan::Locked { lock, key } => [
                shortest_push(&script_num(i64::from(*lock))),
                vec![0xb1, 0x75],
                pk(*key),
                vec![0xba],
            ]
            .concat(),
        }
    }

    fn signatures(&self) -> usize {
        match self {
            Plan::Threshold { signers, .. } => signers.len(),
            _ => 1,
        }
    }

    fn check_opcodes(&self) -> usize {
        match self {
            Plan::Threshold { keys: ks, .. } => ks.len(),
            _ => 1,
        }
    }

    fn arguments(&self, mut sign: impl FnMut(usize) -> Vec<u8>) -> Vec<Vec<u8>> {
        match self {
            Plan::Single { key } | Plan::Locked { key, .. } => vec![sign(*key)],
            Plan::Threshold {
                keys: ks, signers, ..
            } => ks
                .iter()
                .rev()
                .map(|key| {
                    if signers.contains(key) {
                        sign(*key)
                    } else {
                        vec![]
                    }
                })
                .collect(),
        }
    }
}

#[derive(Clone)]
struct Spec {
    branch: BranchId,
    lock_time: u32,
    expiry: u32,
    legacy_in: Vec<(OutPoint, u32, Vec<u8>)>,
    legacy_spent: Vec<TxOut>,
    legacy_out: Vec<TxOut>,
    pq_in: Vec<(OutPoint, u32, Vec<u8>)>,
    pq_spent: Vec<PqTxOut>,
    pq_out: Vec<PqTxOut>,
}

impl Spec {
    fn empty() -> Self {
        Self {
            branch: BranchId::Nu8,
            lock_time: 0,
            expiry: 100,
            legacy_in: Vec::new(),
            legacy_spent: Vec::new(),
            legacy_out: Vec::new(),
            pq_in: Vec::new(),
            pq_spent: Vec::new(),
            pq_out: Vec::new(),
        }
    }

    fn data(&self) -> Result<TransactionData<AuthorizedTx>, BundleRuleError> {
        let spent: i128 = self
            .legacy_spent
            .iter()
            .map(|o| i128::from(o.value().into_u64()))
            .chain(
                self.pq_spent
                    .iter()
                    .map(|o| i128::from(o.value().into_u64())),
            )
            .sum();
        let created: i128 = self
            .legacy_out
            .iter()
            .map(|o| i128::from(o.value().into_u64()))
            .chain(self.pq_out.iter().map(|o| i128::from(o.value().into_u64())))
            .sum();
        let delta = i64::try_from(spent - created).unwrap();
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::from_i64(delta).unwrap();
        fields.value_deltas.fee = ZatBalance::from_i64(-delta).unwrap();

        let legacy = (!self.legacy_in.is_empty() || !self.legacy_out.is_empty()).then(|| Bundle {
            vin: self
                .legacy_in
                .iter()
                .map(|(o, s, sig)| TxIn::from_parts(o.clone(), Script(Code(sig.clone())), *s))
                .collect(),
            vout: self.legacy_out.clone(),
            authorization: Authorized,
        });
        let pq = (!self.pq_in.is_empty() || !self.pq_out.is_empty()).then(|| {
            PqParts::from_parts(
                self.pq_in
                    .iter()
                    .map(|(o, s, sig)| PqTxIn::from_parts(o.clone(), Script(Code(sig.clone())), *s))
                    .collect(),
                self.pq_out.clone(),
            )
        });
        TransactionData::from_parts_v7_with_pq(
            self.branch,
            self.lock_time,
            self.expiry.into(),
            legacy,
            None,
            None,
            None,
            fields,
            pq,
        )
    }

    fn tx(&self) -> Transaction {
        self.data().unwrap().freeze().unwrap()
    }

    fn ref_digest(&self, index: usize) -> [u8; 32] {
        let txid = self.tx().txid();
        ref_pq_digest(
            txid.as_ref(),
            &self.legacy_spent,
            &self.pq_spent,
            &self.pq_in[index].0,
            self.pq_in[index].1,
            index,
        )
    }
}

#[derive(Clone)]
struct GenTx {
    spec: Spec,
    plans: Vec<Plan>,
    digests: Vec<[u8; 32]>,
}

fn outpoint(rng: &mut Rng) -> OutPoint {
    let hash: [u8; 32] = rng.bytes(32).try_into().unwrap();
    OutPoint::new(hash, rng.below(5) as u32)
}

fn gen_plan(rng: &mut Rng, lock_time: u32, sequence: u32) -> Plan {
    let key = rng.below(keys().len());
    match rng.below(10) {
        0..=4 => Plan::Single { key },
        5 if sequence != u32::MAX => {
            let floor = if lock_time >= 500_000_000 {
                500_000_000
            } else {
                0
            };
            let lock = floor + rng.below((lock_time - floor) as usize + 1) as u32;
            Plan::Locked { lock, key }
        }
        _ => {
            let n = rng.range(1, 3);
            let mut pool: Vec<usize> = (0..keys().len()).collect();
            let chosen: Vec<usize> = (0..n).map(|_| pool.remove(rng.below(pool.len()))).collect();
            let k = rng.range(1, n);
            let mut candidates = chosen.clone();
            let signers = (0..k)
                .map(|_| candidates.remove(rng.below(candidates.len())))
                .collect();
            Plan::Threshold {
                k,
                keys: chosen,
                signers,
            }
        }
    }
}

fn sign_spec(spec: &mut Spec, plans: &[Plan]) -> Vec<[u8; 32]> {
    let digests: Vec<[u8; 32]> = (0..plans.len()).map(|i| spec.ref_digest(i)).collect();
    for (i, plan) in plans.iter().enumerate() {
        let arguments = plan.arguments(|key| {
            keys()[key]
                .sign(&digests[i], SIGNING_CONTEXT)
                .expect("signs")
        });
        spec.pq_in[i].2 = input_script(&arguments, &plan.body());
    }
    digests
}

fn generate_tx(seed: u64) -> GenTx {
    let mut rng = Rng(seed);
    let mut s = Spec::empty();
    s.lock_time = *rng.pick(&[
        0,
        1,
        7,
        2_000_000,
        499_999_999,
        500_000_000,
        1_800_000_000,
        u32::MAX,
    ]);
    s.expiry = rng.below(1_000_000) as u32;
    let seq = |rng: &mut Rng| *rng.pick(&[0, 1, 0xffff_fffe, 0xffff_fffe, u32::MAX]);
    for _ in 0..rng.below(3) {
        let sig_len = rng.below(40);
        s.legacy_in
            .push((outpoint(&mut rng), seq(&mut rng), rng.bytes(sig_len)));
        let spk_len = rng.range(1, 30);
        s.legacy_spent.push(TxOut::new(
            zat(rng.range(1, 50_000_000) as u64),
            Script(Code(rng.bytes(spk_len))),
        ));
    }
    let mut plans = Vec::new();
    for _ in 0..rng.range(1, 3) {
        let sequence = seq(&mut rng);
        let p = gen_plan(&mut rng, s.lock_time, sequence);
        s.pq_in.push((outpoint(&mut rng), sequence, vec![]));
        s.pq_spent
            .push(coin(rng.range(1, 50_000_000) as u64, &p.body()));
        plans.push(p);
    }
    let spent: u64 = s
        .legacy_spent
        .iter()
        .map(|o| u64::from(o.value()))
        .sum::<u64>()
        + s.pq_spent.iter().map(|o| u64::from(o.value())).sum::<u64>();
    let legacy_outputs = rng.below(3);
    let pq_outputs = rng.below(4) + usize::from(legacy_outputs == 0);
    let mut left = spent;
    for i in 0..legacy_outputs + pq_outputs {
        let value = rng.below(left as usize / 2 + 1) as u64;
        left -= value;
        if i < legacy_outputs {
            let spk_len = rng.range(1, 30);
            s.legacy_out
                .push(TxOut::new(zat(value), Script(Code(rng.bytes(spk_len)))));
        } else {
            s.pq_out.push(PqTxOut::new(
                zat(value),
                PARAMS,
                rng.bytes(32).try_into().unwrap(),
            ));
        }
    }
    let digests = sign_spec(&mut s, &plans);
    GenTx {
        spec: s,
        plans,
        digests,
    }
}

fn corpus() -> &'static [GenTx] {
    static CORPUS: OnceLock<Vec<GenTx>> = OnceLock::new();
    CORPUS.get_or_init(|| (0..12).map(|seed| generate_tx(0xb0_05a1 + seed)).collect())
}

fn verify_spec(spec: &Spec, index: usize) -> Result<(), String> {
    let tx = spec
        .data()
        .map_err(|e| format!("{e:?}"))?
        .freeze()
        .map_err(|e| format!("{e:?}"))?
        .into_data();
    tx.prepare_pq_inputs(&spec.legacy_spent, &spec.pq_spent)
        .map_err(|e| format!("prepare: {e:?}"))?
        .verify(index)
        .map_err(|e| format!("verify: {e:?}"))
}

fn flip(bytes: &mut [u8], rng: &mut Rng) {
    let at = rng.below(bytes.len());
    bytes[at] ^= 1 << rng.below(8);
}

fn flip_outpoint(o: &OutPoint, rng: &mut Rng) -> OutPoint {
    let mut hash = *o.hash();
    let mut n = o.n().to_le_bytes();
    if rng.chance(80) {
        flip(&mut hash, rng);
    } else {
        flip(&mut n, rng);
    }
    OutPoint::new(hash, u32::from_le_bytes(n))
}

fn flip_value(v: Zatoshis, rng: &mut Rng) -> Zatoshis {
    zat(u64::from(v) ^ (1 << rng.below(50)))
}

fn mutate_effects(s: &mut Spec, rng: &mut Rng) -> Option<&'static str> {
    match rng.below(17) {
        0 if !s.legacy_in.is_empty() => {
            let i = rng.below(s.legacy_in.len());
            s.legacy_in[i].0 = flip_outpoint(&s.legacy_in[i].0, rng);
            Some("legacy prevout")
        }
        1 if !s.legacy_in.is_empty() => {
            let i = rng.below(s.legacy_in.len());
            s.legacy_in[i].1 ^= 1 << rng.below(32);
            Some("legacy sequence")
        }
        2 if !s.legacy_out.is_empty() => {
            let i = rng.below(s.legacy_out.len());
            let o = &s.legacy_out[i];
            s.legacy_out[i] = TxOut::new(flip_value(o.value(), rng), o.script_pubkey().clone());
            Some("legacy output value")
        }
        3 if !s.legacy_out.is_empty() => {
            let i = rng.below(s.legacy_out.len());
            let o = &s.legacy_out[i];
            let mut script = o.script_pubkey().0.0.clone();
            flip(&mut script, rng);
            s.legacy_out[i] = TxOut::new(o.value(), Script(Code(script)));
            Some("legacy output script")
        }
        4 | 5 => {
            let i = rng.below(s.pq_in.len());
            s.pq_in[i].0 = flip_outpoint(&s.pq_in[i].0, rng);
            Some("PQ prevout")
        }
        6 | 7 => {
            let i = rng.below(s.pq_in.len());
            s.pq_in[i].1 ^= 1 << rng.below(32);
            Some("PQ sequence")
        }
        8 if !s.pq_out.is_empty() => {
            let i = rng.below(s.pq_out.len());
            let o = s.pq_out[i];
            s.pq_out[i] = PqTxOut::new(flip_value(o.value(), rng), PARAMS, *o.commitment());
            Some("PQ output value")
        }
        9 if !s.pq_out.is_empty() => {
            let i = rng.below(s.pq_out.len());
            let o = s.pq_out[i];
            let mut c = *o.commitment();
            flip(&mut c, rng);
            s.pq_out[i] = PqTxOut::new(o.value(), PARAMS, c);
            Some("PQ output commitment")
        }
        10 => {
            s.lock_time ^= 1 << rng.below(32);
            Some("lock time")
        }
        11 => {
            s.expiry ^= 1 << rng.below(28);
            Some("expiry height")
        }
        12 => {
            s.pq_out.push(PqTxOut::new(zat(0), PARAMS, [0; 32]));
            Some("added PQ output")
        }
        13 => {
            s.legacy_out.push(TxOut::new(zat(0), Script(Code(vec![]))));
            Some("added legacy output")
        }
        14 if s.pq_out.len() + s.legacy_out.len() >= 2 && !s.pq_out.is_empty() => {
            s.pq_out.remove(rng.below(s.pq_out.len()));
            Some("removed PQ output")
        }
        15 if s.pq_out.len() >= 2 && s.pq_out[0] != s.pq_out[1] => {
            s.pq_out.swap(0, 1);
            Some("swapped PQ outputs")
        }
        16 if !s.pq_out.is_empty() => {
            let o = s.pq_out.remove(0);
            s.legacy_out
                .push(TxOut::new(o.value(), Script(Code(o.commitment().to_vec()))));
            Some("PQ output turned into legacy output")
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Fast proptest properties
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]

    // Properties: PP-2, PP-9, PP-13, PP-33, PP-38, PP-39, PP-73, PP-90, PP-93, PP-94, PP-95, PP-100, PP-134, PP-142
    /// Generated valid v7 PQ transactions round-trip canonically, satisfy local rules, verify on
    /// under the fixed signing context, match fee wire sizes, and match independent sigop/budget
    /// bounds.
    #[test]
    fn prop_generated_v7_transactions_round_trip_verify_and_match_fees(seed in any::<u64>()) {
        let g = generate_tx(seed);
        let tx = g.spec.tx();
        let bytes = write_tx(&tx);
        let read = Transaction::read(&bytes[..], BranchId::Nu8).expect("decodes");
        prop_assert_eq!(write_tx(&read), bytes);
        prop_assert_eq!(read.txid(), tx.txid());
        prop_assert_eq!(read.auth_commitment(), tx.auth_commitment());
        prop_assert!(read.into_data().check_v7_transaction_rules().is_ok());

        for (i, plan) in g.plans.iter().enumerate() {
            prop_assert!(verify_spec(&g.spec, i).is_ok(), "input {}", i);
            let script = &g.spec.pq_in[i].2;
            let count = PqOutput::new(PARAMS, *g.spec.pq_spent[i].commitment())
                .authenticate_spend(script)
                .unwrap()
                .sig_op_count() as usize;
            let budget = check_budget(script.len());
            prop_assert_eq!(count, plan.check_opcodes().min(budget));
            prop_assert!(plan.signatures() <= count);
            prop_assert_eq!(budget, plan.signatures());
        }

        // Wire-size delta for one PQ output = 42 bytes; for one PQ input = 36+4+2+CS(L)+L.
        let mut base = g.spec.clone();
        for _ in 0..7 {
            base.pq_out.push(PqTxOut::new(zat(0), PARAMS, [0; 32]));
        }
        let full = write_tx(&base.tx()).len();
        let mut less_out = base.clone();
        less_out.pq_out.pop();
        prop_assert_eq!(full - write_tx(&less_out.tx()).len(), 42);

        if base.pq_in.len() >= 2 {
            let auth_bytes: usize = base
                .pq_in
                .iter()
                .chain(&base.legacy_in)
                .map(|(_, _, s)| s.len() + 5)
                .sum();
            let last = base.pq_in.last().unwrap().2.len();
            if !(auth_bytes.saturating_sub(last)..auth_bytes + 64).contains(&65_536) {
                let mut less_in = base.clone();
                let (_, _, script) = less_in.pq_in.pop().unwrap();
                less_in.pq_spent.pop();
                let l = script.len();
                prop_assert_eq!(
                    full - write_tx(&less_in.tx()).len(),
                    36 + 4 + 2 + compact_size_len(l) + l
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Corpus-wide security properties (13 properties from matrix-proto/tx_props.rs)
// ---------------------------------------------------------------------------

// Properties: PP-8, PP-18, PP-29, PP-30, PP-89, PP-135, PP-140
/// Any single effecting mutation changes `txid`, changes every PQ input's digest, and
/// invalidates every PQ signature.
#[test]
fn every_effecting_change_invalidates_every_pq_signature() {
    let mut seen = BTreeMap::new();
    for (n, g) in corpus().iter().enumerate() {
        let txid = g.spec.tx().txid();
        let mut rng = Rng(n as u64 ^ 0xeffec7);
        let mut done = 0;
        while done < 10 {
            let mut s = g.spec.clone();
            let Some(name) = mutate_effects(&mut s, &mut rng) else {
                continue;
            };
            done += 1;
            *seen.entry(name).or_insert(0usize) += 1;
            assert_ne!(s.tx().txid(), txid, "tx {n}: {name}");
            assert!(s.pq_in.len() <= g.digests.len(), "tx {n}: {name}");
            for (i, digest) in g.digests.iter().enumerate().take(s.pq_in.len()) {
                assert_ne!(&s.ref_digest(i), digest, "tx {n} input {i}: {name}");
                assert!(verify_spec(&s, i).is_err());
            }
        }
    }
    assert!(seen.len() >= 14, "mutation classes reached: {}", seen.len());
}

// Properties: PP-23, PP-34, PP-35, PP-136, PP-141
/// Every spent coin (legacy or PQ, value or script/commitment) is bound by every PQ signature,
/// including value shifts between two coins that preserve the transaction's declared delta.
#[test]
fn every_spent_coin_is_signed_and_value_shift_invalidates_pq_signatures() {
    let mut moved_pq = 0usize;
    let mut moved_legacy = 0usize;
    for (n, g) in corpus().iter().enumerate() {
        let tx = g.spec.tx().into_data();
        let txid = g.spec.tx().txid();
        let mut rng = Rng(n as u64 ^ 0x5be47);
        for round in 0..6 {
            let mut s = g.spec.clone();
            let name = match round % 4 {
                0 if !s.legacy_spent.is_empty() => {
                    let i = rng.below(s.legacy_spent.len());
                    let o = &s.legacy_spent[i];
                    s.legacy_spent[i] =
                        TxOut::new(flip_value(o.value(), &mut rng), o.script_pubkey().clone());
                    "spent legacy value"
                }
                1 if !s.legacy_spent.is_empty() => {
                    let i = rng.below(s.legacy_spent.len());
                    let o = &s.legacy_spent[i];
                    let mut script = o.script_pubkey().0.0.clone();
                    flip(&mut script, &mut rng);
                    s.legacy_spent[i] = TxOut::new(o.value(), Script(Code(script)));
                    "spent legacy script"
                }
                2 => {
                    let i = rng.below(s.pq_spent.len());
                    let o = s.pq_spent[i];
                    s.pq_spent[i] =
                        PqTxOut::new(flip_value(o.value(), &mut rng), PARAMS, *o.commitment());
                    "spent PQ value"
                }
                _ => {
                    let i = rng.below(s.pq_spent.len());
                    let o = s.pq_spent[i];
                    let mut c = *o.commitment();
                    flip(&mut c, &mut rng);
                    s.pq_spent[i] = PqTxOut::new(o.value(), PARAMS, c);
                    "spent PQ commitment"
                }
            };
            for i in 0..s.pq_in.len() {
                let d = ref_pq_digest(
                    txid.as_ref(),
                    &s.legacy_spent,
                    &s.pq_spent,
                    &s.pq_in[i].0,
                    s.pq_in[i].1,
                    i,
                );
                assert_ne!(d, g.digests[i], "tx {n} input {i}: {name}");
                let verdict = tx
                    .prepare_pq_inputs(&s.legacy_spent, &s.pq_spent)
                    .map_err(|e| format!("{e:?}"))
                    .and_then(|p| p.verify(i).map_err(|e| format!("{e:?}")));
                assert!(verdict.is_err(), "tx {n} input {i}: {name}");
            }
        }

        // Delta-preserving 1-zatoshi shifts between spent coins still fail every PQ signature.
        if g.spec.pq_spent.len() >= 2 {
            let mut pq = g.spec.pq_spent.clone();
            let (a, b) = (pq[0], pq[1]);
            pq[0] = PqTxOut::new(zat(u64::from(a.value()) - 1), PARAMS, *a.commitment());
            pq[1] = PqTxOut::new(zat(u64::from(b.value()) + 1), PARAMS, *b.commitment());
            let prepared = tx.prepare_pq_inputs(&g.spec.legacy_spent, &pq).unwrap();
            for i in 0..g.plans.len() {
                assert!(prepared.verify(i).is_err());
            }
            moved_pq += 1;
        }
        if !g.spec.legacy_spent.is_empty() {
            let mut legacy = g.spec.legacy_spent.clone();
            let mut pq = g.spec.pq_spent.clone();
            legacy[0] = TxOut::new(
                zat(u64::from(legacy[0].value()) - 1),
                legacy[0].script_pubkey().clone(),
            );
            let last = pq.len() - 1;
            pq[last] = PqTxOut::new(
                zat(u64::from(pq[last].value()) + 1),
                PARAMS,
                *pq[last].commitment(),
            );
            let prepared = tx.prepare_pq_inputs(&legacy, &pq).unwrap();
            for i in 0..g.plans.len() {
                assert!(prepared.verify(i).is_err());
            }
            moved_legacy += 1;
        }
    }
    assert!(moved_pq > 0 && moved_legacy > 0);
}

// Properties: PP-31, PP-32, PP-137
/// Authorizing mutations keep `txid` identical and produce distinct `auth_commitment` digests,
/// including swapping scripts or shifting one byte across input or legacy/PQ boundaries.
#[test]
fn authorizing_changes_keep_txid_and_change_auth_digest() {
    for (n, g) in corpus().iter().enumerate() {
        let tx = g.spec.tx();
        let mut rng = Rng(n as u64 ^ 0xa07b);
        let scripts = |s: &Spec| -> Vec<Vec<u8>> {
            s.legacy_in
                .iter()
                .chain(&s.pq_in)
                .map(|i| i.2.clone())
                .collect()
        };
        let mut seen = BTreeMap::new();
        seen.insert(tx.auth_commitment().as_bytes().to_vec(), scripts(&g.spec));
        let mut record = |s: &Spec| {
            let changed = s.tx();
            assert_eq!(changed.txid(), tx.txid());
            let prev = seen.insert(changed.auth_commitment().as_bytes().to_vec(), scripts(s));
            assert!(prev.is_none_or(|p| p == scripts(s)));
            assert_eq!(
                changed.auth_commitment() == tx.auth_commitment(),
                scripts(s) == scripts(&g.spec)
            );
        };
        for _ in 0..8 {
            let mut s = g.spec.clone();
            let total = s.legacy_in.len() + s.pq_in.len();
            let pick = rng.below(total);
            let script = if pick < s.legacy_in.len() {
                &mut s.legacy_in[pick].2
            } else {
                &mut s.pq_in[pick - s.legacy_in.len()].2
            };
            match rng.below(4) {
                0 => script.push(rng.next() as u8),
                1 if !script.is_empty() => {
                    script.pop();
                }
                _ if !script.is_empty() => flip(script, &mut rng),
                _ => script.push(0),
            }
            record(&s);
        }
        if g.spec.pq_in.len() >= 2 {
            let mut s = g.spec.clone();
            let (a, b) = (s.pq_in[0].2.clone(), s.pq_in[1].2.clone());
            s.pq_in[0].2 = b;
            s.pq_in[1].2 = a;
            record(&s);

            let mut shifted = g.spec.clone();
            let byte = shifted.pq_in[0].2.pop().unwrap();
            shifted.pq_in[1].2.insert(0, byte);
            record(&shifted);
        }
        if g.spec.legacy_in.last().is_some_and(|i| !i.2.is_empty()) {
            let mut s = g.spec.clone();
            let byte = s.legacy_in.last_mut().unwrap().2.pop().unwrap();
            s.pq_in[0].2.insert(0, byte);
            record(&s);
        }
    }
}

// Properties: PP-14, PP-17, PP-30, PP-88, PP-135, PP-137, PP-138, PP-147
/// Flipping any single bit of a valid encoded v7 transaction either fails decode, alters `txid`
/// and fails every PQ signature, or alters `auth_commitment` and fails the mutated PQ input.
#[test]
fn single_bit_flips_of_wire_encoding_rejected_or_change_digest() {
    let (mut undecodable, mut effecting, mut authorizing) = (0usize, 0usize, 0usize);
    for (n, g) in corpus().iter().take(6).enumerate() {
        let tx = g.spec.tx();
        let bytes = write_tx(&tx);
        let scripts: Vec<(usize, usize)> = g
            .spec
            .pq_in
            .iter()
            .map(|(_, _, s)| {
                let at = bytes
                    .windows(s.len())
                    .position(|w| w == s.as_slice())
                    .unwrap();
                (at, at + s.len())
            })
            .collect();
        let outside: Vec<usize> = (0..bytes.len())
            .filter(|p| !scripts.iter().any(|(a, b)| (*a..*b).contains(p)))
            .collect();
        let mut rng = Rng(n as u64 ^ 0xb17f11);
        let positions: Vec<usize> = outside
            .iter()
            .copied()
            .chain((0..30).map(|_| rng.below(bytes.len())))
            .collect();
        for at in positions {
            let mut mutated = bytes.clone();
            mutated[at] ^= 1 << rng.below(8);
            let mut reader = &mutated[..];
            let Ok(read) = Transaction::read(&mut reader, BranchId::Nu8) else {
                undecodable += 1;
                continue;
            };
            if !reader.is_empty() {
                undecodable += 1;
                continue;
            }
            assert_eq!(write_tx(&read), mutated);
            let same_id = read.txid() == tx.txid();
            let data = read.clone().into_data();
            let inputs = data.pq_parts().map_or(0, |p| p.inputs().len());
            let verdicts: Vec<bool> = (0..inputs)
                .map(|i| {
                    data.prepare_pq_inputs(&g.spec.legacy_spent, &g.spec.pq_spent)
                        .ok()
                        .is_some_and(|p| p.verify(i).is_ok())
                })
                .collect();
            if same_id {
                authorizing += 1;
                assert_ne!(read.auth_commitment(), tx.auth_commitment());
                if let Some(i) = scripts.iter().position(|(a, b)| (*a..*b).contains(&at)) {
                    assert!(!verdicts[i]);
                }
            } else {
                effecting += 1;
                assert!(verdicts.iter().all(|v| !v));
            }
        }
    }
    assert!(effecting > 100 && authorizing > 100 && undecodable > 30);
}

// Properties: PP-139, PP-140, PP-141
/// Replay protection across input index (even with identical prevout/coin), across distinct
/// transactions spending the same coin, and across distinct bodies for the same Bonsai key.
#[test]
fn signature_does_not_replay_to_another_input_transaction_or_body() {
    for g in corpus().iter().take(6) {
        // Cross-input replay (both distinct prevout and identical prevout differing only in index).
        for same_prevout in [false, true] {
            let mut s = g.spec.clone();
            let mut plans = g.plans.clone();
            let twin = s.pq_in[0].clone();
            let prevout = if same_prevout {
                twin.0.clone()
            } else {
                OutPoint::new([0xab; 32], 9)
            };
            s.pq_in.push((prevout, twin.1, vec![]));
            s.pq_spent.push(s.pq_spent[0]);
            plans.push(plans[0].clone());
            let digests = sign_spec(&mut s, &plans);
            let last = s.pq_in.len() - 1;
            assert_ne!(digests[0], digests[last]);
            assert!(verify_spec(&s, 0).is_ok());
            assert!(verify_spec(&s, last).is_ok());
            let (a, b) = (s.pq_in[0].2.clone(), s.pq_in[last].2.clone());
            s.pq_in[0].2 = b;
            s.pq_in[last].2 = a;
            assert!(verify_spec(&s, 0).is_err());
            assert!(verify_spec(&s, last).is_err());
        }

        // Cross-transaction replay (adding an output paid from fee).
        let mut other = g.spec.clone();
        other.pq_out.push(PqTxOut::new(zat(0), PARAMS, [0x77; 32]));
        for i in 0..g.plans.len() {
            assert!(verify_spec(&other, i).is_err());
        }

        // Cross-body replay for the same key (prepend OP_NOP to single-key body).
        if let Plan::Single { key } = g.plans[0] {
            let pk = keys()[key].public_key();
            let other_body = [vec![0x61], shortest_push(&pk), vec![0xba]].concat();
            let mut s = g.spec.clone();
            let signature = split_input_script(&s.pq_in[0].2).unwrap().0.remove(0);
            s.pq_spent[0] = PqTxOut::new(s.pq_spent[0].value(), PARAMS, commitment(&other_body));
            s.pq_in[0].2 = input_script(&[signature], &other_body);
            assert!(verify_spec(&s, 0).is_err());

            // A signature under any other context fails. This one is the retired
            // per-network Mainnet context.
            let mut s = g.spec.clone();
            let retired = keys()[key]
                .sign(&g.digests[0], b"ZCASH/PQ/OUT/main\x00\x01")
                .expect("signs");
            let body = g.plans[0].body();
            s.pq_in[0].2 = input_script(&[retired], &body);
            assert!(verify_spec(&s, 0).is_err());
            let current = keys()[key]
                .sign(&g.digests[0], SIGNING_CONTEXT)
                .expect("signs");
            s.pq_in[0].2 = input_script(&[current], &body);
            assert!(verify_spec(&s, 0).is_ok());
        }
    }
}

// Properties: PP-43, PP-57, PP-70, PP-73, PP-138
/// Structured third-party mutations (extra args, empty-slot junk, appended hash types, argument
/// reordering, non-minimal PUSHDATA4 re-encoding) and random single-bit flips inside valid PQ
/// input scripts are all rejected.
#[test]
fn third_party_changes_and_single_bit_flips_of_input_scripts_fail() {
    for (n, g) in corpus().iter().take(8).enumerate() {
        let mut rng = Rng(n as u64 ^ 0xf11b);
        for (i, plan) in g.plans.iter().enumerate() {
            let (arguments, body) = split_input_script(&g.spec.pq_in[i].2).unwrap();
            let try_script = |script: Vec<u8>| {
                let mut s = g.spec.clone();
                s.pq_in[i].2 = script;
                verify_spec(&s, i)
            };

            for extra in [vec![], vec![1], vec![0x55; 7_812]] {
                assert!(
                    try_script(input_script(
                        &[vec![extra.clone()], arguments.clone()].concat(),
                        &body
                    ))
                    .is_err()
                );
                assert!(
                    try_script(input_script(
                        &[arguments.clone(), vec![extra]].concat(),
                        &body
                    ))
                    .is_err()
                );
            }
            for (a, argument) in arguments.iter().enumerate() {
                let replace = |with: Vec<u8>| {
                    let mut v = arguments.clone();
                    v[a] = with;
                    v
                };
                if argument.is_empty() {
                    for with in [vec![0], vec![0x80], vec![1]] {
                        assert!(try_script(input_script(&replace(with), &body)).is_err());
                    }
                } else {
                    assert!(try_script(input_script(&replace(vec![]), &body)).is_err());
                    // A signature carries no hash-type byte, so an appended one is refused.
                    assert_eq!(argument.len(), 7_812);
                    for ht in [0x00u8, 0x01, 0x02, 0x03, 0x81] {
                        let mut sig = argument.clone();
                        sig.push(ht);
                        assert!(try_script(input_script(&replace(sig), &body)).is_err());
                    }
                }
            }
            if let Plan::Threshold {
                keys: ks, signers, ..
            } = plan
            {
                if ks.len() >= 2 {
                    let mut swapped = arguments.clone();
                    swapped.swap(0, 1);
                    if swapped != arguments {
                        assert!(try_script(input_script(&swapped, &body)).is_err());
                    }
                }
                assert_eq!(
                    arguments.iter().filter(|a| !a.is_empty()).count(),
                    signers.len()
                );
            }
            let mut respelled = Vec::new();
            for item in arguments.iter().chain([&body]) {
                respelled.push(0x4e);
                respelled.extend((item.len() as u32).to_le_bytes());
                respelled.extend(item);
            }
            assert!(try_script(respelled).is_err());

            // Random single-bit flips inside the valid input script.
            for _ in 0..40 {
                let mut s = g.spec.clone();
                flip(&mut s.pq_in[i].2, &mut rng);
                assert!(verify_spec(&s, i).is_err());
            }
        }
    }
}

// Properties: PP-28
/// `OP_CHECKLOCKTIMEVERIFY` in a PQ body follows BIP 65 over the transaction's `lock_time` and
/// ONLY the sequence number of the PQ input being validated (ignoring other legacy/PQ inputs).
#[test]
fn cltv_follows_bip65_on_the_transaction() {
    let lock_times = [
        0u32,
        1,
        499_999_999,
        500_000_000,
        500_000_001,
        u32::MAX - 1,
        u32::MAX,
    ];
    let operands = [
        1i64,
        2,
        499_999_999,
        500_000_000,
        500_000_001,
        0xffff_fffe,
        0xffff_ffff,
        0x1_0000_0000,
        0x7f_ffff_ffff,
    ];
    let sequences = [0u32, 0xffff_fffe, u32::MAX];
    let mut accepted = 0usize;
    for lock_time in lock_times {
        for operand in operands {
            for sequence in sequences {
                for other_sequence in [0u32, u32::MAX] {
                    let body = [shortest_push(&script_num(operand)), vec![0xb1]].concat();
                    let mut s = Spec::empty();
                    s.lock_time = lock_time;
                    s.legacy_in = vec![(OutPoint::new([1; 32], 0), other_sequence, vec![])];
                    s.legacy_spent = vec![TxOut::new(zat(5), Script(Code(vec![0x51])))];
                    s.pq_in = vec![
                        (
                            OutPoint::new([2; 32], 0),
                            sequence,
                            input_script(&[], &body),
                        ),
                        (
                            OutPoint::new([3; 32], 0),
                            other_sequence,
                            input_script(&[], &[0x51]),
                        ),
                    ];
                    s.pq_spent = vec![coin(5, &body), coin(5, &[0x51])];
                    s.pq_out = vec![PqTxOut::new(zat(15), PARAMS, [0; 32])];
                    let expected = bip65(operand, lock_time, sequence);
                    let got = verify_spec(&s, 0);
                    assert_eq!(
                        got.is_ok(),
                        expected,
                        "lock_time={lock_time} operand={operand} seq={sequence:#x}: {got:?}"
                    );
                    assert!(verify_spec(&s, 1).is_ok());
                    accepted += usize::from(expected);
                }
            }
        }
    }
    assert!(accepted > 20);
}
