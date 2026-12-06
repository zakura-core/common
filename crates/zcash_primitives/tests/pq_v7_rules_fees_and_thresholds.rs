//! v7 post-quantum consensus rules, ZIP 317 fee/sigop formulas, 65,536-pair scheme registry
//! sweep, 64-subset real-Bonsai threshold transactions, `PreparedPqInputs: Send + Sync`, and
//! spec-correct D-06 / `common-3` / `common-8` / `common-14` / `pzip-18` tests.

use std::collections::HashSet;

use sha2::{Digest as _, Sha256};
use transparent::{
    address::Script,
    bundle::{Authorized, Bundle, EffectsOnly, OutPoint, TxIn, TxOut},
    pq::{
        ParameterSet,
        bonsai::{KeyMode, SEED_BYTES, SigningKey},
        output::{self, PqOutput},
    },
    sighash::SIGHASH_ALL,
};
use zcash_primitives::transaction::{
    Authorized as AuthorizedTx, Transaction, TransactionData,
    fees::{FeeRule as _, transparent::InputSize, zip317},
    pq::{PqInputError, PreparedPqInputs},
    sighash::V7SignatureHashes,
    v7::{
        BundleRuleError, BundleType, CoinbaseBundle, LockboxDeposit, LockboxId, PqParts, PqTxIn,
        PqTxOut, TransactionRuleError, V7Fields,
    },
};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId, NetworkType},
    local_consensus::LocalNetwork,
    value::{MAX_MONEY, ZatBalance, Zatoshis},
};
use zcash_script::{
    pq::{OP_CHECKPQSIG, OP_CHECKPQSIGADD},
    script::Code,
};

const PARAMS: ParameterSet = ParameterSet::Bonsai;
const TRUE_BODY: [u8; 1] = [0x51];

fn zat(v: u64) -> Zatoshis {
    Zatoshis::from_u64(v).expect("valid zatoshi amount")
}

fn sha256(data: &[u8]) -> [u8; 32] {
    Sha256::digest(data).into()
}

fn coin(value: u64, body: &[u8]) -> PqTxOut {
    PqTxOut::new(zat(value), PARAMS, sha256(body))
}

fn pq_out(value: u64) -> PqTxOut {
    PqTxOut::new(zat(value), PARAMS, [0x42; 32])
}

fn legacy_out(value: u64) -> TxOut {
    TxOut::new(zat(value), Script(Code(vec![0x51])))
}

fn push(item: &[u8]) -> Vec<u8> {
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
    let mut s: Vec<u8> = arguments.iter().flat_map(|a| push(a)).collect();
    s.extend(push(body));
    s
}

fn open_input(n: u8) -> (OutPoint, u32, Vec<u8>) {
    (
        OutPoint::new([n; 32], 0),
        0xffff_fffe,
        input_script(&[], &TRUE_BODY),
    )
}

fn write_tx(tx: &Transaction) -> Vec<u8> {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).expect("write v7 tx");
    bytes
}

fn compact_size_len(n: usize) -> usize {
    match n {
        0..=252 => 1,
        253..=0xffff => 3,
        0x1_0000..=0xffff_ffff => 5,
        _ => 9,
    }
}

fn pq_input_fee_bytes(l: usize) -> usize {
    36 + 4 + 2 + compact_size_len(l) + l
}

fn logical_actions(in_bytes: usize, out_bytes: usize) -> usize {
    in_bytes.div_ceil(150).max(out_bytes.div_ceil(34))
}

fn conventional_fee(in_bytes: usize, out_bytes: usize) -> u64 {
    5_000 * logical_actions(in_bytes, out_bytes).max(2) as u64
}

fn local_nu8_network() -> LocalNetwork {
    let at = |h: u32| Some(BlockHeight::from_u32(h));
    LocalNetwork {
        overwinter: at(1),
        sapling: at(2),
        blossom: at(3),
        heartwood: at(4),
        canopy: at(5),
        nu5: at(6),
        nu6: at(7),
        nu6_1: at(8),
        nu6_2: at(9),
        nu6_3: at(10),
        nu7: at(11),
        nu8: at(12),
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

    fn build_with_fields(
        &self,
        fields: V7Fields,
    ) -> Result<TransactionData<AuthorizedTx>, BundleRuleError> {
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

    fn with_delta(
        &self,
        transparent_delta: i64,
    ) -> Result<TransactionData<AuthorizedTx>, BundleRuleError> {
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::from_i64(transparent_delta).unwrap();
        fields.value_deltas.fee = ZatBalance::from_i64(-transparent_delta).unwrap();
        self.build_with_fields(fields)
    }

    fn balanced_data(&self) -> Result<TransactionData<AuthorizedTx>, BundleRuleError> {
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
        self.with_delta(i64::try_from(spent - created).unwrap())
    }

    fn balanced_effects_only(&self) -> Result<TransactionData<EffectsOnlyTxAuth>, BundleRuleError> {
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
        let pq = (!self.pq_in.is_empty() || !self.pq_out.is_empty()).then(|| {
            PqParts::from_parts(
                self.pq_in
                    .iter()
                    .map(|(o, s, _)| PqTxIn::from_parts(o.clone(), (), *s))
                    .collect(),
                self.pq_out.clone(),
            )
        });
        TransactionData::from_parts_v7_with_pq(
            self.branch,
            self.lock_time,
            self.expiry.into(),
            None,
            None,
            None,
            None,
            fields,
            pq,
        )
    }

    fn tx(&self) -> Transaction {
        self.balanced_data().unwrap().freeze().unwrap()
    }
}

struct EffectsOnlyTxAuth;

impl zcash_primitives::transaction::Authorization for EffectsOnlyTxAuth {
    type TransparentAuth = EffectsOnly;
    type SaplingAuth = <AuthorizedTx as zcash_primitives::transaction::Authorization>::SaplingAuth;
    type OrchardAuth = <AuthorizedTx as zcash_primitives::transaction::Authorization>::OrchardAuth;
}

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
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

// ---------------------------------------------------------------------------
// v7 consensus rules & 65,536-pair scheme registry sweep
// ---------------------------------------------------------------------------

// Properties: PP-9, PP-10, PP-11, PP-15, PP-87
/// All 16 presence combinations of legacy/PQ inputs and outputs: PQ entries satisfy input/output
/// presence rules, `lock_time` is on the wire iff either input list is non-empty, and the bundle
/// is omitted iff all four lists are empty.
#[test]
fn presence_matrix() {
    for mask in 0u8..16 {
        let (lin, pin, lout, pout) = (mask & 1 != 0, mask & 2 != 0, mask & 4 != 0, mask & 8 != 0);
        let mut s = Spec::empty();
        s.lock_time = 7;
        if lin {
            s.legacy_in = vec![(OutPoint::new([1; 32], 0), 0, vec![0x51])];
            s.legacy_spent = vec![legacy_out(100)];
        }
        if pin {
            s.pq_in = vec![open_input(2)];
            s.pq_spent = vec![coin(100, &TRUE_BODY)];
        }
        if lout {
            s.legacy_out = vec![legacy_out(10)];
        }
        if pout {
            s.pq_out = vec![pq_out(10)];
        }
        let name = format!("lin={lin} pin={pin} lout={lout} pout={pout}");
        let created = 10 * (i64::from(lout) + i64::from(pout));
        let spent = 100 * (i64::from(lin) + i64::from(pin));
        let data = s.with_delta(spent - created).expect(&name);
        let has_in = lin || pin;
        let has_out = lout || pout;
        let rules = data.check_v7_transaction_rules();
        match (has_in, has_out) {
            (true, true) => assert_eq!(rules, Ok(()), "{name}"),
            (false, true) => assert!(
                matches!(
                    rules,
                    Err(TransactionRuleError::FeePositive | TransactionRuleError::NoInputs)
                ),
                "{name}: {rules:?}"
            ),
            (false, false) => assert_eq!(rules, Err(TransactionRuleError::NoInputs), "{name}"),
            (true, false) => assert_eq!(rules, Err(TransactionRuleError::NoOutputs), "{name}"),
        }

        let tx = data.freeze().unwrap();
        let bytes = write_tx(&tx);
        let read = Transaction::read(&bytes[..], BranchId::Nu8).expect(&name);
        assert_eq!(read.lock_time(), if has_in { 7 } else { 0 }, "{name}");
        assert_eq!(write_tx(&read), bytes, "{name}");

        let mut other = s.clone();
        other.lock_time = 99;
        let other_bytes = write_tx(&other.with_delta(spent - created).unwrap().freeze().unwrap());
        if !has_in {
            assert_eq!(
                other_bytes, bytes,
                "{name}: lock_time omitted without inputs"
            );
        } else {
            assert_eq!(other_bytes.len(), bytes.len());
            assert_ne!(other_bytes, bytes, "{name}: lock_time encoded with inputs");
        }
        assert_eq!(
            read.transparent_bundle().is_some() || read.pq_parts().is_some(),
            has_in || has_out,
            "{name}"
        );
    }
}

// Properties: PP-12
/// `OutPoint::NULL` is rejected at every PQ input position while its single-bit neighbors pass.
#[test]
fn null_prevout_boundary() {
    let cases = [
        (OutPoint::new([0; 32], u32::MAX), false),
        (OutPoint::new([0; 32], u32::MAX - 1), true),
        (OutPoint::new([0; 32], 0), true),
        (
            OutPoint::new(
                {
                    let mut h = [0; 32];
                    h[0] = 1;
                    h
                },
                u32::MAX,
            ),
            true,
        ),
        (
            OutPoint::new(
                {
                    let mut h = [0; 32];
                    h[31] = 0x80;
                    h
                },
                u32::MAX,
            ),
            true,
        ),
    ];
    for (prevout, ok) in cases {
        for pos in 0..2 {
            let mut s = Spec::empty();
            s.pq_in = vec![open_input(2), open_input(3)];
            s.pq_in[pos].0 = prevout.clone();
            s.pq_spent = vec![coin(50, &TRUE_BODY); 2];
            s.pq_out = vec![pq_out(100)];
            let rules = s.balanced_data().unwrap().check_v7_transaction_rules();
            assert_eq!(rules.is_ok(), ok, "{prevout:?} at {pos}: {rules:?}");
            if !ok {
                assert_eq!(rules, Err(TransactionRuleError::NullPrevout));
            }
        }
    }
}

// Properties: PP-23, PP-24
/// Transparent value-pool delta lower bound over combined legacy + PQ outputs and exactness
/// inside `prepare_pq_inputs` across all four terms and count mismatches.
#[test]
fn transparent_delta_lower_bound_and_exactness() {
    let mut s = Spec::empty();
    s.pq_in = vec![open_input(2)];
    s.pq_spent = vec![coin(1_000, &TRUE_BODY)];
    s.pq_out = vec![pq_out(300), pq_out(200)];
    s.legacy_out = vec![legacy_out(100)];
    // Combined outputs total 600: -601 violates lower bound, -600/-599 pass delta check into Unbalanced.
    for (delta, expected) in [
        (-601i64, TransactionRuleError::TransparentDeltaMismatch),
        (-600, TransactionRuleError::Unbalanced),
        (-599, TransactionRuleError::Unbalanced),
    ] {
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::from_i64(delta).unwrap();
        assert_eq!(
            s.build_with_fields(fields)
                .unwrap()
                .check_v7_transaction_rules(),
            Err(expected),
            "delta {delta}"
        );
    }
    assert_eq!(
        s.with_delta(-1).unwrap().check_v7_transaction_rules(),
        Err(TransactionRuleError::FeePositive)
    );

    // Exactness across legacy + PQ spent and created coins.
    let mut m = Spec::empty();
    m.legacy_in = vec![(OutPoint::new([1; 32], 0), 0, vec![0x51])];
    m.legacy_spent = vec![legacy_out(700)];
    m.pq_in = vec![open_input(2)];
    m.pq_spent = vec![coin(1_000, &TRUE_BODY)];
    m.pq_out = vec![pq_out(300)];
    m.legacy_out = vec![legacy_out(100)];
    for (delta, ok) in [(1_299i64, false), (1_300, true), (1_301, false)] {
        let data = m.with_delta(delta).unwrap();
        let r = data
            .prepare_pq_inputs(&m.legacy_spent, &m.pq_spent)
            .map(|_| ());
        assert_eq!(r.is_ok(), ok, "delta {delta}");
        if !ok {
            assert_eq!(r, Err(PqInputError::TransparentDeltaMismatch));
        }
    }
    let data = m.with_delta(1_300).unwrap();
    assert_eq!(
        data.prepare_pq_inputs(&[], &m.pq_spent).map(|_| ()),
        Err(PqInputError::PreviousOutputCount)
    );
    assert_eq!(
        data.prepare_pq_inputs(&m.legacy_spent, &[]).map(|_| ()),
        Err(PqInputError::PreviousOutputCount)
    );
}

// Properties: PP-24, PP-25, PP-83, PP-84
/// Totals above `2^63` and `2^64` are summed in 128-bit arithmetic without wrap or panic, and
/// coinbase transactions enforce exact subsidy accounting over PQ outputs and reject PQ inputs.
#[test]
fn value_totals_above_64_bits_do_not_wrap_and_coinbase_rules_hold() {
    // 8,785 coins of MAX_MONEY exceed 2^64 by `excess`; delta 0 must fail (true delta is 2^64).
    let n = 8_785usize;
    let total = n as u128 * u128::from(MAX_MONEY);
    let excess = u64::try_from(total - (1u128 << 64)).unwrap();
    assert!(excess <= MAX_MONEY);
    let mut s = Spec::empty();
    for i in 0..n {
        let mut hash = [9u8; 32];
        hash[..4].copy_from_slice(&(i as u32).to_le_bytes());
        s.pq_in
            .push((OutPoint::new(hash, 0), 0, input_script(&[], &TRUE_BODY)));
    }
    s.pq_spent = vec![coin(MAX_MONEY, &TRUE_BODY); n];
    s.pq_out = vec![pq_out(excess)];
    let data = s.with_delta(0).unwrap();
    assert_eq!(
        data.prepare_pq_inputs(&[], &s.pq_spent).map(|_| ()),
        Err(PqInputError::TransparentDeltaMismatch)
    );

    // Coinbase with 2^64 + subsidy in PQ outputs must not wrap to match -subsidy.
    const SUBSIDY: u64 = 156_250_000;
    let mut fields = V7Fields::default();
    fields.coinbase_bundle = Some(
        CoinbaseBundle::new(
            BlockHeight::from_u32(3_000_001),
            zat(SUBSIDY),
            Vec::<LockboxDeposit>::new(),
            vec![],
            None,
        )
        .unwrap(),
    );
    fields.value_deltas.coinbase = ZatBalance::from_i64(SUBSIDY as i64).unwrap();
    fields.value_deltas.transparent = ZatBalance::from_i64(-(SUBSIDY as i64)).unwrap();
    let _ = LockboxId::DEFERRED_POOL;

    let mut c = Spec::empty();
    c.expiry = 3_000_001;
    c.pq_out = vec![pq_out(MAX_MONEY); n];
    c.pq_out.push(pq_out(excess + SUBSIDY));
    assert_eq!(
        c.build_with_fields(fields.clone())
            .unwrap()
            .check_v7_transaction_rules(),
        Err(TransactionRuleError::TransparentDeltaMismatch)
    );

    // Exact coinbase PQ output passes; off-by-one fails; adding a PQ input fails construction.
    c.pq_out = vec![pq_out(SUBSIDY)];
    assert_eq!(
        c.build_with_fields(fields.clone())
            .unwrap()
            .check_v7_transaction_rules(),
        Ok(())
    );
    for off in [SUBSIDY - 1, SUBSIDY + 1] {
        c.pq_out = vec![pq_out(off)];
        assert_eq!(
            c.build_with_fields(fields.clone())
                .unwrap()
                .check_v7_transaction_rules(),
            Err(TransactionRuleError::TransparentDeltaMismatch)
        );
    }
    c.pq_out = vec![pq_out(SUBSIDY)];
    c.pq_in = vec![open_input(1)];
    assert_eq!(
        c.build_with_fields(fields).unwrap_err(),
        BundleRuleError::CoinbaseSpends(BundleType::TRANSPARENT)
    );
}

// Properties: PP-4, PP-5, PP-6
/// Exhaustive 65,536 `(format, scheme)` pair sweep at `Transaction::read` (only `(0, 1)` decodes)
/// plus `PqTxOut::read` value endpoints (`i64::MIN`, `-1`, `0`, `1`, `MAX-1`, `MAX`, `MAX+1`, `i64::MAX`).
#[test]
fn scheme_registry_all_65536_pairs_and_value_endpoints() {
    // 1. Exhaustive 65,536 (format, scheme) pairs inside a real encoded v7 transaction.
    let mut s = Spec::empty();
    s.pq_in = vec![open_input(2)];
    s.pq_spent = vec![coin(400, &TRUE_BODY)];
    s.pq_out = vec![PqTxOut::new(zat(400), PARAMS, [0x55; 32])];
    let mut wire = write_tx(&s.tx());

    let mut expected_out = Vec::new();
    s.pq_out[0].write(&mut expected_out).unwrap();
    let offsets: Vec<_> = wire
        .windows(expected_out.len())
        .enumerate()
        .filter_map(|(i, w)| (w == expected_out.as_slice()).then_some(i))
        .collect();
    assert_eq!(offsets.len(), 1);
    let pair_off = offsets[0] + 8;

    for format in 0u8..=255 {
        for scheme in 0u8..=255 {
            wire[pair_off..pair_off + 2].copy_from_slice(&[format, scheme]);
            assert_eq!(
                Transaction::read(&wire[..], BranchId::Nu8).is_ok(),
                (format, scheme) == (0, 1),
                "format={format} scheme={scheme}"
            );
        }
    }

    // 2. Direct PqTxOut::read value endpoints.
    const MAX: i64 = MAX_MONEY as i64;
    let mut out_wire = [0u8; 42];
    out_wire[9] = 1;
    for value in [i64::MIN, -1, 0, 1, MAX - 1, MAX, MAX + 1, i64::MAX] {
        out_wire[..8].copy_from_slice(&value.to_le_bytes());
        assert_eq!(
            PqTxOut::read(&out_wire[..]).is_ok(),
            (0..=MAX).contains(&value),
            "value={value}"
        );
    }
}

// ---------------------------------------------------------------------------
// Fees, wire sizes, sigop table, and block check bound
// ---------------------------------------------------------------------------

// Properties: PP-3, PP-94, PP-95, PP-96, PP-97, PP-99, PP-116, PP-119, PP-146
/// ZIP 317 worked examples, 3,000-case randomized monotonicity & formula equality, CompactSize
/// step wire-size parity, and 2,000,000-byte block check bound (<= 256 checks).
#[test]
fn fees_worked_examples_monotone_wire_parity_and_block_bound() {
    // Worked examples from zcash/zips#1518.
    assert_eq!(PqTxOut::SERIALIZED_SIZE, 42);
    assert_eq!(pq_input_fee_bytes(7_859), 7_904);
    assert_eq!(logical_actions(7_904, 0), 53);
    assert_eq!(pq_input_fee_bytes(15_763), 15_808);
    assert_eq!(logical_actions(15_808, 0), 106);
    assert_eq!(15 * 7_816 + 10_003, 127_243);
    assert_eq!(3 * (100 * (42 + 148) / 1_000), 57);
    assert_eq!(logical_actions(7_904, 42 * 42), 53);
    assert_eq!(logical_actions(7_904, 42 * 43), 54);

    // Randomized ZIP 317 fee rule equality & monotonicity (3,000 samples).
    #[allow(deprecated)]
    let rule = zip317::FeeRule::standard();
    let net = local_nu8_network();
    let fee = |lengths: &[usize], legacy_in: usize, pq_out_n: usize, legacy_out_n: usize| -> u64 {
        let sizes = lengths
            .iter()
            .map(|&l| InputSize::Known(pq_input_fee_bytes(l)))
            .chain((0..legacy_in).map(|_| InputSize::STANDARD_P2PKH));
        let outputs = (0..pq_out_n)
            .map(|_| PqTxOut::SERIALIZED_SIZE)
            .chain((0..legacy_out_n).map(|_| 34));
        u64::from(
            rule.fee_required(&net, 12u32.into(), sizes, outputs, 0, 0, 0, 0)
                .unwrap(),
        )
    };
    let mut rng = Rng(0xfee);
    for _ in 0..3_000 {
        let lengths: Vec<usize> = (0..rng.below(5))
            .map(|_| match rng.below(6) {
                0 => *rng.pick(&[0, 1, 252, 253, 254, 65_535, 65_536, 65_537, 174_080]),
                1 => 7_859,
                2 => rng.below(600),
                _ => rng.below(174_081),
            })
            .collect();
        let (lin, pout, lout) = (rng.below(3), rng.below(60), rng.below(4));
        let in_bytes: usize = lengths
            .iter()
            .map(|&l| pq_input_fee_bytes(l))
            .sum::<usize>()
            + 150 * lin;
        let out_bytes = 42 * pout + 34 * lout;
        let base = fee(&lengths, lin, pout, lout);
        assert_eq!(base, conventional_fee(in_bytes, out_bytes));
        if !lengths.is_empty() {
            let mut longer = lengths.clone();
            longer[0] += 1;
            assert!(fee(&longer, lin, pout, lout) >= base);
        }
        assert!(fee(&lengths, lin, pout + 1, lout) >= base);
        assert!(base >= 5_000 * (in_bytes.div_ceil(150) as u64));
    }

    // Fee byte formula matches actual wire bytes across CompactSize boundaries of L.
    for l in [
        0usize, 1, 2, 252, 253, 254, 7_859, 65_535, 65_536, 65_537, 127_243,
    ] {
        let mut s = Spec::empty();
        s.pq_in = vec![(OutPoint::new([1; 32], 0), 0, vec![0x51; 70_000])];
        s.pq_spent = vec![coin(1, &[])];
        s.pq_out = vec![PqTxOut::new(zat(0), PARAMS, [0; 32]); 7];
        let without = write_tx(&s.tx()).len();
        s.pq_in.push((OutPoint::new([2; 32], 0), 0, vec![0x51; l]));
        s.pq_spent.push(coin(1, &[]));
        assert_eq!(
            write_tx(&s.tx()).len() - without,
            pq_input_fee_bytes(l),
            "L={l}"
        );
    }

    // Block check bound: 2,000,000 bytes admits at most 256 PQ checks (253 single-key spends).
    const BLOCK: usize = 2_000_000;
    let mut best = 0usize;
    for k in 1..=20usize {
        let l = k * 7_812;
        let per_input = pq_input_fee_bytes(l);
        let inputs = BLOCK / per_input;
        let left = BLOCK - inputs * per_input;
        let extra = (left.saturating_sub(45) / 7_812).min(20);
        best = best.max(inputs * k + extra);
    }
    assert!(best <= BLOCK / 7_812);
    assert_eq!(BLOCK / 7_812, 256);
    assert_eq!(BLOCK / pq_input_fee_bytes(7_859), 253);
}

#[cfg(all(feature = "circuits", feature = "wallet"))]
// Properties: PP-94, PP-95, PP-96
/// Builder fee for `n` single-key PQ inputs and `m` PQ outputs equals the ZIP 317 formula.
#[test]
fn builder_fee_equals_the_zip_formula() {
    use transparent::pq::single_key;
    use zcash_primitives::transaction::builder::{BuildConfig, Builder, BundlePadding};

    #[allow(deprecated)]
    let rule = zip317::FeeRule::standard();
    type FE = core::convert::Infallible;
    let key = SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]);
    let c = PqTxOut::new(
        zat(1_000_000),
        PARAMS,
        single_key::commitment(PARAMS, &key.public_key()).unwrap(),
    );
    for inputs in 0..=4usize {
        for outputs in [0usize, 1, 2, 42, 43, 84, 85, 200] {
            if inputs + outputs == 0 {
                continue;
            }
            let mut builder = Builder::new(
                local_nu8_network(),
                12u32.into(),
                BuildConfig::Standard {
                    sapling_anchor: None,
                    orchard_anchor: None,
                    ironwood_anchor: None,
                    orchard_padding: BundlePadding::DEFAULT,
                    ironwood_padding: BundlePadding::DEFAULT,
                },
            );
            for i in 0..inputs {
                builder
                    .add_transparent_pq_input_external::<FE>(
                        &key.public_key(),
                        OutPoint::new([i as u8 + 1; 32], 0),
                        c,
                    )
                    .unwrap();
            }
            for _ in 0..outputs {
                builder
                    .add_transparent_pq_output::<FE>(PARAMS, &[9; 32], Zatoshis::const_from_u64(1))
                    .unwrap();
            }
            let fee = u64::from(builder.get_fee(&rule).unwrap());
            assert_eq!(
                fee,
                conventional_fee(inputs * 7_904, outputs * 42),
                "inputs={inputs} outputs={outputs}"
            );
        }
    }
}

// Properties: PP-90, PP-91
/// Signature operation count table across `0..=25` opcodes and `0..=21` budget steps: equals
/// `min(opcodes, min(floor(L / 7,812), 20))` and is monotone in both axes.
#[test]
fn sig_op_count_table_and_monotonicity() {
    let body_with = |n: usize| -> Vec<u8> {
        let mut b = vec![0x51, 0x00, 0x63];
        for i in 0..n {
            b.push([0xba, 0xbb, 0xbc][i % 3]);
            if i == n / 2 {
                b.extend([0x68, 0x6a]);
            }
        }
        if n == 0 {
            b.push(0x68);
        }
        b
    };

    let mut previous_row: Vec<u32> = Vec::new();
    for n in 0..=25usize {
        let body = body_with(n);
        let out = PqOutput::new(PARAMS, sha256(&body));
        let base = input_script(&[], &body).len();
        let mut row = Vec::new();
        let mut last = 0;
        for budget in 0..=21usize {
            for below in [1usize, 0] {
                let target = (budget * 7_812).saturating_sub(below).max(base);
                let mut arguments = Vec::new();
                let mut left = target - base;
                while left > 0 {
                    let take = left.min(7_816);
                    if take < 259 {
                        arguments.extend(core::iter::repeat_n(vec![0x55], take / 2));
                        if take % 2 == 1 {
                            arguments.push(vec![]);
                        }
                        break;
                    }
                    let take = if (1..259).contains(&(left - take)) {
                        take - 259
                    } else {
                        take
                    };
                    arguments.push(vec![0x55; take - 3]);
                    left -= take;
                }
                let input = input_script(&arguments, &body);
                assert_eq!(input.len(), target);
                let count = out.authenticate_spend(&input).unwrap().sig_op_count();
                let expected = n.min((target / 7_812).min(20)) as u32;
                assert_eq!(count, expected, "n={n} L={target}");
                assert!(count <= 20);
                assert!(count >= last);
                last = count;
                if below == 0 {
                    row.push(count);
                }
            }
        }
        for (a, b) in previous_row.iter().zip(&row) {
            assert!(b >= a);
        }
        previous_row = row;
    }
}

// ---------------------------------------------------------------------------
// 64-subset real-Bonsai threshold transactions & PreparedPqInputs Send+Sync
// ---------------------------------------------------------------------------

// Properties: PP-3, PP-31, PP-32, PP-100, PP-137
/// 64-subset threshold transaction suite with 3 Regular + 1 Custody Bonsai keys: for every
/// threshold `k in 1..=4` and every signer subset `mask in 0..16`, wire round-trip keeps a
/// single `txid`, produces 16 distinct `auth_commitment`s, and verifies iff `popcount == k`.
#[test]
fn threshold_authorizations_round_trip_with_one_transaction_id() {
    let keys = [
        (KeyMode::Regular, 1u8),
        (KeyMode::Custody, 2),
        (KeyMode::Regular, 3),
        (KeyMode::Regular, 4),
    ]
    .map(|(mode, seed)| SigningKey::from_seed(mode, &[seed; SEED_BYTES]));
    let publics = keys.each_ref().map(SigningKey::public_key);
    let network = NetworkType::Main;
    let ctx = output::signing_context(network, PARAMS);

    for required in 1u8..=4 {
        let mut body = Vec::new();
        for (i, pk) in publics.iter().enumerate() {
            body.extend(push(pk));
            body.push(if i == 0 {
                OP_CHECKPQSIG
            } else {
                OP_CHECKPQSIGADD
            });
        }
        body.extend(push(&[required]));
        body.push(0x9c); // OP_NUMEQUAL

        let mut s = Spec::empty();
        s.pq_in = vec![(OutPoint::new([0x33; 32], 0), u32::MAX, vec![])];
        s.pq_spent = vec![coin(5_000, &body)];
        s.pq_out = vec![pq_out(4_000)];

        let unsigned_effects = s.balanced_effects_only().unwrap();
        let digest = *V7SignatureHashes::new(&unsigned_effects)
            .unwrap()
            .pq_signature_hash(0, &s.pq_spent)
            .unwrap()
            .as_ref();
        let txid = s.tx().txid();

        let signatures = keys.each_ref().map(|k| {
            let mut sig = k.sign(&digest, ctx).unwrap();
            sig.push(SIGHASH_ALL);
            sig
        });

        let mut commitments = HashSet::new();
        for mask in 0u8..16 {
            let args: Vec<Vec<u8>> = (0..4)
                .rev()
                .map(|i| {
                    if (mask >> i) & 1 != 0 {
                        signatures[i].clone()
                    } else {
                        vec![]
                    }
                })
                .collect();
            s.pq_in[0].2 = input_script(&args, &body);
            let wire = write_tx(&s.tx());
            let mut reader = &wire[..];
            let parsed = Transaction::read(&mut reader, BranchId::Nu8).unwrap();
            assert!(reader.is_empty());
            assert_eq!(parsed.txid(), txid);
            assert!(
                commitments.insert(parsed.auth_commitment().as_bytes().to_vec()),
                "required={required} mask={mask:04b}: duplicate auth commitment"
            );
            let prepared = parsed.prepare_pq_inputs(&[], &s.pq_spent).unwrap();
            let expected = if mask.count_ones() == u32::from(required) {
                Ok(())
            } else {
                Err(PqInputError::ScriptFalse)
            };
            assert_eq!(
                prepared.verify(network, 0),
                expected,
                "required={required} mask={mask:04b}"
            );
        }
    }
}

// Properties: PP-139, PP-140
/// `PreparedPqInputs` is `Send + Sync + Clone + 'static` so node validators can verify PQ
/// inputs in parallel across threads without sharing the outer `Transaction` (#820 binding).
#[test]
fn prepared_pq_inputs_is_send_sync_and_verifies_in_parallel() {
    fn assert_send_sync<T: Send + Sync + Clone + 'static>() {}
    assert_send_sync::<PreparedPqInputs>();

    let key = SigningKey::from_seed(KeyMode::Regular, &[7; SEED_BYTES]);
    let body = transparent::pq::single_key::body(PARAMS, &key.public_key())
        .unwrap()
        .0;
    let mut s = Spec::empty();
    s.pq_in = vec![
        (OutPoint::new([0x11; 32], 0), u32::MAX, vec![]),
        (OutPoint::new([0x22; 32], 0), u32::MAX, vec![]),
    ];
    s.pq_spent = vec![coin(5_000, &body), coin(5_000, &body)];
    s.pq_out = vec![pq_out(9_000)];
    let unsigned_effects = s.balanced_effects_only().unwrap();
    let hashes = V7SignatureHashes::new(&unsigned_effects).unwrap();
    let ctx = output::signing_context(NetworkType::Main, PARAMS);
    for i in 0..2 {
        let d = *hashes.pq_signature_hash(i, &s.pq_spent).unwrap().as_ref();
        let mut sig = key.sign(&d, ctx).unwrap();
        sig.push(SIGHASH_ALL);
        s.pq_in[i].2 = input_script(&[sig], &body);
    }
    let tx = s.tx();
    let prepared = tx.prepare_pq_inputs(&[], &s.pq_spent).unwrap();
    let handles: Vec<_> = (0..2)
        .map(|i| {
            let p = prepared.clone();
            std::thread::spawn(move || p.verify(NetworkType::Main, i))
        })
        .collect();
    for h in handles {
        assert_eq!(h.join().unwrap(), Ok(()));
    }
}

// ---------------------------------------------------------------------------
// Spec-correct tests exposing unfixed D-06 / common-3 / common-8 / common-14 / pzip-18 issues
// ---------------------------------------------------------------------------

// Properties: PP-22
/// D-06 / common-3 / pzip-17: a transaction MUST NOT spend the same outpoint twice within
/// `pq_in`. `check_v7_transaction_rules` (consensus), `Builder::add_transparent_pq_input`,
/// `Builder::add_transparent_pq_input_external`, and `pczt::Bundle::parse` MUST all reject
/// duplicate PQ prevouts rather than wasting few-time signatures and deferring conflict
/// detection to the node coin set.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): none of `check_transaction_local_rules`,
/// `PqBuilder::add_input`, or `pczt::Bundle::parse` checks for repeated prevouts.
///
/// Suggested fix (consensus-critical in rules + non-consensus in builder/PCZT):
/// - Files & functions:
///   1. `crates/zcash_primitives/src/transaction/v7/rules.rs`, `check_transaction_local_rules`
///   2. `crates/zcash_primitives/src/transaction/builder.rs`, `PqBuilder::add_input`
///   3. `crates/zcash_primitives/src/transaction/pq/pczt/parse.rs`, `Bundle::parse`
/// - Root cause: None of the three paths tracks seen `OutPoint`s across inputs.
/// - Proposed fix: Track a `BTreeSet<&OutPoint>` across `transparent_inputs` and `pq_inputs`
///   in `check_transaction_local_rules` returning a new `TransactionRuleError::DuplicatePrevout`,
///   and reject duplicate outpoints eagerly in `Builder` (checking both legacy and PQ builders)
///   and `pczt::Bundle::parse` (`ParseError::DuplicatePrevout`).
#[test]
fn d06_common_3_duplicate_pq_outpoints_rejected_by_rules_builder_and_pczt() {
    // 1. Consensus-level transaction-local rules.
    let mut s = Spec::empty();
    s.pq_in = vec![open_input(2), open_input(2)];
    s.pq_spent = vec![coin(50, &TRUE_BODY); 2];
    s.pq_out = vec![pq_out(100)];
    assert!(
        s.balanced_data()
            .unwrap()
            .check_v7_transaction_rules()
            .is_err(),
        "D-06 / common-3 (PP-22): check_v7_transaction_rules must reject duplicate PQ prevout"
    );

    // 2. PCZT section parser (`pczt::Bundle::parse`).
    #[cfg(feature = "pczt")]
    {
        use std::collections::BTreeMap;
        use zcash_primitives::transaction::pq::pczt;
        let k = SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]);
        let body = transparent::pq::single_key::body(PARAMS, &k.public_key())
            .unwrap()
            .0;
        let mk = || {
            pczt::Input::parse(
                [2; 32],
                0,
                None,
                1_000,
                0,
                1,
                sha256(&body),
                body.clone(),
                None,
                None,
                None,
                BTreeMap::new(),
            )
            .unwrap()
        };
        assert!(
            pczt::Bundle::parse(vec![mk(), mk()], vec![]).is_err(),
            "D-06 / common-3 (PP-22): pczt::Bundle::parse must reject duplicate PQ prevout"
        );
    }

    // 3. Builder (`add_transparent_pq_input` and `add_transparent_pq_input_external`).
    #[cfg(all(feature = "circuits", feature = "wallet"))]
    {
        use zcash_primitives::transaction::builder::{BuildConfig, Builder, BundlePadding};
        type FE = core::convert::Infallible;
        let k = SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]);
        let pk = k.public_key();
        let c = PqTxOut::new(
            zat(1_000_000),
            PARAMS,
            transparent::pq::single_key::commitment(PARAMS, &pk).unwrap(),
        );
        let op = OutPoint::new([2; 32], 0);
        let mk_builder = || {
            Builder::new(
                local_nu8_network(),
                12u32.into(),
                BuildConfig::Standard {
                    sapling_anchor: None,
                    orchard_anchor: None,
                    ironwood_anchor: None,
                    orchard_padding: BundlePadding::DEFAULT,
                    ironwood_padding: BundlePadding::DEFAULT,
                },
            )
        };
        let mut b = mk_builder();
        b.add_transparent_pq_input::<FE>(
            SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]),
            op.clone(),
            c,
        )
        .unwrap();
        assert!(
            b.add_transparent_pq_input::<FE>(
                SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]),
                op.clone(),
                c,
            )
            .is_err(),
            "common-3: Builder::add_transparent_pq_input must reject duplicate prevout"
        );
        let mut b_ext = mk_builder();
        b_ext
            .add_transparent_pq_input_external::<FE>(&pk, op.clone(), c)
            .unwrap();
        assert!(
            b_ext
                .add_transparent_pq_input_external::<FE>(&pk, op, c)
                .is_err(),
            "common-3: Builder::add_transparent_pq_input_external must reject duplicate prevout"
        );
    }
}

// Properties: PP-22
/// D-06 / common-3 / pzip-17: an outpoint MUST NOT appear in both `tx_in` (legacy) and `pq_in`
/// (post-quantum) in one v7 transaction.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): `check_transaction_local_rules` does not
/// compare prevouts across `transparent_bundle.vin` and `pq.inputs`.
///
/// Suggested fix (consensus-critical):
/// - File & function: `crates/zcash_primitives/src/transaction/v7/rules.rs`,
///   `check_transaction_local_rules` (plus `Builder::add_transparent_pq_input` / legacy adders).
/// - Root cause: Legacy and PQ input lists are validated independently with no cross-list
///   uniqueness check.
/// - Proposed fix: Insert every prevout from `transparent_inputs.iter().chain(pq_inputs.iter())`
///   into one `BTreeSet` and return `TransactionRuleError::DuplicatePrevout` on collision.
#[test]
fn d06_common_3_cross_list_duplicate_outpoint_rejected_by_rules() {
    let mut s = Spec::empty();
    s.legacy_in = vec![(OutPoint::new([2; 32], 0), 0, vec![0x51])];
    s.legacy_spent = vec![legacy_out(50)];
    s.pq_in = vec![open_input(2)];
    s.pq_spent = vec![coin(50, &TRUE_BODY)];
    s.pq_out = vec![pq_out(100)];
    assert!(
        s.balanced_data()
            .unwrap()
            .check_v7_transaction_rules()
            .is_err(),
        "D-06 / common-3 (PP-22): check_v7_transaction_rules must reject outpoint repeated across tx_in and pq_in"
    );
}

#[cfg(all(feature = "circuits", feature = "wallet"))]
// Properties: PP-12
/// common-14: `Builder::add_transparent_pq_input` and `add_transparent_pq_input_external` MUST
/// reject `OutPoint::NULL` immediately rather than accepting it and failing later at `build()`.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): `PqBuilder::add_input` in
/// `crates/zcash_primitives/src/transaction/builder.rs` does not check `utxo == OutPoint::NULL`.
///
/// Suggested fix (non-consensus, builder ergonomics):
/// - File & function: `crates/zcash_primitives/src/transaction/builder.rs`,
///   `PqBuilder::add_input`.
/// - Root cause: Null prevout check runs only inside `check_v7_transaction_rules` at build time.
/// - Proposed fix: Reject `utxo == OutPoint::NULL` at entry to `PqBuilder::add_input` alongside
///   the duplicate-prevout check of `common-3`.
#[test]
fn common_14_null_prevout_rejected_at_builder_add_input() {
    use zcash_primitives::transaction::builder::{BuildConfig, Builder, BundlePadding};
    type FE = core::convert::Infallible;
    let k = SigningKey::from_seed(KeyMode::Regular, &[1; SEED_BYTES]);
    let pk = k.public_key();
    let c = PqTxOut::new(
        zat(1_000_000),
        PARAMS,
        transparent::pq::single_key::commitment(PARAMS, &pk).unwrap(),
    );
    let mut b = Builder::new(
        local_nu8_network(),
        12u32.into(),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::DEFAULT,
            ironwood_padding: BundlePadding::DEFAULT,
        },
    );
    assert!(
        b.add_transparent_pq_input_external::<FE>(&pk, OutPoint::NULL, c)
            .is_err(),
        "common-14 (PP-12): Builder::add_transparent_pq_input_external must reject OutPoint::NULL"
    );
}

// Properties: PP-37, PP-139
/// D-06 / common-8 / pzip-6: `pq_in_count` MUST NOT exceed 65,536 (the exact range of the 2-byte
/// zero-based `pq_input_index`, `0..=65,535`). A transaction with 65,536 PQ inputs MUST decode
/// and pass local rules; a transaction with 65,537 PQ inputs (even with check-free `OP_1` bodies)
/// MUST be rejected so validity does not depend on body content at index 65,536.
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): neither `v7::transparent::Effects::read` nor
/// `check_transaction_local_rules` caps `pq_in_count` (or `tx_in_count`) at 65,536; only
/// `sighash_v7::index_bytes` rejects index 65,536 when a body actually checks a signature.
///
/// Suggested fix (consensus-critical):
/// - Files & functions:
///   1. `crates/zcash_primitives/src/transaction/v7/transparent.rs`, `Effects::read`
///   2. `crates/zcash_primitives/src/transaction/v7/pq.rs`, `Effects::read`
///   3. `crates/zcash_primitives/src/transaction/v7/rules.rs`, `check_transaction_local_rules`
/// - Root cause: Input lists decode unbounded `CompactSize` vectors while v7 sighash indices are
///   2 bytes (`u16`).
/// - Proposed fix: Enforce `inputs.len() <= 65_536` for both `tx_in` and `pq_in` during v7
///   effecting decode (`InvalidData`) and in `check_transaction_local_rules` (`TooManyInputs`),
///   matching `pczt::Bundle::parse` (`usize::from(u16::MAX) + 1`).
#[test]
fn d06_common_8_pq_input_count_cap_65536_accepts_and_65537_rejects() {
    let make_spec = |n: usize| {
        let mut s = Spec::empty();
        // Minimal valid 2-byte PQ input script `01 51` pushing the 1-byte body `OP_1` (45B/input).
        s.pq_in = (0..n)
            .map(|i| (OutPoint::new([9; 32], i as u32), u32::MAX, vec![0x01, 0x51]))
            .collect();
        s.pq_spent = vec![coin(1, &TRUE_BODY); n];
        s.pq_out = vec![coin(n as u64, &TRUE_BODY)];
        s
    };

    // 65,536 PQ inputs (indices 0..=65,535): must decode and pass local rules.
    let s_ok = make_spec(65_536);
    let wire_ok = write_tx(&s_ok.tx());
    let read_ok = Transaction::read(&wire_ok[..], BranchId::Nu8).expect("65,536 PQ inputs decode");
    assert_eq!(read_ok.into_data().check_v7_transaction_rules(), Ok(()));

    // 65,537 PQ inputs (fits under 3 MB): must be rejected by decode and/or local rules.
    let s_over = make_spec(65_537);
    let wire_over = write_tx(&s_over.tx());
    assert!(wire_over.len() > 2_000_000 && wire_over.len() < 3_000_000);
    let accepted = Transaction::read(&wire_over[..], BranchId::Nu8)
        .ok()
        .is_some_and(|tx| tx.into_data().check_v7_transaction_rules().is_ok());
    assert!(
        !accepted,
        "D-06 / common-8 (PP-37): 65,537 PQ inputs must be rejected by Transaction::read or check_v7_transaction_rules"
    );
}

// Properties: PP-25
/// D-06 / pzip-18: the combined transparent output total (`sum(tx_out.value) + sum(pq_out.value)`)
/// of a v7 transaction MUST NOT exceed `MAX_MONEY` (21,000,000 ZEC).
///
/// Expected to FAIL on `origin/main` (`ae5f68ebe`): `check_transaction_local_rules` in
/// `crates/zcash_primitives/src/transaction/v7/rules.rs` computes `output_total: i128` to check
/// `transparent_delta >= -output_total` but never bounds `output_total <= MAX_MONEY`.
///
/// Suggested fix (consensus-critical):
/// - File & function: `crates/zcash_primitives/src/transaction/v7/rules.rs`,
///   `check_transaction_local_rules`.
/// - Root cause: Individual `TxOut`/`PqTxOut` values are bounded by `Zatoshis` (`<= MAX_MONEY`),
///   but their combined sum `output_total` is unchecked against `MAX_MONEY`.
/// - Proposed fix: Right after computing `output_total: i128`, return a new
///   `TransactionRuleError::TransparentOutputTotalTooLarge` when
///   `output_total > i128::from(MAX_MONEY)`.
#[test]
fn d06_pzip_18_combined_transparent_output_total_above_max_money_rejected() {
    // Case A: two PQ outputs of MAX_MONEY (sum = 2 * MAX_MONEY).
    let mut s = Spec::empty();
    s.pq_in = vec![open_input(1), open_input(2)];
    s.pq_spent = vec![coin(MAX_MONEY, &TRUE_BODY); 2];
    s.pq_out = vec![pq_out(MAX_MONEY), pq_out(MAX_MONEY)];
    assert!(
        s.with_delta(0)
            .unwrap()
            .check_v7_transaction_rules()
            .is_err(),
        "D-06 / pzip-18 (PP-25): 2 * MAX_MONEY PQ outputs must be rejected by check_v7_transaction_rules"
    );

    // Case B: mixed legacy MAX_MONEY + PQ 1 zatoshi (sum = MAX_MONEY + 1).
    let mut mixed = Spec::empty();
    mixed.pq_in = vec![open_input(1), open_input(2)];
    mixed.pq_spent = vec![coin(MAX_MONEY, &TRUE_BODY), coin(1, &TRUE_BODY)];
    mixed.legacy_out = vec![legacy_out(MAX_MONEY)];
    mixed.pq_out = vec![pq_out(1)];
    assert!(
        mixed
            .with_delta(0)
            .unwrap()
            .check_v7_transaction_rules()
            .is_err(),
        "D-06 / pzip-18 (PP-25): legacy MAX_MONEY + PQ 1 zatoshi must be rejected by check_v7_transaction_rules"
    );
}
