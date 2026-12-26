//! v7 post-quantum transparent codec, digest vectors, wire matrix, single-field mutation,
//! replay protection, and signing-context tests.
//!
//! Expected digests are cross-checked against an independent from-ZIP implementation of
//! ZIP 248 and zcash/zips#1518 in this file (`ref_oracle`) that calls none of Common's
//! transaction-digest or signature-hash functions, and against the pinned vectors
//! independently verified by the Python ZIP digest calculator.

use std::collections::{BTreeSet, HashSet};
use std::sync::OnceLock;

use sha2::{Digest as _, Sha256};
use transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::{
        self, ParameterSet,
        bonsai::{self, KeyMode, SigningKey},
        output,
    },
    sighash::{SighashType, TransparentAuthorizingContext},
};
use zcash_primitives::transaction::{
    Authorized as AuthorizedTx, Transaction, TransactionData,
    pq::PqInputError,
    sighash::{SignableInput, V7SignatureHashes},
    v7::{
        BundleData, BundleId, BundleType, CoinbaseBundle, Envelope, Header, LockboxDeposit,
        LockboxId, PqParts, PqTxIn, PqTxOut, V7Fields, pq_outpoint, pq_output_index, pq_parameters,
    },
};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::{ZatBalance, Zatoshis},
};
use zcash_script::{
    interpreter::{self, CallbackTransactionSignatureChecker, Flags},
    script::Code,
};

const PARAMS: ParameterSet = ParameterSet::Bonsai;
/// The signing context of every PQ spend. The test states the bytes and does not read
/// Common's constant.
const SIGNING_CONTEXT: &[u8] = b"ZcashT";

// ---------------------------------------------------------------------------------------
// Independent from-ZIP digest calculator (calls no Common digest or sighash code)

mod ref_oracle {
    use blake2b_simd::Params;
    use transparent::bundle::{OutPoint, TxOut};
    use zcash_primitives::transaction::v7::PqTxOut;

    pub fn blake2b(personal: &[u8; 16], data: &[u8]) -> [u8; 32] {
        Params::new()
            .hash_length(32)
            .personal(personal)
            .hash(data)
            .as_bytes()
            .try_into()
            .unwrap()
    }

    pub fn compact_size(n: usize) -> Vec<u8> {
        match n {
            0..=252 => vec![n as u8],
            253..=0xffff => {
                let mut v = vec![0xfd];
                v.extend_from_slice(&(n as u16).to_le_bytes());
                v
            }
            _ => {
                let mut v = vec![0xfe];
                v.extend_from_slice(&(n as u32).to_le_bytes());
                v
            }
        }
    }

    struct Cursor<'a> {
        b: &'a [u8],
        i: usize,
    }

    impl<'a> Cursor<'a> {
        fn new(b: &'a [u8]) -> Self {
            Self { b, i: 0 }
        }
        fn take(&mut self, n: usize) -> &'a [u8] {
            assert!(self.i + n <= self.b.len(), "truncated wire bytes");
            let s = &self.b[self.i..self.i + n];
            self.i += n;
            s
        }
        fn cs(&mut self) -> usize {
            let f = self.take(1)[0];
            match f {
                0..=252 => usize::from(f),
                0xfd => {
                    let v = u16::from_le_bytes(self.take(2).try_into().unwrap()) as usize;
                    assert!(v >= 253, "non-canonical compactSize");
                    v
                }
                0xfe => {
                    let v = u32::from_le_bytes(self.take(4).try_into().unwrap()) as usize;
                    assert!(v >= 0x1_0000, "non-canonical compactSize");
                    v
                }
                0xff => {
                    let v = u64::from_le_bytes(self.take(8).try_into().unwrap()) as usize;
                    assert!(v >= 0x1_0000_0000, "non-canonical compactSize");
                    v
                }
            }
        }
        fn done(&self) -> bool {
            self.i == self.b.len()
        }
    }

    fn read_bundles<'a>(r: &mut Cursor<'a>) -> Vec<(usize, usize, &'a [u8])> {
        let count = r.cs();
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let t = r.cs();
            let v = r.cs();
            let len = r.cs();
            let data = r.take(len);
            out.push((t, v, data));
        }
        out
    }

    pub struct ParsedDigests {
        pub txid: [u8; 32],
        pub auth_digest: [u8; 32],
        pub pq_effects_digest: Option<[u8; 32]>,
        pub transparent_effects_digest: Option<[u8; 32]>,
        pub coinbase_effects_digest: Option<[u8; 32]>,
        pub pq_auth_digest: Option<[u8; 32]>,
        pub transparent_auth_digest: Option<[u8; 32]>,
    }

    /// Recomputes ZIP 248 T.1, T.2, T.3, txid, A.1, and auth_digest directly from raw
    /// v7 wire bytes for transparent (0, 0) and coinbase (1, 0) bundles.
    pub fn txid_and_auth_digest(raw: &[u8]) -> ParsedDigests {
        let mut r = Cursor::new(raw);
        let header = r.take(16);
        let branch: [u8; 4] = header[8..12].try_into().unwrap();
        let header_digest = blake2b(b"ZTxIdHeadersH_v7", header);

        let delta_count = r.cs();
        let mut vpd = Vec::new();
        for _ in 0..delta_count {
            let t = r.cs();
            let va = r.cs();
            let val = r.take(8);
            vpd.extend_from_slice(&compact_size(t));
            vpd.extend_from_slice(&compact_size(va));
            vpd.extend_from_slice(val);
        }
        let vpd_digest = blake2b(b"ZTxIdVPDeltaHash", &vpd);

        let eff = read_bundles(&mut r);
        let auth = read_bundles(&mut r);
        assert!(r.done(), "trailing bytes after transaction");

        let mut tagged_eff = Vec::new();
        let mut n_in = 0usize;
        let mut n_pq_in = 0usize;
        let mut pq_effects_digest = None;
        let mut transparent_effects_digest = None;
        let mut coinbase_effects_digest = None;

        for &(t, va, data) in &eff {
            let d = match (t, va) {
                (0, 0) => {
                    let mut tr = Cursor::new(data);
                    n_in = tr.cs();
                    let mut prevouts = Vec::new();
                    let mut sequences = Vec::new();
                    for _ in 0..n_in {
                        prevouts.extend_from_slice(tr.take(36));
                        sequences.extend_from_slice(tr.take(4));
                    }
                    let n_out = tr.cs();
                    let mut outputs = Vec::new();
                    for _ in 0..n_out {
                        let start = tr.i;
                        let _val = tr.take(8);
                        let spk_len = tr.cs();
                        let _spk = tr.take(spk_len);
                        outputs.extend_from_slice(&data[start..tr.i]);
                    }
                    let pq_start = tr.i;
                    n_pq_in = tr.cs();
                    for _ in 0..n_pq_in {
                        let _ = tr.take(40);
                    }
                    let n_pq_out = tr.cs();
                    for _ in 0..n_pq_out {
                        let _ = tr.take(42);
                    }
                    let pq_effects = &data[pq_start..tr.i];
                    let lock_time = if n_in + n_pq_in > 0 { tr.take(4) } else { &[] };
                    assert!(tr.done(), "trailing bytes in transparent effects");

                    let pq_d = blake2b(b"ZTxIdPqTrnspHash", pq_effects);
                    pq_effects_digest = Some(pq_d);
                    let mut t30 = Vec::with_capacity(32 * 4 + lock_time.len());
                    t30.extend_from_slice(&blake2b(b"ZTxIdPrevoutHash", &prevouts));
                    t30.extend_from_slice(&blake2b(b"ZTxIdSequencHash", &sequences));
                    t30.extend_from_slice(&blake2b(b"ZTxIdOutputsHash", &outputs));
                    t30.extend_from_slice(&pq_d);
                    t30.extend_from_slice(lock_time);
                    let d = blake2b(b"ZTxIdTranspaH_v7", &t30);
                    transparent_effects_digest = Some(d);
                    d
                }
                (1, 0) => {
                    let d = blake2b(b"ZTxIdCoinbasHash", data);
                    coinbase_effects_digest = Some(d);
                    d
                }
                _ => panic!("unexpected effecting bundle ({t}, {va})"),
            };
            tagged_eff.extend_from_slice(&compact_size(t));
            tagged_eff.extend_from_slice(&compact_size(va));
            tagged_eff.extend_from_slice(&d);
        }
        let effects_digest = blake2b(b"ZTxIdEffBnd_Hash", &tagged_eff);

        let mut txid_pers = *b"ZcashTxHash_____";
        txid_pers[12..16].copy_from_slice(&branch);
        let mut txid_in = Vec::with_capacity(96);
        txid_in.extend_from_slice(&header_digest);
        txid_in.extend_from_slice(&vpd_digest);
        txid_in.extend_from_slice(&effects_digest);
        let txid = blake2b(&txid_pers, &txid_in);

        let mut tagged_auth = Vec::new();
        let mut pq_auth_digest = None;
        let mut transparent_auth_digest = None;
        for &(t, va, data) in &auth {
            assert_eq!((t, va), (0, 0), "unexpected auth bundle ({t}, {va})");
            let mut ar = Cursor::new(data);
            let mut legacy_records = Vec::new();
            let mut pq_records = Vec::new();
            for idx in 0..(n_in + n_pq_in) {
                let start = ar.i;
                let info_len = ar.cs();
                let info = ar.take(info_len);
                assert_eq!(info, &[0x00], "sighashInfo must be 01 00");
                let script_len = ar.cs();
                let _script = ar.take(script_len);
                if idx < n_in {
                    legacy_records.extend_from_slice(&data[start..ar.i]);
                } else {
                    pq_records.extend_from_slice(&data[start..ar.i]);
                }
            }
            assert!(ar.done(), "trailing bytes in transparent auth");
            let pq_ad = blake2b(b"ZTxAuthPqTrnHash", &pq_records);
            pq_auth_digest = Some(pq_ad);
            let mut a10 = legacy_records;
            a10.extend_from_slice(&pq_ad);
            let d = blake2b(b"ZTxAuthTransH_v7", &a10);
            transparent_auth_digest = Some(d);
            tagged_auth.extend_from_slice(&compact_size(t));
            tagged_auth.extend_from_slice(&compact_size(va));
            tagged_auth.extend_from_slice(&d);
        }
        assert_eq!(
            auth.len() == 1,
            n_in + n_pq_in > 0,
            "auth bundle presence rule"
        );
        let auth_bnd = blake2b(b"ZTxAuthBnd__Hash", &tagged_auth);
        let mut auth_pers = *b"ZTxAuthHash_____";
        auth_pers[12..16].copy_from_slice(&branch);
        let auth_digest = blake2b(&auth_pers, &auth_bnd);

        ParsedDigests {
            txid,
            auth_digest,
            pq_effects_digest,
            transparent_effects_digest,
            coinbase_effects_digest,
            pq_auth_digest,
            transparent_auth_digest,
        }
    }

    pub fn pq_out_bytes(o: &PqTxOut) -> Vec<u8> {
        let mut v = u64::from(o.value()).to_le_bytes().to_vec();
        v.push(o.format());
        v.push(o.scheme());
        v.extend_from_slice(o.commitment());
        v
    }

    pub fn pq_spent_outputs_digest(pq_spent: &[PqTxOut]) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(pq_spent.len() * 42);
        for o in pq_spent {
            bytes.extend_from_slice(&pq_out_bytes(o));
        }
        blake2b(b"ZTxPqSpentOutHsh", &bytes)
    }

    /// Independent ZIP 248 + zcash/zips#1518 PQ signature digest (P.1..P.9).
    pub fn ref_pq_digest(
        txid: &[u8; 32],
        legacy_spent: &[TxOut],
        pq_spent: &[PqTxOut],
        prevout: &OutPoint,
        sequence: u32,
        index: usize,
    ) -> [u8; 32] {
        let mut amounts = Vec::new();
        let mut scripts = Vec::new();
        for o in legacy_spent {
            amounts.extend_from_slice(&u64::from(o.value()).to_le_bytes());
            let s = &o.script_pubkey().0.0;
            scripts.extend_from_slice(&compact_size(s.len()));
            scripts.extend_from_slice(s);
        }
        let pq_spent_digest = pq_spent_outputs_digest(pq_spent);
        let mut m = vec![0u8]; // sighashVariant = 0
        m.extend_from_slice(txid); // S.2
        m.extend_from_slice(&blake2b(b"ZTxTrAmountsHash", &amounts)); // S.3
        m.extend_from_slice(&blake2b(b"ZTxTrScriptsHash", &scripts)); // S.4
        m.extend_from_slice(&pq_spent_digest); // S.4b
        m.extend_from_slice(&[0, 0]); // S.5/S.6: transparent bundle (0, 0)
        m.extend_from_slice(b"ZTxPqSigContext_"); // P.1
        m.extend_from_slice(prevout.hash()); // P.3
        m.extend_from_slice(&prevout.n().to_le_bytes());
        m.extend_from_slice(&pq_out_bytes(&pq_spent[index])); // P.4..P.7
        m.extend_from_slice(&sequence.to_le_bytes()); // P.8
        m.extend_from_slice(&u16::try_from(index).unwrap().to_le_bytes()); // P.9
        blake2b(b"ZcashSigHash_v7_", &m)
    }

    /// Independent ZIP 248 legacy transparent signature digest amended with D-07 shared
    /// `S.4b = pq_spent_outputs_digest` so legacy signers commit to every spent PQ coin.
    pub fn ref_legacy_digest_with_s4b(
        txid: &[u8; 32],
        legacy_spent: &[TxOut],
        pq_spent: &[PqTxOut],
        prevout: &OutPoint,
        sequence: u32,
        index: usize,
    ) -> [u8; 32] {
        let mut amounts = Vec::new();
        let mut scripts = Vec::new();
        for o in legacy_spent {
            amounts.extend_from_slice(&u64::from(o.value()).to_le_bytes());
            let s = &o.script_pubkey().0.0;
            scripts.extend_from_slice(&compact_size(s.len()));
            scripts.extend_from_slice(s);
        }
        let mut m = vec![0u8]; // S.1
        m.extend_from_slice(txid); // S.2
        m.extend_from_slice(&blake2b(b"ZTxTrAmountsHash", &amounts)); // S.3
        m.extend_from_slice(&blake2b(b"ZTxTrScriptsHash", &scripts)); // S.4
        m.extend_from_slice(&pq_spent_outputs_digest(pq_spent)); // S.4b (D-07)
        m.extend_from_slice(&[0, 0]); // S.5/S.6
        m.extend_from_slice(prevout.hash()); // S.7.i
        m.extend_from_slice(&prevout.n().to_le_bytes());
        m.extend_from_slice(&u64::from(legacy_spent[index].value()).to_le_bytes()); // S.7.ii
        let spk = &legacy_spent[index].script_pubkey().0.0;
        m.extend_from_slice(&compact_size(spk.len())); // S.7.iii
        m.extend_from_slice(spk);
        m.extend_from_slice(&sequence.to_le_bytes()); // S.7.iv
        m.extend_from_slice(&u16::try_from(index).unwrap().to_le_bytes()); // S.7.v
        blake2b(b"ZcashSigHash_v7_", &m)
    }
}

// ---------------------------------------------------------------------------------------
// Shared helpers

fn zat(v: u64) -> Zatoshis {
    Zatoshis::from_u64(v).unwrap()
}

fn sha256(data: &[u8]) -> [u8; 32] {
    Sha256::digest(data).into()
}

/// Shortest push encoding required by zcash/zips#1518 for PQ input scripts.
fn push(value: &[u8]) -> Vec<u8> {
    match value {
        [] => vec![0x00],
        [0x81] => vec![0x4f],
        [b] if (1..=16).contains(b) => vec![0x50 + b],
        _ => {
            let mut out = if value.len() < 0x4c {
                vec![value.len() as u8]
            } else if value.len() < 0x100 {
                vec![0x4c, value.len() as u8]
            } else if value.len() < 0x10000 {
                let mut p = vec![0x4d];
                p.extend_from_slice(&(value.len() as u16).to_le_bytes());
                p
            } else {
                let mut p = vec![0x4e];
                p.extend_from_slice(&(value.len() as u32).to_le_bytes());
                p
            };
            out.extend_from_slice(value);
            out
        }
    }
}

fn bonsai_key(id: u8) -> SigningKey {
    let mut seed = [id; bonsai::SEED_BYTES];
    seed[0] ^= 0x5a;
    SigningKey::from_seed(KeyMode::Regular, &seed)
}

fn single_key_body(pk: &[u8]) -> Vec<u8> {
    let mut b = vec![0x28];
    b.extend_from_slice(pk);
    b.push(0xba);
    b
}

fn single_key_script(sig: &[u8], body: &[u8]) -> Vec<u8> {
    let mut s = push(sig);
    s.extend_from_slice(&push(body));
    s
}

/// The format 0 commitment to `body`: BLAKE2b-256 personalized with `ZcashIP273Script`.
fn commitment(body: &[u8]) -> [u8; 32] {
    ref_oracle::blake2b(b"ZcashIP273Script", body)
}

fn coin(value: u64, body: &[u8]) -> PqTxOut {
    PqTxOut::new(zat(value), PARAMS, commitment(body))
}

fn write_tx(tx: &Transaction) -> Vec<u8> {
    let mut b = Vec::new();
    tx.write(&mut b).unwrap();
    b
}

fn read_tx(bytes: &[u8]) -> std::io::Result<Transaction> {
    Transaction::read(bytes, BranchId::Nu8)
}

fn read_tx_exact(bytes: &[u8]) -> std::io::Result<Transaction> {
    let mut r = bytes;
    let tx = Transaction::read(&mut r, BranchId::Nu8)?;
    if !r.is_empty() {
        return Err(std::io::Error::other("trailing bytes"));
    }
    Ok(tx)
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
            legacy_in: vec![],
            legacy_spent: vec![],
            legacy_out: vec![],
            pq_in: vec![],
            pq_spent: vec![],
            pq_out: vec![],
        }
    }

    fn data(&self) -> Result<TransactionData<AuthorizedTx>, String> {
        let v = |z: Zatoshis| i64::try_from(u64::from(z)).unwrap();
        let spent: i64 = self.legacy_spent.iter().map(|o| v(o.value())).sum::<i64>()
            + self.pq_spent.iter().map(|o| v(o.value())).sum::<i64>();
        let created: i64 = self.legacy_out.iter().map(|o| v(o.value())).sum::<i64>()
            + self.pq_out.iter().map(|o| v(o.value())).sum::<i64>();
        let mut fields = V7Fields::default();
        let delta = spent - created;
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
        .map_err(|e| format!("{e:?}"))
    }

    fn tx(&self) -> Transaction {
        self.data()
            .expect("spec conforms")
            .freeze()
            .expect("freeze")
    }

    fn ref_digest(&self, index: usize) -> [u8; 32] {
        let wire = write_tx(&self.tx());
        let parsed = ref_oracle::txid_and_auth_digest(&wire);
        assert_eq!(parsed.txid, *self.tx().txid().as_ref());
        ref_oracle::ref_pq_digest(
            &parsed.txid,
            &self.legacy_spent,
            &self.pq_spent,
            &self.pq_in[index].0,
            self.pq_in[index].1,
            index,
        )
    }

    fn sign_single(&mut self, index: usize, key: &SigningKey) {
        let digest = self.ref_digest(index);
        let sig = key.sign(&digest, SIGNING_CONTEXT).unwrap();
        self.pq_in[index].2 = single_key_script(&sig, &single_key_body(&key.public_key()));
    }

    fn verify(&self, index: usize) -> Result<(), PqInputError> {
        let tx = self.tx().into_data();
        tx.prepare_pq_inputs(&self.legacy_spent, &self.pq_spent)?
            .verify(index)
    }
}

fn base_spec() -> (Spec, SigningKey, SigningKey) {
    let (a, b) = (bonsai_key(1), bonsai_key(2));
    let mut s = Spec::empty();
    s.lock_time = 7;
    s.legacy_in = vec![(OutPoint::new([1; 32], 0), 0xffff_fffe, vec![0x51])];
    s.legacy_spent = vec![TxOut::new(zat(1_000), Script(Code(vec![0x51])))];
    s.legacy_out = vec![TxOut::new(zat(300), Script(Code(vec![0x52])))];
    s.pq_in = vec![
        (OutPoint::new([2; 32], 5), 0xffff_fffe, vec![]),
        (OutPoint::new([3; 32], 1), 0, vec![]),
    ];
    s.pq_spent = vec![
        coin(700, &single_key_body(&a.public_key())),
        coin(800, &single_key_body(&b.public_key())),
    ];
    s.pq_out = vec![
        PqTxOut::new(zat(400), PARAMS, [0x11; 32]),
        PqTxOut::new(zat(600), PARAMS, [0x22; 32]),
    ];
    (s, a, b)
}

fn signed_base() -> (Spec, SigningKey, SigningKey) {
    let (mut s, a, b) = base_spec();
    s.sign_single(0, &a);
    s.sign_single(1, &b);
    (s, a, b)
}

fn cached_base() -> &'static (Spec, SigningKey, SigningKey) {
    static BASE: OnceLock<(Spec, SigningKey, SigningKey)> = OnceLock::new();
    BASE.get_or_init(signed_base)
}

fn with_payloads(
    bytes: &[u8],
    effects: impl FnOnce(Vec<u8>) -> Option<Vec<u8>>,
    auth: impl FnOnce(Option<Vec<u8>>) -> Option<Vec<u8>>,
) -> Vec<u8> {
    let (header, deltas, mut eff, mut au) = Envelope::read(bytes).unwrap().into_parts();
    let i = eff
        .iter()
        .position(|b| b.bundle == BundleId::TRANSPARENT)
        .unwrap();
    match effects(eff[i].data.clone()) {
        Some(d) => eff[i].data = d,
        None => {
            eff.remove(i);
        }
    }
    let j = au.iter().position(|b| b.bundle == BundleId::TRANSPARENT);
    let old = j.map(|j| au.remove(j).data);
    if let Some(d) = auth(old) {
        au.insert(
            0,
            BundleData {
                bundle: BundleId::TRANSPARENT,
                data: d,
            },
        );
    }
    let mut out = Vec::new();
    Envelope::new(header, deltas, eff, au)
        .expect("envelope accepts mutated payload")
        .write(&mut out)
        .unwrap();
    out
}

fn effects_only(bytes: &[u8], f: impl FnOnce(Vec<u8>) -> Vec<u8>) -> Vec<u8> {
    with_payloads(bytes, |e| Some(f(e)), |a| a)
}

fn auth_only(bytes: &[u8], f: impl FnOnce(Vec<u8>) -> Vec<u8>) -> Vec<u8> {
    with_payloads(bytes, Some, |a| Some(f(a.unwrap())))
}

fn coinbase_fields(height: u32) -> (V7Fields, u64) {
    const SUBSIDY: u64 = 156_250_000;
    const LOCKBOX: u64 = 18_750_000;
    let mut fields = V7Fields::default();
    fields.coinbase_bundle = Some(
        CoinbaseBundle::new(
            BlockHeight::from_u32(height),
            zat(SUBSIDY),
            vec![LockboxDeposit {
                lockbox_id: LockboxId::DEFERRED_POOL,
                value: zat(LOCKBOX),
            }],
            vec![],
            None,
        )
        .unwrap(),
    );
    let paid = SUBSIDY - LOCKBOX;
    fields.value_deltas.coinbase = ZatBalance::from_i64(paid as i64).unwrap();
    fields.value_deltas.transparent = ZatBalance::from_i64(-(paid as i64)).unwrap();
    (fields, paid)
}

// ---------------------------------------------------------------------------------------
// 1. Pinned v7 protocol vectors (5 transactions, 6 PQ digests, empty-list constants)

/// Checks the three empty-list PQ digest constants pinned by the independent Python ZIP
/// digest calculator.
// Properties: PP-2, PP-30, PP-32, PP-34
#[test]
fn empty_list_pq_digest_constants_match_zip() {
    assert_eq!(
        hex::encode(ref_oracle::blake2b(b"ZTxIdPqTrnspHash", &[0x00, 0x00])),
        "454212529eb8d49edf5fe3c9fcb451054459502ccf3f5b9cc94a9129ddb33740"
    );
    assert_eq!(
        hex::encode(ref_oracle::blake2b(b"ZTxAuthPqTrnHash", b"")),
        "532a18fefec9098eeb71168fd70a831e2a2b1b1b9666bb286020237106008571"
    );
    assert_eq!(
        hex::encode(ref_oracle::blake2b(b"ZTxPqSpentOutHsh", b"")),
        "a75ca9c4c29a38765ce37eeae16602daa650c1b1e89c2b08373602761da37aa9"
    );
}

/// Reproduces all five signed v7 transactions from the protocol vector set (`single-key`,
/// `two-of-three`, `mixed-legacy-and-pq`, `pq-only-two-inputs-one-key`, and
/// `coinbase-with-pq-output`), confirming agreement between Common, the independent
/// from-ZIP Rust calculator, and the independently computed Python ZIP digests.
// Properties: PP-2, PP-9, PP-13, PP-29, PP-30, PP-31, PP-32, PP-33, PP-34, PP-38, PP-84, PP-87, PP-99, PP-100, PP-134
#[test]
fn five_signed_protocol_vectors_match_independent_zip_digests() {
    let (a, b, c) = (bonsai_key(1), bonsai_key(2), bonsai_key(3));

    let sign_slots = |s: &mut Spec, i: usize, body: &[u8], signers: &[Option<&SigningKey>]| {
        let digest = s.ref_digest(i);
        let mut script = Vec::new();
        for k in signers.iter().rev() {
            match k {
                Some(k) => {
                    let sig = k.sign(&digest, SIGNING_CONTEXT).unwrap();
                    script.extend_from_slice(&push(&sig));
                }
                None => script.push(0x00),
            }
        }
        script.extend_from_slice(&push(body));
        s.pq_in[i].2 = script;
        digest
    };

    // Vector 1: single-key (one PQ input, one PQ output, no legacy entries).
    {
        let body = single_key_body(&a.public_key());
        let mut s = Spec::empty();
        s.pq_in = vec![(OutPoint::new([0x11; 32], 1), u32::MAX, vec![])];
        s.pq_spent = vec![coin(10_000_000_000, &body)];
        s.pq_out = vec![PqTxOut::new(
            zat(10_000_000_000 - 265_000),
            PARAMS,
            [0x22; 32],
        )];
        let d0 = sign_slots(&mut s, 0, &body, &[Some(&a)]);
        assert_eq!(s.pq_in[0].2.len(), 7_858);
        assert_eq!(
            hex::encode(d0),
            "1bead4d8bd9770758dc1fac14e48e4fb1ac7765a34a3c17ad7cc95c0dfa0e2d7"
        );
        let tx = s.tx();
        let wire = write_tx(&tx);
        let parsed = ref_oracle::txid_and_auth_digest(&wire);
        assert_eq!(
            hex::encode(tx.txid().as_ref()),
            "e926f3b2c13b5b0b1d6a7d5b75eac20edb4474010f9997d1a05b51437f816836"
        );
        assert_eq!(
            hex::encode(tx.auth_commitment().as_bytes()),
            "c9d13d711c0d1032b348e244822bba62cd0facdceb2edba5ccf2ea22fbbae281"
        );
        assert_eq!(parsed.txid, *tx.txid().as_ref());
        assert_eq!(parsed.auth_digest, *tx.auth_commitment().as_bytes());
        assert_eq!(
            hex::encode(parsed.pq_effects_digest.unwrap()),
            "a7a61ab76d9957e811b64703bcb46f8f635e89162d5b389c351437d6573c88ac"
        );
        assert_eq!(
            hex::encode(parsed.transparent_effects_digest.unwrap()),
            "b139837f0f616d2745a605fe7d10422fa52994feef1ee369c8e9dffdf824729a"
        );
        assert_eq!(
            hex::encode(parsed.pq_auth_digest.unwrap()),
            "4cfc3dd0cf59ae6b6f18b8041abfe3b5102c1718b93157c065d19d31149a4429"
        );
        assert_eq!(
            hex::encode(parsed.transparent_auth_digest.unwrap()),
            "ed6700143080f1d43fedb7e37b90402840484e9637da6891f019118a87b61e29"
        );
        assert_eq!(
            hex::encode(ref_oracle::pq_spent_outputs_digest(&s.pq_spent)),
            "95ab87c7c99fcc2eb094d051604745de4a1248a46d504ead90181719f9dd5276"
        );
        assert_eq!(s.verify(0), Ok(()));
        assert_eq!(tx.into_data().check_v7_transaction_rules(), Ok(()));
    }

    // Vector 2: 2-of-3 threshold body (128 bytes), signed by keys 1 and 2.
    {
        let mut body = Vec::new();
        for (i, k) in [&a, &b, &c].iter().enumerate() {
            body.extend_from_slice(&push(&k.public_key()));
            body.push(if i == 0 { 0xba } else { 0xbc });
        }
        body.extend_from_slice(&[0x52, 0x9c]);
        assert_eq!(body.len(), 128);
        let mut s = Spec::empty();
        s.pq_in = vec![(OutPoint::new([0x33; 32], 0), 0xffff_fffe, vec![])];
        s.pq_spent = vec![coin(5_000_000, &body)];
        s.pq_out = vec![PqTxOut::new(zat(4_000_000), PARAMS, [0x44; 32])];
        let d0 = sign_slots(&mut s, 0, &body, &[Some(&a), Some(&b), None]);
        assert_eq!(s.pq_in[0].2.len(), 15_761);
        assert_eq!(
            hex::encode(d0),
            "5ab59cb26782ade0919c99f920ac03de0199371bdc2c15e80d5d54a264f5c44f"
        );
        let tx = s.tx();
        let wire = write_tx(&tx);
        let parsed = ref_oracle::txid_and_auth_digest(&wire);
        assert_eq!(
            hex::encode(tx.txid().as_ref()),
            "955ce954e429e6203a62aafee707e33e410194942a06fb19dcbf178af0e3127a"
        );
        assert_eq!(
            hex::encode(tx.auth_commitment().as_bytes()),
            "665517d98853ea8c01f4d86f63c2dd32863c0e67c5b051b308050d67fa28cda7"
        );
        assert_eq!(parsed.txid, *tx.txid().as_ref());
        assert_eq!(parsed.auth_digest, *tx.auth_commitment().as_bytes());
        assert_eq!(s.verify(0), Ok(()));
        assert_eq!(tx.into_data().check_v7_transaction_rules(), Ok(()));
    }

    // Vector 3: mixed legacy + PQ (1 legacy in/out, 2 PQ in/out, lock_time 7).
    {
        let (ba, bb) = (
            single_key_body(&a.public_key()),
            single_key_body(&b.public_key()),
        );
        let mut s = Spec::empty();
        s.lock_time = 7;
        s.legacy_in = vec![(OutPoint::new([1; 32], 0), 0xffff_fffe, vec![0x51])];
        s.legacy_spent = vec![TxOut::new(zat(1_000_000), Script(Code(vec![0x51])))];
        s.legacy_out = vec![TxOut::new(
            zat(300_000),
            Script(Code(
                hex::decode("76a914000102030405060708090a0b0c0d0e0f1011121388ac").unwrap(),
            )),
        )];
        s.pq_in = vec![
            (OutPoint::new([2; 32], 5), 0xffff_fffe, vec![]),
            (OutPoint::new([3; 32], 1), 0, vec![]),
        ];
        s.pq_spent = vec![coin(700_000, &ba), coin(800_000, &bb)];
        s.pq_out = vec![
            PqTxOut::new(zat(400_000), PARAMS, [0x55; 32]),
            PqTxOut::new(zat(600_000), PARAMS, [0x66; 32]),
        ];
        let d0 = sign_slots(&mut s, 0, &ba, &[Some(&a)]);
        let d1 = sign_slots(&mut s, 1, &bb, &[Some(&b)]);
        assert_eq!(
            hex::encode(d0),
            "32a184512536b369dc4d7a5f50cb633ef456014060e6c9ee4df15dd38696bdda"
        );
        assert_eq!(
            hex::encode(d1),
            "4a2821584ea5837c2bb227fac591a10303c3e39ae77ccae5988d63c33574982b"
        );
        let tx = s.tx();
        let wire = write_tx(&tx);
        let parsed = ref_oracle::txid_and_auth_digest(&wire);
        assert_eq!(
            hex::encode(tx.txid().as_ref()),
            "45d44a081784e92e75aff17d06651b65af862c599370ab16e759cb73b96aff88"
        );
        assert_eq!(
            hex::encode(tx.auth_commitment().as_bytes()),
            "bc0752338682cb2b441b0f0da3c5b02728c4a4c034818efd25533ee5c9bb2985"
        );
        assert_eq!(parsed.txid, *tx.txid().as_ref());
        assert_eq!(parsed.auth_digest, *tx.auth_commitment().as_bytes());
        assert_eq!(s.verify(0), Ok(()));
        assert_eq!(s.verify(1), Ok(()));
        assert_eq!(tx.into_data().check_v7_transaction_rules(), Ok(()));
    }

    // Vector 4: PQ-only with two inputs under one key (digests differ by prevout index & P.9).
    {
        let body = single_key_body(&c.public_key());
        let mut s = Spec::empty();
        s.pq_in = vec![
            (OutPoint::new([0x77; 32], 0), u32::MAX, vec![]),
            (OutPoint::new([0x77; 32], 1), u32::MAX, vec![]),
        ];
        s.pq_spent = vec![coin(2_000_000, &body), coin(2_000_000, &body)];
        s.pq_out = vec![
            PqTxOut::new(zat(3_000_000), PARAMS, [0x88; 32]),
            PqTxOut::new(zat(400_000), PARAMS, commitment(&body)),
        ];
        let d0 = sign_slots(&mut s, 0, &body, &[Some(&c)]);
        let d1 = sign_slots(&mut s, 1, &body, &[Some(&c)]);
        assert_eq!(
            hex::encode(d0),
            "b325e2630176df2a988e3357bbc821aa04c11a5e3e8bbe2dd91582bd555a82ca"
        );
        assert_eq!(
            hex::encode(d1),
            "8ff9b94818cc0eb8e99cce0c51ea2f89bb941e2dd0c207d341ecbb612cddfb24"
        );
        let tx = s.tx();
        let wire = write_tx(&tx);
        let parsed = ref_oracle::txid_and_auth_digest(&wire);
        assert_eq!(
            hex::encode(tx.txid().as_ref()),
            "45049508793c07824c88ac868280d3958060b6a2fe5ac55af2b85d02f230b651"
        );
        assert_eq!(
            hex::encode(tx.auth_commitment().as_bytes()),
            "ced235060350af02ef46bbaa2da6ae7c8c21397d70c70efcbea78904cfb4daf4"
        );
        assert_eq!(parsed.txid, *tx.txid().as_ref());
        assert_eq!(parsed.auth_digest, *tx.auth_commitment().as_bytes());
        assert_eq!(s.verify(0), Ok(()));
        assert_eq!(s.verify(1), Ok(()));
        assert_eq!(tx.into_data().check_v7_transaction_rules(), Ok(()));
    }

    // Vector 5: coinbase paying one PQ output, no authorizing bundle.
    {
        let height = 3_000_001u32;
        let (fields, paid) = coinbase_fields(height);
        let body = single_key_body(&a.public_key());
        let tx = TransactionData::<AuthorizedTx>::from_parts_v7_with_pq(
            BranchId::Nu8,
            0,
            BlockHeight::from_u32(height),
            None,
            None,
            None,
            None,
            fields,
            Some(PqParts::from_parts(
                vec![],
                vec![PqTxOut::new(zat(paid), PARAMS, commitment(&body))],
            )),
        )
        .unwrap()
        .freeze()
        .unwrap();
        let wire = write_tx(&tx);
        let parsed = ref_oracle::txid_and_auth_digest(&wire);
        assert_eq!(
            hex::encode(tx.txid().as_ref()),
            "3de08bf0f872908f961e06028ede65230672966546bf467de37f0c840a12b370"
        );
        assert_eq!(
            hex::encode(tx.auth_commitment().as_bytes()),
            "a5891b683e8e0a1d1ace1b32fda78f7e99d343d5fe9f26cb8489fbe18a0e2291"
        );
        assert_eq!(
            hex::encode(parsed.coinbase_effects_digest.unwrap()),
            "e5ebe17121147d251e7074327cd54fdb37ef989571428bdeeeba3c2133037f8e"
        );
        assert_eq!(parsed.txid, *tx.txid().as_ref());
        assert_eq!(parsed.auth_digest, *tx.auth_commitment().as_bytes());
        assert_eq!(tx.into_data().check_v7_transaction_rules(), Ok(()));
    }
}

// ---------------------------------------------------------------------------------------
// 2. Signed single-key spend: pinned digests and one signature for every network

/// The three signing contexts Common used before #871, one per network. A signature made
/// under any of them must not authorize a spend now.
const FORMER_NETWORK_CONTEXTS: [&[u8]; 3] = [
    b"ZCASH/PQ/OUT/main\x00\x01",
    b"ZCASH/PQ/OUT/test\x00\x01",
    b"ZCASH/PQ/OUT/regtest\x00\x01",
];

const EXPECTED_SPEND_PUBLIC_KEY: &str =
    "0303030303030303030303030303030303030303fbd45267d2c6eb9dc84567fb7a7ff757c8d1db7e";
const EXPECTED_SPEND_COMMITMENT: &str =
    "6878b1f4fca8a99619421bcb6deffddb8482375231539e99f19d6430a06a5046";
const EXPECTED_SPEND_TXID: &str =
    "c588dc3e0f2615a3f8ff3ba96901fc0794c80f25c21ffecd8e7f24ac038cf37a";
const EXPECTED_SPEND_DIGEST: &str =
    "c041239034b2cd42fce18fbdef495dcbb6f905d590ecd6fef174e3e2b1a84af1";
const EXPECTED_SPEND_AUTH_DIGEST: &str =
    "3054eaff6d7a20730f341e66a501589a5dadf2170334649624f940a942724e80";
const EXPECTED_SPEND_FILE_SHA256: &str =
    "2baf94dc1c9f4045e6c4976e9f3f7ca31ac6bc5a3384c2b55a2034a96befe449";

/// Reproduces the signed single-key v7 spend byte for byte (`file_sha256`) and checks every
/// digest against both Common and the independent from-ZIP calculator.
///
/// The signing context names no network, so one signed transaction serves Mainnet, Testnet
/// and Regtest: the bytes and every digest are the same on each. A signature under a former
/// per-network context fails.
// Properties: PP-2, PP-13, PP-33, PP-38, PP-39, PP-97, PP-99, PP-134, PP-142
#[test]
fn signed_single_key_spend_matches_pinned_digests_on_every_network() {
    // The repeated seed byte 3 differs from `bonsai_key(3)`, which xors 0x5a into byte 0.
    let key = SigningKey::from_seed(KeyMode::Regular, &[3; bonsai::SEED_BYTES]);
    let pk = key.public_key();
    assert_eq!(hex::encode(pk), EXPECTED_SPEND_PUBLIC_KEY);
    let body = single_key_body(&pk);
    let commitment = commitment(&body);
    assert_eq!(hex::encode(commitment), EXPECTED_SPEND_COMMITMENT);

    let unsigned = || {
        let mut s = Spec::empty();
        s.lock_time = 0;
        s.expiry = 100;
        s.legacy_out = vec![TxOut::new(zat(90), Script(Code(vec![0x51])))];
        s.pq_in = vec![(OutPoint::new([7; 32], 0), 0, vec![])];
        s.pq_spent = vec![PqTxOut::new(zat(100), PARAMS, commitment)];
        s
    };

    let mut s = unsigned();
    let digest = s.ref_digest(0);
    assert_eq!(hex::encode(digest), EXPECTED_SPEND_DIGEST);
    s.sign_single(0, &key);

    let tx = s.tx();
    let wire = write_tx(&tx);
    assert_eq!(
        hex::encode(sha256(&wire)),
        EXPECTED_SPEND_FILE_SHA256,
        "wire bytes must match the pinned signed spend byte for byte"
    );

    let parsed_oracle = ref_oracle::txid_and_auth_digest(&wire);
    assert_eq!(hex::encode(parsed_oracle.txid), EXPECTED_SPEND_TXID);
    assert_eq!(
        hex::encode(parsed_oracle.auth_digest),
        EXPECTED_SPEND_AUTH_DIGEST
    );

    let decoded = read_tx_exact(&wire).expect("Common decodes signed spend");
    assert_eq!(decoded.txid().as_ref(), &parsed_oracle.txid);
    assert_eq!(
        decoded.auth_commitment().as_bytes(),
        &parsed_oracle.auth_digest
    );
    let env = Envelope::read(&wire[..]).expect("Envelope reads signed spend");
    assert_eq!(env.txid(|_| None).unwrap(), decoded.txid());
    assert_eq!(
        env.auth_digest(|_| None).unwrap(),
        decoded.auth_commitment()
    );

    // Verification takes no network. The one signed transaction is the spend on each.
    let prepared = decoded
        .prepare_pq_inputs(&[], &s.pq_spent)
        .expect("prepare succeeds");
    assert_eq!(prepared.verify(0), Ok(()));
    assert_eq!(prepared.verify_all(), Ok(()));

    // Common's context is the six bytes the ZIP fixes, and it names no network.
    assert_eq!(output::SIGNING_CONTEXT, SIGNING_CONTEXT);
    for name in [b"main".as_slice(), b"test", b"regtest"] {
        assert!(
            !SIGNING_CONTEXT
                .windows(name.len())
                .any(|window| window == name)
        );
    }

    // A signature under a former per-network context authorizes nothing.
    for former in FORMER_NETWORK_CONTEXTS {
        let mut old = unsigned();
        let sig = key.sign(&digest, former).unwrap();
        old.pq_in[0].2 = single_key_script(&sig, &body);
        assert_eq!(old.tx().txid(), tx.txid());
        assert_all_pq_inputs_nullfail(&old, "former per-network context");
    }
}

// ---------------------------------------------------------------------------------------
// 3. 69-case wire matrix (16 presence shapes, effects/auth separation, CompactSize edges,
//    5 presence-rule rejections)

#[derive(Clone, Copy)]
enum AuthChange {
    None,
    Legacy,
    Pq,
}

#[derive(Clone, Copy)]
enum InvalidShape {
    None,
    EmptyEffect,
    MissingLock,
    ExtraLock,
    MissingAuth,
    ExtraAuth,
}

fn build_wire_matrix_case(
    counts: [usize; 4],
    effect_change: bool,
    auth_change: AuthChange,
    script_size: usize,
    invalid: InvalidShape,
) -> (Vec<u8>, u32) {
    let [li, lo, pi, po] = counts;
    let has_inputs = li + pi > 0;
    let has_effects = li + lo + pi + po > 0;
    let mut lock: u32 = if has_inputs { 3_000_000 } else { 0 };

    let sized = |data: &[u8]| -> Vec<u8> {
        let mut out = ref_oracle::compact_size(data.len());
        out.extend_from_slice(data);
        out
    };
    let vector = |items: &[Vec<u8>]| -> Vec<u8> {
        let mut out = ref_oracle::compact_size(items.len());
        for item in items {
            out.extend_from_slice(item);
        }
        out
    };
    let entry = |kind: u8, payload: &[u8]| -> Vec<u8> {
        let mut out = vec![kind, 0];
        out.extend_from_slice(&sized(payload));
        out
    };
    let inputs = |n: usize, tag: u8| -> Vec<u8> {
        let items: Vec<Vec<u8>> = (0..n)
            .map(|i| {
                let mut v = vec![tag; 32];
                v.extend_from_slice(&(i as u32).to_le_bytes());
                v.extend_from_slice(&0xffff_fffeu32.to_le_bytes());
                v
            })
            .collect();
        vector(&items)
    };

    let mut legacy_outputs = vector(
        &(0..lo)
            .map(|_| {
                let mut v = 1i64.to_le_bytes().to_vec();
                v.extend_from_slice(&sized(&[0x51]));
                v
            })
            .collect::<Vec<_>>(),
    );
    let mut pq_outputs = vector(
        &(0..po)
            .map(|i| {
                let mut v = 1i64.to_le_bytes().to_vec();
                v.extend_from_slice(&[0x00, 0x01]);
                v.extend_from_slice(&[(i % 256) as u8; 32]);
                v
            })
            .collect::<Vec<_>>(),
    );

    if effect_change && has_inputs {
        lock += 1;
    } else if effect_change && lo > 0 {
        *legacy_outputs.last_mut().unwrap() = 0x52;
    } else if effect_change && po > 0 {
        *pq_outputs.last_mut().unwrap() ^= 1;
    }

    let mut payload = Vec::new();
    payload.extend_from_slice(&inputs(li, 0x11));
    payload.extend_from_slice(&legacy_outputs);
    payload.extend_from_slice(&inputs(pi, 0x22));
    payload.extend_from_slice(&pq_outputs);
    if has_inputs && !matches!(invalid, InvalidShape::MissingLock) {
        payload.extend_from_slice(&lock.to_le_bytes());
    }
    if matches!(invalid, InvalidShape::ExtraLock) {
        payload.extend_from_slice(&0u32.to_le_bytes());
    }

    let mut effects = Vec::new();
    if has_effects || matches!(invalid, InvalidShape::EmptyEffect) {
        effects.push(entry(0, &payload));
    }

    let spent = 10_000i64 * (li + pi) as i64;
    let created = (lo + po) as i64;
    let delta = spent - created;
    let mut deltas = Vec::new();
    if delta != 0 {
        let mut d = vec![0x00, 0x00];
        d.extend_from_slice(&delta.to_le_bytes());
        deltas.push(d);
    }

    let height = 3_000_001u32;
    if !has_inputs {
        let mut dep = vec![0x00];
        dep.extend_from_slice(&42i64.to_le_bytes());
        let deposits = vector(&[dep]);
        let extra: &[u8] = if effect_change && !has_effects {
            &[0x01]
        } else {
            &[]
        };
        let mut cb = Vec::new();
        cb.extend_from_slice(&height.to_le_bytes());
        cb.extend_from_slice(&(42i64 + created).to_le_bytes());
        cb.extend_from_slice(&deposits);
        cb.extend_from_slice(&sized(extra));
        cb.push(0x00);
        effects.push(entry(1, &cb));
        if delta != 0 {
            let mut d = vec![0x01, 0x00];
            d.extend_from_slice(&(-delta).to_le_bytes());
            deltas.push(d);
        }
    } else if delta != 0 {
        let mut d = vec![0x05, 0x00];
        d.extend_from_slice(&(-delta).to_le_bytes());
        deltas.push(d);
    }

    let records = |n: usize, is_changed: bool| -> Vec<u8> {
        let mut out = Vec::new();
        for i in 0..n {
            out.extend_from_slice(&[0x01, 0x00]);
            let fill = ((i + 81 + usize::from(is_changed && i == 0)) % 256) as u8;
            out.extend_from_slice(&sized(&vec![fill; script_size]));
        }
        out
    };
    let mut auth_payload = records(li, matches!(auth_change, AuthChange::Legacy));
    auth_payload.extend_from_slice(&records(pi, matches!(auth_change, AuthChange::Pq)));

    let mut auths = Vec::new();
    if has_inputs && !matches!(invalid, InvalidShape::MissingAuth) {
        auths.push(entry(0, &auth_payload));
    }
    if matches!(invalid, InvalidShape::ExtraAuth) {
        auths.push(entry(0, &[0x01, 0x00, 0x00]));
    }

    let mut header = Vec::with_capacity(16);
    header.extend_from_slice(&0x8000_0007u32.to_le_bytes());
    header.extend_from_slice(&0x8787_a320u32.to_le_bytes());
    header.extend_from_slice(&0x42e1_3092u32.to_le_bytes());
    header.extend_from_slice(&height.to_le_bytes());

    let mut wire = header;
    wire.extend_from_slice(&vector(&deltas));
    wire.extend_from_slice(&vector(&effects));
    wire.extend_from_slice(&vector(&auths));
    (wire, lock)
}

/// Runs all 69 canonical wire-matrix cases (16 presence shapes, 16 effect edits, 16
/// authorizing edits, 8 list-count CompactSize boundaries, 8 script-length CompactSize
/// boundaries, and 5 presence-rule rejections) through Common's typed reader, envelope
/// reader, and the independent from-ZIP digest calculator.
// Properties: PP-9, PP-10, PP-11, PP-13, PP-15, PP-17, PP-29, PP-30, PP-31, PP-32, PP-137
#[test]
fn wire_matrix_69_cases_agree_with_independent_oracle() {
    let mut names = HashSet::new();
    let mut total_cases = 0usize;

    let mut check_accept = |name: String,
                            counts: [usize; 4],
                            effect_change: bool,
                            auth_change: AuthChange,
                            script_size: usize|
     -> ([u8; 32], [u8; 32]) {
        assert!(names.insert(name.clone()), "duplicate case {name}");
        total_cases += 1;
        let (bytes, lock) = build_wire_matrix_case(
            counts,
            effect_change,
            auth_change,
            script_size,
            InvalidShape::None,
        );
        let oracle = ref_oracle::txid_and_auth_digest(&bytes);

        let tx = read_tx_exact(&bytes).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(write_tx(&tx), bytes, "{name} canonical round-trip");
        assert_eq!(tx.txid().as_ref(), &oracle.txid, "{name} txid");
        assert_eq!(
            tx.auth_commitment().as_bytes(),
            &oracle.auth_digest,
            "{name} auth"
        );

        let env = Envelope::read(&bytes[..]).expect("read envelope");
        assert_eq!(env.txid(|_| None).unwrap(), tx.txid(), "{name} env txid");
        assert_eq!(
            env.auth_digest(|_| None).unwrap(),
            tx.auth_commitment(),
            "{name} env auth"
        );

        let (li, lo) = tx
            .transparent_bundle()
            .map_or((0, 0), |b| (b.vin.len(), b.vout.len()));
        let (pi, po) = tx
            .pq_parts()
            .map_or((0, 0), |b| (b.inputs().len(), b.outputs().len()));
        assert_eq!([li, lo, pi, po], counts, "{name} list counts");
        assert_eq!(tx.lock_time(), lock, "{name} lock_time");
        assert_eq!(
            env.effect_bundle(BundleType::TRANSPARENT).is_some(),
            li + lo + pi + po > 0,
            "{name} effects presence"
        );
        assert_eq!(
            env.auth_bundle(BundleType::TRANSPARENT).is_some(),
            li + pi > 0,
            "{name} auth presence"
        );
        (oracle.txid, oracle.auth_digest)
    };

    // 16 presence shapes + 16 effecting edits + 16 authorizing edits = 48 cases.
    for mask in 0usize..16 {
        let counts = [(mask >> 3) & 1, (mask >> 2) & 1, (mask >> 1) & 1, mask & 1];
        let label = format!("{}{}{}{}", counts[0], counts[1], counts[2], counts[3]);
        let (txid, auth) = check_accept(label.clone(), counts, false, AuthChange::None, 1);
        let (eff_txid, eff_auth) = check_accept(
            format!("{label}-effects"),
            counts,
            true,
            AuthChange::None,
            1,
        );
        assert_ne!(eff_txid, txid, "{label}: effecting change must alter txid");
        assert_eq!(
            eff_auth, auth,
            "{label}: effecting change must keep auth_digest"
        );
        if counts[0] > 0 {
            let (auth_txid, auth_changed) = check_accept(
                format!("{label}-legacy-auth"),
                counts,
                false,
                AuthChange::Legacy,
                1,
            );
            assert_eq!(auth_txid, txid, "{label}: legacy auth keeps txid");
            assert_ne!(
                auth_changed, auth,
                "{label}: legacy auth alters auth_digest"
            );
        }
        if counts[2] > 0 {
            let (auth_txid, auth_changed) =
                check_accept(format!("{label}-pq-auth"), counts, false, AuthChange::Pq, 1);
            assert_eq!(auth_txid, txid, "{label}: PQ auth keeps txid");
            assert_ne!(auth_changed, auth, "{label}: PQ auth alters auth_digest");
        }
    }

    // 8 CompactSize list-count boundaries (252 and 253 across each of 4 lists).
    for axis in 0..4 {
        for n in [252usize, 253] {
            let mut counts = [1, 1, 1, 1];
            counts[axis] = n;
            check_accept(
                format!("count-{axis}-{n}"),
                counts,
                false,
                AuthChange::None,
                1,
            );
        }
    }

    // 8 CompactSize script-length boundaries (252, 253, 65,535, 65,536 for legacy and PQ).
    for counts in [[1, 1, 0, 0], [0, 0, 1, 1]] {
        for size in [252usize, 253, 65_535, 65_536] {
            check_accept(
                format!("script-{}-{size}", counts[0]),
                counts,
                false,
                AuthChange::None,
                size,
            );
        }
    }

    // 5 presence-rule rejections.
    for (name, counts, invalid) in [
        ("empty-effect", [0, 0, 0, 0], InvalidShape::EmptyEffect),
        ("missing-lock", [0, 0, 1, 1], InvalidShape::MissingLock),
        ("extra-lock", [0, 0, 0, 1], InvalidShape::ExtraLock),
        ("missing-auth", [0, 0, 1, 1], InvalidShape::MissingAuth),
        ("extra-auth", [0, 0, 0, 1], InvalidShape::ExtraAuth),
    ] {
        assert!(names.insert(name.to_string()));
        total_cases += 1;
        let (bytes, _) = build_wire_matrix_case(counts, false, AuthChange::None, 1, invalid);
        assert!(
            read_tx(&bytes).is_err(),
            "{name}: typed decoder must reject malformed presence shape"
        );
    }

    assert_eq!(total_cases, 69, "exact 69-case wire matrix");
}

// ---------------------------------------------------------------------------------------
// 4. Codec edge cases: mixed/multi-input/coinbase, non-canonical counts, sighashInfo,
//    outpoint numbering, and mutated-byte resilience

/// Verifies round-trip canonicity, non-canonical CompactSize rejection, trailing/missing
/// payload bytes, and `sighashInfo == 01 00` enforcement on mixed, PQ-only, and coinbase
/// v7 transactions.
// Properties: PP-4, PP-5, PP-6, PP-10, PP-11, PP-14, PP-17, PP-18, PP-83, PP-84
#[test]
fn codec_canonicity_sighash_info_and_coinbase_rules() {
    let (signed, _, _) = cached_base();
    let bytes = write_tx(&signed.tx());
    let parsed = read_tx_exact(&bytes).unwrap();
    assert_eq!(write_tx(&parsed), bytes);

    // Non-canonical CompactSize encodings at each of the four list counts.
    let eff = Envelope::read(&bytes[..])
        .unwrap()
        .effect_bundle(BundleType::TRANSPARENT)
        .unwrap()
        .data
        .clone();
    let pq_in_count = 1 + 40 + 1 + (8 + 2);
    let pq_out_count = pq_in_count + 1 + 2 * 40;
    assert_eq!(eff[pq_in_count], 2);
    assert_eq!(eff[pq_out_count], 2);
    for at in [0, 41, pq_in_count, pq_out_count] {
        for wide in [
            vec![0xfd, eff[at], 0],
            vec![0xfe, eff[at], 0, 0, 0],
            vec![0xff, eff[at], 0, 0, 0, 0, 0, 0, 0],
        ] {
            let b = effects_only(&bytes, |mut e| {
                e.splice(at..at + 1, wide.clone());
                e
            });
            assert!(
                read_tx(&b).is_err(),
                "non-canonical count at {at}: {wide:?}"
            );
        }
    }

    // Trailing or truncated bytes in effecting or authorizing payloads.
    assert!(
        read_tx(&effects_only(&bytes, |mut e| {
            e.push(0);
            e
        }))
        .is_err()
    );
    assert!(
        read_tx(&effects_only(&bytes, |mut e| {
            e.pop();
            e
        }))
        .is_err()
    );
    assert!(
        read_tx(&auth_only(&bytes, |mut a| {
            a.push(0);
            a
        }))
        .is_err()
    );
    assert!(
        read_tx(&auth_only(&bytes, |mut a| {
            a.pop();
            a
        }))
        .is_err()
    );

    // `sighashInfo` must be `01 00` for both legacy and PQ inputs.
    let auth = Envelope::read(&bytes[..])
        .unwrap()
        .auth_bundle(BundleType::TRANSPARENT)
        .unwrap()
        .data
        .clone();
    assert_eq!(&auth[..4], &[1, 0, 1, 0x51]);
    assert_eq!(&auth[4..9], &[1, 0, 0xfd, 0xb2, 0x1e]);
    for (at, replacement) in [
        (4usize, vec![1u8, 1]),
        (4, vec![2, 0, 0]),
        (4, vec![0xfd, 1, 0, 0]),
        (4, vec![0]),
        (0, vec![1, 1]),
        (0, vec![2, 0, 7]),
    ] {
        let b = auth_only(&bytes, |mut a| {
            a.splice(at..at + 2, replacement.clone());
            a
        });
        assert!(
            read_tx(&b).is_err(),
            "invalid sighashInfo {replacement:?} at {at}"
        );
    }

    // Coinbase with a PQ input fails both typed construction and wire decoding.
    let height = 3_000_001u32;
    let (fields, paid) = coinbase_fields(height);
    assert!(
        TransactionData::<AuthorizedTx>::from_parts_v7_with_pq(
            BranchId::Nu8,
            0,
            BlockHeight::from_u32(height),
            None,
            None,
            None,
            None,
            fields.clone(),
            Some(PqParts::from_parts(
                vec![PqTxIn::from_parts(
                    OutPoint::new([1; 32], 0),
                    Script::default(),
                    0,
                )],
                vec![PqTxOut::new(zat(paid), PARAMS, [0x77; 32])],
            )),
        )
        .is_err()
    );
    let cb_ok = TransactionData::<AuthorizedTx>::from_parts_v7_with_pq(
        BranchId::Nu8,
        7,
        BlockHeight::from_u32(height),
        None,
        None,
        None,
        None,
        fields.clone(),
        Some(PqParts::from_parts(
            vec![],
            vec![PqTxOut::new(zat(paid), PARAMS, [0x77; 32])],
        )),
    )
    .unwrap()
    .freeze()
    .unwrap();
    // Without inputs lock_time is not serialized, so reading back gives 0.
    assert_eq!(cb_ok.lock_time(), 0);
    let cb_wire = write_tx(&cb_ok);
    let cb_with_pq_in = with_payloads(
        &cb_wire,
        |e| {
            let mut n = vec![0u8, 0, 1];
            n.extend([1u8; 32]);
            n.extend([0u8; 8]);
            n.extend_from_slice(&e[3..]);
            n.extend([0u8; 4]);
            Some(n)
        },
        |_| Some(vec![1, 0, 1, 0x51]),
    );
    assert!(read_tx(&cb_with_pq_in).is_err());

    // Outpoint numbering: PQ output j sits at n_legacy + j and overflows past u32::MAX.
    let tx = signed.tx();
    assert_eq!(pq_output_index(0, 0), Some(0));
    assert_eq!(pq_output_index(u32::MAX as usize, 0), Some(u32::MAX));
    assert_eq!(pq_output_index(u32::MAX as usize, 1), None);
    let n = tx.transparent_bundle().unwrap().vout.len();
    let op = pq_outpoint(tx.txid(), n, 1).unwrap();
    assert_eq!(op.n(), (n + 1) as u32);
    assert_eq!(op.hash(), tx.txid().as_ref());

    // Only (0, 1) is defined in pq_parameters.
    for format in 0u8..=255 {
        for scheme in 0u8..=255 {
            assert_eq!(
                pq_parameters(format, scheme).is_some(),
                (format, scheme) == (0, 1)
            );
        }
    }
}

// ---------------------------------------------------------------------------------------
// 5. Single-field mutations, replay protection, and the one signing context

fn assert_all_pq_inputs_nullfail(s: &Spec, what: &str) {
    for i in 0..s.pq_in.len() {
        let r = s.verify(i);
        assert!(
            matches!(
                &r,
                Err(PqInputError::Output(output::Error::Pq(
                    zcash_script::pq::Error::Script(zcash_script::script::Error::Interpreter(
                        _,
                        interpreter::Error::PqNullFail,
                    ))
                )))
            ),
            "{what}: PQ input {i} gave {r:?}"
        );
    }
}

/// Mutating any single effecting field changes `txid` and invalidates every PQ signature;
/// mutating authorizing data keeps `txid` fixed and produces a distinct `auth_commitment`;
/// mutating spent coins keeps `txid` fixed and invalidates every PQ signature.
// Properties: PP-29, PP-30, PP-31, PP-32, PP-33, PP-34, PP-35, PP-135, PP-136, PP-137, PP-138
#[test]
fn single_field_mutations_bind_expected_digests() {
    let (b, _, _) = cached_base();
    let base_tx = b.tx();
    let base_txid = base_tx.txid();
    let base_auth = base_tx.auth_commitment();
    assert_eq!(b.verify(0), Ok(()));
    assert_eq!(b.verify(1), Ok(()));

    // Effecting mutations: txid changes, auth_commitment stays fixed (for pure effecting
    // edits with identical scripts), and every PQ signature fails with PqNullFail.
    type SpecMutation = (&'static str, Box<dyn Fn(&mut Spec)>);
    let mut cases: Vec<SpecMutation> = vec![
        (
            "legacy prevout hash",
            Box::new(|s| s.legacy_in[0].0 = OutPoint::new([9; 32], 0)),
        ),
        (
            "legacy prevout index",
            Box::new(|s| s.legacy_in[0].0 = OutPoint::new([1; 32], 1)),
        ),
        ("legacy sequence", Box::new(|s| s.legacy_in[0].1 ^= 1)),
        (
            "legacy output value",
            Box::new(|s| s.legacy_out[0] = TxOut::new(zat(301), Script(Code(vec![0x52])))),
        ),
        (
            "legacy output script",
            Box::new(|s| s.legacy_out[0] = TxOut::new(zat(300), Script(Code(vec![0x53])))),
        ),
        (
            "legacy output added",
            Box::new(|s| s.legacy_out.push(TxOut::new(zat(1), Script(Code(vec![]))))),
        ),
        ("legacy output removed", Box::new(|s| s.legacy_out.clear())),
        ("lock time", Box::new(|s| s.lock_time = 8)),
        ("lock time zero", Box::new(|s| s.lock_time = 0)),
        ("expiry height", Box::new(|s| s.expiry = 101)),
        (
            "PQ output 0 value",
            Box::new(|s| s.pq_out[0] = PqTxOut::new(zat(401), PARAMS, [0x11; 32])),
        ),
        (
            "PQ output 1 commitment",
            Box::new(|s| s.pq_out[1] = PqTxOut::new(zat(600), PARAMS, [0x23; 32])),
        ),
        ("PQ outputs swapped", Box::new(|s| s.pq_out.swap(0, 1))),
        (
            "PQ output added",
            Box::new(|s| s.pq_out.push(PqTxOut::new(zat(1), PARAMS, [0; 32]))),
        ),
        (
            "PQ output removed",
            Box::new(|s| {
                s.pq_out.pop();
            }),
        ),
        (
            "PQ output moved to legacy",
            Box::new(|s| {
                s.pq_out.pop();
                s.legacy_out
                    .push(TxOut::new(zat(600), Script(Code(vec![0x22; 32]))));
            }),
        ),
    ];
    for k in 0..2usize {
        cases.push((
            "PQ prevout hash",
            Box::new(move |s| s.pq_in[k].0 = OutPoint::new([0x77; 32], s.pq_in[k].0.n())),
        ));
        cases.push((
            "PQ prevout index",
            Box::new(move |s| {
                s.pq_in[k].0 = OutPoint::new(*s.pq_in[k].0.hash(), s.pq_in[k].0.n() + 1)
            }),
        ));
        cases.push((
            "PQ sequence",
            Box::new(move |s| s.pq_in[k].1 ^= 0x8000_0000),
        ));
        cases.push((
            "PQ spent value (with delta)",
            Box::new(move |s| {
                s.pq_spent[k] = PqTxOut::new(
                    zat(u64::from(s.pq_spent[k].value()) + 1),
                    PARAMS,
                    *s.pq_spent[k].commitment(),
                )
            }),
        ));
    }
    for (name, mutate) in cases {
        let mut s = b.clone();
        mutate(&mut s);
        let mutated_tx = s.tx();
        assert_ne!(mutated_tx.txid(), base_txid, "{name}: txid must change");
        assert_eq!(
            mutated_tx.auth_commitment(),
            base_auth,
            "{name}: pure effecting change must keep auth_commitment fixed"
        );
        assert_all_pq_inputs_nullfail(&s, name);
    }

    // Authorizing mutations: txid stays fixed, every mutation yields a distinct auth_commitment.
    let mut seen_auth = vec![base_auth];
    let mut check_auth = |s: &Spec, what: &str| {
        let tx = s.tx();
        assert_eq!(tx.txid(), base_txid, "{what}: txid must stay fixed");
        assert!(
            !seen_auth.contains(&tx.auth_commitment()),
            "{what}: auth_commitment must be distinct"
        );
        seen_auth.push(tx.auth_commitment());
    };
    let mut s = b.clone();
    s.pq_in[0].2[10] ^= 1;
    check_auth(&s, "PQ signature bit");
    let mut s = b.clone();
    s.pq_in[1].2 = vec![0x51];
    check_auth(&s, "PQ script replaced");
    let mut s = b.clone();
    s.pq_in[1].2 = vec![];
    check_auth(&s, "PQ script emptied");
    let mut s = b.clone();
    let (a_script, b_script) = (s.pq_in[0].2.clone(), s.pq_in[1].2.clone());
    s.pq_in[0].2 = b_script;
    s.pq_in[1].2 = a_script;
    check_auth(&s, "PQ scripts swapped");
    let mut s = b.clone();
    s.legacy_in[0].2 = vec![0x52];
    check_auth(&s, "legacy scriptSig");
    let mut s = b.clone();
    s.legacy_in[0].2 = vec![];
    check_auth(&s, "legacy scriptSig emptied");

    // Spent coin mutations preserving txid and delta: txid stays fixed, PQ signatures fail.
    let mut s = b.clone();
    s.pq_spent[0] = PqTxOut::new(zat(701), PARAMS, *s.pq_spent[0].commitment());
    s.pq_spent[1] = PqTxOut::new(zat(799), PARAMS, *s.pq_spent[1].commitment());
    assert_eq!(s.tx().txid(), base_txid);
    assert_all_pq_inputs_nullfail(&s, "spent PQ coin value shift");

    let mut s = b.clone();
    s.legacy_spent[0] = TxOut::new(zat(1_000), Script(Code(vec![0x52])));
    assert_eq!(s.tx().txid(), base_txid);
    assert_all_pq_inputs_nullfail(&s, "spent legacy scriptPubKey change");

    // P.2 covers other PQ coins even when input 0's own coin is unchanged.
    let c = bonsai_key(3);
    let mut t = b.clone();
    t.pq_in.push((OutPoint::new([4; 32], 0), 0, vec![]));
    t.pq_spent.push(coin(50, &single_key_body(&c.public_key())));
    t.sign_single(0, &bonsai_key(1));
    t.sign_single(1, &bonsai_key(2));
    t.sign_single(2, &c);
    for i in 0..3 {
        assert_eq!(t.verify(i), Ok(()));
    }
    let mut u = t.clone();
    u.pq_spent[1] = PqTxOut::new(zat(801), PARAMS, *u.pq_spent[1].commitment());
    u.pq_spent[2] = PqTxOut::new(zat(49), PARAMS, *u.pq_spent[2].commitment());
    assert_eq!(u.tx().txid(), t.tx().txid());
    assert!(u.verify(0).is_err(), "P.2 binds other PQ coins");
}

/// Replay protection across consensus branch IDs, expiry height, input indices
/// (including identical prevout/coin twins), and body commitments, plus cross-kind isolation
/// against the legacy interpreter.
// Properties: PP-7, PP-38, PP-39, PP-88, PP-89, PP-139, PP-140, PP-141, PP-142, PP-143, PP-144, PP-145
#[test]
fn replay_protection_across_branch_expiry_index_and_commitment() {
    let (b, a, _) = cached_base();

    // 1. Branch ID: pre-NU8 branches refuse v7 construction; Envelope with another branch
    //    changes txid, fails NU8 Transaction::read, and changes the PQ signature digest.
    for branch in [BranchId::Nu7, BranchId::Nu6_3, BranchId::Nu6] {
        let mut s = b.clone();
        s.branch = branch;
        assert!(s.data().is_err(), "{branch:?} must not construct v7");
    }
    let bytes = write_tx(&b.tx());
    let (header, deltas, eff, auth) = Envelope::read(&bytes[..]).unwrap().into_parts();
    assert_eq!(header.consensus_branch_id, u32::from(BranchId::Nu8));
    for other_branch in [u32::from(BranchId::Nu7), 0xdead_beef] {
        let env = Envelope::new(
            Header {
                consensus_branch_id: other_branch,
                expiry_height: header.expiry_height,
            },
            deltas.clone(),
            eff.clone(),
            auth.clone(),
        )
        .unwrap();
        let other_txid = env.txid(|_| None).unwrap();
        assert_ne!(other_txid, b.tx().txid());
        let mut out = Vec::new();
        env.write(&mut out).unwrap();
        assert!(Transaction::read(&out[..], BranchId::Nu8).is_err());
        assert_ne!(
            b.ref_digest(0),
            ref_oracle::ref_pq_digest(
                other_txid.as_ref(),
                &b.legacy_spent,
                &b.pq_spent,
                &b.pq_in[0].0,
                b.pq_in[0].1,
                0,
            )
        );
    }

    // 2. Expiry height replay fails.
    let mut exp = b.clone();
    exp.expiry += 1;
    assert_all_pq_inputs_nullfail(&exp, "expiry height replay");

    // 3. The signature names no network, so no network replay rule exists. A signature
    //    under a former per-network context still fails.
    for former in FORMER_NETWORK_CONTEXTS {
        let (mut former_spec, key_a, _) = base_spec();
        let digest = former_spec.ref_digest(0);
        let sig = key_a.sign(&digest, former).unwrap();
        former_spec.pq_in[0].2 = single_key_script(&sig, &single_key_body(&key_a.public_key()));
        assert!(former_spec.verify(0).is_err());
    }
    let (mut current_spec, key_a, _) = base_spec();
    current_spec.sign_single(0, &key_a);
    assert_eq!(current_spec.verify(0), Ok(()));

    // 4. Input index replay fails, even with identical prevout, coin, and sequence (only P.9 differs).
    let (mut same_coin, key_a, _) = base_spec();
    same_coin.pq_spent[1] = same_coin.pq_spent[0];
    same_coin.pq_in[1].0 = same_coin.pq_in[0].0.clone();
    same_coin.pq_in[1].1 = same_coin.pq_in[0].1;
    same_coin.sign_single(0, &key_a);
    same_coin.sign_single(1, &key_a);
    assert_eq!(same_coin.verify(0), Ok(()));
    assert_eq!(same_coin.verify(1), Ok(()));
    let mut swapped = same_coin.clone();
    swapped.pq_in[0].2 = same_coin.pq_in[1].2.clone();
    swapped.pq_in[1].2 = same_coin.pq_in[0].2.clone();
    assert_all_pq_inputs_nullfail(&swapped, "swapped input-index replay");

    // 5. Commitment / body replay: same key in `<pk> CHECKPQSIGVERIFY OP_1` fails with original sig.
    let pk = a.public_key();
    let mut alt_body = vec![0x28];
    alt_body.extend_from_slice(&pk);
    alt_body.extend_from_slice(&[0xbb, 0x51]);
    let mut alt_spec = b.clone();
    alt_spec.pq_spent[0] = coin(700, &alt_body);
    let sig_push = &b.pq_in[0].2[..3 + 7_812];
    let mut script = sig_push.to_vec();
    script.extend_from_slice(&push(&alt_body));
    alt_spec.pq_in[0].2 = script;
    assert_all_pq_inputs_nullfail(&alt_spec, "commitment/body replay");
    // Re-signed for the alternate body, it verifies.
    let digest = alt_spec.ref_digest(0);
    let sig = a.sign(&digest, SIGNING_CONTEXT).unwrap();
    alt_spec.pq_in[0].2 = single_key_script(&sig, &alt_body);
    assert_eq!(alt_spec.verify(0), Ok(()));

    // 6. Commitment mismatch fails before signature verification.
    let mut wrong_commit = b.clone();
    wrong_commit.pq_spent[0] = PqTxOut::new(zat(700), PARAMS, [0x55; 32]);
    assert_eq!(
        wrong_commit.verify(0),
        Err(PqInputError::Output(output::Error::CommitmentMismatch))
    );

    // 7. Cross-kind isolation: a PQ single-key body and signature do not satisfy legacy eval.
    let body = single_key_body(&pk);
    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some([0u8; 32]);
    let checker = CallbackTransactionSignatureChecker {
        sighash: &sighash,
        lock_time: 0,
        is_final: true,
    };
    let r = zcash_script::script::Raw::from_raw_parts(sig_push.to_vec(), body)
        .eval(Flags::P2SH | Flags::CHECKLOCKTIMEVERIFY, &checker);
    assert!(r.is_err(), "legacy interpreter must fail on OP_CHECKPQSIG");
}

/// Checks the one ZIP signing context byte for byte and the raw Bonsai framing
/// (`len || ctx || digest`). A signature verifies under that context alone: every former
/// per-network context, every one-byte neighbor, every prefix and every extension fails.
// Properties: PP-38, PP-39, PP-142, PP-143
#[test]
fn signing_context_matches_zip_and_no_neighbor_context_verifies() {
    assert_eq!(hex::encode(output::SIGNING_CONTEXT), "5a6361736854");
    assert_eq!(output::SIGNING_CONTEXT, SIGNING_CONTEXT);

    // Raw Bonsai verification agrees with the length-prefixed framing.
    let key = bonsai_key(9);
    let pk = key.public_key();
    let digest = [0xabu8; 32];
    let sig = key.sign(&digest, SIGNING_CONTEXT).unwrap();
    assert_eq!(sig.len(), bonsai::SIGNATURE_BYTES);
    assert!(pq::verify(PARAMS, &pk, &digest, SIGNING_CONTEXT, &sig).is_ok());
    assert_eq!(1 + SIGNING_CONTEXT.len() + digest.len(), 39);

    let mut others: BTreeSet<Vec<u8>> = FORMER_NETWORK_CONTEXTS
        .iter()
        .map(|context| context.to_vec())
        .collect();
    for at in 0..SIGNING_CONTEXT.len() {
        for bit in 0..8 {
            let mut context = SIGNING_CONTEXT.to_vec();
            context[at] ^= 1 << bit;
            others.insert(context);
        }
        others.insert(SIGNING_CONTEXT[..at].to_vec());
    }
    for extra in [0x00u8, 0x01, b'/'] {
        let mut context = SIGNING_CONTEXT.to_vec();
        context.push(extra);
        others.insert(context);
    }
    assert_eq!(others.len(), 3 + 6 * 8 + 6 + 3);
    for context in &others {
        assert!(
            pq::verify(PARAMS, &pk, &digest, context, &sig).is_err(),
            "context {} must not verify",
            hex::encode(context)
        );
    }
}

// ---------------------------------------------------------------------------------------
// 6. Spec-correct test exposing D-07 (pzip-26 / PP-35): shared S.4b commitment to spent PQ coins

#[derive(Debug)]
struct LegacyAuthContext {
    amounts: Vec<Zatoshis>,
    scripts: Vec<Script>,
}

impl TransparentAuthorizingContext for LegacyAuthContext {
    fn input_amounts(&self) -> Vec<Zatoshis> {
        self.amounts.clone()
    }
    fn input_scriptpubkeys(&self) -> Vec<Script> {
        self.scripts.clone()
    }
}

struct LegacyUnauthorized;

impl transparent::bundle::Authorization for LegacyAuthContext {
    type ScriptSig = Script;
}

impl zcash_primitives::transaction::Authorization for LegacyUnauthorized {
    type TransparentAuth = LegacyAuthContext;
    type SaplingAuth = <AuthorizedTx as zcash_primitives::transaction::Authorization>::SaplingAuth;
    type OrchardAuth = <AuthorizedTx as zcash_primitives::transaction::Authorization>::OrchardAuth;
}

/// D-07 / pzip-26: every v7 signer (legacy transparent and shielded as well as PQ) MUST
/// commit to `pq_spent_outputs_digest` via shared `S.4b` so a legacy signer cannot be blind
/// to how spent PQ coin values are split across PQ inputs.
// Properties: PP-34, PP-35, PP-136
#[test]
fn legacy_sighash_commits_to_spent_pq_coins_s4b() {
    let (victim, other) = (bonsai_key(1), bonsai_key(2));
    let legacy_coin = TxOut::new(zat(1_500), Script(Code(vec![0x51])));
    let pq_spent_a = vec![
        coin(2_000, &single_key_body(&victim.public_key())),
        coin(1, &single_key_body(&other.public_key())),
    ];
    let pq_spent_b = vec![
        coin(1, &single_key_body(&victim.public_key())),
        coin(2_000, &single_key_body(&other.public_key())),
    ];

    let mut fields = V7Fields::default();
    // Spent 1,500 + 2,001 = 3,501; created 1,500 + 2,000 = 3,500; delta = +1, fee = -1.
    fields.value_deltas.transparent = ZatBalance::const_from_i64(1);
    fields.value_deltas.fee = ZatBalance::const_from_i64(-1);

    let tx_data = TransactionData::<LegacyUnauthorized>::from_parts_v7_with_pq(
        BranchId::Nu8,
        0,
        100u32.into(),
        Some(Bundle {
            vin: vec![TxIn::from_parts(
                OutPoint::new([1; 32], 0),
                Script(Code(vec![0x51])),
                u32::MAX,
            )],
            vout: vec![TxOut::new(zat(1_500), Script(Code(vec![0x52])))],
            authorization: LegacyAuthContext {
                amounts: vec![legacy_coin.value()],
                scripts: vec![legacy_coin.script_pubkey().clone()],
            },
        }),
        None,
        None,
        None,
        fields.clone(),
        Some(PqParts::from_parts(
            vec![
                PqTxIn::from_parts(OutPoint::new([2; 32], 0), Script::default(), u32::MAX),
                PqTxIn::from_parts(OutPoint::new([3; 32], 0), Script::default(), u32::MAX),
            ],
            vec![PqTxOut::new(zat(2_000), PARAMS, [0xee; 32])],
        )),
    )
    .unwrap();

    let authorized_tx = TransactionData::<AuthorizedTx>::from_parts_v7_with_pq(
        BranchId::Nu8,
        0,
        100u32.into(),
        Some(Bundle {
            vin: vec![TxIn::from_parts(
                OutPoint::new([1; 32], 0),
                Script(Code(vec![0x51])),
                u32::MAX,
            )],
            vout: vec![TxOut::new(zat(1_500), Script(Code(vec![0x52])))],
            authorization: Authorized,
        }),
        None,
        None,
        None,
        fields.clone(),
        Some(PqParts::from_parts(
            vec![
                PqTxIn::from_parts(OutPoint::new([2; 32], 0), Script::default(), u32::MAX),
                PqTxIn::from_parts(OutPoint::new([3; 32], 0), Script::default(), u32::MAX),
            ],
            vec![PqTxOut::new(zat(2_000), PARAMS, [0xee; 32])],
        )),
    )
    .unwrap()
    .freeze()
    .unwrap();
    let txid_hash = authorized_tx.txid();

    let signable = SignableInput::Transparent(
        transparent::sighash::SignableInput::from_parts(
            tx_data.transparent_bundle().unwrap(),
            SighashType::ALL,
            0,
            legacy_coin.script_pubkey(),
            legacy_coin.script_pubkey(),
            legacy_coin.value(),
        )
        .unwrap(),
    );
    let actual_legacy_digest = *V7SignatureHashes::new(&tx_data, &pq_spent_a)
        .unwrap()
        .signature_hash(&signable)
        .unwrap()
        .as_ref();

    let expected_s4b_a = ref_oracle::ref_legacy_digest_with_s4b(
        txid_hash.as_ref(),
        std::slice::from_ref(&legacy_coin),
        &pq_spent_a,
        &OutPoint::new([1; 32], 0),
        u32::MAX,
        0,
    );
    let expected_s4b_b = ref_oracle::ref_legacy_digest_with_s4b(
        txid_hash.as_ref(),
        std::slice::from_ref(&legacy_coin),
        &pq_spent_b,
        &OutPoint::new([1; 32], 0),
        u32::MAX,
        0,
    );
    assert_ne!(
        expected_s4b_a, expected_s4b_b,
        "S.4b digests must distinguish different PQ spent coin value splits"
    );
    assert_eq!(
        actual_legacy_digest, expected_s4b_a,
        "D-07 (pzip-26 / PP-35): legacy v7 sighash must include shared S.4b (pq_spent_outputs_digest)"
    );
}
