//! `pq_spend`: PQ inputs inside whole v7 transactions.
//!
//! The harness builds a transaction from a base (picked by the first byte, so the
//! signatures it needs are cached across cases), optionally edits it, signs every PQ input
//! under the reference's digest and context, and then edits it again without re-signing.
//!
//! Production entry points compared with the reference:
//! - `Transaction::read`, `TransactionData::prepare_pq_inputs` and `PreparedPqInputs::verify`
//!   (the verifier's path), input by input;
//! - `V7SignatureHashes::pq_signature_hash` (the signer's digest path), byte for byte;
//! - `PqOutput::verify_spend` under the signer's digest, which must agree with the
//!   verifier's path.
//!
//! An input that production accepts after it checked a signature must belong to a
//! transaction whose committed bytes are exactly those it was signed with.
//!
//! A third of the bases share one authorization across their PQ inputs (sighash variant
//! 1, from NU9): no legacy inputs, two to four PQ inputs spending coins locked alike, one
//! sequence number, and only the first input signed, over the shared digest.

use crate::build::{self, Spend};
use crate::input::Input;
use crate::keys;
use crate::production as prod;
use crate::reference::script::{self as rs, Coin};
use crate::reference::tx::{
    LegacyInput, LegacyOutput, MAX_MONEY, NU7_BRANCH_ID, NU8_BRANCH_ID, NU9_BRANCH_ID, PqInput,
    PqOutput, Tx, TxVerdict, V7_HEADER, V7_VERSION_GROUP_ID,
};
use crate::soak::Stats;

pub static STATS: Stats = Stats::new("pq_spend", crate::soak::SPEND_MILESTONES);

fn prevout(input: &mut Input<'_>) -> [u8; 36] {
    let mut p = [0; 36];
    p[..32].copy_from_slice(&input.array::<32>());
    p[32..].copy_from_slice(&u32::from(input.u8() % 4).to_le_bytes());
    p
}

fn sequence(input: &mut Input<'_>) -> u32 {
    match input.u8() % 3 {
        0 => u32::MAX,
        1 => u32::MAX - 1,
        _ => input.u32(),
    }
}

fn value(input: &mut Input<'_>) -> i64 {
    match input.u8() % 8 {
        0 => 0,
        1 => MAX_MONEY / 4,
        _ => i64::from(input.u32() % 1_000_000_000),
    }
}

/// Builds the base transaction: its inputs, outputs, coins and the spends its PQ inputs make.
fn base(input: &mut Input<'_>) -> (Tx, Vec<Spend>) {
    let shared = input.one_in(3);
    let mut tx = Tx {
        header: V7_HEADER,
        version_group_id: V7_VERSION_GROUP_ID,
        branch_id: if shared { NU9_BRANCH_ID } else { NU8_BRANCH_ID },
        expiry_height: if input.bool() {
            0
        } else {
            input.u32() % 500_000_000
        },
        value_pool_deltas: vec![],
        legacy_inputs: vec![],
        legacy_outputs: vec![],
        pq_inputs: vec![],
        pq_outputs: vec![],
        lock_time: if input.bool() { 0 } else { input.u32() },
    };
    // A shared authorization has no legacy inputs.
    for _ in 0..if shared { 0 } else { input.below(3) } {
        let script_len = input.below(30);
        tx.legacy_inputs.push(LegacyInput {
            prevout: prevout(input),
            sequence: sequence(input),
            sighash_info: vec![0],
            script_sig: input.bytes_below(40),
            coin_value: value(input),
            coin_script: input.bytes(script_len),
        });
    }
    let mut spends = Vec::new();
    let new_spend = |input: &mut Input<'_>| {
        if input.one_in(4) {
            build::spend(input)
        } else {
            build::valid_spend(input)
        }
    };
    // Every input of a shared authorization spends a coin of one script, with one
    // sequence number.
    let shared_spend = shared.then(|| (new_spend(input), sequence(input)));
    for id in 0..usize::from(shared) + 1 + input.below(3) {
        let (spend, sequence) = match &shared_spend {
            Some((spend, sequence)) => (spend.clone(), *sequence),
            None => (new_spend(input), sequence(input)),
        };
        tx.pq_inputs.push(PqInput {
            prevout: prevout(input),
            sequence,
            sighash_info: vec![u8::from(shared)],
            script: vec![],
            coin: Coin {
                value: value(input),
                format: 0,
                scheme: 1,
                commitment: rs::commitment(&spend.body),
            },
            id: id as u16,
        });
        spends.push(spend);
    }
    let spent = tx.expected_transparent_delta().max(0) as i64;
    for _ in 0..input.below(3) {
        let script_len = input.below(30);
        tx.legacy_outputs.push(LegacyOutput {
            value: spent / 8,
            script: input.bytes(script_len),
        });
    }
    for _ in 0..input.below(3) {
        tx.pq_outputs.push(PqOutput {
            value: spent / 4,
            format: 0,
            scheme: 1,
            commitment: input.array(),
        });
    }
    rebalance(&mut tx);
    (tx, spends)
}

/// Sets the transparent and fee deltas so the transparent one matches the coins and outputs
/// and they sum to zero.
fn rebalance(tx: &mut Tx) {
    let delta = tx.expected_transparent_delta();
    tx.value_pool_deltas.clear();
    if let Ok(d) = i64::try_from(delta)
        && d != 0
        && (-MAX_MONEY..=MAX_MONEY).contains(&d)
    {
        tx.value_pool_deltas.push((0, 0, d));
        tx.value_pool_deltas.push((5, 0, -d));
    }
}

/// Signs and encodes every PQ input's script under the reference digest. When the inputs
/// share one authorization, only the first is signed and every later script is empty.
fn sign(tx: &mut Tx, spends: &[Spend]) {
    let shared = tx.shared();
    for i in 0..tx.pq_inputs.len() {
        let digest = tx.pq_signature_digest(i);
        let id = usize::from(tx.pq_inputs[i].id);
        tx.pq_inputs[i].script = if shared && i > 0 {
            vec![]
        } else {
            build::render(&spends[id], &digest, rs::context())
        };
    }
}

/// One edit to the transaction. Returns a label for the dump.
fn edit(tx: &mut Tx, spends: &mut [Spend], signed: &[[u8; 32]], input: &mut Input<'_>) -> String {
    let pq = tx.pq_inputs.len();
    let i = input.below(pq.max(1));
    let label = match input.u8() % 31 {
        0 => {
            tx.expiry_height = if input.bool() {
                tx.expiry_height ^ 1
            } else {
                input.u32()
            };
            "expiry height"
        }
        1 => {
            tx.branch_id = match input.u8() % 4 {
                0 => NU7_BRANCH_ID,
                1 => NU8_BRANCH_ID,
                2 => NU9_BRANCH_ID,
                _ => input.u32(),
            };
            "branch id"
        }
        2 => {
            if input.bool() {
                tx.header ^= 1 << (input.u8() % 32);
            } else {
                tx.version_group_id ^= 1 << (input.u8() % 32);
            }
            "header"
        }
        3 => {
            let d = i64::from(input.u8() % 3) - 1;
            if let Some(entry) = tx.value_pool_deltas.get_mut(input.below(2)) {
                entry.2 += d;
            }
            "value pool delta"
        }
        4 => {
            let entry = (
                u64::from(input.u8() % 8),
                u64::from(input.u8() % 2),
                value(input),
            );
            let at = input.below(tx.value_pool_deltas.len() + 1);
            tx.value_pool_deltas.insert(at, entry);
            "value pool delta entry"
        }
        5 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            let at = input.below(36);
            tx.legacy_inputs[j].prevout[at] ^= 1;
            "legacy prevout"
        }
        6 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            tx.legacy_inputs[j].sequence ^= 1 << (input.u8() % 32);
            "legacy sequence"
        }
        7 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            tx.legacy_inputs[j].coin_value += 1;
            rebalance(tx);
            "legacy coin value"
        }
        8 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            tx.legacy_inputs[j].coin_script.push(input.u8());
            "legacy coin script"
        }
        9 => {
            let at = input.below(tx.legacy_inputs.len() + 1);
            tx.legacy_inputs.insert(
                at,
                LegacyInput {
                    prevout: prevout(input),
                    sequence: sequence(input),
                    sighash_info: vec![0],
                    script_sig: vec![],
                    coin_value: value(input),
                    coin_script: vec![0x51],
                },
            );
            rebalance(tx);
            "add legacy input"
        }
        10 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            tx.legacy_inputs.remove(j);
            rebalance(tx);
            "remove legacy input"
        }
        11 if !tx.legacy_outputs.is_empty() => {
            let j = input.below(tx.legacy_outputs.len());
            tx.legacy_outputs[j].value = (tx.legacy_outputs[j].value - 1).max(0);
            rebalance(tx);
            "legacy output value"
        }
        12 => {
            let script_len = input.below(30);
            tx.legacy_outputs.push(LegacyOutput {
                value: 0,
                script: input.bytes(script_len),
            });
            "add legacy output"
        }
        13 if pq > 0 => {
            let at = input.below(36);
            tx.pq_inputs[i].prevout[at] ^= 1 << (input.u8() % 8);
            "pq prevout"
        }
        14 if pq > 0 => {
            tx.pq_inputs[i].sequence ^= 1 << (input.u8() % 32);
            "pq sequence"
        }
        15 if pq > 0 => {
            tx.pq_inputs[i].coin.value = (tx.pq_inputs[i].coin.value + 1).min(MAX_MONEY);
            rebalance(tx);
            "pq coin value"
        }
        16 if pq > 0 => {
            tx.pq_inputs[i].coin.commitment[input.below(32)] ^= 1;
            "pq coin commitment"
        }
        17 if pq > 1 => {
            let j = input.below(pq);
            tx.pq_inputs.swap(i, j);
            "swap pq inputs"
        }
        18 if !tx.pq_outputs.is_empty() => {
            let j = input.below(tx.pq_outputs.len());
            let o = &mut tx.pq_outputs[j];
            match input.u8() % 4 {
                0 => o.value = (o.value - 1).max(0),
                1 => o.commitment[input.below(32)] ^= 1,
                2 => o.format = input.u8(),
                _ => o.scheme = input.u8(),
            }
            rebalance(tx);
            "pq output"
        }
        19 => {
            tx.pq_outputs.push(PqOutput {
                value: 0,
                format: 0,
                scheme: 1,
                commitment: input.array(),
            });
            "add pq output"
        }
        20 if !tx.pq_outputs.is_empty() => {
            tx.pq_outputs.remove(input.below(tx.pq_outputs.len()));
            rebalance(tx);
            "remove pq output"
        }
        21 => {
            tx.lock_time = match input.u8() % 3 {
                0 => tx.lock_time ^ 1,
                1 => 0,
                _ => input.u32(),
            };
            "lock time"
        }
        22 if pq > 0 => {
            // A copy of an input under another outpoint: the copy's signatures were made for
            // a different input.
            let mut copy = tx.pq_inputs[i].clone();
            copy.prevout[0] ^= 0x80;
            let at = input.below(pq + 1);
            tx.pq_inputs.insert(at, copy);
            rebalance(tx);
            "duplicate pq input"
        }
        23 if pq > 1 => {
            tx.pq_inputs.remove(i);
            rebalance(tx);
            "remove pq input"
        }
        // Edits outside what a signature commits to.
        24 if pq > 0 => {
            tx.pq_inputs[i].sighash_info = match input.u8() % 4 {
                0 => vec![],
                1 => vec![1],
                2 => vec![0, input.u8()],
                _ => vec![input.u8()],
            };
            "pq sighashInfo"
        }
        25 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            tx.legacy_inputs[j].script_sig = input.bytes_below(40);
            "legacy scriptSig"
        }
        26 if !tx.legacy_inputs.is_empty() => {
            let j = input.below(tx.legacy_inputs.len());
            tx.legacy_inputs[j].sighash_info = vec![input.u8() % 2];
            "legacy sighashInfo"
        }
        27 | 28 if pq > 0 => {
            // Re-encode one PQ input with an edited spend, under the digest it was signed
            // for: its signatures stay valid for the signed transaction.
            let id = usize::from(tx.pq_inputs[i].id);
            let spend = &mut spends[id];
            match input.u8() % 4 {
                0 if !spend.input.args.is_empty() => {
                    let at = input.below(spend.input.args.len());
                    spend.input.args[at].1 =
                        build::PushEncoding::With([0x4c, 0x4d, 0x4e][input.below(3)]);
                }
                1 => spend.input.body_encoding = build::PushEncoding::With(0x4d),
                2 => spend.input.args.push((
                    build::Arg::Bytes(vec![input.u8()]),
                    build::PushEncoding::Shortest,
                )),
                _ => spend
                    .input
                    .edits
                    .push(build::Edit::Overwrite(input.u16().into(), input.u8())),
            }
            tx.pq_inputs[i].script = build::render(spend, &signed[id], rs::context());
            "re-encode pq script"
        }
        29 if pq > 1 => {
            // Another input's script, which this input's signatures do not commit to.
            let j = (i + 1) % pq;
            tx.pq_inputs[j].script = input.bytes_below(8);
            "other pq script"
        }
        30 if pq > 0 => {
            // Every input selects the other variant, which every digest commits to.
            let other = u8::from(!tx.shared());
            for pq_input in &mut tx.pq_inputs {
                pq_input.sighash_info = vec![other];
            }
            "switch sighash variant"
        }
        _ => "none",
    };
    label.to_string()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let base_seed = keys::derive(&[b'b', input.u8()]);
    let before = input.u8().is_multiple_of(4);
    let mut base_bytes = base_seed.to_vec();
    base_bytes.extend_from_slice(&keys::derive(&base_seed));
    let (mut tx, mut spends) = base(&mut Input::new(&base_bytes));

    let mut log = Vec::new();
    if before {
        for _ in 0..1 + input.below(3) {
            let unsigned = vec![[0; 32]; spends.len()];
            log.push(format!(
                "before signing: {}",
                edit(&mut tx, &mut spends, &unsigned, &mut input)
            ));
        }
    }
    // Edits before signing may have copied inputs: give every input its own name.
    spends = tx
        .pq_inputs
        .iter()
        .map(|i| spends[usize::from(i.id)].clone())
        .collect();
    for (id, pq_input) in tx.pq_inputs.iter_mut().enumerate() {
        pq_input.id = id as u16;
    }
    sign(&mut tx, &spends);
    let signed_tx = tx.clone();
    let mut signed_digests = vec![[0; 32]; spends.len()];
    let mut signed_projection = vec![Vec::new(); spends.len()];
    for (i, pq_input) in signed_tx.pq_inputs.iter().enumerate() {
        let id = usize::from(pq_input.id);
        signed_digests[id] = signed_tx.pq_signature_digest(i);
        signed_projection[id] = signed_tx.committed_projection(i);
    }
    for _ in 0..input.below(4) {
        log.push(format!(
            "after signing: {}",
            edit(&mut tx, &mut spends, &signed_digests, &mut input)
        ));
    }

    let count = tx.pq_inputs.len();
    let bytes = tx.encode();
    let reference: Vec<TxVerdict> = (0..count).map(|i| tx.verify_pq_input(i)).collect();
    let legacy_coins: Option<Vec<_>> = tx
        .legacy_inputs
        .iter()
        .map(|i| prod::legacy_coin(i.coin_value, &i.coin_script))
        .collect();
    let pq_coins: Option<Vec<_>> = tx
        .pq_inputs
        .iter()
        .map(|i| prod::pq_coin(&i.coin))
        .collect();
    let (Some(legacy_coins), Some(pq_coins)) = (legacy_coins, pq_coins) else {
        // A coin no valid transaction could have created; the harness never makes one.
        unreachable!("unrepresentable coin");
    };

    let parsed = prod::parse(&bytes);
    let production: Vec<prod::TxStage> = match &parsed {
        Err(e) => {
            STATS.bump(6);
            vec![prod::TxStage::Parse(e.clone()); count]
        }
        Ok(parsed) => prod::verify_all(parsed, &legacy_coins, &pq_coins, count),
    };
    let dump = |why: &str| {
        let mut out = format!("{why}\nedits {log:?}\ntx {}\n", hex(&bytes));
        for i in 0..count {
            out += &format!(
                "input {i} (id {}): reference {} (checks {}), production {:?}\n",
                tx.pq_inputs[i].id,
                reference[i].reason(),
                reference[i].signature_checks(),
                production[i]
            );
        }
        out
    };

    // The same verdict on every input.
    for i in 0..count {
        if production[i].accepted() != reference[i].accepted() {
            panic!(
                "{}",
                dump(&format!(
                    "verdict: input {i}: production and reference disagree"
                ))
            );
        }
        STATS.bump(if reference[i].accepted() { 1 } else { 2 });
    }

    if let Ok(parsed) = parsed {
        // The signer's digests, byte for byte, and the signer's verdict through them.
        match prod::signer_digests(parsed.into_data(), &legacy_coins, &pq_coins, count) {
            Err(e) if !tx.has_pq_signature_digest() && e == "NotSharedPqAuthorization" => {}
            Ok(_) if !tx.has_pq_signature_digest() => panic!(
                "{}",
                dump("signer digest: a shared spend with a legacy input has a digest")
            ),
            Err(e) => panic!(
                "{}",
                dump(&format!("signer digest refused a parsed transaction: {e}"))
            ),
            Ok(digests) => {
                for (i, digest) in digests.iter().enumerate() {
                    STATS.bump(3);
                    let expected = tx.pq_signature_digest(i);
                    if *digest != expected {
                        panic!(
                            "{}",
                            dump(&format!(
                                "digest: input {i}: production {}, reference {}",
                                hex(digest),
                                hex(&expected)
                            ))
                        );
                    }
                    if !matches!(production[i], prod::TxStage::Prepare(_)) {
                        // A shared authorization is the first input's script, which must
                        // also check a signature.
                        let shared = tx.shared();
                        let pq_input = &tx.pq_inputs[if shared { 0 } else { i }];
                        let verify = if shared {
                            prod::verify_shared_spend
                        } else {
                            prod::verify_spend
                        };
                        let signer = verify(
                            &pq_input.script,
                            pq_input.coin.commitment,
                            Some(*digest),
                            tx.lock_time,
                            pq_input.sequence,
                        );
                        let signer_accepts = matches!(signer, Ok(true));
                        if signer_accepts != production[i].accepted() {
                            panic!(
                                "{}",
                                dump(&format!(
                                    "signer and verifier disagree on input {i}: {signer:?}"
                                ))
                            );
                        }
                    }
                }
            }
        }
        if prod::signing_context() != rs::CONTEXT {
            panic!("signing context: production {:?}", prod::signing_context());
        }
    }

    // Nothing accepted for a transaction it was not signed for, and the reference's digest
    // follows exactly the bytes it commits to.
    for i in 0..count {
        let id = usize::from(tx.pq_inputs[i].id);
        let same = tx.committed_projection(i) == signed_projection[id];
        let digest = tx.pq_signature_digest(i);
        if same != (digest == signed_digests[id]) && tx.check_rules().is_ok() {
            panic!(
                "{}",
                dump(&format!(
                    "reference digest of input {i} does not follow its committed bytes"
                ))
            );
        }
        if production[i].accepted() && reference[i].signature_checks() > 0 {
            STATS.bump(4);
            STATS.bump(5);
            if !same {
                panic!(
                    "{}",
                    dump(&format!(
                        "replay: input {i} accepted after a committed byte changed since signing"
                    ))
                );
            }
        }
    }

    STATS.case_done();
}
