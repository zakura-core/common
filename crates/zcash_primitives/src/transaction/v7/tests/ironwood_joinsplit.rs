use alloc::{vec, vec::Vec};

use orchard::{
    Proof,
    bundle::opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::JoinSplitOutput,
};
use transparent::{
    address::Script,
    bundle::{Bundle, OutPoint, TxIn, TxOut},
    pq::ParameterSet,
};
use zcash_note_encryption::EphemeralKeyBytes;
use zcash_protocol::{
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};

use super::{
    super::{
        BundleData, BundleId, BundleRuleError, BundleType, BundleVariant, Envelope, Header,
        MAX_V7_EXPIRY_HEIGHT, PqParts, PqTxIn, PqTxOut, ValuePoolDelta,
        ironwood_joinsplit::{
            Authorization, Effects, EncryptedJoinSplit, Error, JoinSplit, JoinSplitKind,
            KeySwitchAuthorization, UnsignedTransparent, minimum_fee,
        },
        orchard_key_switch::OrchardSpend,
        pq_shielded::{Operation, transaction::read_joinsplit},
    },
    transaction::SpentOutputs,
};
use crate::transaction::Transaction;

pub(super) fn header() -> Header {
    Header {
        consensus_branch_id: BranchId::Nu9.into(),
        expiry_height: 123,
    }
}

fn nullifier(byte: u8) -> Nullifier {
    Nullifier::from_bytes(&[byte; 32]).unwrap()
}

/// A JoinSplit whose fields count up from `first`. It is no valid spend.
fn joinsplit(first: u8, inputs: u8, outputs: u8, value_balance: i64) -> JoinSplit {
    JoinSplit {
        nullifiers: (0..inputs).map(|i| nullifier(first + i)).collect(),
        value_balance: ZatBalance::const_from_i64(value_balance),
        outputs: (0..outputs)
            .map(|i| {
                JoinSplitOutput::from_parts(
                    ExtractedNoteCommitment::from_bytes(&[first + 20 + i; 32]).unwrap(),
                    EphemeralKeyBytes([first + 30 + i; 32]),
                    core::array::from_fn(|k| (k + usize::from(i)) as u8),
                    [first + 40 + i; 80],
                )
            })
            .collect(),
    }
}

fn payloads(count: u8) -> Vec<OpaquePayload> {
    (0..count)
        .map(|i| OpaquePayload::from_bytes(vec![50 + i; OPAQUE_PAYLOAD_LEN]).unwrap())
        .collect()
}

fn effects(kind: JoinSplitKind, joinsplits: Vec<JoinSplit>) -> Result<Effects, Error> {
    let outputs = joinsplits.iter().map(|js| js.outputs.len() as u8).sum();
    let fee = Zatoshis::const_from_u64(800);
    let mut payloads = payloads(outputs).into_iter();
    let encrypted = joinsplits
        .into_iter()
        .map(|js| {
            let associated = payloads.by_ref().take(js.outputs.len()).collect();
            EncryptedJoinSplit::new(js, associated)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Effects::new(header(), fee, kind, encrypted)
}

fn proof(bytes: &[u8]) -> Proof {
    Proof::new(bytes.to_vec())
}

pub(super) fn payment() -> Transaction {
    effects(JoinSplitKind::Payment, vec![joinsplit(1, 2, 2, 800)])
        .unwrap()
        .authorize(Authorization {
            anchor: [7; 32],
            proofs: vec![proof(&[1, 2, 3])],
            key_switch: None,
        })
        .unwrap()
}

fn script(byte: u8) -> Script {
    Script(zcash_script::script::Code(vec![byte]))
}

/// A legacy coin worth 1000 and a post-quantum one worth 2000, with the key hash
/// `commitment`.
fn coins(commitment: [u8; 32]) -> (TxOut, PqTxOut) {
    let value = Zatoshis::const_from_u64;
    (
        TxOut::new(value(1000), script(0x51)),
        PqTxOut::new(value(2000), ParameterSet::Bonsai, commitment),
    )
}

/// A bundle that spends both `coins`, if there are any, and pays `paid` to a new coin of each
/// kind, unless it is 0.
fn transparent(coins: Option<&(TxOut, PqTxOut)>, paid: u64) -> UnsignedTransparent {
    let paid = Zatoshis::const_from_u64(paid);
    let pays = usize::from(paid != Zatoshis::ZERO);
    let bundle = Bundle {
        vin: (coins.iter())
            .map(|_| TxIn::from_parts(OutPoint::new([7; 32], 1), Script::default(), 5))
            .collect(),
        vout: vec![TxOut::new(paid, script(0x52)); pays],
        authorization: SpentOutputs {
            reads: Default::default(),
            amounts: coins.iter().map(|(coin, _)| coin.value()).collect(),
            script_pubkeys: (coins.iter())
                .map(|(coin, _)| coin.script_pubkey().clone())
                .collect(),
        },
    };
    let pq = PqParts::from_parts(
        (coins.iter())
            .map(|_| PqTxIn::from_parts(OutPoint::new([7; 32], 2), Script::default(), 6))
            .collect(),
        vec![PqTxOut::new(paid, ParameterSet::Bonsai, [3; 32]); pays],
    );
    let pq_coins: Vec<_> = coins.iter().map(|(_, coin)| *coin).collect();
    UnsignedTransparent::new(Some(bundle), Some(pq), &pq_coins).unwrap()
}

fn orchard_spend(value: u64) -> OrchardSpend {
    OrchardSpend {
        nullifiers: core::array::from_fn(|i| nullifier(5 + i as u8)),
        value_balance: Zatoshis::const_from_u64(value),
    }
}

/// Two JoinSplits beside one Orchard spend of `value`.
fn key_switch(value: u32) -> (Effects, Authorization) {
    let kind = JoinSplitKind::KeySwitch {
        commitment: [9; 64],
        orchard: vec![orchard_spend(value.into())],
    };
    let joinsplits = vec![
        joinsplit(1, 10, 2, -4000),
        joinsplit(11, 10, 2, 4800 - i64::from(value)),
    ];
    let authorization = Authorization {
        anchor: [7; 32],
        proofs: vec![proof(&[1, 2, 3]), proof(&[4])],
        key_switch: Some(KeySwitchAuthorization {
            proof: vec![5, 6],
            orchard: Some(([8; 32], vec![proof(&[7, 8])])),
        }),
    };
    (effects(kind, joinsplits).unwrap(), authorization)
}

/// Two JoinSplits that take value from one Orchard spend.
pub(super) fn signed_key_switch() -> Transaction {
    let (effects, authorization) = key_switch(5000);
    effects.authorize(authorization).unwrap()
}

#[test]
fn a_key_switch_reports_the_value_leaving_each_pool() {
    let tx = sent(&signed_key_switch());
    let view = tx.v7_transparent().unwrap();
    assert!(view.inputs.is_empty() && view.outputs.is_empty());
    assert!(view.pq_inputs.is_empty() && view.pq_outputs.is_empty());
    assert_eq!(i64::from(tx.orchard_value_balance()), 5000);
    assert_eq!(i64::from(tx.ironwood_value_balance()), -4200);
}

fn encode(tx: &Transaction) -> Vec<u8> {
    let mut bytes = vec![];
    tx.write(&mut bytes).unwrap();
    bytes
}

/// `tx` as a node reads it, which must be the same transaction. Only the reader that opts in
/// to PQ shielded bundles reads it, and only on NU9.
pub(super) fn sent(tx: &Transaction) -> Transaction {
    let mut bytes = encode(tx);
    let envelope = Envelope::read(&bytes[..]).unwrap();
    assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
    let auth_digest = envelope.auth_digest(|_| None).unwrap();
    assert_eq!(auth_digest, tx.auth_commitment());
    let read = Transaction::from_v7_envelope_with_pq_shielded(envelope).unwrap();
    assert_eq!(read.txid(), tx.txid());
    assert_eq!(read.auth_commitment(), auth_digest);
    assert_eq!(encode(&read), bytes);
    read.check_v7_transaction_rules().unwrap();

    for branch in [BranchId::Nu9, BranchId::Nu8] {
        bytes[8..12].copy_from_slice(&u32::from(branch).to_le_bytes());
        let error = Transaction::read(&bytes[..], branch).unwrap_err();
        assert_eq!(
            alloc::format!("{error}"),
            "PQ shielded bundles require explicit opt-in"
        );
    }
    let other = Envelope::read(&bytes[..]).unwrap();
    assert!(Transaction::from_v7_envelope_with_pq_shielded(other).is_err());
    read
}

type Parts = (
    Header,
    Vec<ValuePoolDelta>,
    Vec<BundleData>,
    Vec<BundleData>,
);
pub(super) type Edit = fn(&mut Parts);

/// The envelope of `tx` after a change that the envelope's own rules still allow.
pub(super) fn edited(tx: &Transaction, edit: Edit) -> Envelope {
    let mut parts = Envelope::read(&encode(tx)[..]).unwrap().into_parts();
    edit(&mut parts);
    let (header, deltas, effects, auth) = parts;
    Envelope::new(header, deltas, effects, auth).unwrap()
}

fn hash(bytes: &[u8]) -> blake2b_simd::Hash {
    blake2b_simd::Params::new().hash_length(32).hash(bytes)
}

// Encoded and hashed separately with Python's struct and hashlib.blake2b, for a branch that
// only the envelope takes. The proof bytes exercise framing only.
#[test]
fn independent_vectors() {
    for (tx, bytes, txid, auth_digest, sighash) in [
        (
            payment(),
            "6b4090aa094dc2ac43607620750f6d732324d71c61a9f6bb39d31557c38ee837",
            "ec1b613217e0ee9083161f3814e82ce4c3aefb0802877c9706a63d805913df57",
            "8284bd59449557dc54dc87e7bedf09afb3512c4c75f5bd13060a527b917e50ff",
            "ca167096a347e5a090d31d55f377934a0a0e8f77a392e352ef5ba0684c0dc607",
        ),
        (
            signed_key_switch(),
            "723f604787f88a3dd47655c5c394337a42ab39c43ba261c219214b6d87e1c8dd",
            "54e524c2416e3cd43d5c2e482c20048365b51d5c62377e39a0d9f32bbce601c8",
            "6135546a9b672e478ca1b7763ddad5c138748cbfc92ecb58b19b7c887fd043d9",
            "f4926a22ad30f9f12836509d14d14e353495487cd56e060fba736f8130719433",
        ),
    ] {
        let mut encoded = encode(&tx);
        encoded[8..12].copy_from_slice(&0x11223344u32.to_le_bytes());
        assert_eq!(hash(&encoded).to_hex().as_str(), bytes);
        let envelope = Envelope::read(&encoded[..]).unwrap();
        let id = envelope.txid(|_| None).unwrap();
        assert_eq!(hex::encode(id.as_ref()), txid);
        let auth = envelope.auth_digest(|_| None).unwrap();
        assert_eq!(hex::encode(auth.as_bytes()), auth_digest);
        #[cfg(feature = "pq-shielded-verification")]
        assert_eq!(
            hex::encode(crate::transaction::sighash_v7::pq_shielded_digest(
                BundleId::IRONWOOD_JOINSPLIT,
                id,
                &Default::default(),
            )),
            sighash
        );
        let _ = sighash;
    }
}

/// A payment can spend transparent coins, make them, or both.
#[test]
fn transparent_bundles() {
    let coins = coins([2; 32]);
    let proofs = || Authorization {
        anchor: [7; 32],
        proofs: vec![proof(&[1, 2, 3])],
        key_switch: None,
    };
    let pay = |value_balance, transparent| {
        let joinsplit = joinsplit(1, 2, 2, value_balance);
        let encrypted = vec![EncryptedJoinSplit::new(joinsplit, payloads(2)).unwrap()];
        let fee = Zatoshis::const_from_u64(800);
        Effects::with_transparent(header(), fee, encrypted, transparent)
    };
    let scripts = [script(0x61), script(0x62)];
    for (coins, paid, value_balance) in [
        (Some(&coins), 0, 800 - 3000),
        (None, 500, 800 + 1000),
        (Some(&coins), 500, 800 - 3000 + 1000),
    ] {
        let bundle = transparent(coins, paid);
        let balance = bundle.value_balance();
        assert_eq!(i64::from(balance), 800 - value_balance);
        let lengths = &[1][..usize::from(coins.is_some())];
        let estimate = bundle.payment_fee_inputs(1, 0, lengths, lengths).unwrap();
        let effects = pay(value_balance, bundle).unwrap();
        let id = effects.txid();
        let scripts = scripts[..2 * usize::from(coins.is_some())].to_vec();
        let tx = effects
            .clone()
            .authorize_with_transparent(proofs(), scripts.clone())
            .unwrap();
        let tx = sent(&tx);
        assert_eq!(tx.txid(), id);
        let signed = tx.pq_shielded().unwrap().fee_inputs().unwrap();
        assert_eq!(signed, estimate);
        // The two short inputs share one action. The 52 output bytes cost two.
        let actions = if paid == 0 { 161 } else { 162 };
        assert_eq!(signed.logical_actions(), Some(actions));
        assert_eq!(
            signed.minimum_fee().unwrap().into_u64(),
            u64::from(actions) * 400
        );
        let delta = tx.v7_fields().unwrap().value_deltas.transparent;
        assert_eq!(delta, balance);
        assert_eq!(i64::from(tx.ironwood_value_balance()), value_balance);
        assert_eq!(tx.orchard_value_balance(), ZatBalance::zero());
        let view = tx.v7_transparent().unwrap();
        assert_eq!(view.lock_time, 0);
        assert_eq!(view.outputs.len(), usize::from(paid > 0));
        assert_eq!(view.pq_outputs.len(), usize::from(paid > 0));
        assert_eq!(
            view.pq_sighash_variant,
            tx.pq_parts().unwrap().sighash_variant()
        );
        let read: Vec<_> = view
            .inputs
            .iter()
            .map(TxIn::script_sig)
            .chain(view.pq_inputs.iter().map(PqTxIn::script_sig))
            .cloned()
            .collect();
        assert_eq!(read, scripts);

        #[cfg(feature = "std")]
        {
            use super::super::pq_shielded::PreparedPayment;
            use alloc::sync::Arc;
            let tx = Arc::new(tx);
            let legacy = coins.map_or(&[][..], |c| core::slice::from_ref(&c.0));
            let pq = coins.map_or(&[][..], |c| core::slice::from_ref(&c.1));
            let prepared = PreparedPayment::new(tx.clone(), legacy, pq).unwrap();
            assert!(core::ptr::eq(prepared.transaction(), tx.as_ref()));
            assert_eq!(prepared.pq_inputs().is_some(), coins.is_some());
            #[cfg(feature = "pq-shielded-verification")]
            assert_eq!(prepared.sighash(), effects.sighash());
            if coins.is_some() {
                assert!(PreparedPayment::new(tx.clone(), legacy, &[]).is_none());
                assert!(PreparedPayment::new(tx.clone(), &[], pq).is_none());
                let wrong = TxOut::new(Zatoshis::ZERO, script(0x51));
                assert!(PreparedPayment::new(tx, &[wrong], pq).is_none());
            }
        }

        // Each input has one script.
        let extra = [scripts, vec![script(0x63)]].concat();
        let error = effects.authorize_with_transparent(proofs(), extra);
        assert!(matches!(error, Err(Error::TransparentInputs)));
    }

    // The value must add up, and only a payment can have the bundle.
    let error = pay(800, transparent(None, 500));
    assert!(matches!(error, Err(Error::Balance)));
    let paid = pay(1800, transparent(None, 500))
        .unwrap()
        .authorize(proofs())
        .unwrap();
    let (_, paid_deltas, paid_effects, _) =
        Envelope::read(&encode(&paid)[..]).unwrap().into_parts();
    let (header, mut deltas, mut effects, auth) = Envelope::read(&encode(&signed_key_switch())[..])
        .unwrap()
        .into_parts();
    deltas.insert(0, paid_deltas[0]);
    effects.insert(0, paid_effects[0].clone());
    let envelope = Envelope::new(header, deltas, effects, auth).unwrap();
    assert!(matches!(read_joinsplit(&envelope), Err(Error::Bundles)));
}

/// JoinSplits whose value cancels out appear in no output, so a vault signer's policy sees
/// them only as shielded activity.
#[cfg(feature = "pczt")]
#[test]
fn a_vault_signer_sees_joinsplits_as_shielded_activity() {
    use super::transaction::Verifying;
    use crate::transaction::pq::pczt;
    use zcash_protocol::ShieldedPool;

    let coin = PqTxOut::new(Zatoshis::const_from_u64(800), ParameterSet::Bonsai, [2; 32]);
    let input = PqTxIn::from_parts(OutPoint::new([7; 32], 2), Script::default(), 6);
    let pq = PqParts::<SpentOutputs>::from_parts(vec![input], vec![]);
    let bundle = UnsignedTransparent::new(None, Some(pq), &[coin]).unwrap();
    let encrypted = vec![EncryptedJoinSplit::new(joinsplit(1, 2, 2, 0), payloads(2)).unwrap()];
    let authorization = Authorization {
        anchor: [7; 32],
        proofs: vec![proof(&[1, 2, 3])],
        key_switch: None,
    };
    let tx = Effects::with_transparent(header(), coin.value(), encrypted, bundle)
        .unwrap()
        .authorize_with_transparent(authorization, vec![Script::default()])
        .unwrap()
        .into_data()
        .map_bundles::<Verifying>(
            |_| None,
            |_| None,
            |_| None,
            |pq| pq.map(|pq| pq.map_script_sigs(|script| script)),
        );

    let input = pczt::Input::parse(
        [7; 32],
        2,
        Some(6),
        None,
        None,
        None,
        coin.value().into_u64(),
        coin.format(),
        coin.scheme(),
        *coin.commitment(),
        None,
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap();
    let mut section = pczt::Bundle::parse(vec![input], vec![]).unwrap();
    let signer = section
        .prepare_signing::<_, core::convert::Infallible>(&tx)
        .unwrap();
    let summary = signer.payment_summary();
    assert!(summary.outputs().is_empty());
    assert_eq!(summary.shielded_activity(), &[ShieldedPool::Ironwood]);
}

#[test]
fn payment_quotes_round_all_inputs_together_and_count_both_proof_sizes() {
    let bundle = transparent(Some(&coins([2; 32])), 0);
    let quote = |legacy, pq| {
        bundle
            .payment_fee_inputs(1, 1, legacy, pq)?
            .logical_actions()
    };
    // The legacy input weighs 5 * 44 bytes and the PQ input 45 + 535 bytes.
    assert_eq!(quote(&[1], &[535]), Some(361));
    assert_eq!(quote(&[1], &[536]), Some(362));
    assert_eq!(quote(&[], &[535]), None);
    assert_eq!(quote(&[1], &[535, 0]), None);
    assert_eq!(quote(&[1], &[usize::MAX]), None);
    assert!(bundle.payment_fee_inputs(0, 0, &[1], &[535]).is_none());
    assert!(
        bundle
            .payment_fee_inputs(usize::MAX, 1, &[1], &[535])
            .is_none()
    );
}

#[test]
fn shared_vault_inputs_use_one_signature_and_credit_net_removals() {
    use super::super::PqSighashVariant;
    let coin = coins([2; 32]).1;
    let quote = |outputs, lengths: &[usize]| {
        let inputs = (0..2)
            .map(|i| PqTxIn::from_parts(OutPoint::new([7; 32], i), Script::default(), 5))
            .collect();
        let pq = PqParts::<SpentOutputs>::from_parts(inputs, vec![coin; outputs])
            .with_sighash_variant(PqSighashVariant::Shared);
        UnsignedTransparent::new(None, Some(pq), &[coin; 2])
            .unwrap()
            .payment_fee_inputs(1, 0, &[], lengths)?
            .logical_actions()
    };
    // The first input weighs 1340 + 45, and the later one 5 * 43. Removing both
    // coins halves the resulting 1600 bytes. One output reduces that credit to 25%.
    assert_eq!(quote(0, &[1340, 0]), Some(161));
    assert_eq!(quote(0, &[1341, 0]), Some(162));
    assert_eq!(quote(1, &[1340, 0]), Some(162));
    assert_eq!(quote(0, &[1340, 1]), None);
    assert_eq!(quote(0, &[0, 0]), None);
}

/// The identifier and the digest under the proofs, hashed separately with Python's
/// hashlib.blake2b.
#[cfg(feature = "pq-shielded-verification")]
#[test]
fn proofs_commit_to_the_spent_coins() {
    let fee = Zatoshis::const_from_u64(800);
    let effects = |commitment| {
        let joinsplit = joinsplit(1, 2, 2, -1200);
        let encrypted = vec![EncryptedJoinSplit::new(joinsplit, payloads(2)).unwrap()];
        let transparent = transparent(Some(&coins(commitment)), 500);
        Effects::with_transparent(header(), fee, encrypted, transparent).unwrap()
    };
    let vault = effects([2; 32]);
    assert_eq!(
        hex::encode(vault.txid().as_ref()),
        "dc7a099d16486a18c55a06419f1cc91886fd4df5a62ee43fb05cde2b7c4e3b83"
    );
    assert_eq!(
        hex::encode(vault.sighash()),
        "eec605b3244061efe54690af4e7d4efdc1b14a75843f1b960577a9baa8f6bfb0"
    );
    // The identifier has the outpoint of the coin that an input spends, not the coin.
    let other = effects([3; 32]);
    assert_eq!(other.txid(), vault.txid());
    assert_ne!(other.sighash(), vault.sighash());
}

#[test]
fn payments_and_key_switches_use_variant_one() {
    // Replace one identifier in all three maps without changing the payloads.
    fn retire(envelope: Envelope, pool: BundleType) -> Envelope {
        let current = BundleId::new(pool, BundleVariant::V1);
        let retired = BundleId::new(pool, BundleVariant::V4);
        assert!(retired.registration().is_none());
        let (header, mut deltas, mut effects, mut auth) = envelope.into_parts();
        for map in [&mut effects, &mut auth] {
            let entry = map.iter_mut().find(|b| b.bundle == current).unwrap();
            entry.bundle = retired;
        }
        let delta = deltas.iter_mut().find(|d| d.bundle == current).unwrap();
        delta.bundle = retired;
        Envelope::new(header, deltas, effects, auth).unwrap()
    }

    for (tx, pool, previous, error) in [
        (
            payment(),
            BundleType::IRONWOOD,
            "8ef6af751e5743ceff8de593d079442fd77c3b4b5d7a2dbbd4b0b03139a4bb76",
            "the v7 bundle is not registered",
        ),
        (
            signed_key_switch(),
            BundleType::ORCHARD,
            "9f63ee4817b7e864317e9d4af76c1d50f70e0c825573b2c07d7dd76bb005ef67",
            "unexpected bundles",
        ),
        (
            signed_key_switch(),
            BundleType::IRONWOOD,
            "04afcb1d2c803ec10f4a181eef6ad1f0dedbee2f31d4e238ad3ef12b597dbcb9",
            "PQ shielded bundles require explicit opt-in",
        ),
    ] {
        let mut bytes = encode(&tx);
        let retired = retire(Envelope::read(&bytes[..]).unwrap(), pool);
        let rejected = Transaction::from_v7_envelope_with_pq_shielded(retired);
        assert_eq!(alloc::format!("{}", rejected.unwrap_err()), error);

        // Reproduce the historical wire hashes on the branch used by independent_vectors.
        // When Ironwood still used variant four, Orchard did too.
        bytes[8..12].copy_from_slice(&0x11223344u32.to_le_bytes());
        let mut historical = retire(Envelope::read(&bytes[..]).unwrap(), pool);
        if pool == BundleType::IRONWOOD && tx.orchard_key_switch().is_some() {
            historical = retire(historical, BundleType::ORCHARD);
        }
        // Variant four used 1,600-byte payloads. Restore that width only for replay.
        let (header, deltas, mut effects, auth) = historical.into_parts();
        let ironwood = &mut effects.last_mut().unwrap().data;
        let count = tx.ironwood_joinsplits().unwrap().payloads().len();
        let payloads = ironwood.split_off(ironwood.len() - count * OPAQUE_PAYLOAD_LEN);
        for payload in payloads.as_chunks::<OPAQUE_PAYLOAD_LEN>().0 {
            ironwood.extend_from_slice(&payload[..1_600]);
        }
        let historical = Envelope::new(header, deltas, effects, auth).unwrap();
        let mut old = vec![];
        historical.write(&mut old).unwrap();
        assert_eq!(
            old.len(),
            bytes.len() - count * (OPAQUE_PAYLOAD_LEN - 1_600)
        );
        assert_eq!(hash(&old).to_hex().as_str(), previous);
    }
}

// A scanner receives the nullifiers and compact outputs. The remaining hashes were
// calculated independently with Python's hashlib from the payment above.
#[test]
fn compact_scan_and_three_supplied_hashes_recover_the_payment_digest() {
    let tx = payment();
    let bundle = tx.ironwood_joinsplits().unwrap();
    let payment = &bundle.joinsplits()[0];
    let hasher = |domain: &[u8; 16]| {
        blake2b_simd::Params::new()
            .hash_length(32)
            .personal(domain)
            .to_state()
    };
    let mut compact = hasher(b"ZTxIdIrnJSplCHsh");
    for nf in &payment.nullifiers {
        compact.update(&nf.to_bytes());
    }
    for output in &payment.outputs {
        compact.update(&output.cmx().to_bytes());
        compact.update(&output.ephemeral_key().0);
        compact.update(&output.enc_ciphertext()[..52]);
    }
    let memos =
        hex::decode("4c4d98d0541e602824a4a5346727f76b4eeeac10badfaf157310302b67d39b5d").unwrap();
    let rest =
        hex::decode("b17c677acc26bd44f0ef5525bc4844764f78e93e650747e6b8d41f9305b81bee").unwrap();
    let payloads =
        hex::decode("6ff64d95b270f7057bc9e0369549e0ac39e3eebbab865710f5e69208bf6459b2").unwrap();
    let mut root = hasher(b"ZTxIdIrnJSpl_Hsh");
    root.update(compact.finalize().as_bytes());
    root.update(&memos);
    root.update(&rest);
    root.update(&[1]); // Payment tag.
    root.update(&payloads);
    assert_eq!(root.finalize(), bundle.effects_digest());
}

#[test]
fn payload_order_is_bound_even_when_compact_fields_are_unchanged() {
    let tx = payment();
    let reordered = edited(&tx, |(_, _, effects, _)| {
        let bytes = &mut effects[0].data;
        let start = bytes.len() - 2 * OPAQUE_PAYLOAD_LEN;
        bytes[start..].rotate_left(OPAQUE_PAYLOAD_LEN);
    });
    assert_ne!(reordered.txid(|_| None).unwrap(), tx.txid());
    assert_eq!(
        reordered.auth_digest(|_| None).unwrap(),
        tx.auth_commitment()
    );
}

#[test]
fn pq_shielded_distinguishes_switches_without_orchard_from_payments() {
    let ordinary = Envelope::read(&include_bytes!("nu8/ironwood.bin")[..]).unwrap();
    assert!(
        Transaction::from_v7_envelope_with_pq_shielded(ordinary)
            .unwrap()
            .pq_shielded()
            .is_none()
    );
    assert!(matches!(
        sent(&payment()).pq_shielded(),
        Some(Operation::Payment { .. })
    ));
    let switch = effects(
        JoinSplitKind::KeySwitch {
            commitment: [9; 64],
            orchard: vec![],
        },
        vec![joinsplit(1, 10, 2, 800)],
    )
    .unwrap()
    .authorize(Authorization {
        anchor: [7; 32],
        proofs: vec![proof(&[1])],
        key_switch: Some(KeySwitchAuthorization {
            proof: vec![2],
            orchard: None,
        }),
    })
    .unwrap();
    assert!(matches!(
        sent(&switch).pq_shielded(),
        Some(Operation::KeySwitch { orchard: None, .. })
    ));
}

#[test]
fn output_positions_restart_but_payloads_continue_across_joinsplits() {
    let tx = sent(&signed_key_switch());
    let bundle = tx.ironwood_joinsplits().unwrap();
    let spent: Vec<_> = bundle.nullifiers().copied().collect();
    assert_eq!(spent, (1..=20).map(nullifier).collect::<Vec<_>>());
    let outputs: Vec<_> = bundle.outputs().collect();
    assert_eq!(outputs.len(), 4);
    for (position, input) in [0, 1, 10, 11].into_iter().enumerate() {
        let item = outputs[position];
        assert_eq!(item.rho.to_bytes(), spent[input].to_bytes());
        assert_eq!(
            item.output,
            &bundle.joinsplits()[position / 2].outputs[position % 2]
        );
        assert_eq!(item.payload, &payloads(4)[position]);
    }
}

#[test]
fn typed_round_trips() {
    let payment = sent(&payment());
    let joinsplits = payment.ironwood_joinsplits().unwrap();
    assert!(joinsplits.commitment().is_none() && payment.orchard_key_switch().is_none());
    assert_eq!(joinsplits.joinsplits(), [joinsplit(1, 2, 2, 800)]);
    let inline = payment.ironwood_opaque_payloads();
    assert!(inline.eq(payloads(2).iter().map(|payload| payload.as_bytes())));

    // Orchard spends that are worth nothing have no value pool delta, but keep their bundle.
    for (value, deltas) in [(5000, 3), (0, 2)] {
        let (effects, authorization) = key_switch(value);
        let id = effects.txid();
        let tx = sent(&effects.authorize(authorization).unwrap());
        assert_eq!(tx.txid(), id);
        assert_eq!(tx.value_pool_deltas().unwrap().len(), deltas);
        assert_eq!(
            tx.ironwood_joinsplits().unwrap().commitment(),
            Some(&[9; 64])
        );
        assert!(matches!(
            tx.pq_shielded(),
            Some(Operation::KeySwitch {
                orchard: Some(_),
                ..
            })
        ));
        let spends = tx.orchard_key_switch().unwrap().spends();
        assert_eq!(spends, [orchard_spend(value.into())]);
    }
}

/// Bundle mapping can put an ordinary Sapling or Orchard bundle beside a payment. Every
/// occupied slot is still digested, and the mixture cannot become a transaction.
#[test]
fn mapped_bundles_are_digested_but_cannot_be_frozen_with_a_payment() {
    use crate::transaction::txid::{BlockTxCommitmentDigester, TxIdDigester};

    let bytes = hex::decode(super::vectors::TEST_VECTORS[0].tx).unwrap();
    let ordinary =
        Transaction::from_v7_envelope_with_pq_shielded(Envelope::read(&bytes[..]).unwrap())
            .unwrap();
    let standard = ordinary.digest(TxIdDigester);
    assert!(standard.sapling_digest.is_some() && standard.orchard_digest.is_some());

    let payment = payment();
    let alone = payment.digest(TxIdDigester);
    for sapling in [true, false] {
        let mixed = payment
            .clone()
            .into_data()
            .map_bundles::<crate::transaction::Authorized>(
                |_| None,
                |_| ordinary.sapling_bundle().filter(|_| sapling).cloned(),
                |_| ordinary.orchard_bundle().filter(|_| !sapling).cloned(),
                |_| None,
            );
        let parts = mixed.digest(TxIdDigester);
        assert_eq!(
            parts.sapling_digest,
            standard.sapling_digest.filter(|_| sapling)
        );
        assert_eq!(
            parts.orchard_digest,
            standard.orchard_digest.filter(|_| !sapling)
        );
        assert_eq!(parts.ironwood_digest, alone.ironwood_digest);
        assert_ne!(
            mixed.digest(BlockTxCommitmentDigester),
            payment.auth_commitment()
        );
        let error = mixed.freeze().unwrap_err();
        assert_eq!(
            error
                .get_ref()
                .and_then(|e| e.downcast_ref::<BundleRuleError>()),
            Some(&BundleRuleError::MixedPqShielded)
        );
    }
}

#[test]
fn pq_shielded_quotes_match_the_signed_operation() {
    use super::super::pq_shielded::FeeInputs::{KeySwitch, Payment};
    let quoted = |tx: Transaction| sent(&tx).pq_shielded().unwrap().fee_inputs().unwrap();
    assert_eq!(quoted(payment()), Payment { two: 1, five: 0 });
    assert_eq!(
        quoted(signed_key_switch()),
        KeySwitch {
            joinsplits: 2,
            orchard_spends: 1
        }
    );
    let mixed = effects(
        JoinSplitKind::Payment,
        vec![joinsplit(1, 2, 2, 400), joinsplit(3, 5, 5, 400)],
    )
    .unwrap()
    .authorize(Authorization {
        anchor: [7; 32],
        proofs: vec![proof(&[1]), proof(&[2])],
        key_switch: None,
    })
    .unwrap();
    let bundle = mixed.ironwood_joinsplits().unwrap();
    assert!(
        bundle
            .outputs()
            .map(|item| item.rho.to_bytes())
            .eq((1..=7).map(|i| nullifier(i).to_bytes()))
    );
    assert!(
        bundle
            .outputs()
            .map(|item| item.payload)
            .eq(payloads(7).iter())
    );
    let inputs = quoted(mixed);
    assert_eq!(inputs, Payment { two: 1, five: 1 });
    assert_eq!(inputs.logical_actions(), Some(360));
    assert_eq!(inputs.minimum_fee(), minimum_fee(&[2, 5], 0));
    for invalid in [
        Payment { two: 0, five: 0 },
        KeySwitch {
            joinsplits: 0,
            orchard_spends: 1,
        },
        Payment {
            two: usize::MAX,
            five: 0,
        },
        KeySwitch {
            joinsplits: 1,
            orchard_spends: usize::MAX,
        },
        Payment {
            two: (u32::MAX / 160) as usize,
            five: 1,
        },
    ] {
        assert_eq!(invalid.logical_actions(), None);
        assert_eq!(invalid.minimum_fee(), None);
    }
}

#[test]
fn fees() {
    let fee = |joinsplits: &[usize], orchard| minimum_fee(joinsplits, orchard).map(u64::from);
    assert_eq!(fee(&[2], 0), Some(64_000));
    assert_eq!(fee(&[5], 0), Some(80_000));
    assert_eq!(fee(&[10], 1), Some(188_000));
    assert_eq!(fee(&[5, 5], 0), Some(160_000));
    assert_eq!(fee(&[10], 0), Some(120_000));
    assert_eq!(fee(&[10, 10], 1), Some(260_000));
    // Sizes that no transaction has together.
    for (joinsplits, orchard) in [
        (&[][..], 0),
        (&[3], 0),
        (&[2, 10], 0),
        (&[10, 2], 0),
        (&[2], 1),
    ] {
        assert_eq!(fee(joinsplits, orchard), None);
    }
}

#[test]
fn encrypted_joinsplits_check_each_payload_count_before_combining() {
    // One missing and one extra would cancel out in a bundle-wide count.
    for count in [1, 3] {
        assert!(matches!(
            EncryptedJoinSplit::new(joinsplit(1, 2, 2, 800), payloads(count)),
            Err(Error::Size)
        ));
    }
    assert!(matches!(
        EncryptedJoinSplit::new(joinsplit(1, 5, 2, 800), payloads(2)),
        Err(Error::Size)
    ));
}

#[test]
fn malformed_effects() {
    let key_switch = |orchard| JoinSplitKind::KeySwitch {
        commitment: [9; 64],
        orchard,
    };
    let size = |kind, joinsplits| matches!(effects(kind, joinsplits), Err(Error::Size));
    assert!(size(JoinSplitKind::Payment, vec![]));
    assert!(size(JoinSplitKind::Payment, vec![joinsplit(1, 10, 2, 800)]));
    assert!(size(key_switch(vec![]), vec![joinsplit(1, 2, 2, 800)]));

    // A nullifier may repeat only across the pools.
    let repeated = vec![joinsplit(1, 2, 2, 400), joinsplit(2, 2, 2, 400)];
    let error = effects(JoinSplitKind::Payment, repeated);
    assert!(matches!(error, Err(Error::DuplicateNullifier)));
    let spends = vec![orchard_spend(5000), orchard_spend(5000)];
    let error = effects(key_switch(spends), vec![joinsplit(1, 10, 2, -9200)]);
    assert!(matches!(error, Err(Error::DuplicateNullifier)));

    let error = effects(JoinSplitKind::Payment, vec![joinsplit(1, 2, 2, 801)]);
    assert!(matches!(error, Err(Error::Balance)));

    let other = Header {
        consensus_branch_id: BranchId::Nu8.into(),
        ..header()
    };
    let fee = Zatoshis::const_from_u64(800);
    let encrypted = || vec![EncryptedJoinSplit::new(joinsplit(1, 2, 2, 800), payloads(2)).unwrap()];
    let error = Effects::new(other, fee, JoinSplitKind::Payment, encrypted());
    assert!(matches!(error, Err(Error::Branch)));

    let last = Header {
        expiry_height: MAX_V7_EXPIRY_HEIGHT,
        ..header()
    };
    assert!(Effects::new(last, fee, JoinSplitKind::Payment, encrypted()).is_ok());
    let late = Header {
        expiry_height: MAX_V7_EXPIRY_HEIGHT + 1,
        ..header()
    };
    let error = Effects::new(late, fee, JoinSplitKind::Payment, encrypted());
    assert!(matches!(error, Err(Error::Expiry)));
}

#[test]
fn authorization_size_includes_anchor_and_proof_length() {
    use zcash_protocol::encoding::MAX_COMPACT_SIZE;

    // A proof this large has a five-byte CompactSize prefix.
    let limit = MAX_COMPACT_SIZE as usize - 32 - 5;
    let authorize = |len| {
        effects(JoinSplitKind::Payment, vec![joinsplit(1, 2, 2, 800)])
            .unwrap()
            .authorize(Authorization {
                anchor: [7; 32],
                proofs: vec![Proof::new(vec![0; len])],
                key_switch: None,
            })
    };
    assert!(authorize(limit).is_ok());
    assert!(matches!(authorize(limit + 1), Err(Error::Encoding(_))));

    let (effects, mut auth) = key_switch(5000);
    auth.key_switch.as_mut().unwrap().orchard =
        Some(([8; 32], vec![Proof::new(vec![0; limit + 1])]));
    assert!(matches!(effects.authorize(auth), Err(Error::Encoding(_))));
}

#[test]
fn malformed_proofs() {
    let rejects = |edit: fn(&mut Authorization)| {
        let (effects, mut changed) = key_switch(5000);
        edit(&mut changed);
        matches!(effects.authorize(changed), Err(Error::Proofs))
    };
    assert!(rejects(|auth| auth.proofs.truncate(1)));
    assert!(rejects(|auth| auth.proofs[1] = proof(&[])));
    assert!(rejects(|auth| auth.key_switch = None));
    assert!(rejects(
        |auth| auth.key_switch.as_mut().unwrap().orchard = None
    ));
}

#[test]
fn malformed_envelopes() {
    let parse = |tx: Transaction, edit: Edit| {
        let envelope = edited(&tx, edit);
        let parsed = read_joinsplit(&envelope);
        let typed = Transaction::from_v7_envelope_with_pq_shielded(envelope);
        assert_eq!(typed.is_ok(), parsed.is_ok());
        parsed
    };
    assert!(parse(signed_key_switch(), |_| ()).is_ok());
    // Trailing bytes, in each payload.
    for edit in [
        (|(_, _, effects, _)| effects[0].data.push(0)) as Edit,
        |(_, _, effects, _)| effects[1].data.push(0),
        |(_, _, _, auth)| auth[0].data.push(0),
        |(_, _, _, auth)| auth[1].data.push(0),
    ] {
        let error = parse(signed_key_switch(), edit);
        assert!(matches!(error, Err(Error::Encoding(_))));
    }
    // The tag byte follows the two JoinSplits of the key switch.
    const TAG: usize = 1 + 2 * (2 + 10 * 32 + 8 + 2 * 724);
    // A payment can't spend Orchard notes.
    let edit: Edit = |(_, _, effects, _)| {
        assert_eq!(core::mem::replace(&mut effects[1].data[TAG], 1), 3);
    };
    assert!(parse(signed_key_switch(), edit).is_err());
    // Nor can a payment that is well formed by itself carry the Orchard spends of a key
    // switch beside it. No proof of a payment covers them.
    let edit: Edit = |(_, deltas, effects, auth)| {
        let switch = Envelope::read(&encode(&signed_key_switch())[..]).unwrap();
        let (_, switch_deltas, switch_effects, switch_auth) = switch.into_parts();
        *deltas = switch_deltas;
        effects.insert(0, switch_effects[0].clone());
        auth.insert(0, switch_auth[0].clone());
    };
    assert!(matches!(parse(payment(), edit), Err(Error::Bundles)));
    // No other byte marks a kind of transaction.
    for edit in [
        (|(_, _, effects, _)| effects[1].data[TAG] = 0) as Edit,
        |(_, _, effects, _)| effects[1].data[TAG] = 2,
        |(_, _, effects, _)| effects[1].data[TAG] = 4,
        |(_, _, effects, _)| effects[1].data[TAG] = 0xff,
    ] {
        let error = parse(signed_key_switch(), edit);
        assert!(matches!(error, Err(Error::Encoding(_))));
    }
    // A node refuses an expiry height past the limit when it reads the transaction.
    let edit: Edit = |(header, ..)| header.expiry_height = MAX_V7_EXPIRY_HEIGHT + 1;
    assert!(matches!(parse(payment(), edit), Err(Error::Expiry)));
    // Another bundle can't take the place of ours, and the Orchard one can't be alone.
    let edit: Edit = |(_, deltas, effects, auth)| {
        deltas[0].bundle = BundleId::IRONWOOD;
        effects[0].bundle = BundleId::IRONWOOD;
        auth[0].bundle = BundleId::IRONWOOD;
    };
    assert!(matches!(parse(payment(), edit), Err(Error::Bundles)));
    let edit: Edit = |(_, _, effects, auth)| {
        effects.pop();
        auth.pop();
    };
    let error = parse(signed_key_switch(), edit);
    assert!(matches!(error, Err(Error::Bundles)));
    // The deltas must be those of the bundles.
    let edit: Edit = |(_, deltas, ..)| deltas.clear();
    assert!(matches!(parse(payment(), edit), Err(Error::Balance)));
}

/// The envelope's digests come from bytes that nothing has checked yet.
#[test]
fn malformed_effects_have_no_digest() {
    for edit in [
        // No JoinSplits and no payloads.
        (|(_, _, effects, _)| effects[0].data = vec![0, 1]) as Edit,
        // One payload too few.
        |(_, _, effects, _)| {
            let length = effects[0].data.len() - OPAQUE_PAYLOAD_LEN;
            effects[0].data.truncate(length);
        },
    ] {
        let envelope = edited(&payment(), edit);
        assert!(envelope.txid(|_| None).is_err());
        assert!(envelope.auth_digest(|_| None).is_err());
    }
}

/// Real proofs of both kinds, checked from the encoded transactions alone.
/// Reading and authorizing a bundle give each statement a proof. The verifier refuses a
/// bundle that lacks them, where it once had no statement left to check and accepted it.
#[cfg(feature = "pq-shielded-verification")]
#[test]
fn a_bundle_without_its_proofs_does_not_verify() {
    use super::super::ironwood_joinsplit::IronwoodJoinSplits;

    let tx = payment();
    let mut effects = vec![];
    let bundle = tx.ironwood_joinsplits().unwrap();
    bundle.write_effects(&mut effects).unwrap();
    let unproved = IronwoodJoinSplits::read_effects(&mut &effects[..]).unwrap();
    assert!(!unproved.verify_payment([0; 32], None, None));
}

#[cfg(feature = "pq-shielded-transaction")]
mod proofs {
    use bonsai_reference::{KeyMode, SigningKey};
    use orchard::{
        Address, Note,
        circuit::{
            KeyCommitment, KeyCommitmentExtra, KeySwitchAuthKey, KeySwitchOrchardKey,
            KeySwitchOrchardWitness, KeySwitchValidityKey, LegacyLeaf, OrchardRecoveryTree,
            RecoveryTree,
            ironwood_joinsplit::{BonsaiAuthorization, BonsaiJoinSplitKey, JoinSplitWitness},
        },
        hardware_wallet::{BONSAI_V2, DeviceSecrets, bonsai_viewing_key, payment_message},
        keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
        note::{NoteVersion, RandomSeed, Rho},
        note_encryption::{CompactAction, OrchardDomain, OrchardNoteEncryption},
        value::NoteValue,
    };
    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::Domain;

    use super::{
        super::super::{orchard_key_switch::OrchardKeySwitch, pq_shielded::Verifier},
        *,
    };

    fn address(fvk: &FullViewingKey) -> Address {
        fvk.address(Diversifier::from_bytes([1; 11]), Scope::External)
    }

    fn note(fvk: &FullViewingKey, value: u64, seed: u8, version: NoteVersion) -> Note {
        let rho = Rho::from_bytes(&[seed; 32]).unwrap();
        let rseed = RandomSeed::from_bytes([seed; 32], &rho).unwrap();
        Note::from_parts(
            address(fvk),
            NoteValue::from_raw(value),
            rho,
            rseed,
            version,
        )
        .unwrap()
    }

    /// The action that made `note` in the closed Orchard pool.
    fn action(note: Note) -> CompactAction {
        let encryption = OrchardNoteEncryption::new(None, note, [0; 512]);
        CompactAction::from_parts(
            Nullifier::from_bytes(&note.rho().to_bytes()).unwrap(),
            note.commitment().into(),
            OrchardDomain::epk_bytes(encryption.epk()),
            *encryption.encrypt_note_plaintext().first_chunk().unwrap(),
        )
    }

    #[test]
    fn encrypted_witness_still_gives_the_inputs_of_its_proof() {
        let mut rng = StdRng::seed_from_u64(3);
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes([9; 32]).unwrap());
        let notes = [1, 2].map(|seed| note(&fvk, 1000, seed, NoteVersion::V3));
        let leaves = notes.each_ref().map(LegacyLeaf::from);
        let tree = RecoveryTree::build(leaves).unwrap();
        let inputs = [0, 1].map(|i| (notes[i], tree.path(i as u32, leaves[i]).unwrap()));
        let outputs = [1200, 0].map(|value| (address(&fvk), NoteValue::from_raw(value)));
        let witness =
            JoinSplitWitness::<2>::new(fvk, None, tree.anchor(), inputs, outputs, &mut rng)
                .unwrap();

        let (joinsplit, witness) =
            JoinSplit::encrypt(witness, [(None, [0; 512]); 2], &mut rng).unwrap();
        assert_eq!(joinsplit.payloads().len(), 2);
        let joinsplit = joinsplit.joinsplit();

        // The witness still gives what its proof will show, which is what was encrypted.
        assert_eq!(joinsplit.nullifiers, witness.nullifiers());
        let encrypted: Vec<_> = joinsplit
            .outputs
            .iter()
            .map(|output| *output.cmx())
            .collect();
        assert_eq!(encrypted, witness.commitments());
        let _public_inputs = witness.instance([0; 32]);
        assert_eq!(i64::from(joinsplit.value_balance), 800);
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "proof generation requires --release")]
    fn switch_old_notes_and_pay_with_them() {
        let mut rng = StdRng::seed_from_u64(1);
        let sk = SpendingKey::from_bytes([7; 32]).unwrap();
        let old = FullViewingKey::from(&sk);
        let mut secrets = DeviceSecrets::derive(&sk);
        let signer = SigningKey::from_seed(
            KeyMode::Regular,
            &mut secrets.bonsai_secret,
            secrets.bonsai_public_seed,
        );
        let new = bonsai_viewing_key(&old, &signer.public_key()).unwrap();
        let fee = Zatoshis::const_from_u64(800);

        let auth_key = KeySwitchAuthKey::new().unwrap();
        let validity_key = KeySwitchValidityKey::new().unwrap();
        let orchard_key = KeySwitchOrchardKey::new().unwrap();
        let ovk = new.to_ovk(Scope::Internal);
        let memos = [(Some(&ovk), [0; 512]); 2];

        let closed = [action(note(&old, 5000, 3, NoteVersion::V2))];
        let closed = OrchardRecoveryTree::build(&closed).unwrap();
        let paths = [closed.path(0).unwrap()];
        let orchard =
            KeySwitchOrchardWitness::new(old.clone(), closed.anchor(), &paths, &mut rng).unwrap();

        // Both switches move 6000 into a 5200 note and an 800 fee.
        let mut switch = |ironwood: Note, orchard: Option<&KeySwitchOrchardWitness>| {
            let leaf = LegacyLeaf::from(&ironwood);
            let tree = RecoveryTree::build([leaf]).unwrap();
            let inputs = core::array::from_fn(|i| match i {
                0 => (ironwood, tree.path(0, leaf).unwrap()),
                _ => JoinSplitWitness::<10, 2>::dummy_input(&old, &mut rng),
            });
            let outputs = [5200, 0].map(|value| (address(&new), NoteValue::from_raw(value)));
            let anchor = tree.anchor();
            let witness = JoinSplitWitness::<10, 2>::new(
                old.clone(),
                None,
                anchor,
                inputs,
                outputs,
                &mut rng,
            )
            .unwrap();
            let (joinsplit, witness) = JoinSplit::encrypt(witness, memos, &mut rng).unwrap();
            let extra = KeyCommitmentExtra::for_key_switch(&witness.nullifiers()[0]);
            let trapdoor = secrets.trapdoor_secret.trapdoor(&extra);
            let kind = JoinSplitKind::KeySwitch {
                commitment: KeyCommitment::derive(&old, &extra, &trapdoor).to_bytes(),
                orchard: orchard
                    .into_iter()
                    .map(|w| OrchardSpend::new(w).unwrap())
                    .collect(),
            };
            let effects = Effects::new(header(), fee, kind, vec![joinsplit]).unwrap();
            let sighash = effects.sighash();
            let approval = auth_key.prove(&sk, &extra, &trapdoor, &sighash).unwrap();
            let validity = validity_key
                .prove(&witness, &extra, &trapdoor, sighash)
                .unwrap();
            let authorization = Authorization {
                anchor: anchor.to_bytes(),
                proofs: vec![validity],
                key_switch: Some(KeySwitchAuthorization {
                    proof: approval.as_bytes().to_vec(),
                    orchard: orchard.map(|w| {
                        let recovery = orchard_key.prove(w, &extra, &trapdoor, sighash).unwrap();
                        (closed.anchor().to_bytes(), vec![recovery])
                    }),
                }),
            };
            let tx = sent(&effects.authorize(authorization).unwrap());
            (tx, *witness.output_notes())
        };
        let verify = |tx: &Transaction| {
            tx.verify_pq_shielded(Verifier::KeySwitch {
                authorization: &auth_key,
                validity: &validity_key,
                orchard: &orchard_key,
            })
        };
        let (ironwood_only, _) = switch(note(&old, 6000, 4, NoteVersion::V3), None);
        assert!(matches!(
            ironwood_only.pq_shielded(),
            Some(Operation::KeySwitch { orchard: None, .. })
        ));
        assert!(verify(&ironwood_only));
        let changed = edited(&ironwood_only, |(header, ..)| header.expiry_height += 1);
        let changed = Transaction::from_v7_envelope_with_pq_shielded(changed).unwrap();
        assert!(!verify(&changed));

        let (tx, notes) = switch(note(&old, 1000, 2, NoteVersion::V3), Some(&orchard));
        assert!(verify(&tx));

        // Every proof is for these effects and these anchors.
        for edit in [
            (|(header, ..)| header.expiry_height += 1) as Edit,
            // Each bundle's anchor, its first proof, and the approval at the end.
            |(.., auth)| auth[0].data[0] ^= 1,
            |(.., auth)| auth[1].data[0] ^= 1,
            |(.., auth)| auth[0].data[200] ^= 1,
            |(.., auth)| auth[1].data[200] ^= 1,
            |(.., auth)| *auth[1].data.last_mut().unwrap() ^= 1,
            // A nullifier of each pool, the key commitment after the tag byte, and the
            // payload of the last output.
            |(_, _, effects, _)| effects[0].data[1] ^= 1,
            |(_, _, effects, _)| effects[1].data[3] ^= 1,
            |(_, _, effects, _)| effects[1].data[1 + (2 + 10 * 32 + 8 + 2 * 724) + 1] ^= 1,
            |(_, _, effects, _)| *effects[1].data.last_mut().unwrap() ^= 1,
        ] {
            let changed = edited(&tx, edit);
            let changed = Transaction::from_v7_envelope_with_pq_shielded(changed).unwrap();
            assert!(!verify(&changed));
        }

        // Each Orchard spend needs its own proof. The other proofs hold without them, so
        // only the count keeps spends that nothing proves from passing.
        let ironwood = tx.ironwood_joinsplits().unwrap();
        let orchard_bundle = tx.orchard_key_switch().unwrap();
        let sighash = crate::transaction::sighash_v7::pq_shielded_digest(
            BundleId::IRONWOOD_JOINSPLIT,
            tx.txid(),
            &Default::default(),
        );
        let verify_with = |orchard: &OrchardKeySwitch| {
            ironwood.verify_key_switch(
                sighash,
                Some(orchard),
                &auth_key,
                &validity_key,
                &orchard_key,
            )
        };
        let mut spends = vec![];
        orchard_bundle.write_effects(&mut spends).unwrap();
        let unproved = OrchardKeySwitch::read_effects(&mut &spends[..]).unwrap();
        assert!(verify_with(orchard_bundle));
        assert!(!verify_with(&unproved));

        // A node adds the outputs of the key switch to its tree, and the payment spends them.
        let mut outputs = tx.ironwood_joinsplits().unwrap().outputs();
        let leaves: [_; 2] = core::array::from_fn(|_| {
            let item = outputs.next().unwrap();
            LegacyLeaf::from_parts(*item.output.cmx(), item.rho)
        });
        assert!(outputs.next().is_none());
        let tree = RecoveryTree::build(leaves).unwrap();
        let inputs = [0, 1].map(|i| (notes[i], tree.path(i as u32, leaves[i]).unwrap()));
        let outputs = [4400, 0].map(|value| (address(&new), NoteValue::from_raw(value)));
        let anchor = tree.anchor();
        let witness =
            JoinSplitWitness::<2>::new(new, None, anchor, inputs, outputs, &mut rng).unwrap();
        let (joinsplit, witness) = JoinSplit::encrypt(witness, memos, &mut rng).unwrap();
        let effects = Effects::new(header(), fee, JoinSplitKind::Payment, vec![joinsplit]).unwrap();
        let sighash = effects.sighash();
        let message = payment_message(&sighash, &(0..2));
        let signature = BonsaiAuthorization {
            public_key: signer.public_key(),
            inputs: 0..2,
            signature: signer.sign(&message, BONSAI_V2.context).unwrap(),
        };
        let key = BonsaiJoinSplitKey::<2>::new().unwrap();
        let proof = key.prove(&signature, &witness, sighash, 0).unwrap();
        let payment = effects.authorize(Authorization {
            anchor: anchor.to_bytes(),
            proofs: vec![proof],
            key_switch: None,
        });
        let payment = sent(&payment.unwrap());
        let verifier = key.into_verifier();
        let verify_payment = |tx: &Transaction, two| {
            tx.verify_pq_shielded(Verifier::IronwoodPayment { two, five: None })
        };
        assert!(verify_payment(&payment, Some(&verifier)));
        assert!(!verify_payment(&payment, None));
        // The proof and the signature inside it are for these effects and this anchor.
        for edit in [
            (|(header, ..)| header.expiry_height += 1) as Edit,
            // A nullifier and the payload of the last output.
            |(_, _, effects, _)| effects[0].data[3] ^= 1,
            |(_, _, effects, _)| *effects[0].data.last_mut().unwrap() ^= 1,
            // The anchor and the proof.
            |(.., auth)| auth[0].data[0] ^= 1,
            |(.., auth)| auth[0].data[200] ^= 1,
        ] {
            let changed = edited(&payment, edit);
            let changed = Transaction::from_v7_envelope_with_pq_shielded(changed).unwrap();
            assert!(!verify_payment(&changed, Some(&verifier)));
        }

        // No kind passes for another, including the earlier format for spending keys only.
        assert!(!verify(&payment));
        assert!(!verify_payment(&tx, Some(&verifier)));
        assert!(!verify_payment(&ironwood_only, Some(&verifier)));
        let bytes = include_bytes!("signed/ironwood-joinsplit-2x2.bin");
        let other = Envelope::read(&bytes[..]).unwrap();
        assert!(Transaction::from_v7_envelope_with_pq_shielded(other).is_err());
    }

    /// Coins become a note without spending any other, and the note then pays both kinds of
    /// transparent address.
    #[test]
    #[cfg_attr(debug_assertions, ignore = "proof generation requires --release")]
    fn shield_coins_and_pay_transparent_addresses() {
        use crate::transaction::pq::{single_key_script_sig, transparent_sighash};
        use transparent::pq::{
            bonsai as vault,
            output::{PqOutput, SIGNING_CONTEXT},
            single_key,
        };

        let mut rng = StdRng::seed_from_u64(3);
        let sk = SpendingKey::from_bytes([9; 32]).unwrap();
        let mut secrets = DeviceSecrets::derive(&sk);
        let signer = SigningKey::from_seed(
            KeyMode::Regular,
            &mut secrets.bonsai_secret,
            secrets.bonsai_public_seed,
        );
        let fvk = bonsai_viewing_key(&FullViewingKey::from(&sk), &signer.public_key()).unwrap();
        let key = BonsaiJoinSplitKey::<2>::new().unwrap();
        // Sends what `inputs` and the transparent bundle leave over to a note of `value`.
        // With `signed_coins`, the proof signs those coins in place of the ones the bundle
        // was made from, which no wallet does.
        let prove = |inputs: [_; 2],
                     tree: &RecoveryTree,
                     value,
                     transparent,
                     signed_coins: Option<crate::transaction::sighash_v7::SpentOutputs>,
                     rng: &mut StdRng| {
            let outputs = [value, 0].map(|value| (address(&fvk), NoteValue::from_raw(value)));
            let anchor = tree.anchor();
            let witness =
                JoinSplitWitness::<2>::new(fvk.clone(), None, anchor, inputs, outputs, &mut *rng)
                    .unwrap();
            let (joinsplit, witness) =
                JoinSplit::encrypt(witness, [(None, [0; 512]); 2], rng).unwrap();
            let fee = Zatoshis::const_from_u64(800);
            let mut effects =
                Effects::with_transparent(header(), fee, vec![joinsplit], transparent).unwrap();
            if let Some(coins) = signed_coins {
                effects.spent = coins;
            }
            let sighash = effects.sighash();
            let message = payment_message(&sighash, &(0..2));
            let signature = BonsaiAuthorization {
                public_key: signer.public_key(),
                inputs: 0..2,
                signature: signer.sign(&message, BONSAI_V2.context).unwrap(),
            };
            let authorization = Authorization {
                anchor: anchor.to_bytes(),
                proofs: vec![key.prove(&signature, &witness, sighash, 0).unwrap()],
                key_switch: None,
            };
            (effects, authorization, witness.output_notes()[0])
        };

        let vault_key =
            vault::SigningKey::from_seed(vault::KeyMode::Regular, &[3; vault::SEED_BYTES]);
        let body = single_key::body(ParameterSet::Bonsai, &vault_key.public_key()).unwrap();
        let output = PqOutput::committing_to(ParameterSet::Bonsai, &body).unwrap();
        let coins = coins(*output.commitment());
        let inputs = [(); 2].map(|_| JoinSplitWitness::<2>::dummy_input(&fvk, &mut rng));
        let tree = RecoveryTree::build([LegacyLeaf::from(&inputs[0].0)]).unwrap();
        let bundle = transparent(Some(&coins), 0);
        let estimated = bundle
            .payment_fee_inputs(
                1,
                0,
                &[1],
                &[crate::transaction::pq::single_key_script_sig_len(
                    ParameterSet::Bonsai,
                    body.0.len(),
                )],
            )
            .unwrap();
        let (effects, authorization, note) = prove(inputs, &tree, 2200, bundle, None, &mut rng);
        let signed_coins = effects.spent.clone();
        let digests = effects.signature_hashes().unwrap();
        let digest = digests.pq_signature_hash(0).unwrap();
        let signature = vault_key.sign(digest.as_ref(), SIGNING_CONTEXT).unwrap();
        let scripts = vec![script(0x51), single_key_script_sig(&signature, &body.0)];
        let shield = effects.authorize_with_transparent(authorization, scripts);
        let shield = alloc::sync::Arc::new(sent(&shield.unwrap()));
        assert_eq!(shield.pq_shielded().unwrap().fee_inputs(), Some(estimated));

        let leaf = LegacyLeaf::from(&note);
        let tree = RecoveryTree::build([leaf]).unwrap();
        let inputs = [
            (note, tree.path(0, leaf).unwrap()),
            JoinSplitWitness::<2>::dummy_input(&fvk, &mut rng),
        ];
        let (effects, authorization, _) =
            prove(inputs, &tree, 400, transparent(None, 500), None, &mut rng);
        let pay = sent(&effects.authorize(authorization).unwrap());

        // The proof signs the coins and the transparent delta as separate values. This
        // signer states a delta for a legacy coin worth 9000 more than the one it spends,
        // and signs the real coins, so the note it makes holds 9000 that no coin paid.
        let stated = (
            TxOut::new(Zatoshis::const_from_u64(10_000), script(0x51)),
            coins.1,
        );
        let inputs = [(); 2].map(|_| JoinSplitWitness::<2>::dummy_input(&fvk, &mut rng));
        let tree = RecoveryTree::build([LegacyLeaf::from(&inputs[0].0)]).unwrap();
        let bundle = transparent(Some(&stated), 0);
        let (effects, authorization, _) = prove(
            inputs,
            &tree,
            11_200,
            bundle,
            Some(signed_coins.clone()),
            &mut rng,
        );
        let scripts = vec![script(0x51), script(0x51)];
        let inflated = effects.authorize_with_transparent(authorization, scripts);
        let inflated = sent(&inflated.unwrap());

        let verifier = key.into_verifier();
        let verify = |tx: &Transaction, coins: &[TxOut], pq_coins: &[PqTxOut]| {
            let keys = Verifier::IronwoodPayment {
                two: Some(&verifier),
                five: None,
            };
            tx.verify_pq_shielded_with_coins(keys, coins, pq_coins)
        };
        assert!(verify(&pay, &[], &[]));

        // A verifier gets the signers' digests from the coins that it looks up.
        let (coins, pq_coins) = ([coins.0], [coins.1]);
        assert!(verify(&shield, &coins, &pq_coins));
        assert!(transparent_sighash(&shield, 0, &coins, &pq_coins).is_some());
        #[cfg(feature = "std")]
        {
            let prepared = crate::transaction::v7::pq_shielded::PreparedPayment::new(
                shield.clone(),
                &coins,
                &pq_coins,
            )
            .unwrap();
            prepared.pq_inputs().unwrap().verify_all().unwrap();
            let keys = |two| Verifier::IronwoodPayment { two, five: None };
            assert!(prepared.verify_proofs(keys(Some(&verifier))));
            assert!(!prepared.verify_proofs(keys(None)));
            // A coin of the same value with another script funds the payment too, but the
            // proof does not cover it.
            let other = [TxOut::new(coins[0].value(), script(0x53))];
            let prepared = crate::transaction::v7::pq_shielded::PreparedPayment::new(
                shield.clone(),
                &other,
                &pq_coins,
            )
            .unwrap();
            assert!(!prepared.verify_proofs(keys(Some(&verifier))));
        }
        // Its proof holds for the coins it spends, but they do not fund the delta it states.
        let digest = crate::transaction::sighash_v7::pq_shielded_digest(
            BundleId::IRONWOOD_JOINSPLIT,
            inflated.txid(),
            &signed_coins,
        );
        let joinsplits = inflated.ironwood_joinsplits().unwrap();
        assert!(joinsplits.verify_payment(digest, Some(&verifier), None));
        assert!(!verify(&inflated, &coins, &pq_coins));
        assert!(!verify(&shield, &[], &[]));
        assert!(!verify(&shield, &coins, &[]));
        assert!(!verify(&shield, &[], &pq_coins));
        assert!(!verify(&pay, &coins, &pq_coins));
        let wrong_value = [PqTxOut::new(
            Zatoshis::const_from_u64(1999),
            ParameterSet::Bonsai,
            *output.commitment(),
        )];
        assert!(!verify(&shield, &coins, &wrong_value));
        let other = [TxOut::new(coins[0].value(), script(0x53))];
        assert!(!verify(&shield, &other, &pq_coins));
        // Another output script, and another outpoint.
        for (tx, coins, pq_coins, byte) in [
            (&pay, &[][..], &[][..], 11),
            (shield.as_ref(), &coins[..], &pq_coins[..], 1),
        ] {
            let mut parts = Envelope::read(&encode(tx)[..]).unwrap().into_parts();
            parts.2[0].data[byte] ^= 1;
            let changed = Envelope::new(parts.0, parts.1, parts.2, parts.3).unwrap();
            let changed = Transaction::from_v7_envelope_with_pq_shielded(changed).unwrap();
            assert!(!verify(&changed, coins, pq_coins));
        }
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "proof generation requires --release")]
    fn mixed_payment_requires_both_verifying_keys() {
        // Two wallets share the transaction. Alice pays from the first inputs with a spending
        // key, and Bob's Bonsai key signs for the others.
        let mut rng = StdRng::seed_from_u64(2);
        let [alice_sk, bob_sk] = [8, 9].map(|byte| SpendingKey::from_bytes([byte; 32]).unwrap());
        let mut secrets = DeviceSecrets::derive(&bob_sk);
        let signer = SigningKey::from_seed(
            KeyMode::Regular,
            &mut secrets.bonsai_secret,
            secrets.bonsai_public_seed,
        );
        let alice = FullViewingKey::from(&alice_sk);
        let bob = bonsai_viewing_key(&FullViewingKey::from(&bob_sk), &signer.public_key()).unwrap();
        let notes = [1, 2, 3, 4, 5, 6, 7].map(|seed| {
            let owner = if seed <= 5 { &alice } else { &bob };
            note(owner, 1000, seed, NoteVersion::V3)
        });
        let leaves = notes.each_ref().map(LegacyLeaf::from);
        let tree = RecoveryTree::build(leaves).unwrap();
        let input = |i: usize| (notes[i], tree.path(i as u32, leaves[i]).unwrap());
        let anchor = tree.anchor();
        let five = JoinSplitWitness::<5>::new(
            alice.clone(),
            None,
            anchor,
            [0, 1, 2, 3, 4].map(input),
            [5000, 0, 0, 0, 0].map(|value| (address(&alice), NoteValue::from_raw(value))),
            &mut rng,
        )
        .unwrap();
        let two = JoinSplitWitness::<2>::new(
            bob.clone(),
            None,
            anchor,
            [5, 6].map(input),
            [1200, 0].map(|value| (address(&bob), NoteValue::from_raw(value))),
            &mut rng,
        )
        .unwrap();
        let (first, five) = JoinSplit::encrypt(five, [(None, [0; 512]); 5], &mut rng).unwrap();
        let (second, two) = JoinSplit::encrypt(two, [(None, [0; 512]); 2], &mut rng).unwrap();
        let effects = Effects::new(
            header(),
            Zatoshis::const_from_u64(800),
            JoinSplitKind::Payment,
            vec![first, second],
        )
        .unwrap();
        let sighash = effects.sighash();
        let message = payment_message(&sighash, &(5..7));
        let signature = BonsaiAuthorization {
            public_key: signer.public_key(),
            inputs: 5..7,
            signature: signer.sign(&message, BONSAI_V2.context).unwrap(),
        };
        let two_key = BonsaiJoinSplitKey::<2>::new().unwrap();
        let five_key = BonsaiJoinSplitKey::<5>::new().unwrap();
        let proofs = vec![
            five_key
                .prove_with_spending_key(&alice_sk, &five, sighash, 0)
                .unwrap(),
            two_key.prove(&signature, &two, sighash, 5).unwrap(),
        ];
        let payment = effects
            .authorize(Authorization {
                anchor: anchor.to_bytes(),
                proofs,
                key_switch: None,
            })
            .unwrap();
        let tx = sent(&payment);
        let two = two_key.into_verifier();
        let five = five_key.into_verifier();
        let verify = |two, five| tx.verify_pq_shielded(Verifier::IronwoodPayment { two, five });
        assert!(verify(Some(&two), Some(&five)));
        assert!(!verify(Some(&two), None));
        assert!(!verify(None, Some(&five)));
    }
}

#[test]
fn decoded_payments_keep_only_the_script_and_proof_bytes_read() {
    let coins = coins([2; 32]);
    let encrypted = EncryptedJoinSplit::new(joinsplit(1, 2, 2, -1200), payloads(2)).unwrap();
    let effects = Effects::with_transparent(
        header(),
        Zatoshis::const_from_u64(800),
        vec![encrypted],
        transparent(Some(&coins), 500),
    )
    .unwrap();
    let decode = |proof_len, script_len| {
        let auth = Authorization {
            anchor: [7; 32],
            proofs: vec![Proof::new(vec![1; proof_len])],
            key_switch: None,
        };
        let scripts = vec![Script(zcash_script::script::Code(vec![2; script_len])); 2];
        let tx = effects
            .clone()
            .authorize_with_transparent(auth, scripts)
            .unwrap();
        sent(&tx)
    };
    let base = decode(1, 1);
    let heap = base.pq_shielded_heap_bytes().unwrap();
    assert_eq!(
        base.transparent_bundle().unwrap().vout[0]
            .script_pubkey()
            .0
            .0
            .capacity(),
        1
    );
    for len in [4_096, 4_097, 68_352] {
        let tx = decode(len, 1);
        assert_eq!(tx.pq_shielded_heap_bytes(), Some(heap + len - 1));
    }
    // One legacy and one PQ transparent input.
    assert_eq!(
        decode(1, 4097).pq_shielded_heap_bytes(),
        Some(heap + 2 * 4096)
    );
}

#[test]
fn key_switch_heap_includes_spare_capacity_until_decoded() {
    let (effects, mut auth) = key_switch(500);
    auth.key_switch.as_mut().unwrap().proof.reserve(4096);
    let tx = effects.authorize(auth).unwrap();
    let decoded = sent(&tx);
    let heap = decoded.pq_shielded_heap_bytes().unwrap();
    assert!(tx.pq_shielded_heap_bytes().unwrap() >= heap + 4096 - 2);
    assert_eq!(decoded.clone().pq_shielded_heap_bytes(), Some(heap));
}
