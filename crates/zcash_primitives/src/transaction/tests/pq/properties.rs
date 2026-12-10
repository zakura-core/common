// Property tests of what a post-quantum signature digest commits to, and of the v7
// encoding of post-quantum inputs and outputs.
//
// ZIP 273 "Digests" defines the digest a PQ input signs as the ZIP 248 "Variant 0
// Signature Digest" of the transparent bundle, with the PQ input context of S.7. That
// digest is a hash of:
//
// - S.2 `txid_digest`: the header (T.1: version, branch, expiry height), the value pool
//   deltas (T.2) and the effects of every bundle (T.3). For the transparent bundle that
//   is T.3.0: the legacy prevouts (a), the legacy sequence numbers (b), the legacy
//   outputs (c), the PQ inputs' prevouts and sequence numbers and the PQ outputs (d),
//   and the lock time (e);
// - S.3 and S.4: the value and script of every coin the legacy inputs spend;
// - S.4b: the value, format, scheme and commitment of every coin the PQ inputs spend;
// - S.7, P.1 to P.8: the signed input's prevout, its coin's value, format, scheme and
//   commitment, its sequence number and its index among the PQ inputs.
//
// No part of it hashes authorizing data, so an input script (a legacy one, the signed
// PQ input's own, or another PQ input's) changes no digest. The authorizing digest
// (A.1.0) covers them instead.
//
// Format and scheme are not varied below: format 0 with Bonsai is the only defined pair,
// so no other PQ coin can be written. The consensus branch is not varied either: NU8 is
// the only branch with v7 transactions. The shielded bundles are left out; their effects
// enter the digest through T.3 like the transparent bundle's, which is all that is checked
// here.

use alloc::vec::Vec;
use std::sync::OnceLock;

use proptest::prelude::*;
use proptest::sample::Index;

use super::{CONTEXT, PARAMETERS, program, pushed, spend_null_fail};
use crate::transaction::{
    Authorized as AuthorizedTx, TransactionData,
    pq::{PqInputError, pq_sighash},
    tests::{TestTransparentAuth, TestUnauthorized, check_roundtrip},
    v7::{MAX_V7_EXPIRY_HEIGHT, PqParts, PqTxIn, PqTxOut, V7Fields},
};
use transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::{
        bonsai::{KeyMode, SEED_BYTES, SigningKey},
        output,
    },
};
use zcash_protocol::{
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};
use zcash_script::script::Code;

/// The largest coin or output value the generated transactions use. A few of them sum to
/// well below `MAX_MONEY`, so every delta built from them is a valid balance.
const MAX_VALUE: u64 = 1 << 40;

/// One legacy transparent input and the coin it spends.
#[derive(Clone, Debug)]
struct LegacyInput {
    prevout: OutPoint,
    sequence: u32,
    script_sig: Vec<u8>,
    coin: TxOut,
}

/// One PQ input and the PQ coin it spends.
#[derive(Clone, Debug)]
struct PqInput {
    prevout: OutPoint,
    sequence: u32,
    script_sig: Vec<u8>,
    coin: PqTxOut,
}

/// A v7 transaction with only a transparent bundle, described by its parts so that a test
/// can change one part and build it again.
#[derive(Clone, Debug)]
struct Model {
    lock_time: u32,
    expiry_height: u32,
    legacy_inputs: Vec<LegacyInput>,
    legacy_outputs: Vec<TxOut>,
    pq_inputs: Vec<PqInput>,
    pq_outputs: Vec<PqTxOut>,
    transparent_delta: i64,
    fee_delta: i64,
}

impl Model {
    /// The value of every coin spent less the value of every output created.
    fn balance(&self) -> i64 {
        let spent: u64 = self
            .legacy_inputs
            .iter()
            .map(|i| i.coin.value().into_u64())
            .chain(self.pq_inputs.iter().map(|i| i.coin.value().into_u64()))
            .sum();
        let created: u64 = self
            .legacy_outputs
            .iter()
            .map(|o| o.value().into_u64())
            .chain(self.pq_outputs.iter().map(|o| o.value().into_u64()))
            .sum();
        i64::try_from(spent).unwrap() - i64::try_from(created).unwrap()
    }

    /// Sets the transparent delta to the balance, and the fee to its negation.
    fn balanced(mut self) -> Self {
        self.transparent_delta = self.balance();
        self.fee_delta = -self.transparent_delta;
        self
    }

    fn legacy_coins(&self) -> Vec<TxOut> {
        self.legacy_inputs.iter().map(|i| i.coin.clone()).collect()
    }

    fn pq_coins(&self) -> Vec<PqTxOut> {
        self.pq_inputs.iter().map(|i| i.coin).collect()
    }

    fn build(&self) -> TransactionData<TestUnauthorized> {
        let legacy_coins = self.legacy_coins();
        let transparent = Bundle {
            vin: self
                .legacy_inputs
                .iter()
                .map(|i| {
                    TxIn::from_parts(
                        i.prevout.clone(),
                        Script(Code(i.script_sig.clone())),
                        i.sequence,
                    )
                })
                .collect(),
            vout: self.legacy_outputs.clone(),
            authorization: TestTransparentAuth {
                input_amounts: legacy_coins.iter().map(TxOut::value).collect(),
                input_scriptpubkeys: legacy_coins
                    .iter()
                    .map(|c| c.script_pubkey().clone())
                    .collect(),
            },
        };
        let pq = PqParts::from_parts(
            self.pq_inputs
                .iter()
                .map(|i| {
                    PqTxIn::from_parts(
                        i.prevout.clone(),
                        Script(Code(i.script_sig.clone())),
                        i.sequence,
                    )
                })
                .collect(),
            self.pq_outputs.clone(),
        );
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = ZatBalance::from_i64(self.transparent_delta).unwrap();
        fields.value_deltas.fee = ZatBalance::from_i64(self.fee_delta).unwrap();
        TransactionData::from_parts_v7_with_pq(
            BranchId::Nu8,
            self.lock_time,
            self.expiry_height.into(),
            Some(transparent),
            None,
            None,
            None,
            fields,
            Some(pq),
        )
        .expect("a transparent bundle with PQ inputs meets the v7 bundle rules")
    }

    /// The digest that each PQ input signs.
    fn pq_digests(&self) -> Vec<[u8; 32]> {
        let tx = self.build();
        let (legacy, pq) = (self.legacy_coins(), self.pq_coins());
        (0..self.pq_inputs.len())
            .map(|index| pq_sighash(&tx, index, &legacy, &pq).expect("the digest is defined"))
            .collect()
    }
}

fn arb_value() -> impl Strategy<Value = Zatoshis> {
    (0..=MAX_VALUE).prop_map(|v| Zatoshis::from_u64(v).unwrap())
}

fn arb_bytes(max: usize) -> impl Strategy<Value = Vec<u8>> {
    proptest::collection::vec(any::<u8>(), 0..=max)
}

prop_compose! {
    fn arb_outpoint()(hash in any::<[u8; 32]>(), n in any::<u32>()) -> OutPoint {
        OutPoint::new(hash, n)
    }
}

prop_compose! {
    fn arb_txout()(value in arb_value(), script in arb_bytes(30)) -> TxOut {
        TxOut::new(value, Script(Code(script)))
    }
}

prop_compose! {
    fn arb_pq_txout()(value in arb_value(), commitment in any::<[u8; 32]>()) -> PqTxOut {
        PqTxOut::new(value, PARAMETERS, commitment)
    }
}

prop_compose! {
    fn arb_legacy_input()(
        prevout in arb_outpoint(),
        sequence in any::<u32>(),
        script_sig in arb_bytes(30),
        coin in arb_txout(),
    ) -> LegacyInput {
        LegacyInput { prevout, sequence, script_sig, coin }
    }
}

prop_compose! {
    fn arb_pq_input()(
        prevout in arb_outpoint(),
        sequence in any::<u32>(),
        script_sig in arb_bytes(60),
        coin in arb_pq_txout(),
    ) -> PqInput {
        PqInput { prevout, sequence, script_sig, coin }
    }
}

prop_compose! {
    /// A balanced v7 transaction with one to three PQ inputs, and up to two of each other
    /// transparent part.
    fn arb_model()(
        lock_time in any::<u32>(),
        expiry_height in 0..=MAX_V7_EXPIRY_HEIGHT,
        legacy_inputs in proptest::collection::vec(arb_legacy_input(), 0..=2),
        legacy_outputs in proptest::collection::vec(arb_txout(), 0..=2),
        pq_inputs in proptest::collection::vec(arb_pq_input(), 1..=3),
        pq_outputs in proptest::collection::vec(arb_pq_txout(), 0..=2),
    ) -> Model {
        Model {
            lock_time,
            expiry_height,
            legacy_inputs,
            legacy_outputs,
            pq_inputs,
            pq_outputs,
            transparent_delta: 0,
            fee_delta: 0,
        }
        .balanced()
    }
}

/// A change to one part of a transaction or of the coins it spends. `index` picks the
/// input or output, and `word` and `bytes` supply the new value, which always differs from
/// the old one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    // T.3.0e
    LockTime,
    // T.1d
    ExpiryHeight,
    // T.2
    FeeDelta,
    // T.3.0a
    LegacyPrevout,
    // T.3.0b
    LegacySequence,
    // T.3.0c
    LegacyOutputValue,
    LegacyOutputScript,
    LegacyOutputAdded,
    LegacyOutputRemoved,
    // T.3.0d, and P.2 for the signed input
    PqPrevout,
    // T.3.0d, and P.7 for the signed input
    PqSequence,
    // T.3.0d
    PqOutputValue,
    PqOutputCommitment,
    PqOutputAdded,
    PqOutputRemoved,
    // T.3.0d and S.4b, and P.8 for every input after it
    PqInputAdded,
    // T.3.0d, and P.8 for the two inputs swapped
    PqInputsSwapped,
    // S.3
    LegacyCoinValue,
    // S.4
    LegacyCoinScript,
    // S.4b, and P.3 for the signed input
    PqCoinValue,
    // S.4b, and P.6 for the signed input
    PqCoinCommitment,
    // Authorizing data only (A.1.0), which no signature digest commits to.
    LegacyScriptSig,
    PqScriptSig,
}

impl Part {
    const COMMITTED: [Part; 21] = [
        Part::LockTime,
        Part::ExpiryHeight,
        Part::FeeDelta,
        Part::LegacyPrevout,
        Part::LegacySequence,
        Part::LegacyOutputValue,
        Part::LegacyOutputScript,
        Part::LegacyOutputAdded,
        Part::LegacyOutputRemoved,
        Part::PqPrevout,
        Part::PqSequence,
        Part::PqOutputValue,
        Part::PqOutputCommitment,
        Part::PqOutputAdded,
        Part::PqOutputRemoved,
        Part::PqInputAdded,
        Part::PqInputsSwapped,
        Part::LegacyCoinValue,
        Part::LegacyCoinScript,
        Part::PqCoinValue,
        Part::PqCoinCommitment,
    ];

    const UNCOMMITTED: [Part; 2] = [Part::LegacyScriptSig, Part::PqScriptSig];
}

/// A new value for an old one, different from it, in `0..=max`.
fn other(old: u64, word: u64, max: u64) -> u64 {
    (old + 1 + word % max) % (max + 1)
}

/// Bytes other than `old`: `bytes`, or `old` with one more byte if they are equal.
fn other_bytes(old: &[u8], bytes: &[u8]) -> Vec<u8> {
    if old == bytes {
        [old, &[0]].concat()
    } else {
        bytes.to_vec()
    }
}

/// An array other than `old`.
fn other_array(old: &[u8; 32], mut new: [u8; 32]) -> [u8; 32] {
    if &new == old {
        new[0] ^= 1;
    }
    new
}

/// Applies a change and returns the new position of each original PQ input alongside the
/// changed model. Returns `None` if the model has nothing of the selected kind to change.
fn change(
    model: &Model,
    part: Part,
    index: Index,
    word: u64,
    bytes: [u8; 32],
) -> Option<(Model, Vec<usize>)> {
    let mut m = model.clone();
    let mut positions: Vec<_> = (0..m.pq_inputs.len()).collect();
    let pick = |len: usize| (len > 0).then(|| index.index(len));
    match part {
        Part::LockTime => {
            m.lock_time = other(m.lock_time.into(), word, u32::MAX.into()) as u32;
        }
        Part::ExpiryHeight => {
            m.expiry_height =
                other(m.expiry_height.into(), word, MAX_V7_EXPIRY_HEIGHT.into()) as u32;
        }
        Part::FeeDelta => {
            // Another fee, which may unbalance the transaction: the digest is defined
            // regardless.
            let step = 1 + (word >> 1) as i64 % MAX_VALUE as i64;
            m.fee_delta += if word & 1 == 0 { step } else { -step };
        }
        Part::LegacyPrevout => {
            let input = &mut m.legacy_inputs[pick(model.legacy_inputs.len())?];
            input.prevout =
                OutPoint::new(other_array(input.prevout.hash(), bytes), input.prevout.n());
        }
        Part::LegacySequence => {
            let input = &mut m.legacy_inputs[pick(model.legacy_inputs.len())?];
            input.sequence = other(input.sequence.into(), word, u32::MAX.into()) as u32;
        }
        Part::LegacyOutputValue => {
            let output = &mut m.legacy_outputs[pick(model.legacy_outputs.len())?];
            let value = other(output.value().into_u64(), word, MAX_VALUE);
            *output = TxOut::new(
                Zatoshis::from_u64(value).unwrap(),
                output.script_pubkey().clone(),
            );
        }
        Part::LegacyOutputScript => {
            let output = &mut m.legacy_outputs[pick(model.legacy_outputs.len())?];
            let script = other_bytes(&output.script_pubkey().0.0, &bytes[..word as usize % 32]);
            *output = TxOut::new(output.value(), Script(Code(script)));
        }
        Part::LegacyOutputAdded => {
            let at = index.index(m.legacy_outputs.len() + 1);
            m.legacy_outputs.insert(
                at,
                TxOut::new(
                    Zatoshis::from_u64(word % MAX_VALUE).unwrap(),
                    Script(Code(bytes[..word as usize % 32].to_vec())),
                ),
            );
        }
        Part::LegacyOutputRemoved => {
            m.legacy_outputs.remove(pick(model.legacy_outputs.len())?);
        }
        Part::PqPrevout => {
            let input = &mut m.pq_inputs[index.index(model.pq_inputs.len())];
            input.prevout = OutPoint::new(
                *input.prevout.hash(),
                other(input.prevout.n().into(), word, u32::MAX.into()) as u32,
            );
        }
        Part::PqSequence => {
            let input = &mut m.pq_inputs[index.index(model.pq_inputs.len())];
            input.sequence = other(input.sequence.into(), word, u32::MAX.into()) as u32;
        }
        Part::PqOutputValue => {
            let output = &mut m.pq_outputs[pick(model.pq_outputs.len())?];
            let value = other(output.value().into_u64(), word, MAX_VALUE);
            *output = PqTxOut::new(
                Zatoshis::from_u64(value).unwrap(),
                PARAMETERS,
                *output.commitment(),
            );
        }
        Part::PqOutputCommitment => {
            let output = &mut m.pq_outputs[pick(model.pq_outputs.len())?];
            *output = PqTxOut::new(
                output.value(),
                PARAMETERS,
                other_array(output.commitment(), bytes),
            );
        }
        Part::PqOutputAdded => {
            let at = index.index(m.pq_outputs.len() + 1);
            m.pq_outputs.insert(
                at,
                PqTxOut::new(
                    Zatoshis::from_u64(word % MAX_VALUE).unwrap(),
                    PARAMETERS,
                    bytes,
                ),
            );
        }
        Part::PqOutputRemoved => {
            m.pq_outputs.remove(pick(model.pq_outputs.len())?);
        }
        Part::PqInputAdded => {
            let at = index.index(m.pq_inputs.len() + 1);
            for position in &mut positions[at..] {
                *position += 1;
            }
            m.pq_inputs.insert(
                at,
                PqInput {
                    prevout: OutPoint::new(bytes, word as u32),
                    sequence: (word >> 32) as u32,
                    script_sig: vec![],
                    coin: PqTxOut::new(
                        Zatoshis::from_u64(word % MAX_VALUE).unwrap(),
                        PARAMETERS,
                        bytes,
                    ),
                },
            );
        }
        Part::PqInputsSwapped => {
            let len = model.pq_inputs.len();
            if len < 2 {
                return None;
            }
            let a = index.index(len);
            let b = (a + 1 + word as usize % (len - 1)) % len;
            positions.swap(a, b);
            m.pq_inputs.swap(a, b);
        }
        Part::LegacyCoinValue => {
            let input = &mut m.legacy_inputs[pick(model.legacy_inputs.len())?];
            let value = other(input.coin.value().into_u64(), word, MAX_VALUE);
            input.coin = TxOut::new(
                Zatoshis::from_u64(value).unwrap(),
                input.coin.script_pubkey().clone(),
            );
        }
        Part::LegacyCoinScript => {
            let input = &mut m.legacy_inputs[pick(model.legacy_inputs.len())?];
            let script = other_bytes(
                &input.coin.script_pubkey().0.0,
                &bytes[..word as usize % 32],
            );
            input.coin = TxOut::new(input.coin.value(), Script(Code(script)));
        }
        Part::PqCoinValue => {
            let input = &mut m.pq_inputs[index.index(model.pq_inputs.len())];
            let value = other(input.coin.value().into_u64(), word, MAX_VALUE);
            input.coin = PqTxOut::new(
                Zatoshis::from_u64(value).unwrap(),
                PARAMETERS,
                *input.coin.commitment(),
            );
        }
        Part::PqCoinCommitment => {
            let input = &mut m.pq_inputs[index.index(model.pq_inputs.len())];
            input.coin = PqTxOut::new(
                input.coin.value(),
                PARAMETERS,
                other_array(input.coin.commitment(), bytes),
            );
        }
        Part::LegacyScriptSig => {
            let input = &mut m.legacy_inputs[pick(model.legacy_inputs.len())?];
            input.script_sig = other_bytes(&input.script_sig, &bytes[..word as usize % 32]);
        }
        Part::PqScriptSig => {
            let input = &mut m.pq_inputs[index.index(model.pq_inputs.len())];
            input.script_sig = other_bytes(&input.script_sig, &bytes[..word as usize % 32]);
        }
    }
    Some((m, positions))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Changing anything that ZIP 248's variant 0 digest commits to changes the digest of
    /// every PQ input, and changing an input script changes none of them.
    #[test]
    fn a_pq_digest_commits_to_the_effects_and_spent_coins_but_not_the_scripts(
        model in arb_model(),
        committed in proptest::sample::select(&Part::COMMITTED[..]),
        uncommitted in proptest::sample::select(&Part::UNCOMMITTED[..]),
        index in any::<Index>(),
        word in any::<u64>(),
        bytes in any::<[u8; 32]>(),
    ) {
        let before = model.pq_digests();

        if let Some((changed, positions)) = change(&model, committed, index, word, bytes) {
            let after = changed.pq_digests();
            for (i, new_index) in positions.into_iter().enumerate() {
                if matches!(committed, Part::PqInputAdded | Part::PqInputsSwapped) {
                    prop_assert_eq!(&model.pq_inputs[i].prevout, &changed.pq_inputs[new_index].prevout);
                }
                prop_assert_ne!(
                    before[i], after[new_index],
                    "{:?} left the digest of PQ input {} unchanged", committed, i
                );
            }
        }

        if let Some((changed, _)) = change(&model, uncommitted, index, word, bytes) {
            prop_assert_eq!(&before, &changed.pq_digests(), "{:?} changed a digest", uncommitted);
        }
    }
}

/// The number of signed transactions the signature property draws from.
const SIGNED_MODELS: usize = 2;

/// Arbitrary transactions whose PQ input 0 is signed, made once: a Bonsai signature takes
/// most of a second in an unoptimized test build, so the property varies the change and
/// not the signature.
fn signed_models() -> &'static [Model] {
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;

    static MODELS: OnceLock<Vec<Model>> = OnceLock::new();
    MODELS.get_or_init(|| {
        let key = SigningKey::from_seed(KeyMode::Regular, &[3; SEED_BYTES]);
        let body = program(&key.public_key());
        let commitment = *output::PqOutput::committing_to(PARAMETERS, &body)
            .unwrap()
            .commitment();
        let mut runner = TestRunner::deterministic();
        (0..SIGNED_MODELS)
            .map(|_| {
                let mut model = arb_model().new_tree(&mut runner).unwrap().current();
                // Input 0 spends a coin that commits to the key's single-key script.
                let coin = model.pq_inputs[0].coin;
                model.pq_inputs[0].coin = PqTxOut::new(coin.value(), PARAMETERS, commitment);
                let mut model = model.balanced();
                let signature = key.sign(&model.pq_digests()[0], CONTEXT).unwrap();
                model.pq_inputs[0].script_sig = [pushed(&signature), pushed(&body.0)].concat();
                model
            })
            .collect()
    })
}

/// Verifies the selected PQ input as a validator does.
fn verify_input(model: &Model, index: usize) -> Result<(), PqInputError> {
    let pq: Vec<_> = model
        .pq_inputs
        .iter()
        .map(|i| (i.prevout.clone(), i.coin))
        .collect();
    model
        .build()
        .prepare_pq_inputs(&model.legacy_coins(), &pq)?
        .verify(index)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    /// A signature over PQ input 0's digest spends that input, and no longer spends it
    /// once any committed part changes. Another PQ input's script may change without
    /// affecting it.
    #[test]
    fn a_pq_signature_spends_only_the_transaction_it_signs(
        which in 0..SIGNED_MODELS,
        committed in proptest::sample::select(&Part::COMMITTED[..]),
        index in any::<Index>(),
        word in any::<u64>(),
        bytes in any::<[u8; 32]>(),
    ) {
        let model = &signed_models()[which];
        prop_assert_eq!(verify_input(model, 0), Ok(()));

        // Another PQ input's script is authorizing data, which the signature does not
        // cover.
        if model.pq_inputs.len() > 1 {
            let mut other = model.clone();
            let at = 1 + index.index(model.pq_inputs.len() - 1);
            other.pq_inputs[at].script_sig = other_bytes(&other.pq_inputs[at].script_sig, &bytes);
            prop_assert_eq!(verify_input(&other, 0), Ok(()));
        }

        let Some((changed, positions)) = change(model, committed, index, word, bytes) else {
            return Ok(());
        };
        // Keep the transparent delta equal to the coins spent less the outputs created, so
        // that the transaction can be prepared. A change of the fee stays as it is.
        let fee_delta = changed.fee_delta;
        let mut changed = changed.balanced();
        if committed == Part::FeeDelta {
            changed.fee_delta = fee_delta;
        }
        let signed_input = positions[0];
        let result = verify_input(&changed, signed_input);
        if changed.pq_inputs[signed_input].coin.commitment() == model.pq_inputs[0].coin.commitment() {
            // The body still matches the coin, so the signature itself is refused.
            prop_assert_eq!(
                result,
                Err(PqInputError::Output(spend_null_fail().unwrap_err())),
                "{:?}", committed
            );
        } else {
            prop_assert!(result.is_err(), "{:?}", committed);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// A v7 transaction with PQ inputs and outputs reads back as the transaction that was
    /// written: the same PQ inputs, scripts and outputs, the same identifiers, and the
    /// same bytes when written again.
    #[test]
    fn pq_inputs_and_outputs_round_trip_through_the_wire(model in arb_model()) {
        let tx = model.build();
        let authorized = TransactionData::<AuthorizedTx>::from_parts_v7_with_pq(
            tx.consensus_branch_id(),
            tx.lock_time(),
            tx.expiry_height(),
            tx.transparent_bundle().map(|b| Bundle {
                vin: b
                    .vin
                    .iter()
                    .map(|i| TxIn::from_parts(i.prevout().clone(), i.script_sig().clone(), i.sequence()))
                    .collect(),
                vout: b.vout.clone(),
                authorization: Authorized,
            }),
            None,
            None,
            None,
            tx.v7_fields().cloned().unwrap(),
            tx.pq_parts().cloned().map(|p| p.map_script_sigs::<Authorized>(|s| s)),
        )
        .unwrap()
        .freeze()
        .unwrap();

        let mut bytes = Vec::new();
        authorized.write(&mut bytes).unwrap();
        let read = crate::transaction::Transaction::read(&bytes[..], BranchId::Nu8).unwrap();
        prop_assert_eq!(read.pq_parts(), authorized.pq_parts());
        prop_assert_eq!(read.lock_time(), model.lock_time);
        check_roundtrip(authorized)?;
    }
}
