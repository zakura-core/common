// Signing and verifying the post-quantum inputs of v7 transactions, through
// `prepare_pq_inputs` and `PreparedPqInputs::verify`. These tests do not activate PQ
// validation or establish node acceptance.

use alloc::vec::Vec;

// The property tests keep their slow fixtures in `std` statics.
#[cfg(feature = "std")]
mod properties;
mod shared;

use crate::transaction::{
    TransactionData,
    pq::{PqInputError, pq_sighash, transparent_sighash},
    tests::{TestTransparentAuth, TestUnauthorized},
    v7::{PqParts, PqTxIn, PqTxOut, V7Fields},
};
use transparent::{
    address::Script,
    bundle::{Authorized, Bundle, OutPoint, TxIn, TxOut},
    pq::{
        ParameterSet,
        bonsai::{self as crypto, SigningKey},
        output,
    },
};
use zcash_protocol::{
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};
use zcash_script::{
    interpreter::Error as InterpreterError,
    pq as pq_script,
    script::{self, Code},
};

/// The parameter set of every PQ output these tests spend.
const PARAMETERS: ParameterSet = ParameterSet::Bonsai;
/// The context every PQ signature signs under.
const CONTEXT: &[u8] = output::SIGNING_CONTEXT;

fn program(key: &[u8]) -> Code {
    let mut bytes = vec![u8::try_from(key.len()).unwrap()];
    bytes.extend_from_slice(key);
    bytes.push(pq_script::OP_CHECKPQSIG);
    Code(bytes)
}

/// The shortest encoding of this payload. PQ inputs must use it, and a script body
/// means the same thing either way.
fn pushed(value: &[u8]) -> Vec<u8> {
    match value {
        [] => vec![0x00],                                       // OP_0
        [0x81] => vec![0x4f],                                   // OP_1NEGATE
        [byte] if (1..=16).contains(byte) => vec![0x50 + byte], // OP_1 ..= OP_16
        _ => {
            let mut input = if value.len() < 0x4c {
                vec![value.len() as u8]
            } else if value.len() < 0x100 {
                vec![0x4c, value.len() as u8]
            } else {
                let mut prefix = vec![0x4d];
                prefix.extend_from_slice(&u16::try_from(value.len()).unwrap().to_le_bytes());
                prefix
            };
            input.extend_from_slice(value);
            input
        }
    }
}

/// `<K1> CHECKPQSIG <K2> CHECKPQSIGADD ... <Kn> CHECKPQSIGADD <required>
/// NUMEQUAL`.
fn threshold_program(required: u8, keys: &[[u8; crypto::PUBLIC_KEY_BYTES]]) -> Code {
    let mut bytes = Vec::new();
    for (index, key) in keys.iter().enumerate() {
        bytes.extend(pushed(key));
        bytes.push(if index == 0 {
            pq_script::OP_CHECKPQSIG
        } else {
            pq_script::OP_CHECKPQSIGADD
        });
    }
    bytes.extend(pushed(&zcash_script::num::serialize(i64::from(required))));
    bytes.push(0x9c); // NUMEQUAL
    Code(bytes)
}

/// The arguments [`threshold_program`] takes: a signature or an empty item for each key,
/// the first key's on top of the stack.
fn slots(signatures: &[Option<&Vec<u8>>]) -> Vec<u8> {
    signatures
        .iter()
        .rev()
        .flat_map(|signature| signature.map_or_else(|| vec![0], |signature| pushed(signature)))
        .collect()
}

/// A v7 transaction with post-quantum inputs, and the PQ outputs they spend,
/// which a node would supply from its set of unspent outputs. They are kept beside the
/// transaction, where a test can change one, rather than in it.
struct Fixture {
    tx: TransactionData<TestUnauthorized>,
    spent: Vec<PqTxOut>,
}

impl core::ops::Deref for Fixture {
    type Target = TransactionData<TestUnauthorized>;

    fn deref(&self) -> &Self::Target {
        &self.tx
    }
}

impl core::ops::DerefMut for Fixture {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.tx
    }
}

fn transaction(body: &Code) -> Fixture {
    v7_transaction(body, 1)
}

/// A v7 transaction whose transparent bundle has `inputs` post-quantum inputs, each
/// spending its own 100-zatoshi PQ output committing to `body`, one 90-zatoshi legacy
/// output, and no legacy inputs.
fn v7_transaction(body: &Code, inputs: u32) -> Fixture {
    let spent = usize::try_from(inputs).unwrap();
    let transparent = Bundle {
        vin: vec![],
        vout: vec![TxOut::new(
            Zatoshis::const_from_u64(90),
            Script(Code(vec![0x51])),
        )],
        authorization: TestTransparentAuth {
            input_amounts: vec![],
            input_scriptpubkeys: vec![],
        },
    };
    let pq = PqParts::from_parts(
        (0..inputs)
            .map(|index| PqTxIn::from_parts(OutPoint::new([7; 32], index), Script::default(), 0))
            .collect(),
        vec![],
    );
    let released = i64::from(inputs) * 100 - 90;
    let mut fields = V7Fields::default();
    // One transparent delta: the PQ coins spent less the legacy output.
    fields.value_deltas.transparent = ZatBalance::const_from_i64(released);
    fields.value_deltas.fee = ZatBalance::const_from_i64(-released);
    let tx = TransactionData::from_parts_v7_with_pq(
        BranchId::Nu8,
        0,
        100u32.into(),
        Some(transparent),
        None,
        None,
        None,
        fields,
        Some(pq),
    )
    .expect("a PQ spend with matching deltas meets the v7 bundle rules");
    let output = output::PqOutput::committing_to(PARAMETERS, body).unwrap();
    let previous = PqTxOut::new(
        Zatoshis::const_from_u64(100),
        output.parameters(),
        *output.commitment(),
    );
    Fixture {
        tx,
        spent: vec![previous; spent],
    }
}

/// The PQ outputs the fixture's PQ inputs spend.
fn pq_previous_outputs(tx: &Fixture) -> Vec<PqTxOut> {
    tx.spent.clone()
}

/// The digest that the PQ input at `index` signs.
fn pq_digest(tx: &Fixture, index: usize) -> [u8; 32] {
    pq_sighash(&tx.tx, index, &[], &pq_previous_outputs(tx))
        .expect("the fixture's PQ inputs have digests")
}

/// Replaces the PQ input at `index`.
fn set_pq_input(
    tx: &mut Fixture,
    index: usize,
    prevout: OutPoint,
    script_sig: Script,
    sequence: u32,
) {
    tx.pq.as_mut().unwrap().inputs_mut()[index] = PqTxIn::from_parts(prevout, script_sig, sequence);
}

fn install_input(tx: &mut Fixture, input: &[u8]) {
    install_input_at(tx, 0, input)
}

fn install_input_at(tx: &mut Fixture, index: usize, input: &[u8]) {
    let previous = tx.pq_parts().unwrap().inputs()[index].clone();
    set_pq_input(
        tx,
        index,
        previous.prevout().clone(),
        Script(Code(input.to_vec())),
        previous.sequence(),
    );
}

fn signed_input(key: &SigningKey, tx: &Fixture, body: &Code, context: &[u8]) -> Vec<u8> {
    signed_input_at(key, tx, 0, body, context)
}

/// The serialized input spending the output at `index`: one `SIGHASH_ALL` signature over
/// that input's digest, then the body.
fn signed_input_at(
    key: &SigningKey,
    tx: &Fixture,
    index: usize,
    body: &Code,
    context: &[u8],
) -> Vec<u8> {
    let digest = pq_digest(tx, index);
    let signature = key.sign(&digest, context).unwrap();
    let mut input = pushed(&signature);
    input.extend_from_slice(&pushed(&body.0));
    input
}

/// A spend that its `CHECKPQSIG` ends with `error`.
fn checksig_error(error: InterpreterError) -> Result<bool, output::Error> {
    Err(output::Error::Pq(pq_script::Error::Script(
        script::Error::Interpreter(
            Some(zcash_script::opcode::PossiblyBad::Bad(
                zcash_script::opcode::Bad::Unknown(pq_script::OP_CHECKPQSIG),
            )),
            error,
        ),
    )))
}

/// What a non-empty signature that fails to verify does to a single-key spend.
fn spend_null_fail() -> Result<bool, output::Error> {
    checksig_error(InterpreterError::PqNullFail)
}

fn check(tx: &Fixture) -> Result<bool, output::Error> {
    check_at(tx, 0)
}

fn check_at(tx: &Fixture, index: usize) -> Result<bool, output::Error> {
    verify_on(tx, &[], &tx.spent, index)
}

/// Prepares `tx` with the outputs its legacy and PQ inputs spend, `legacy` and `pq`, and
/// verifies its PQ input at `index`. `Ok(false)` is a script that ended false.
fn verify_on(
    tx: &TransactionData<TestUnauthorized>,
    legacy: &[TxOut],
    pq: &[PqTxOut],
    index: usize,
) -> Result<bool, output::Error> {
    let prepared = tx
        .prepare_pq_inputs(legacy, &tx.paired_with_prevouts(pq))
        .expect("the previous outputs match the transparent delta");
    match prepared.verify(index) {
        Ok(()) => Ok(true),
        Err(PqInputError::ScriptFalse) => Ok(false),
        Err(PqInputError::Output(error)) => Err(error),
        other => panic!("expected a PQ spend with complete previous outputs: {other:?}"),
    }
}

#[test]
fn transaction_verifier_checks_the_input_and_its_previous_outputs() {
    let body = Code(vec![0x51]);
    let tx = transaction(&body);
    let spent = pq_previous_outputs(&tx);
    let prepared = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&spent))
        .unwrap();
    assert_eq!(prepared.verify(1), Err(PqInputError::MissingInput));
    assert_eq!(prepared.verify(usize::MAX), Err(PqInputError::MissingInput));
    assert_eq!(
        tx.prepare_pq_inputs(&[], &[]).err(),
        Some(PqInputError::PreviousOutputCount)
    );
    assert_eq!(
        tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&[spent[0], spent[0]]))
            .err(),
        Some(PqInputError::PreviousOutputCount)
    );
    // The transaction has no transparent inputs, so no transparent outputs are spent.
    let legacy = TxOut::new(spent[0].value(), Script(body.clone()));
    assert_eq!(
        tx.prepare_pq_inputs(&[legacy], &tx.paired_with_prevouts(&spent))
            .err(),
        Some(PqInputError::PreviousOutputCount)
    );
    // A transaction with two inputs needs both previous outputs at preparation.
    assert_eq!(
        v7_transaction(&body, 2)
            .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&spent))
            .err(),
        Some(PqInputError::PreviousOutputCount)
    );
    // A transaction without PQ inputs or outputs has nothing to prepare.
    let mut legacy_only = transaction(&body);
    legacy_only.pq = None;
    assert_eq!(
        legacy_only.prepare_pq_inputs(&[], &[]).err(),
        Some(PqInputError::MissingInput)
    );
    let false_body = Code(vec![0x00]);
    let mut declined = transaction(&false_body);
    install_input(&mut declined, &pushed(&false_body.0));
    assert_eq!(check(&declined), Ok(false));
}

/// Each PQ coin comes with the outpoint the caller found it at. Preparation refuses a
/// coin that is not at its input's previous output, so coins found out of order are an
/// error, not digests that commit to each coin in another input's place.
#[test]
fn preparation_refuses_a_coin_at_another_outpoint() {
    let body = Code(vec![0x51]);
    let tx = v7_transaction(&body, 2);
    let mut spent = tx.paired_with_prevouts(&tx.spent);
    assert!(tx.prepare_pq_inputs(&[], &spent).is_ok());
    spent.swap(0, 1);
    assert_eq!(
        tx.prepare_pq_inputs(&[], &spent).err(),
        Some(PqInputError::PreviousOutputMismatch { index: 0 })
    );
    spent.swap(0, 1);
    spent[1].0 = OutPoint::new([8; 32], 1);
    assert_eq!(
        tx.prepare_pq_inputs(&[], &spent).err(),
        Some(PqInputError::PreviousOutputMismatch { index: 1 })
    );
}

/// Preparing a transaction once gives each of its PQ inputs the digest that computing
/// everything for that input alone gives, and the same verdict: the inputs signed for
/// their own position verify, and one carrying another input's signature does not.
#[test]
fn prepared_inputs_match_the_per_input_digests_and_verdicts() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    let mut tx = v7_transaction(&body, 3);
    let signed: Vec<_> = (0..3)
        .map(|index| signed_input_at(&key, &tx, index, &body, CONTEXT))
        .collect();
    install_input_at(&mut tx, 0, &signed[0]);
    install_input_at(&mut tx, 1, &signed[0]);
    install_input_at(&mut tx, 2, &signed[2]);

    let spent = pq_previous_outputs(&tx);
    let prepared = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&spent))
        .unwrap();
    for index in 0..3 {
        let digest = prepared.input_digest(index);
        assert!(digest.is_some(), "PQ input {index} has a digest");
        assert_eq!(
            digest,
            pq_sighash(&tx, index, &[], &spent),
            "PQ input {index}"
        );
    }
    assert_eq!(prepared.verify(0), Ok(()));
    assert_eq!(check_at(&tx, 1), spend_null_fail());
    assert_eq!(prepared.verify(2), Ok(()));
    assert_eq!(prepared.verify(3), Err(PqInputError::MissingInput));

    // The node caches the prepared value beside an owned transaction and verifies
    // the inputs on several threads.
    fn shared_between_threads<T: Send + Sync + 'static>(_: &T) {}
    shared_between_threads(&prepared);
}

#[test]
fn prepared_verification_is_bound_to_the_original_payment() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    let mut tx = transaction(&body);
    let signed = signed_input(&key, &tx, &body, CONTEXT);
    install_input(&mut tx, &signed);
    let original = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
        .unwrap();

    // Redirect the payment without changing the inputs, their scripts or the fee.
    tx.transparent_bundle.as_mut().unwrap().vout[0] =
        TxOut::new(Zatoshis::const_from_u64(90), Script(Code(vec![0x52])));
    let redirected = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
        .unwrap();
    assert_ne!(original.input_digest(0), redirected.input_digest(0));
    assert_eq!(
        redirected.verify(0),
        Err(PqInputError::Output(spend_null_fail().unwrap_err()))
    );

    // A later script change cannot replace the authorization already prepared either.
    install_input(&mut tx, &[]);
    drop(tx);
    assert_eq!(original.verify(0), Ok(()));
}

/// A 2-of-3 `CHECKPQSIGADD` body accepts each pair of signers, each in its own slot.
#[test]
fn serialized_threshold_authenticates_each_signer_in_its_own_slot() {
    let keys: Vec<_> = (3..=5)
        .map(|seed| SigningKey::from_seed(crypto::KeyMode::Regular, &[seed; crypto::SEED_BYTES]))
        .collect();
    let body = threshold_program(
        2,
        &keys.iter().map(SigningKey::public_key).collect::<Vec<_>>(),
    );
    let mut tx = v7_transaction(&body, 1);
    let signatures: Vec<_> = keys
        .iter()
        .map(|key| {
            let mut input = signed_input(key, &tx, &body, CONTEXT);
            input.truncate(input.len() - pushed(&body.0).len());
            input
        })
        .collect();
    // The serialized signature pushes, unwrapped back into payloads for `slots`.
    let payloads: Vec<Vec<u8>> = signatures.iter().map(|push| push[3..].to_vec()).collect();
    for pair in [[0, 1], [0, 2], [1, 2]] {
        let chosen: Vec<_> = (0..3)
            .map(|index| pair.contains(&index).then(|| &payloads[index]))
            .collect();
        install_input(&mut tx, &[slots(&chosen), pushed(&body.0)].concat());
        assert_eq!(check(&tx), Ok(true), "signers {pair:?}");
    }
    // A signature in another key's slot is a failed signature, not a skipped one.
    let crossed = [Some(&payloads[1]), Some(&payloads[0]), None];
    install_input(&mut tx, &[slots(&crossed), pushed(&body.0)].concat());
    assert_eq!(check(&tx), spend_null_fail());
    let mut forged = payloads[0].clone();
    forged[0] ^= 1;
    let forged = [Some(&forged), None, Some(&payloads[2])];
    install_input(&mut tx, &[slots(&forged), pushed(&body.0)].concat());
    assert_eq!(check(&tx), spend_null_fail());
}

#[test]
fn a_pq_spend_rejects_the_old_suffixed_signature() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    let mut tx = transaction(&body);
    let mut signature = key.sign(&pq_digest(&tx, 0), CONTEXT).unwrap();
    signature.push(1);
    install_input(&mut tx, &[pushed(&signature), pushed(&body.0)].concat());
    assert_eq!(
        check(&tx),
        Err(output::Error::Pq(zcash_script::pq::Error::PushSize))
    );
}

#[test]
fn a_v7_signature_is_bound_to_its_input_position() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    // Two inputs that differ in nothing but their position: the same previous output,
    // and so the same amount and script, and the same sequence number. No transaction
    // with a repeated input is valid, but its digests are defined, and here the
    // repetition leaves the position as the only thing that can tell them apart.
    let mut tx = v7_transaction(&body, 2);
    let first = tx.pq_parts().unwrap().inputs()[0].clone();
    set_pq_input(
        &mut tx,
        1,
        first.prevout().clone(),
        Script::default(),
        first.sequence(),
    );
    let inputs = tx.pq_parts().unwrap().inputs();
    assert_eq!(inputs[0].prevout(), inputs[1].prevout());
    assert_eq!(inputs[0].sequence(), inputs[1].sequence());
    let spent = pq_previous_outputs(&tx);
    assert_eq!(spent[0], spent[1]);

    let digests: Vec<_> = (0..2).map(|index| pq_digest(&tx, index)).collect();
    assert_ne!(
        digests[0], digests[1],
        "the digest does not depend on the input's position"
    );

    let inputs: Vec<_> = (0..2)
        .map(|index| signed_input_at(&key, &tx, index, &body, CONTEXT))
        .collect();
    for (index, input) in inputs.iter().enumerate() {
        install_input_at(&mut tx, index, input);
    }
    for index in 0..2 {
        assert_eq!(check_at(&tx, index), Ok(true), "input {index}");
    }

    // Each signature moved to the other position, where everything it signed is the
    // same except the position: neither spends there.
    for index in 0..2 {
        install_input_at(&mut tx, index, &inputs[1 - index]);
    }
    for index in 0..2 {
        assert_eq!(check_at(&tx, index), spend_null_fail(), "input {index}");
    }
}

/// The fixture as an authorized transaction, which can be written to the wire.
fn authorized(tx: &Fixture) -> crate::transaction::Transaction {
    use crate::transaction::Authorized as AuthorizedTransaction;

    let bundle = tx.transparent_bundle().unwrap();
    TransactionData::<AuthorizedTransaction>::from_parts_v7_with_pq(
        tx.transaction_branch(),
        tx.lock_time(),
        tx.expiry_height(),
        Some(Bundle {
            vin: vec![],
            vout: bundle.vout.clone(),
            authorization: Authorized,
        }),
        None,
        None,
        None,
        tx.v7_fields()
            .cloned()
            .expect("the fixture built a v7 transaction, which has v7 fields"),
        tx.pq_parts()
            .cloned()
            .map(|b| b.map_script_sigs::<Authorized>(|script_sig| script_sig)),
    )
    .expect("the same parts met the v7 bundle rules when the fixture built them")
    .freeze()
    .expect("a v7 transaction under NU8 can be identified")
}

/// A transaction that spends only PQ coins keeps its lock time on the wire, after its
/// PQ lists, so a timelocked PQ script it satisfies still verifies once read back.
#[test]
fn a_pq_only_spend_keeps_its_lock_time_on_the_wire() {
    use crate::transaction::Transaction;

    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let mut body = vec![0x01, 100, 0xb1, 0x75]; // 100 CLTV DROP
    body.extend_from_slice(&program(&key.public_key()).0);
    let body = Code(body);
    let mut tx = transaction(&body);
    assert!(tx.transparent_bundle().unwrap().vin.is_empty());
    tx.lock_time = 100;
    let input = signed_input(&key, &tx, &body, CONTEXT);
    install_input(&mut tx, &input);

    let mut wire = Vec::new();
    authorized(&tx).write(&mut wire).unwrap();
    let parsed = Transaction::read(&wire[..], BranchId::Nu8).unwrap();
    assert_eq!(parsed.lock_time(), 100);
    assert_eq!(
        parsed
            .prepare_pq_inputs(&[], &parsed.paired_with_prevouts(&pq_previous_outputs(&tx)))
            .unwrap()
            .verify(0),
        Ok(())
    );
}

/// A signature made for one transaction and one committed script spends nothing else.
#[test]
fn serialized_spend_authenticates_the_committed_script_and_transaction() {
    type Mutation = fn(&mut Fixture);

    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    let mut tx = v7_transaction(&body, 1);
    let input = signed_input(&key, &tx, &body, CONTEXT);
    install_input(&mut tx, &input);
    assert_eq!(check(&tx), Ok(true));

    let mutations: [Mutation; 8] = [
        |tx| {
            let fields = tx.v7.as_mut().unwrap();
            fields.value_deltas.fee = ZatBalance::const_from_i64(-9);
        },
        |tx: &mut Fixture| tx.lock_time += 1,
        |tx: &mut Fixture| tx.expiry_height = 101u32.into(),
        |tx: &mut Fixture| {
            // Another script at the same value leaves every delta as it was, so only
            // the output itself changes what the signature covers.
            tx.transparent_bundle.as_mut().unwrap().vout[0] =
                TxOut::new(Zatoshis::const_from_u64(90), Script(Code(vec![0x52])));
        },
        |tx: &mut Fixture| {
            // A PQ output with no value leaves every delta as it was, so only the
            // output itself changes what the signature covers.
            let parts = tx.pq.take().unwrap();
            let output = PqTxOut::new(Zatoshis::ZERO, PARAMETERS, [1; 32]);
            tx.pq = Some(PqParts::from_parts(parts.inputs().to_vec(), vec![output]));
        },
        |tx: &mut Fixture| {
            // The transparent delta follows the spent value, so the change reaches
            // the signature rather than the transaction rules.
            let spent = tx.spent[0];
            tx.spent[0] = PqTxOut::new(
                Zatoshis::const_from_u64(101),
                spent.parameters(),
                *spent.commitment(),
            );
            let fields = tx.v7.as_mut().unwrap();
            fields.value_deltas.transparent = ZatBalance::const_from_i64(101 - 90);
            fields.value_deltas.fee = ZatBalance::const_from_i64(-11);
        },
        |tx: &mut Fixture| {
            set_pq_input(tx, 0, OutPoint::new([8; 32], 0), Script::default(), 0);
        },
        |tx: &mut Fixture| {
            set_pq_input(tx, 0, OutPoint::new([7; 32], 0), Script::default(), 1);
        },
    ];
    let signed_digest = pq_digest(&tx, 0);
    for (index, mutate) in mutations.into_iter().enumerate() {
        let mut changed = v7_transaction(&body, 1);
        mutate(&mut changed);
        // The change leaves the digest defined and makes it a different one, so the
        // rejection below is a signature over another message and not a missing one.
        let changed_digest = pq_digest(&changed, 0);
        assert_ne!(
            changed_digest, signed_digest,
            "change {index} did not change the digest"
        );
        install_input(&mut changed, &input);
        assert_eq!(check(&changed), spend_null_fail(), "change {index}");
    }
    // The digest also commits to the spent coin's commitment. A coin with another one
    // would fail the commitment check before any signature, so only the digest is
    // compared here.
    let spent = pq_previous_outputs(&tx);
    let other_commitment = PqTxOut::new(spent[0].value(), spent[0].parameters(), [0; 32]);
    assert_ne!(
        pq_sighash(&tx, 0, &[], &[other_commitment]),
        Some(signed_digest)
    );

    // A body that runs the same way in other bytes is another output, which the
    // signature does not spend.
    let mut changed_body = vec![0x61]; // NOP
    changed_body.extend_from_slice(&body.0);
    let changed_body = Code(changed_body);
    let mut substituted = input[..input.len() - pushed(&body.0).len()].to_vec();
    substituted.extend_from_slice(&pushed(&changed_body.0));
    let mut changed_tx = v7_transaction(&changed_body, 1);
    install_input(&mut changed_tx, &substituted);
    assert_eq!(check(&changed_tx), spend_null_fail());
}

/// Each PQ signature commits to every coin the transaction spends, legacy and PQ, and its
/// context keeps it apart from a legacy input's signature in the same bundle.
#[test]
fn a_pq_signature_commits_to_every_coin_spent() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    // One legacy input spending 50 zatoshis, and two PQ inputs spending 100 and 200.
    let legacy = [TxOut::new(
        Zatoshis::const_from_u64(50),
        Script(Code(vec![0x51])),
    )];
    let mut tx = v7_transaction(&body, 2);
    tx.spent[1] = PqTxOut::new(
        Zatoshis::const_from_u64(200),
        PARAMETERS,
        *tx.spent[0].commitment(),
    );
    let bundle = tx.transparent_bundle.as_mut().unwrap();
    bundle.vin = vec![TxIn::from_parts(
        OutPoint::new([1; 32], 0),
        Script::default(),
        0,
    )];
    bundle.authorization = TestTransparentAuth {
        input_amounts: vec![legacy[0].value()],
        input_scriptpubkeys: vec![legacy[0].script_pubkey().clone()],
    };
    let fields = tx.v7.as_mut().unwrap();
    fields.value_deltas.transparent = ZatBalance::const_from_i64(50 + 100 + 200 - 90);
    fields.value_deltas.fee = ZatBalance::const_from_i64(-(50 + 100 + 200 - 90));
    let pq = tx.spent.clone();

    let signed = |digest: [u8; 32]| {
        let signature = key.sign(&digest, CONTEXT).unwrap();
        [pushed(&signature), pushed(&body.0)].concat()
    };
    for index in 0..2 {
        let input = signed(pq_sighash(&tx, index, &legacy, &pq).unwrap());
        install_input_at(&mut tx, index, &input);
    }
    for index in 0..2 {
        assert_eq!(verify_on(&tx, &legacy, &pq, index), Ok(true));
    }

    // Another value for the other PQ coin changes input 0's digest. Preparation refuses
    // it first, since it no longer matches the transparent delta.
    let mut other_value = pq.clone();
    other_value[1] = PqTxOut::new(
        Zatoshis::const_from_u64(201),
        PARAMETERS,
        *pq[1].commitment(),
    );
    assert_ne!(
        pq_sighash(&tx, 0, &legacy, &other_value),
        pq_sighash(&tx, 0, &legacy, &pq)
    );
    assert_eq!(
        tx.prepare_pq_inputs(&legacy, &tx.paired_with_prevouts(&other_value))
            .err(),
        Some(PqInputError::TransparentDeltaMismatch)
    );
    // With the PQ coins' values swapped the delta still matches, but each signature
    // commits to its own coin's value.
    let swapped = [pq[1], pq[0]];
    for index in 0..2 {
        assert_eq!(verify_on(&tx, &legacy, &swapped, index), spend_null_fail());
    }
    // Another script for the legacy coin leaves the delta alone and changes every digest.
    let other_script = [TxOut::new(legacy[0].value(), Script(Code(vec![0x52])))];
    assert_eq!(verify_on(&tx, &other_script, &pq, 0), spend_null_fail());

    // The legacy and PQ digests of input 0 are in the same bundle, (0, 0), and the PQ
    // context tag keeps them apart: the PQ key's signature over the legacy digest does
    // not spend the PQ coin.
    let legacy_digest = transparent_sighash(&tx, 0, &legacy, &pq).unwrap();
    assert_ne!(Some(legacy_digest), pq_sighash(&tx, 0, &legacy, &pq));
    install_input_at(&mut tx, 0, &signed(legacy_digest));
    assert_eq!(verify_on(&tx, &legacy, &pq, 0), spend_null_fail());
}

#[test]
fn output_spends_retain_absolute_locktime() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let mut body = vec![0x01, 100, 0xb1, 0x75]; // 100 CLTV DROP
    body.extend_from_slice(&program(&key.public_key()).0);
    let body = Code(body);
    let mut tx = transaction(&body);
    tx.lock_time = 100;
    let input = signed_input(&key, &tx, &body, CONTEXT);
    install_input(&mut tx, &input);
    assert_eq!(check(&tx), Ok(true));
    tx.lock_time = 99;
    assert!(matches!(
        check(&tx),
        Err(output::Error::Pq(pq_script::Error::Script(
            script::Error::Interpreter(_, InterpreterError::UnsatisfiedLockTime)
        )))
    ));
    tx.lock_time = 100;
    set_pq_input(
        &mut tx,
        0,
        OutPoint::new([7; 32], 0),
        Script(Code(input)),
        u32::MAX,
    );
    assert!(matches!(
        check(&tx),
        Err(output::Error::Pq(pq_script::Error::Script(
            script::Error::Interpreter(_, InterpreterError::UnsatisfiedLockTime)
        )))
    ));
}

#[test]
fn pq_signatures_commit_to_the_wallet_replay_domain() {
    use crate::transaction::Transaction;
    use crate::transaction::TransactionBranch;
    let raw = 0x01020304;
    let future = TransactionBranch::compatible_nu8(raw).unwrap();
    assert!(BranchId::try_from(raw).is_err());
    assert!(TransactionBranch::compatible_nu8(BranchId::Nu8.into()).is_none());
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let body = program(&key.public_key());
    let mut tx = transaction(&body);
    tx.branch = future;
    let input = signed_input(&key, &tx, &body, CONTEXT);
    install_input(&mut tx, &input);
    let mut wire = Vec::new();
    authorized(&tx).write(&mut wire).unwrap();
    assert!(Transaction::read(&wire[..], BranchId::Nu8).is_err());
    assert!(
        Transaction::read_for_branch(
            &wire[..],
            TransactionBranch::compatible_nu8(raw + 1).unwrap()
        )
        .is_err()
    );
    let parsed = Transaction::read_for_branch(&wire[..], future).unwrap();
    assert_eq!(parsed.transaction_branch(), future);
    assert_eq!(parsed.consensus_branch_id(), BranchId::Nu8);
    let previous = parsed.paired_with_prevouts(&pq_previous_outputs(&tx));
    assert_eq!(
        parsed.prepare_pq_inputs(&[], &previous).unwrap().verify(0),
        Ok(())
    );
    tx.branch = BranchId::Nu8.into();
    let old = authorized(&tx);
    assert_ne!(parsed.txid(), old.txid());
    assert!(
        old.prepare_pq_inputs(&[], &previous)
            .unwrap()
            .verify(0)
            .is_err()
    );
}
