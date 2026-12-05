// Library integration for supplied programs and for scripts authenticated against the
// PQ output that commits to them. These tests do not activate PQ validation or
// establish node acceptance.

use alloc::vec::Vec;

use crate::transaction::tests::{TestTransparentAuth, TestUnauthorized};
use self::crypto::SigningKey;
use crate::transaction::{
    TransactionData, TxVersion,
    sighash::{SighashError, SignableInput, signature_hash},
    txid::TxIdDigester,
    v7::V7Fields,
};
use transparent::{
    address::Script,
    bundle::{Bundle, OutPoint, TxIn, TxOut},
    pq::{self},
    sighash::{self, SighashType},
};
use zcash_protocol::{
    consensus::{BranchId, NetworkType},
    value::{ZatBalance, Zatoshis},
};
use zcash_script::{
    interpreter::{CallbackTransactionSignatureChecker, Error as InterpreterError, Flags},
    pq as pq_script,
    script::{self, Code},
    signature::HashType,
};

/// The network the script tests spend on, and the context its signatures sign under.
const NETWORK: NetworkType = NetworkType::Main;
const CONTEXT: &[u8] = pq::output::signing_context(NETWORK, PARAMETERS);

fn program(key: &[u8]) -> Code {
    let mut bytes = vec![u8::try_from(key.len()).unwrap()];
    bytes.extend_from_slice(key);
    bytes.push(pq_script::OP_CHECKBONSAISIG);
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

fn transaction(key: &[u8]) -> TransactionData<TestUnauthorized> {
    transaction_with_program(&program(key))
}

fn transaction_with_program(code: &Code) -> TransactionData<TestUnauthorized> {
    spending_transaction(TxVersion::V7, BranchId::Nu8, code, 1)
}

/// A transaction of `version` with `inputs` transparent inputs, each spending its own
/// 100-zatoshi output locked by `code`, and one 90-zatoshi output. Only v5, v6 and v7
/// are built here: v7 to spend, and v5 and v6 to show they cannot.
fn spending_transaction(
    version: TxVersion,
    branch: BranchId,
    code: &Code,
    inputs: u32,
) -> TransactionData<TestUnauthorized> {
    let spent = usize::try_from(inputs).unwrap();
    let bundle = Bundle {
        vin: (0..inputs)
            .map(|index| TxIn::from_parts(OutPoint::new([7; 32], index), Script::default(), 0))
            .collect(),
        vout: vec![TxOut::new(
            Zatoshis::const_from_u64(90),
            Script(Code(vec![0x51])),
        )],
        authorization: TestTransparentAuth {
            input_amounts: vec![Zatoshis::const_from_u64(100); spent],
            input_scriptpubkeys: vec![Script(code.clone()); spent],
        },
    };
    match version {
        TxVersion::V5 => TransactionData::from_parts(
            version,
            branch,
            0,
            100u32.into(),
            Some(bundle),
            None,
            None,
            None,
        ),
        TxVersion::V6 => {
            TransactionData::from_parts_v6(branch, 0, 100u32.into(), Some(bundle), None, None, None)
        }
        TxVersion::V7 => {
            // A v7 transaction states what its transparent bundle releases and the fee
            // that takes it.
            let released = i64::from(inputs) * 100 - 90;
            let mut fields = V7Fields::default();
            fields.value_deltas.transparent = ZatBalance::const_from_i64(released);
            fields.value_deltas.fee = ZatBalance::const_from_i64(-released);
            TransactionData::from_parts_v7(
                branch,
                0,
                100u32.into(),
                Some(bundle),
                None,
                None,
                None,
                fields,
            )
            .expect(
                "a transparent-only transaction with a matching delta meets the v7 bundle rules",
            )
        }
        other => panic!("these tests build only v5, v6 and v7 transactions, not {other:?}"),
    }
}

fn digest(tx: &TransactionData<TestUnauthorized>, selector: u8) -> Option<[u8; 32]> {
    let previous = &tx
        .transparent_bundle()
        .unwrap()
        .authorization
        .input_scriptpubkeys[0];
    digest_with_script(tx, selector, previous)
}

fn digest_with_script(
    tx: &TransactionData<TestUnauthorized>,
    selector: u8,
    script_code: &Script,
) -> Option<[u8; 32]> {
    // A digest the transaction's version does not define means there is nothing to sign.
    input_digest(tx, 0, selector, script_code)?.ok()
}

/// The digest a signature with hash type `selector` signs for the input at `index`, under
/// the rules of the transaction's own version. `None` is an undefined hash type byte. An
/// error comes from the transaction's signature digest implementation.
fn input_digest(
    tx: &TransactionData<TestUnauthorized>,
    index: usize,
    selector: u8,
    script_code: &Script,
) -> Option<Result<[u8; 32], SighashError>> {
    let bundle = tx.transparent_bundle().unwrap();
    let hash_type = SighashType::parse(selector)?;
    let previous = &bundle.authorization.input_scriptpubkeys[index];
    let input = sighash::SignableInput::from_parts(
        bundle,
        hash_type,
        index,
        script_code,
        previous,
        bundle.authorization.input_amounts[index],
    )
    .unwrap();
    Some(
        signature_hash(
            tx,
            &SignableInput::Transparent(input),
            &tx.digest(TxIdDigester),
        )
        .map(|digest| *digest.as_ref()),
    )
}

mod output_spends {
    use super::*;
    use crate::transaction::{
        pq::{PqInputError, pq_sighash},
        v7::{PqParts, PqTxIn, PqTxOut},
    };
    use transparent::{bundle::Authorized, pq::output};
    fn context() -> &'static [u8] {
        output::signing_context(NETWORK, PARAMETERS)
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

    /// A v7 transaction whose `inputs` inputs each spend an output committing to `body`.
    fn v7_transaction(body: &Code, inputs: u32) -> Fixture {
        transaction_of(TxVersion::V7, BranchId::Nu8, body, inputs)
    }

    /// A v7 transaction whose transparent bundle has `inputs` post-quantum inputs, each
    /// spending its own 100-zatoshi PQ output committing to `body`, one 90-zatoshi legacy
    /// output, and no legacy inputs.
    fn transaction_of(version: TxVersion, branch: BranchId, body: &Code, inputs: u32) -> Fixture {
        assert_eq!(version, TxVersion::V7, "only a v7 transaction has PQ inputs");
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
            branch,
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
        tx.pq.as_mut().unwrap().inputs_mut()[index] =
            PqTxIn::from_parts(prevout, script_sig, sequence);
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

    fn signed_input(
        key: &SigningKey,
        tx: &Fixture,
        body: &Code,
        selector: u8,
        context: &[u8],
    ) -> Vec<u8> {
        signed_input_at(key, tx, 0, body, selector, context)
    }

    /// The serialized input spending the output at `index`: one signature over that
    /// input's digest, then the body.
    fn signed_input_at(
        key: &SigningKey,
        tx: &Fixture,
        index: usize,
        body: &Code,
        selector: u8,
        context: &[u8],
    ) -> Vec<u8> {
        // A PQ digest takes no hash type: the rules refuse every byte but `SIGHASH_ALL`.
        let digest = pq_digest(tx, index);
        let mut signature = key.sign(&digest, context).unwrap();
        signature.push(selector);
        let mut input = pushed(&signature);
        input.extend_from_slice(&pushed(&body.0));
        input
    }

    fn spend_null_fail() -> Result<bool, output::Error> {
        null_fail().map_err(output::Error::Pq)
    }

    /// A spend that its `CHECKBONSAISIG` ends with `error`.
    fn checksig_error(error: InterpreterError) -> Result<bool, output::Error> {
        Err(output::Error::Pq(pq_script::Error::Script(
            script::Error::Interpreter(
                Some(zcash_script::opcode::PossiblyBad::Bad(
                    zcash_script::opcode::Bad::Unknown(pq_script::OP_CHECKBONSAISIG),
                )),
                error,
            ),
        )))
    }

    fn check(tx: &Fixture) -> Result<bool, output::Error> {
        check_at(tx, 0)
    }

    fn check_at(tx: &Fixture, index: usize) -> Result<bool, output::Error> {
        let prepared = tx
            .prepare_pq_inputs(&[], &pq_previous_outputs(tx))
            .expect("the fixture's previous outputs match its transparent delta");
        match prepared.verify(tx, NETWORK, index) {
            Ok(()) => Ok(true),
            Err(PqInputError::ScriptFalse) => Ok(false),
            Err(PqInputError::Output(error)) => Err(error),
            other => panic!("expected a PQ spend with complete previous outputs: {other:?}"),
        }
    }

    /// The v7 rules hold PQ inputs and outputs to the same rules as legacy ones, under one
    /// transparent delta: no input has a null previous output, the delta never takes back
    /// more than the legacy and PQ outputs create, and without legacy or PQ inputs it is
    /// exactly minus their value.
    #[test]
    fn transaction_rules_check_pq_inputs_and_outputs_under_the_transparent_delta() {
        use crate::transaction::v7::TransactionRuleError as E;

        let body = Code(vec![0x51]);
        let tx = transaction(&body);
        assert_eq!(tx.check_v7_transaction_rules(), Ok(()));

        let mut null = transaction(&body);
        set_pq_input(&mut null, 0, OutPoint::NULL, Script::default(), 0);
        assert_eq!(null.check_v7_transaction_rules(), Err(E::NullPrevout));

        // With PQ inputs, a delta below minus the legacy output's value.
        let mut below = transaction(&body);
        below.v7.as_mut().unwrap().value_deltas.transparent = ZatBalance::const_from_i64(-91);
        assert_eq!(below.check_v7_transaction_rules(), Err(E::TransparentDeltaMismatch));

        // Without inputs, any delta but minus the value of the legacy output (90) and the
        // PQ output (10).
        let output = PqTxOut::new(
            Zatoshis::const_from_u64(10),
            PARAMETERS,
            tx_output_commitment(&body),
        );
        for (delta, result) in [
            (-100, Ok(())),
            (-99, Err(E::TransparentDeltaMismatch)),
            (-101, Err(E::TransparentDeltaMismatch)),
        ] {
            let mut other = transaction(&body);
            other.pq = Some(PqParts::from_parts(vec![], vec![output]));
            other.v7.as_mut().unwrap().value_deltas.transparent =
                ZatBalance::const_from_i64(delta);
            let rules = other.check_v7_transaction_rules();
            if result.is_ok() {
                // The other rules may still reject the edited transaction, but not for
                // its transparent delta.
                assert_ne!(rules, Err(E::TransparentDeltaMismatch), "delta {delta}");
            } else {
                assert_eq!(rules, result, "delta {delta}");
            }
        }
    }

    /// The commitment of the PQ outputs the fixture spends.
    fn tx_output_commitment(body: &Code) -> [u8; 32] {
        *output::PqOutput::committing_to(PARAMETERS, body)
            .unwrap()
            .commitment()
    }

    #[test]
    fn transaction_verifier_checks_the_input_and_its_previous_outputs() {
        let body = Code(vec![0x51]);
        let tx = transaction(&body);
        let spent = pq_previous_outputs(&tx);
        let prepared = tx.prepare_pq_inputs(&[], &spent).unwrap();
        assert_eq!(prepared.verify(&tx, NETWORK, 1), Err(PqInputError::MissingInput));
        assert_eq!(prepared.verify(&tx, NETWORK, usize::MAX), Err(PqInputError::MissingInput));
        assert_eq!(tx.prepare_pq_inputs(&[], &[]).err(), Some(PqInputError::PreviousOutputCount));
        assert_eq!(
            tx.prepare_pq_inputs(&[], &[spent[0], spent[0]]).err(),
            Some(PqInputError::PreviousOutputCount)
        );
        // The transaction has no transparent inputs, so no transparent outputs are spent.
        let legacy = TxOut::new(spent[0].value(), Script(body.clone()));
        assert_eq!(
            tx.prepare_pq_inputs(&[legacy], &spent).err(),
            Some(PqInputError::PreviousOutputCount)
        );
        // Outputs prepared for one PQ input do not verify a transaction with two.
        let two = v7_transaction(&body, 2);
        assert_eq!(prepared.verify(&two, NETWORK, 0), Err(PqInputError::PreviousOutputCount));
        let false_body = Code(vec![0x00]);
        let mut declined = transaction(&false_body);
        install_input(&mut declined, &pushed(&false_body.0));
        assert_eq!(check(&declined), Ok(false));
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
            .map(|index| signed_input_at(&key, &tx, index, &body, sighash::SIGHASH_ALL, context()))
            .collect();
        install_input_at(&mut tx, 0, &signed[0]);
        install_input_at(&mut tx, 1, &signed[0]);
        install_input_at(&mut tx, 2, &signed[2]);

        let spent = pq_previous_outputs(&tx);
        let prepared = tx.prepare_pq_inputs(&[], &spent).unwrap();
        for index in 0..3 {
            let digest = prepared.input_digest(&tx, index);
            assert!(digest.is_some(), "PQ input {index} has a digest");
            assert_eq!(digest, pq_sighash(&tx, index, &[], &spent), "PQ input {index}");
        }
        assert_eq!(prepared.verify(&tx, NETWORK, 0), Ok(()));
        assert_eq!(check_at(&tx, 1), spend_null_fail());
        assert_eq!(prepared.verify(&tx, NETWORK, 2), Ok(()));
        assert_eq!(prepared.verify(&tx, NETWORK, 3), Err(PqInputError::MissingInput));

        // The node caches the prepared value beside an owned transaction and verifies
        // the inputs on several threads.
        fn shared_between_threads<T: Send + Sync + 'static>(_: &T) {}
        shared_between_threads(&prepared);
    }

    /// A legacy script of the shape PQ outputs once had inside the transparent bundle:
    /// `OP_0 OP_1` and a push of the body's 32-byte commitment. Nothing gives it a meaning of
    /// its own any more: it is an ordinary legacy script.
    fn old_output_shape(body: &Code) -> Code {
        let output = output::PqOutput::committing_to(PARAMETERS, body).unwrap();
        let mut bytes = vec![0x00, 0x51, 0x20];
        bytes.extend_from_slice(output.commitment());
        Code(bytes)
    }

    /// Only a v7 transaction's PQ input spends a PQ output. A legacy transparent input of
    /// any version, even one spending a legacy output shaped like the old PQ output, is no
    /// PQ input.
    #[test]
    fn only_a_v7_transaction_can_spend_a_pq_output() {
        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let body = program(&key.public_key());
        let old_shape = old_output_shape(&body);
        for version in [TxVersion::V5, TxVersion::V6, TxVersion::V7] {
            let tx = spending_transaction(version, BranchId::Nu8, &old_shape, 1);
            let spent = TxOut::new(Zatoshis::const_from_u64(100), Script(old_shape.clone()));
            assert_eq!(
                tx.prepare_pq_inputs(&[spent], &[]).err(),
                Some(PqInputError::MissingInput),
                "{version:?}"
            );
        }
        let mut tx = v7_transaction(&body, 1);
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
        install_input(&mut tx, &input);
        assert_eq!(check(&tx), Ok(true));
    }

    /// A 2-of-3 `CHECKBONSAISIGADD` body accepts each pair of signers, each in its own slot.
    #[test]
    fn serialized_threshold_authenticates_each_signer_in_its_own_slot() {
        let keys: Vec<_> = (3..=5)
            .map(|seed| SigningKey::from_seed(crypto::KeyMode::Regular, &[seed; crypto::SEED_BYTES]))
            .collect();
        let body = threshold_program(
            2,
            &keys.iter().map(SigningKey::public_key).collect::<Vec<_>>(),
            false,
        );
        let mut tx = v7_transaction(&body, 1);
        let signatures: Vec<_> = keys
            .iter()
            .map(|key| {
                let mut input =
                    signed_input(key, &tx, &body, sighash::SIGHASH_ALL, context());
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

    /// The serialized input with its one signature's hash type byte replaced. The
    /// signature is the last byte before the pushed body.
    fn with_hash_type(input: &[u8], body: &Code, selector: u8) -> Vec<u8> {
        let mut changed = input.to_vec();
        let position = input.len() - pushed(&body.0).len() - 1;
        changed[position] = selector;
        changed
    }

    /// Every value the hash type byte of a v7 signature can take: only `SIGHASH_ALL`
    /// spends.
    #[test]
    fn a_v7_signature_must_name_sighash_all() {
        use zcash_script::signature::{Error as SignatureError, InvalidHashType};

        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let body = program(&key.public_key());
        let mut tx = v7_transaction(&body, 1);
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());

        let undefined =
            |invalid| checksig_error(InterpreterError::from(SignatureError::from(invalid)));
        let (mut refused_for_the_rule, mut refused_as_undefined) = (0, 0);
        for selector in 0..=u8::MAX {
            // The signature is valid for the v7 transaction, so each rejection there is
            // for the hash type byte alone.
            install_input(&mut tx, &with_hash_type(&input, &body, selector));
            let in_v7 = check(&tx);
            let case = format!("hash type {selector:#04x}");
            // Bits no hash type uses.
            let extra_bits = selector & 0x7c;
            if selector == sighash::SIGHASH_ALL {
                assert_eq!(in_v7, Ok(true), "{case}");
            } else if extra_bits != 0 {
                // Not a hash type in any version.
                let expected = undefined(InvalidHashType::ExtraBitsSet(i32::from(extra_bits)));
                assert_eq!(in_v7, expected, "{case}");
                refused_as_undefined += 1;
            } else if selector & 0x03 == 0 {
                // No output selection (0x00 and 0x80): not a hash type in any version.
                let expected = undefined(InvalidHashType::InvalidSignedOutputs);
                assert_eq!(in_v7, expected, "{case}");
                refused_as_undefined += 1;
            } else {
                // NONE, SINGLE, and the ANYONECANPAY forms of all three: hash types
                // ZIP 244 defines, which a v7 signature may not name. The spend is
                // refused for the hash type before any digest is looked for.
                assert_eq!(
                    in_v7,
                    checksig_error(InterpreterError::SigHashNotAll),
                    "{case}"
                );
                refused_for_the_rule += 1;
            }
        }
        assert_eq!((refused_for_the_rule, refused_as_undefined), (5, 250));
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
        set_pq_input(&mut tx, 1, first.prevout().clone(), Script::default(), first.sequence());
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
            .map(|index| signed_input_at(&key, &tx, index, &body, sighash::SIGHASH_ALL, context()))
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
            assert_eq!(
                check_at(&tx, index),
                spend_null_fail(),
                "input {index}"
            );
        }
    }

    /// The fixture as an authorized transaction, which can be written to the wire.
    fn authorized(tx: &Fixture) -> crate::transaction::Transaction {
        use crate::transaction::Authorized as AuthorizedTransaction;

        let bundle = tx.transparent_bundle().unwrap();
        TransactionData::<AuthorizedTransaction>::from_parts_v7_with_pq(
            tx.consensus_branch_id(),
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
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
        install_input(&mut tx, &input);

        let mut wire = Vec::new();
        authorized(&tx).write(&mut wire).unwrap();
        let parsed = Transaction::read(&wire[..], BranchId::Nu8).unwrap();
        assert_eq!(parsed.lock_time(), 100);
        assert_eq!(
            parsed
                .prepare_pq_inputs(&[], &pq_previous_outputs(&tx))
                .unwrap()
                .verify(&parsed, NETWORK, 0),
            Ok(())
        );
    }

    /// A v7 transaction carrying a PQ spend, whose input script is one whole signature
    /// and the body, is the same transaction after it is written and read back, and the
    /// spend it carries still verifies.
    #[test]
    fn a_v7_transaction_with_a_pq_spend_round_trips_on_the_wire() {
        use crate::transaction::Transaction;

        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let body = program(&key.public_key());
        let mut tx = v7_transaction(&body, 1);
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
        assert!(input.len() > crypto::SIGNATURE_BYTES);
        install_input(&mut tx, &input);

        let authorized = authorized(&tx);

        let mut wire = Vec::new();
        authorized.write(&mut wire).unwrap();
        assert!(wire.len() > input.len());
        let parsed = Transaction::read(&wire[..], BranchId::Nu8).unwrap();
        let mut rewritten = Vec::new();
        parsed.write(&mut rewritten).unwrap();
        assert_eq!(rewritten, wire);
        assert_eq!(parsed.version(), TxVersion::V7);
        assert_eq!(parsed.txid(), authorized.txid());
        assert_eq!(parsed.auth_commitment(), authorized.auth_commitment());

        // The spend is verified from what was read, with the spent output supplied as a
        // validator would supply it.
        let parsed_parts = parsed.pq_parts().unwrap();
        assert_eq!(parsed_parts.inputs()[0].script_sig().0.0, input);
        let spent = pq_previous_outputs(&tx);
        assert_eq!(
            parsed.prepare_pq_inputs(&[], &spent).unwrap().verify(&parsed, NETWORK, 0),
            Ok(())
        );
        let wrong_amount = PqTxOut::new(
            Zatoshis::const_from_u64(101),
            spent[0].parameters(),
            *spent[0].commitment(),
        );
        // Another spent value no longer matches the transparent delta, and changes the
        // digest the signature covers.
        assert_eq!(
            parsed.prepare_pq_inputs(&[], &[wrong_amount]).err(),
            Some(PqInputError::TransparentDeltaMismatch)
        );
        assert_ne!(
            pq_sighash(&parsed, 0, &[], &[wrong_amount]),
            pq_sighash(&parsed, 0, &[], &spent)
        );
    }

    /// A signature made for one transaction and one committed script spends nothing else.
    #[test]
    fn serialized_spend_authenticates_the_committed_script_and_transaction() {
        type Mutation = fn(&mut Fixture);

        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let body = program(&key.public_key());
        let mut tx = v7_transaction(&body, 1);
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
        install_input(&mut tx, &input);
        assert_eq!(check(&tx), Ok(true));

        let mutations: [Mutation; 7] = [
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
            assert_eq!(
                check(&changed),
                spend_null_fail(),
                "change {index}"
            );
        }

        let mut forged = input.clone();
        forged[3] ^= 1;
        install_input(&mut tx, &forged);
        assert_eq!(check(&tx), spend_null_fail());

        // Equivalent execution with different bytes still needs a different output/signature.
        let mut changed_body = vec![0x61]; // NOP
        changed_body.extend_from_slice(&body.0);
        let changed_body = Code(changed_body);
        let mut substituted = input[..input.len() - pushed(&body.0).len()].to_vec();
        substituted.extend_from_slice(&pushed(&changed_body.0));
        install_input(&mut tx, &substituted);
        assert_eq!(
            check(&tx),
            Err(output::Error::CommitmentMismatch)
        );
        let mut changed_tx = v7_transaction(&changed_body, 1);
        install_input(&mut changed_tx, &substituted);
        assert_eq!(check(&changed_tx), spend_null_fail());

        let wrong_context = signed_input(
            &key,
            &tx,
            &body,
            sighash::SIGHASH_ALL,
            output::signing_context(NetworkType::Test, PARAMETERS),
        );
        install_input(&mut tx, &wrong_context);
        assert_eq!(check(&tx), spend_null_fail());
    }

    #[test]
    fn the_output_scheme_is_bound_by_the_v7_digest() {
        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let body = program(&key.public_key());
        let mut tx = v7_transaction(&body, 1);
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
        install_input(&mut tx, &input);
        assert_eq!(check(&tx), Ok(true));
        let spent = pq_previous_outputs(&tx);
        let signed_digest = pq_digest(&tx, 0);

        // The PQ digest commits to the spent output's value and commitment.
        let other_value = PqTxOut::new(
            Zatoshis::const_from_u64(101),
            spent[0].parameters(),
            *spent[0].commitment(),
        );
        let other_commitment =
            PqTxOut::new(spent[0].value(), spent[0].parameters(), [0; 32]);
        for other_output in [other_value, other_commitment] {
            assert_ne!(pq_sighash(&tx, 0, &[], &[other_output]), Some(signed_digest));
        }

        // A PQ output whose scheme no rules define does not decode.
        let other = (1..=16u8)
            .find(|scheme| pq::ParameterSet::from_scheme(*scheme).is_none())
            .expect("some scheme is undefined");
        let mut wire = Vec::new();
        spent[0].write(&mut wire).unwrap();
        assert_eq!(PqTxOut::read(&wire[..]).unwrap(), spent[0]);
        wire[9] = other;
        assert!(PqTxOut::read(&wire[..]).is_err());

    }

    /// A legacy output shaped like the old PQ output gets no special treatment: the legacy
    /// rules run it as the three pushes it is, so an empty scriptSig satisfies it, exactly
    /// as they would any other script that leaves a truthy value on the stack. The PQ
    /// output committing to the same body is a bundle field, not a script, and only a real
    /// signature over the committed body spends it.
    #[test]
    fn a_legacy_script_shaped_like_the_old_pq_output_is_only_legacy() {
        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let body = program(&key.public_key());
        let old_shape = old_output_shape(&body);

        // No signature check runs in any of this; the script is three pushes.
        let sighash = |_: &Code, _: &HashType| None;
        let checker = CallbackTransactionSignatureChecker {
            sighash: &sighash,
            lock_time: 0,
            is_final: false,
        };
        for flags in [
            Flags::P2SH,
            Flags::P2SH | Flags::SigHashAllOnly,
            Flags::P2SH | Flags::CHECKLOCKTIMEVERIFY | Flags::SigHashAllOnly,
        ] {
            for sig in [Vec::new(), vec![0x51], pushed(&body.0)] {
                assert_eq!(
                    script::Raw::from_raw_parts(sig, old_shape.0.clone()).eval(flags, &checker),
                    Ok(true)
                );
            }
        }

        // The same inputs do not spend the PQ output, which only a signature spends.
        let mut tx = transaction(&body);
        for sig in [Vec::new(), vec![0x51]] {
            install_input(&mut tx, &sig);
            assert!(check(&tx).is_err());
        }
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
        install_input(&mut tx, &input);
        assert_eq!(check(&tx), Ok(true));
    }

    #[test]
    fn output_spends_retain_absolute_locktime() {
        let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
        let mut body = vec![0x01, 100, 0xb1, 0x75]; // 100 CLTV DROP
        body.extend_from_slice(&program(&key.public_key()).0);
        let body = Code(body);
        let mut tx = transaction(&body);
        tx.lock_time = 100;
        let input = signed_input(&key, &tx, &body, sighash::SIGHASH_ALL, context());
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
        set_pq_input(&mut tx, 0, OutPoint::new([7; 32], 0), Script(Code(input)), u32::MAX);
        assert!(matches!(
            check(&tx),
            Err(output::Error::Pq(pq_script::Error::Script(
                script::Error::Interpreter(_, InterpreterError::UnsatisfiedLockTime)
            )))
        ));
    }
}

/// Spends a PQ output that commits to `code` on `network` with `input` followed by the
/// push of `code`, with `tx` supplying the digest and the lock time.
fn check(
    tx: &TransactionData<TestUnauthorized>,
    input: &[u8],
    code: &Code,
    network: NetworkType,
) -> Result<bool, pq_script::Error> {
    let sighash = |_: &Code, hash_type: &HashType| digest(tx, hash_type.raw_bits() as u8);
    let checker = CallbackTransactionSignatureChecker {
        sighash: &sighash,
        lock_time: i64::from(tx.lock_time()),
        is_final: tx.transparent_bundle().unwrap().vin[0].sequence() == u32::MAX,
    };
    let spend = [input, &pushed(&code.0)].concat();
    pq::output::PqOutput::new(PARAMETERS, transparent::util::sha256::hash(&code.0))
        .verify_spend(network, &spend, &checker)
        .map_err(|error| match error {
            pq::output::Error::Pq(error) => error,
            pq::output::Error::CommitmentMismatch => unreachable!("the output commits to `code`"),
        })
}

/// What a non-empty signature that fails to verify does to a single-key spend.
fn null_fail() -> Result<bool, pq_script::Error> {
    Err(pq_script::Error::Script(script::Error::Interpreter(
        Some(zcash_script::opcode::PossiblyBad::Bad(
            zcash_script::opcode::Bad::Unknown(pq_script::OP_CHECKBONSAISIG),
        )),
        InterpreterError::PqNullFail,
    )))
}

fn signature(key: &SigningKey, tx: &TransactionData<TestUnauthorized>, selector: u8) -> Vec<u8> {
    let mut signature = key.sign(&digest(tx, selector).unwrap(), CONTEXT).unwrap();
    signature.push(selector);
    signature
}

/// `<K1> CHECKBONSAISIG <K2> CHECKBONSAISIGADD ... <Kn> CHECKBONSAISIGADD <required>
/// NUMEQUAL[VERIFY]`.
fn threshold_program(
    required: u8,
    keys: &[[u8; crypto::PUBLIC_KEY_BYTES]],
    verify: bool,
) -> Code {
    let mut bytes = Vec::new();
    for (index, key) in keys.iter().enumerate() {
        bytes.extend(pushed(key));
        bytes.push(if index == 0 {
            pq_script::OP_CHECKBONSAISIG
        } else {
            pq_script::OP_CHECKBONSAISIGADD
        });
    }
    bytes.extend(pushed(&zcash_script::num::serialize(i64::from(required))));
    bytes.push(if verify { 0x9d } else { 0x9c }); // NUMEQUALVERIFY or NUMEQUAL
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

fn interpreter_error(result: Result<bool, pq_script::Error>) -> InterpreterError {
    match result {
        Err(pq_script::Error::Script(script::Error::Interpreter(_, error))) => error,
        other => panic!("expected script execution to abort, got {other:?}"),
    }
}

#[test]
fn pq_script_executes_serialized_signature_over_real_v7_digest() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let public_key = key.public_key();
    let mut tx = transaction(&public_key);
    let code = program(&public_key);
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    let input = pushed(&argument);
    assert_eq!(input.len(), crypto::SIGNATURE_BYTES + 4);

    // Pass through the same length-prefixed script field used in transaction inputs.
    let mut wire = Vec::new();
    Script(Code(input.clone())).write(&mut wire).unwrap();
    let decoded = Script::read(&wire[..]).unwrap();
    assert_eq!(decoded.0.0, input);
    tx.transparent_bundle.as_mut().unwrap().vin[0] =
        TxIn::from_parts(OutPoint::new([7; 32], 0), decoded.clone(), 0);
    assert_eq!(check(&tx, &decoded.0.0, &code, NETWORK), Ok(true));

    let mut verify_program = code.clone();
    *verify_program.0.last_mut().unwrap() = pq_script::OP_CHECKBONSAISIGVERIFY;
    verify_program.0.push(0x51);
    assert_eq!(check(&tx, &input, &verify_program, NETWORK), Ok(true));

    // The same bytes are not accepted by the unchanged legacy parser/evaluator.
    let legacy = script::Raw::from_raw_parts(input.clone(), code.0.clone());
    let sighash = |_: &Code, _: &HashType| digest(&tx, sighash::SIGHASH_ALL);
    let checker = CallbackTransactionSignatureChecker {
        sighash: &sighash,
        lock_time: 0,
        is_final: false,
    };
    assert!(matches!(
        legacy.eval(Flags::empty(), &checker),
        Err((
            script::ComponentType::Sig,
            script::Error::Opcode(zcash_script::opcode::Error::PushSize(_))
        ))
    ));
    let legacy = script::Raw::from_raw_parts(pushed(&[1; 521]), vec![0x51]);
    assert!(matches!(
        legacy.eval(Flags::empty(), &checker),
        Err((
            script::ComponentType::Sig,
            script::Error::Opcode(zcash_script::opcode::Error::PushSize(_))
        ))
    ));

    assert_eq!(check(&tx, &input, &code, NetworkType::Test), null_fail());
    let other_key = SigningKey::from_seed(crypto::KeyMode::Regular, &[4; crypto::SEED_BYTES]).public_key();
    assert_eq!(check(&tx, &input, &program(&other_key), NETWORK), null_fail());

    for position in [0, 20, crypto::SIGNATURE_BYTES - 1] {
        let mut altered = argument.clone();
        altered[position] ^= 1;
        assert_eq!(check(&tx, &pushed(&altered), &code, NETWORK), null_fail());
    }
    for mutate in [
        |tx: &mut TransactionData<TestUnauthorized>| tx.lock_time += 1,
        |tx: &mut TransactionData<TestUnauthorized>| tx.expiry_height = 101u32.into(),
        |tx: &mut TransactionData<TestUnauthorized>| tx.consensus_branch_id = BranchId::Nu6,
        |tx: &mut TransactionData<TestUnauthorized>| {
            tx.transparent_bundle.as_mut().unwrap().vout[0] =
                TxOut::new(Zatoshis::const_from_u64(89), Script(Code(vec![0x51])));
        },
        |tx: &mut TransactionData<TestUnauthorized>| {
            tx.transparent_bundle
                .as_mut()
                .unwrap()
                .authorization
                .input_amounts[0] = Zatoshis::const_from_u64(101);
        },
        |tx: &mut TransactionData<TestUnauthorized>| {
            tx.transparent_bundle.as_mut().unwrap().vin[0] =
                TxIn::from_parts(OutPoint::new([8; 32], 0), Script::default(), 0);
        },
        |tx: &mut TransactionData<TestUnauthorized>| {
            tx.transparent_bundle
                .as_mut()
                .unwrap()
                .authorization
                .input_scriptpubkeys[0] = Script(Code(vec![0x51]));
        },
    ] {
        let mut changed = transaction(&public_key);
        mutate(&mut changed);
        assert_eq!(check(&changed, &input, &code, NETWORK), null_fail());
    }
}

#[test]
fn pq_script_preserves_false_and_abort() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let tx = transaction(&key.public_key());
    let code = program(&key.public_key());
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    assert_eq!(check(&tx, &[0], &code, NETWORK), Ok(false));
    let mut negated = code.clone();
    negated.0.push(0x91); // NOT: a false signature result remains usable by Script.
    assert_eq!(check(&tx, &[0], &negated, NETWORK), Ok(true));
    let mut verify_code = code.clone();
    *verify_code.0.last_mut().unwrap() = pq_script::OP_CHECKBONSAISIGVERIFY;
    assert!(matches!(
        check(&tx, &[0], &verify_code, NETWORK),
        Err(pq_script::Error::Script(script::Error::Interpreter(
            _,
            InterpreterError::Verify
        )))
    ));
    for length in [crypto::PUBLIC_KEY_BYTES - 1, crypto::PUBLIC_KEY_BYTES + 1] {
        let mut bad_program = program(&vec![0; length]);
        bad_program.0.push(0x91);
        assert!(matches!(
            check(&tx, &[0], &bad_program, NETWORK),
            Err(pq_script::Error::Script(script::Error::Interpreter(
                _,
                InterpreterError::PubKeyType
            )))
        ));
    }
    // One byte short, still naming SIGHASH_ALL, so it reaches the size check: the evaluator
    // reads the last byte as the hash type before the checker sees the signature.
    let mut short = argument[..crypto::SIGNATURE_BYTES - 1].to_vec();
    short.push(sighash::SIGHASH_ALL);
    assert_eq!(
        interpreter_error(check(&tx, &pushed(&short), &code, NETWORK)),
        InterpreterError::PqSignatureSize
    );
    // A check is charged before its signature is examined, so an input too small to pay
    // for one is refused for that first. Either way nothing is verified.
    assert_eq!(
        interpreter_error(check(&tx, &pushed(&argument[..1]), &code, NETWORK)),
        InterpreterError::PqCheckBudget
    );
    let mut extended = argument.clone();
    extended.push(0);
    // One byte past a signature and its mode byte is past the per-argument bound, which is
    // sized to exactly that, so the input is refused before anything executes.
    assert_eq!(
        check(&tx, &pushed(&extended), &code, NETWORK),
        Err(pq_script::Error::PushSize)
    );
    let mut bad_selector = argument.clone();
    *bad_selector.last_mut().unwrap() = 0x04;
    assert!(check(&tx, &pushed(&bad_selector), &code, NETWORK).is_err());
    *bad_selector.last_mut().unwrap() = sighash::SIGHASH_NONE;
    assert_eq!(
        interpreter_error(check(&tx, &pushed(&bad_selector), &code, NETWORK)),
        InterpreterError::SigHashNotAll
    );
}

fn threshold_error(result: Result<bool, pq_script::Error>, opcode: u8) -> InterpreterError {
    match result {
        Err(pq_script::Error::Script(script::Error::Interpreter(Some(op), error))) => {
            assert_eq!(Vec::<u8>::from(&op), vec![opcode]);
            error
        }
        other => panic!("expected an interpreter error, got {other:?}"),
    }
}

#[test]
fn pq_script_one_of_one_threshold_takes_a_signature_or_an_empty_item() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    for verify in [false, true] {
        let mut code = threshold_program(1, &[key.public_key()], verify);
        if verify {
            code.0.push(0x51);
        }
        let tx = transaction_with_program(&code);
        let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
        assert_eq!(
            check(&tx, &slots(&[Some(&argument)]), &code, NETWORK),
            Ok(true)
        );
        // Declining is an empty item, which fails the threshold, not the signature.
        let declined = check(&tx, &slots(&[None]), &code, NETWORK);
        if verify {
            assert_eq!(threshold_error(declined, 0x9d), InterpreterError::Verify);
        } else {
            assert_eq!(declined, Ok(false));
        }
        // No dummy argument any more: an extra item is left on the stack and refused.
        assert_eq!(
            check(&tx, &[vec![0], pushed(&argument)].concat(), &code, NETWORK),
            Err(pq_script::Error::Script(script::Error::CleanStack))
        );
        let mut altered = argument;
        altered[0] ^= 1;
        assert_eq!(
            check(&tx, &slots(&[Some(&altered)]), &code, NETWORK),
            null_fail()
        );
    }
}

#[test]
fn pq_script_one_of_two_checks_only_the_signer() {
    let alice = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let bob = SigningKey::from_seed(crypto::KeyMode::Regular, &[4; crypto::SEED_BYTES]);
    let code = threshold_program(1, &[alice.public_key(), bob.public_key()], false);
    let tx = transaction_with_program(&code);
    let alice_signature = signature(&alice, &tx, sighash::SIGHASH_ALL);
    let bob_signature = signature(&bob, &tx, sighash::SIGHASH_ALL);
    // Either key alone, with an empty item in the other's slot: one check, never a trial.
    for chosen in [[Some(&alice_signature), None], [None, Some(&bob_signature)]] {
        assert_eq!(check(&tx, &slots(&chosen), &code, NETWORK), Ok(true));
    }
    // Both signing is a valid count of two, which a one-of-two does not accept.
    assert_eq!(
        check(
            &tx,
            &slots(&[Some(&alice_signature), Some(&bob_signature)]),
            &code,
            NETWORK
        ),
        Ok(false)
    );
    // Bob's signature in Alice's slot fails, where CHECKMULTISIG would have moved on.
    let crossed = check(&tx, &slots(&[Some(&bob_signature), None]), &code, NETWORK);
    assert_eq!(crossed, null_fail());
}

#[test]
fn pq_script_two_of_three_accepts_each_pair_and_rejects_misplaced_signatures() {
    let keys: Vec<_> = (3..=5)
        .map(|seed| SigningKey::from_seed(crypto::KeyMode::Regular, &[seed; crypto::SEED_BYTES]))
        .collect();
    for verify in [false, true] {
        let mut code = threshold_program(
            2,
            &keys.iter().map(SigningKey::public_key).collect::<Vec<_>>(),
            verify,
        );
        if verify {
            code.0.push(0x51);
        }
        let tx = transaction_with_program(&code);
        let arguments: Vec<_> = keys
            .iter()
            .map(|key| signature(key, &tx, sighash::SIGHASH_ALL))
            .collect();
        for pair in [[0, 1], [0, 2], [1, 2]] {
            let chosen: Vec<_> = (0..3)
                .map(|index| pair.contains(&index).then(|| &arguments[index]))
                .collect();
            assert_eq!(
                check(&tx, &slots(&chosen), &code, NETWORK),
                Ok(true),
                "pair {pair:?}"
            );
        }
        // The first and third signatures in each other's slots.
        let swapped = [Some(&arguments[2]), None, Some(&arguments[0])];
        assert_eq!(check(&tx, &slots(&swapped), &code, NETWORK), null_fail());
        let mut forged = vec![0; crypto::SIGNATURE_BYTES];
        forged.push(sighash::SIGHASH_ALL);
        let with_forgery = [None, Some(&forged), Some(&arguments[2])];
        assert_eq!(
            threshold_error(
                check(&tx, &slots(&with_forgery), &code, NETWORK),
                pq_script::OP_CHECKBONSAISIGADD
            ),
            InterpreterError::PqNullFail
        );
        assert!(
            check(&tx, &[0, 0], &code, NETWORK).is_err(),
            "insufficient stack arguments abort"
        );
    }
}

#[test]
fn pq_script_large_thresholds_and_multiple_checks_fit_bounded_resources() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    // Past CHECKMULTISIG's twenty keys. Duplicate keys remain legal, as in legacy Script;
    // this fixture measures signature transport and verifications, not ownership.
    let keys = 25;
    let code = threshold_program(keys, &vec![key.public_key(); usize::from(keys)], false);
    let tx = transaction_with_program(&code);
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    let input = slots(&vec![Some(&argument); usize::from(keys)]);
    let start = std::time::Instant::now();
    assert_eq!(check(&tx, &input, &code, NETWORK), Ok(true));
    std::eprintln!(
        "{keys}-of-{keys}: input={} bytes, verification={:?}",
        input.len(),
        start.elapsed()
    );

    // One signer among twenty keys: nineteen empty slots, one check.
    let mut wrong = key.public_key();
    wrong[0] ^= 1;
    let mut public_keys = vec![key.public_key()];
    public_keys.extend([wrong; 19]);
    let code = threshold_program(1, &public_keys, false);
    let tx = transaction_with_program(&code);
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    let mut chosen = vec![None; 20];
    chosen[0] = Some(&argument);
    let start = std::time::Instant::now();
    assert_eq!(check(&tx, &slots(&chosen), &code, NETWORK), Ok(true));
    std::eprintln!("1-of-20 with nineteen declined slots: {:?}", start.elapsed());

    // Two checks of one signature need two copies of it in the input, each paying.
    let mut code = program(&key.public_key());
    *code.0.last_mut().unwrap() = pq_script::OP_CHECKBONSAISIGVERIFY;
    code.0.extend(program(&key.public_key()).0);
    let tx = transaction_with_program(&code);
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    assert_eq!(
        check(
            &tx,
            &[pushed(&argument), pushed(&argument)].concat(),
            &code,
            NETWORK
        ),
        Ok(true)
    );
    // And one copy checked twice is over budget.
    let mut copied = vec![0x76]; // DUP
    copied.extend(&code.0);
    let copied = Code(copied);
    let tx = transaction_with_program(&copied);
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    assert_eq!(
        threshold_error(check(&tx, &pushed(&argument), &copied, NETWORK),
            pq_script::OP_CHECKBONSAISIG
        ),
        InterpreterError::PqCheckBudget
    );
}

#[test]
fn pq_script_absolute_locktime_checks_boundaries_types_and_sequence() {
    // These exercise the script condition, not block-height or mempool finality.
    for (required, lock_time, sequence, succeeds) in [
        (100, 99, 0, false),
        (100, 100, 0, true),
        (100, 101, 0, true),
        (100, 100, u32::MAX - 1, true),
        (100, 100, u32::MAX, false),
        (499_999_999, 500_000_000, 0, false),
        (500_000_000, 499_999_999, 0, false),
        (500_000_001, 500_000_000, 0, false),
        (500_000_000, 500_000_000, 0, true),
        (500_000_000, 500_000_001, 0, true),
        (500_000_000, 500_000_000, u32::MAX, false),
        (u32::MAX, u32::MAX, 0, true),
    ] {
        let mut bytes = pushed(&zcash_script::num::serialize(i64::from(required)));
        bytes.extend_from_slice(&[0xb1, 0x75, 0x51]); // CLTV DROP TRUE
        let code = Code(bytes);
        let mut tx = transaction_with_program(&code);
        tx.lock_time = lock_time;
        tx.transparent_bundle.as_mut().unwrap().vin[0] =
            TxIn::from_parts(OutPoint::new([7; 32], 0), Script::default(), sequence);
        let result = check(&tx, &[], &code, NETWORK);
        let case = format!("deadline {required}, locktime {lock_time}, sequence {sequence}");
        if succeeds {
            assert_eq!(result, Ok(true), "{case}");
        } else {
            assert_eq!(
                interpreter_error(result),
                InterpreterError::UnsatisfiedLockTime,
                "{case}"
            );
        }
    }

    let code = Code(vec![0x4f, 0xb1, 0x75, 0x51]); // -1 CLTV DROP TRUE
    let tx = transaction_with_program(&code);
    assert_eq!(
        interpreter_error(check(&tx, &[], &code, NETWORK)),
        InterpreterError::NegativeLockTime
    );
}

#[test]
fn pq_script_recovery_branch_requires_its_key_and_absolute_locktime() {
    let owner = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let recovery = SigningKey::from_seed(crypto::KeyMode::Regular, &[4; crypto::SEED_BYTES]);
    let cosigner = SigningKey::from_seed(crypto::KeyMode::Regular, &[5; crypto::SEED_BYTES]);
    let mut bytes = vec![0x63]; // IF: owner and cosigner may spend before recovery.
    bytes.extend_from_slice(
        &threshold_program(2, &[owner.public_key(), cosigner.public_key()], false).0,
    );
    bytes.push(0x67); // ELSE
    bytes.extend_from_slice(&pushed(&[100]));
    bytes.extend_from_slice(&[0xb1, 0x75]); // 100 CLTV DROP
    bytes.extend_from_slice(&program(&recovery.public_key()).0);
    bytes.push(0x68); // ENDIF
    let code = Code(bytes);

    for lock_time in [99, 100] {
        let mut tx = transaction_with_program(&code);
        tx.lock_time = lock_time;
        // Sign each transaction separately so the earlier failure is the timelock,
        // rather than a stale signature for a different transaction locktime.
        let owner_signature = signature(&owner, &tx, sighash::SIGHASH_ALL);
        let cosigner_signature = signature(&cosigner, &tx, sighash::SIGHASH_ALL);
        let recovery_signature = signature(&recovery, &tx, sighash::SIGHASH_ALL);

        let mut input = slots(&[Some(&owner_signature), Some(&cosigner_signature)]);
        input.push(0x51);
        assert_eq!(check(&tx, &input, &code, NETWORK), Ok(true));

        // The recovery key's signature in the owner's slot is a failed signature.
        let mut input = slots(&[Some(&recovery_signature), Some(&cosigner_signature)]);
        input.push(0x51);
        assert_eq!(check(&tx, &input, &code, NETWORK), null_fail());

        for (argument, succeeds) in [(&owner_signature, false), (&recovery_signature, true)] {
            let mut input = pushed(argument);
            input.push(0);
            let result = check(&tx, &input, &code, NETWORK);
            if lock_time < 100 {
                assert_eq!(
                    interpreter_error(result),
                    InterpreterError::UnsatisfiedLockTime
                );
            } else if succeeds {
                assert_eq!(result, Ok(true));
            } else {
                assert_eq!(result, null_fail());
            }
        }
    }
}

#[test]
fn pq_script_uses_existing_branches_and_absolute_locktime() {
    let key = SigningKey::from_seed(crypto::KeyMode::Regular, &[3; crypto::SEED_BYTES]);
    let public_key = key.public_key();
    let single = program(&public_key);
    let mut bytes = vec![0x63, 0x51, 0xb1, 0x75]; // IF 1 CLTV DROP
    bytes.extend_from_slice(&single.0);
    bytes.push(0x67); // ELSE
    bytes.extend_from_slice(&single.0);
    bytes.push(0x68); // ENDIF
    let code = Code(bytes);
    let mut tx = transaction(&public_key);
    tx.lock_time = 1;
    tx.transparent_bundle
        .as_mut()
        .unwrap()
        .authorization
        .input_scriptpubkeys[0] = Script(code.clone());
    let argument = signature(&key, &tx, sighash::SIGHASH_ALL);
    let mut input = pushed(&argument);
    input.push(0x51);
    assert_eq!(check(&tx, &input, &code, NETWORK), Ok(true));
    *input.last_mut().unwrap() = 0;
    assert_eq!(check(&tx, &input, &code, NETWORK), Ok(true));
    *input.last_mut().unwrap() = 0x51;
    tx.lock_time = 0;
    assert!(matches!(
        check(&tx, &input, &code, NETWORK),
        Err(pq_script::Error::Script(script::Error::Interpreter(
            _,
            InterpreterError::UnsatisfiedLockTime
        )))
    ));
}
