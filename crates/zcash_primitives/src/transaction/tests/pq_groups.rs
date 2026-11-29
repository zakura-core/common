// Tests of the PQ authorization of all the transparent inputs of a transaction, and of one
// authorization for a group of inputs that spend one output script. This file is included
// after `pq.rs`, once for each parameter set, and uses its fixtures. `cargo fmt` does not
// reach it: format it with `rustfmt --edition 2024`.

mod grouped_authorization {
    use super::*;
    use crate::transaction::{
        pq_authorization::{
            PqAuthorizationError, PqInputAuthorization, SpendFailure, pq_sig_op_counts,
            signing::{
                PqSigningError, PqSigningMessage, pq_script_sig, pq_signing_messages,
                pq_signing_modes,
            },
            verify_pq_authorization,
        },
        v7::{TransparentGroupError, TransparentSigningMode},
    };
    use PqInputAuthorization::{Group, Individual, NotPq};
    use transparent::pq::output;
    use zcash_protocol::consensus::NetworkType;

    type Tx = TransactionData<TestUnauthorized>;

    const NETWORK: NetworkType = NetworkType::Main;
    /// `OP_NOP`.
    const OP_NOP: u8 = 0x61;
    /// `OP_1`.
    const OP_1: u8 = 0x51;

    fn key(seed: u8) -> SigningKey {
        SigningKey::from_seed(&[seed; crypto::SEED_BYTES])
    }

    /// The PQ output that commits to `body`.
    fn pq_output(body: &Code) -> Code {
        output::output_script(PARAMETERS, body).unwrap()
    }

    /// An output that is not a PQ output.
    fn legacy_output() -> Code {
        Code(vec![OP_1])
    }

    /// A body that checks no signature, so that anyone can spend the output committing to
    /// it. The tests of rules that are decided before any signature is checked use it,
    /// and so need no signature for the spend they start from to be authorized.
    fn open_body() -> Code {
        Code(vec![OP_1])
    }

    /// The body `<deadline> OP_CHECKLOCKTIMEVERIFY OP_DROP OP_1`: no signature, and a lock
    /// time.
    fn timelocked_body(deadline: i64) -> Code {
        let mut bytes = pushed(&zcash_script::num::serialize(deadline));
        bytes.extend_from_slice(&[0xb1, 0x75, OP_1]);
        Code(bytes)
    }

    /// A transaction of `version` with one input for each of `spent`, the script of the
    /// output that the input spends.
    fn spending(version: TxVersion, branch: BranchId, spent: &[&Code]) -> Tx {
        let inputs = u32::try_from(spent.len()).unwrap();
        let mut tx = spending_transaction(version, branch, spent[0], inputs);
        let scripts = &mut tx
            .transparent_bundle
            .as_mut()
            .unwrap()
            .authorization
            .input_scriptpubkeys;
        for (script, spent) in scripts.iter_mut().zip(spent) {
            *script = Script((*spent).clone());
        }
        tx
    }

    /// A v7 transaction with one input for each of `spent`. Every input signs
    /// individually and has no `scriptSig`.
    fn v7_spending(spent: &[&Code]) -> Tx {
        spending(TxVersion::V7, BranchId::Nu7_1, spent)
    }

    /// Puts the inputs at the positions of each of `groups` in one group, and leaves the
    /// others signing individually. Nothing is checked.
    fn set_groups(tx: &mut Tx, groups: &[&[usize]]) {
        let inputs = tx.transparent_bundle().unwrap().vin.len();
        let mut modes = vec![TransparentSigningMode::Individual; inputs];
        for positions in groups {
            let first = u16::try_from(positions[0]).unwrap();
            for position in *positions {
                modes[*position] = TransparentSigningMode::Group { first };
            }
        }
        tx.v7.as_mut().unwrap().transparent_signing_modes = modes.into_iter().collect();
    }

    fn set_script_sig(tx: &mut Tx, position: usize, script_sig: Vec<u8>) {
        let vin = &mut tx.transparent_bundle.as_mut().unwrap().vin;
        vin[position] = TxIn::from_parts(
            vin[position].prevout().clone(),
            Script(Code(script_sig)),
            vin[position].sequence(),
        );
    }

    fn set_sequence(tx: &mut Tx, position: usize, sequence: u32) {
        let vin = &mut tx.transparent_bundle.as_mut().unwrap().vin;
        vin[position] = TxIn::from_parts(
            vin[position].prevout().clone(),
            vin[position].script_sig().clone(),
            sequence,
        );
    }

    fn set_spent_script(tx: &mut Tx, position: usize, script: &Code) {
        tx.transparent_bundle
            .as_mut()
            .unwrap()
            .authorization
            .input_scriptpubkeys[position] = Script(script.clone());
    }

    /// The message of the group of `tx` with these positions, or why it has none.
    fn try_group_message(tx: &Tx, positions: &[usize]) -> Result<[u8; 32], SighashError> {
        signature_hash(
            tx,
            &SignableInput::V7TransparentGroup {
                hash_type: SighashType::ALL,
                positions,
            },
            &tx.digest(TxIdDigester),
        )
        .map(|digest| *digest.as_ref())
    }

    /// The message of the group that `tx` declares with these positions.
    fn group_message(tx: &Tx, positions: &[usize]) -> [u8; 32] {
        try_group_message(tx, positions).expect("the transaction declares the group")
    }

    /// The message of the input of `tx` at `position`, which signs individually.
    fn input_message(tx: &Tx, position: usize) -> [u8; 32] {
        input_digest(tx, position, sighash::SIGHASH_ALL, &Script::default())
            .expect("SIGHASH_ALL is a hash type")
            .expect("the input signs individually, so it has a digest")
    }

    /// A signature by `key` over `message` followed by the hash type byte `selector`.
    fn sign_as(key: &SigningKey, message: &[u8; 32], selector: u8) -> Vec<u8> {
        let mut signature = key
            .sign(message, output::signing_context(NETWORK, PARAMETERS))
            .unwrap();
        signature.push(selector);
        signature
    }

    /// A signature by `key` over `message` followed by the hash type byte `SIGHASH_ALL`.
    fn sign(key: &SigningKey, message: &[u8; 32]) -> Vec<u8> {
        sign_as(key, message, sighash::SIGHASH_ALL)
    }

    /// A `scriptSig` that pushes each of `arguments`, then `body`.
    fn revealing(arguments: &[&[u8]], body: &Code) -> Vec<u8> {
        let mut script_sig: Vec<u8> = arguments
            .iter()
            .flat_map(|argument| pushed(argument))
            .collect();
        script_sig.extend(pushed(&body.0));
        script_sig
    }

    fn verify(tx: &Tx) -> Result<Vec<PqInputAuthorization>, PqAuthorizationError> {
        verify_pq_authorization(tx, NETWORK)
    }

    /// The failure of a run whose `OP_CHECKSIG` aborted with `error`.
    fn checksig_aborted(error: InterpreterError) -> SpendFailure {
        SpendFailure::Rejected(output::Error::Pq(pq_script::Error::Script(
            script::Error::Interpreter(
                Some(zcash_script::opcode::PossiblyBad::Good(
                    zcash_script::op::CHECKSIG,
                )),
                error,
            ),
        )))
    }

    /// The failure of a single-key spend whose signature does not verify for the message
    /// it was checked against.
    fn signature_does_not_verify() -> SpendFailure {
        checksig_aborted(InterpreterError::PqNullFail)
    }

    /// The failure of a spend by an input with an empty `scriptSig`.
    fn reveals_nothing() -> SpendFailure {
        SpendFailure::Rejected(output::Error::Pq(pq_script::Error::MissingScript))
    }

    /// Whether `failure` is a run that an unsatisfied lock time aborted.
    fn is_unsatisfied_lock_time(failure: &SpendFailure) -> bool {
        matches!(
            failure,
            SpendFailure::Rejected(output::Error::Pq(pq_script::Error::Script(
                script::Error::Interpreter(_, InterpreterError::UnsatisfiedLockTime)
            )))
        )
    }

    /// A v7 transaction whose two inputs spend outputs that commit to [`open_body`], in
    /// one group that is authorized, with the body.
    fn authorized_open_pair() -> (Tx, Code) {
        let body = open_body();
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent, &spent]);
        set_groups(&mut tx, &[&[0, 1]]);
        set_script_sig(&mut tx, 0, revealing(&[], &body));
        assert_eq!(verify(&tx), Ok(vec![Group { first: 0 }; 2]));
        (tx, body)
    }

    #[test]
    fn one_signature_authorizes_a_group_of_two_and_a_group_of_three_inputs() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        for inputs in [2, 3] {
            let positions: Vec<usize> = (0..inputs).collect();
            let mut tx = v7_spending(&vec![&spent; inputs]);
            set_groups(&mut tx, &[&positions]);
            let signature = sign(&key, &group_message(&tx, &positions));
            set_script_sig(&mut tx, 0, revealing(&[&signature], &body));
            assert_eq!(
                verify(&tx),
                Ok(vec![Group { first: 0 }; inputs]),
                "{inputs} inputs"
            );
        }
    }

    #[test]
    fn interleaved_groups_an_individual_input_and_a_legacy_input_are_each_reported() {
        let (alice, bob) = (key(3), key(4));
        let (alice_body, bob_body) = (program(&alice.public_key()), program(&bob.public_key()));
        let (to_alice, to_bob) = (pq_output(&alice_body), pq_output(&bob_body));
        let legacy = legacy_output();
        let mut tx = v7_spending(&[&to_alice, &legacy, &to_bob, &to_alice, &to_bob, &to_bob]);
        set_groups(&mut tx, &[&[0, 3], &[2, 5]]);

        let for_alice = sign(&alice, &group_message(&tx, &[0, 3]));
        let for_bob = sign(&bob, &group_message(&tx, &[2, 5]));
        // The same script as the second group's, spent by an input outside the group.
        let for_bob_alone = sign(&bob, &input_message(&tx, 4));
        set_script_sig(&mut tx, 0, revealing(&[&for_alice], &alice_body));
        set_script_sig(&mut tx, 2, revealing(&[&for_bob], &bob_body));
        set_script_sig(&mut tx, 4, revealing(&[&for_bob_alone], &bob_body));

        assert_eq!(
            verify(&tx),
            Ok(vec![
                Group { first: 0 },
                NotPq,
                Group { first: 2 },
                Group { first: 0 },
                Individual,
                Group { first: 2 },
            ])
        );
    }

    #[test]
    fn a_group_is_authorized_exactly_when_its_inputs_signed_one_by_one_are() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        // The same outputs spent twice: once as a group, once input by input.
        let mut grouped = v7_spending(&[&spent, &spent]);
        set_groups(&mut grouped, &[&[0, 1]]);
        let mut one_by_one = v7_spending(&[&spent, &spent]);
        let for_group = sign(&key, &group_message(&grouped, &[0, 1]));
        let for_inputs = [0, 1].map(|position| sign(&key, &input_message(&one_by_one, position)));

        type Change = fn(&mut Vec<u8>);
        let cases: [(&str, Change, Option<SpendFailure>); 5] = [
            ("the signatures as made", |_| {}, None),
            (
                "a changed signature",
                |signature| signature[0] ^= 1,
                Some(signature_does_not_verify()),
            ),
            (
                "a hash type other than SIGHASH_ALL",
                |signature| *signature.last_mut().unwrap() = sighash::SIGHASH_NONE,
                Some(checksig_aborted(InterpreterError::SigHashNotAll)),
            ),
            (
                "a signature without its hash type byte",
                |signature| signature.truncate(signature.len() - 1),
                Some(checksig_aborted(InterpreterError::PqSignatureSize)),
            ),
            (
                "no signature",
                Vec::clear,
                Some(SpendFailure::EvaluatedFalse),
            ),
        ];
        for (case, change, failure) in cases {
            let mut argument = for_group.clone();
            change(&mut argument);
            set_script_sig(&mut grouped, 0, revealing(&[&argument], &body));
            for (position, signature) in for_inputs.iter().enumerate() {
                let mut argument = signature.clone();
                change(&mut argument);
                set_script_sig(&mut one_by_one, position, revealing(&[&argument], &body));
            }
            let (as_group, as_inputs) = match failure {
                None => (Ok(vec![Group { first: 0 }; 2]), Ok(vec![Individual; 2])),
                Some(failure) => (
                    Err(PqAuthorizationError::GroupSpend {
                        first: 0,
                        failure: failure.clone(),
                    }),
                    Err(PqAuthorizationError::IndividualSpend {
                        position: 0,
                        failure,
                    }),
                ),
            };
            assert_eq!(verify(&grouped), as_group, "{case}, as a group");
            assert_eq!(verify(&one_by_one), as_inputs, "{case}, input by input");
        }
    }

    #[test]
    fn a_signature_cannot_move_between_an_individual_input_and_a_group() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let mut grouped = v7_spending(&[&spent, &spent]);
        set_groups(&mut grouped, &[&[0, 1]]);
        let mut one_by_one = v7_spending(&[&spent, &spent]);
        // The two transactions differ in their signing modes only, which no signature
        // commits to, so the messages differ in nothing but the sighash variant and the
        // context of the signature.
        let (group_message, input_message) = (
            group_message(&grouped, &[0, 1]),
            input_message(&one_by_one, 0),
        );
        assert_ne!(group_message, input_message);
        let for_group = revealing(&[&sign(&key, &group_message)], &body);
        let for_input = revealing(&[&sign(&key, &input_message)], &body);

        // Each signature authorizes what it was made for. In the second transaction that
        // is the first input alone, so the failure is the second input's.
        set_script_sig(&mut grouped, 0, for_group.clone());
        assert_eq!(verify(&grouped), Ok(vec![Group { first: 0 }; 2]));
        set_script_sig(&mut one_by_one, 0, for_input.clone());
        assert_eq!(
            verify(&one_by_one),
            Err(PqAuthorizationError::IndividualSpend {
                position: 1,
                failure: reveals_nothing(),
            })
        );

        // And neither authorizes what the other was made for.
        set_script_sig(&mut grouped, 0, for_input);
        assert_eq!(
            verify(&grouped),
            Err(PqAuthorizationError::GroupSpend {
                first: 0,
                failure: signature_does_not_verify(),
            })
        );
        set_script_sig(&mut one_by_one, 0, for_group);
        assert_eq!(
            verify(&one_by_one),
            Err(PqAuthorizationError::IndividualSpend {
                position: 0,
                failure: signature_does_not_verify(),
            })
        );
    }

    #[test]
    fn a_group_signature_does_not_authorize_a_group_of_other_positions() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        // Three inputs that spend outputs with one script, so any of them could form a
        // group, and a signature for the group of the first two.
        let mut signed = v7_spending(&[&spent; 3]);
        set_groups(&mut signed, &[&[0, 1]]);
        let message = group_message(&signed, &[0, 1]);
        let for_first_two = revealing(&[&sign(&key, &message)], &body);

        // It authorizes that group: the failure is the third input's, which signs
        // individually and has no `scriptSig`.
        set_script_sig(&mut signed, 0, for_first_two.clone());
        assert_eq!(
            verify(&signed),
            Err(PqAuthorizationError::IndividualSpend {
                position: 2,
                failure: reveals_nothing(),
            })
        );

        // A group with one more input, and a group of the same size with another input.
        for positions in [&[0, 1, 2][..], &[0, 2]] {
            let mut moved = v7_spending(&[&spent; 3]);
            set_groups(&mut moved, &[positions]);
            assert_ne!(group_message(&moved, positions), message, "{positions:?}");
            set_script_sig(&mut moved, 0, for_first_two.clone());
            assert_eq!(
                verify(&moved),
                Err(PqAuthorizationError::GroupSpend {
                    first: 0,
                    failure: signature_does_not_verify(),
                }),
                "{positions:?}"
            );
        }

        // A group of the same script that starts at another input. The first input now
        // signs individually and is authorized, so that the group's run is reached.
        let mut moved = v7_spending(&[&spent; 3]);
        set_groups(&mut moved, &[&[1, 2]]);
        assert_ne!(group_message(&moved, &[1, 2]), message);
        let for_first = sign(&key, &input_message(&moved, 0));
        set_script_sig(&mut moved, 0, revealing(&[&for_first], &body));
        set_script_sig(&mut moved, 1, for_first_two);
        assert_eq!(
            verify(&moved),
            Err(PqAuthorizationError::GroupSpend {
                first: 1,
                failure: signature_does_not_verify(),
            })
        );

        // The same positions in another order have no message at all.
        assert_eq!(
            try_group_message(&signed, &[1, 0]),
            Err(SighashError::InvalidGroupPositions)
        );
    }

    #[test]
    fn a_group_signature_does_not_authorize_another_transaction() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let mut signed = v7_spending(&[&spent, &spent]);
        set_groups(&mut signed, &[&[0, 1]]);
        let message = group_message(&signed, &[0, 1]);
        let script_sig = revealing(&[&sign(&key, &message)], &body);
        set_script_sig(&mut signed, 0, script_sig.clone());
        assert_eq!(verify(&signed), Ok(vec![Group { first: 0 }; 2]));

        // The same inputs and group, paying the same value to another script.
        let mut other = v7_spending(&[&spent, &spent]);
        set_groups(&mut other, &[&[0, 1]]);
        let outputs = &mut other.transparent_bundle.as_mut().unwrap().vout;
        outputs[0] = TxOut::new(outputs[0].value(), Script(Code(vec![0x52])));
        assert_ne!(group_message(&other, &[0, 1]), message);
        set_script_sig(&mut other, 0, script_sig);
        assert_eq!(
            verify(&other),
            Err(PqAuthorizationError::GroupSpend {
                first: 0,
                failure: signature_does_not_verify(),
            })
        );
    }

    #[test]
    fn a_group_whose_inputs_spend_different_scripts_is_rejected() {
        let mismatch = Err(PqAuthorizationError::GroupScriptMismatch {
            position: 1,
            first: 0,
        });

        // A body that means the same and is not the same bytes.
        let (mut tx, body) = authorized_open_pair();
        let same_meaning = Code([&[OP_NOP][..], &body.0].concat());
        set_spent_script(&mut tx, 1, &pq_output(&same_meaning));
        assert_eq!(verify(&tx), mismatch);

        // The same commitment under the other scheme.
        let (mut tx, body) = authorized_open_pair();
        let other = match PARAMETERS {
            pq::ParameterSet::Sha2_128f => pq::ParameterSet::Sha2_192s,
            pq::ParameterSet::Sha2_192s => pq::ParameterSet::Sha2_128f,
        };
        set_spent_script(&mut tx, 1, &output::output_script(other, &body).unwrap());
        assert_eq!(verify(&tx), mismatch);

        // An output that is not a PQ output, covered by a group of one that is.
        let (mut tx, _) = authorized_open_pair();
        set_spent_script(&mut tx, 1, &legacy_output());
        assert_eq!(verify(&tx), mismatch);

        // Two bodies for one key. Nothing is signed: the scripts are compared before
        // any script runs.
        let key = key(3);
        let body = program(&key.public_key());
        let longer_body = Code([&[OP_NOP][..], &body.0].concat());
        let mut tx = v7_spending(&[&pq_output(&body), &pq_output(&longer_body)]);
        set_groups(&mut tx, &[&[0, 1]]);
        set_script_sig(&mut tx, 0, revealing(&[], &body));
        assert_eq!(verify(&tx), mismatch);
        assert_eq!(pq_sig_op_counts(&tx), mismatch.map(|_| Vec::new()));
    }

    #[test]
    fn a_group_that_does_not_spend_pq_outputs_is_rejected() {
        // Outputs with one script that is not a PQ output. A verifier of legacy scripts
        // alone would accept the covered input, whose empty `scriptSig` satisfies it.
        let (mut tx, _) = authorized_open_pair();
        for position in [0, 1] {
            set_spent_script(&mut tx, position, &legacy_output());
        }
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::GroupNotPqOutput { first: 0 })
        );

        // Outputs in the PQ namespace with a scheme that is not defined.
        let (mut tx, body) = authorized_open_pair();
        let mut undefined = pq_output(&body);
        undefined.0[1] = 0x53; // OP_3: scheme 3
        for position in [0, 1] {
            set_spent_script(&mut tx, position, &undefined);
        }
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::UndefinedPqOutput {
                position: 0,
                error: output::Error::UnsupportedScheme(3),
            })
        );
    }

    #[test]
    fn a_group_whose_first_input_reveals_another_script_is_rejected() {
        let (mut tx, body) = authorized_open_pair();
        let another = Code([&[OP_NOP][..], &body.0].concat());
        set_script_sig(&mut tx, 0, revealing(&[], &another));
        let rejected = Err(PqAuthorizationError::GroupSpend {
            first: 0,
            failure: SpendFailure::Rejected(output::Error::CommitmentMismatch),
        });
        assert_eq!(verify(&tx), rejected);
        // It has no signature-operation count either.
        assert_eq!(pq_sig_op_counts(&tx), rejected.map(|_| Vec::new()));
    }

    #[test]
    fn the_previous_outputs_must_be_one_for_each_input() {
        type Change = fn(&mut TestTransparentAuth);
        let cases: [(Change, usize, usize); 3] = [
            (|spent| spent.input_scriptpubkeys.truncate(1), 2, 1),
            (|spent| spent.input_amounts.truncate(1), 1, 2),
            (
                |spent| spent.input_amounts.push(Zatoshis::const_from_u64(100)),
                3,
                2,
            ),
        ];
        for (change, amounts, script_pubkeys) in cases {
            let (mut tx, _) = authorized_open_pair();
            change(&mut tx.transparent_bundle.as_mut().unwrap().authorization);
            let miscounted = Err(PqAuthorizationError::PreviousOutputCount {
                inputs: 2,
                amounts,
                script_pubkeys,
            });
            assert_eq!(verify(&tx), miscounted);
            assert_eq!(pq_sig_op_counts(&tx), miscounted.map(|_| Vec::new()));
        }
    }

    #[test]
    fn a_group_that_breaks_a_rule_of_the_transaction_alone_is_rejected() {
        let rejected = |error| Err(PqAuthorizationError::InputGroups(error));

        let (mut tx, body) = authorized_open_pair();
        set_script_sig(&mut tx, 1, revealing(&[], &body));
        assert_eq!(
            verify(&tx),
            rejected(TransparentGroupError::CoveredInputHasScriptSig { position: 1 })
        );

        let (mut tx, _) = authorized_open_pair();
        set_sequence(&mut tx, 1, 1);
        assert_eq!(
            verify(&tx),
            rejected(TransparentGroupError::SequenceMismatch {
                position: 1,
                first: 0,
            })
        );

        let (mut tx, _) = authorized_open_pair();
        set_script_sig(&mut tx, 0, Vec::new());
        assert_eq!(
            verify(&tx),
            rejected(TransparentGroupError::FirstInputHasNoScriptSig { first: 0 })
        );

        let (mut tx, _) = authorized_open_pair();
        set_groups(&mut tx, &[&[0]]);
        assert_eq!(
            verify(&tx),
            rejected(TransparentGroupError::SingleInputGroup { first: 0 })
        );
    }

    #[test]
    fn a_group_signature_must_name_sighash_all() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent, &spent]);
        set_groups(&mut tx, &[&[0, 1]]);
        // The signature is valid for the group's message, so each rejection is for the
        // hash type byte alone.
        let message = group_message(&tx, &[0, 1]);
        let signature = sign(&key, &message);
        for selector in [0x01, 0x02, 0x03, 0x81, 0x82, 0x83] {
            let mut argument = signature.clone();
            *argument.last_mut().unwrap() = selector;
            set_script_sig(&mut tx, 0, revealing(&[&argument], &body));
            let expected = if selector == sighash::SIGHASH_ALL {
                Ok(vec![Group { first: 0 }; 2])
            } else {
                Err(PqAuthorizationError::GroupSpend {
                    first: 0,
                    failure: checksig_aborted(InterpreterError::SigHashNotAll),
                })
            };
            assert_eq!(verify(&tx), expected, "hash type {selector:#04x}");
        }
    }

    #[test]
    fn a_two_of_three_script_in_a_group_needs_two_signatures() {
        let keys: Vec<_> = (3..=5).map(key).collect();
        let public_keys: Vec<_> = keys.iter().map(SigningKey::public_key).collect();
        let body = threshold_program(2, &public_keys, false);
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent; 3]);
        set_groups(&mut tx, &[&[0, 1, 2]]);
        let message = group_message(&tx, &[0, 1, 2]);
        let signatures: Vec<_> = keys[..2].iter().map(|key| sign(key, &message)).collect();

        let two = slots(&[Some(&signatures[0]), Some(&signatures[1]), None]);
        set_script_sig(&mut tx, 0, [two, pushed(&body.0)].concat());
        assert_eq!(verify(&tx), Ok(vec![Group { first: 0 }; 3]));
        // Both signers' checks count for the group, and nothing counts for the inputs
        // it covers.
        assert_eq!(pq_sig_op_counts(&tx), Ok(vec![Some(2), Some(0), Some(0)]));

        let one = slots(&[Some(&signatures[0]), None, None]);
        set_script_sig(&mut tx, 0, [one, pushed(&body.0)].concat());
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::GroupSpend {
                first: 0,
                failure: SpendFailure::EvaluatedFalse,
            })
        );
    }

    #[test]
    fn a_timelocked_script_in_a_group_follows_the_lock_time_and_the_group_sequence_number() {
        let body = timelocked_body(100);
        let spent = pq_output(&body);
        for (lock_time, sequence, satisfied) in [
            (99, 0, false),
            (100, 0, true),
            (101, 0, true),
            (100, u32::MAX - 1, true),
            // A final sequence number disables the lock time, so the check fails.
            (100, u32::MAX, false),
        ] {
            let case = format!("lock time {lock_time}, sequence number {sequence}");
            // The same outputs spent as a group and input by input.
            let mut grouped = v7_spending(&[&spent, &spent]);
            let mut one_by_one = v7_spending(&[&spent, &spent]);
            for tx in [&mut grouped, &mut one_by_one] {
                tx.lock_time = lock_time;
                for position in [0, 1] {
                    set_sequence(tx, position, sequence);
                }
            }
            set_groups(&mut grouped, &[&[0, 1]]);
            set_script_sig(&mut grouped, 0, revealing(&[], &body));
            for position in [0, 1] {
                set_script_sig(&mut one_by_one, position, revealing(&[], &body));
            }
            if satisfied {
                assert_eq!(verify(&grouped), Ok(vec![Group { first: 0 }; 2]), "{case}");
                assert_eq!(verify(&one_by_one), Ok(vec![Individual; 2]), "{case}");
            } else {
                assert!(
                    matches!(
                        verify(&grouped),
                        Err(PqAuthorizationError::GroupSpend { first: 0, failure })
                            if is_unsatisfied_lock_time(&failure)
                    ),
                    "{case}"
                );
                assert!(
                    matches!(
                        verify(&one_by_one),
                        Err(PqAuthorizationError::IndividualSpend { position: 0, failure })
                            if is_unsatisfied_lock_time(&failure)
                    ),
                    "{case}"
                );
            }
        }
    }

    #[test]
    fn a_failed_group_run_fails_the_call_and_reports_no_input() {
        let (open, timelocked) = (open_body(), timelocked_body(100));
        let to_timelocked = pq_output(&timelocked);
        // An input that is authorized by itself, then a group.
        let mut tx = v7_spending(&[&pq_output(&open), &to_timelocked, &to_timelocked]);
        set_groups(&mut tx, &[&[1, 2]]);
        set_script_sig(&mut tx, 0, revealing(&[], &open));
        set_script_sig(&mut tx, 1, revealing(&[], &timelocked));

        tx.lock_time = 100;
        assert_eq!(
            verify(&tx),
            Ok(vec![Individual, Group { first: 1 }, Group { first: 1 }])
        );

        // With the group's run failing, there is no report: not for the input the group
        // covers, and not for the first input, whose own run succeeded.
        tx.lock_time = 99;
        assert!(matches!(
            verify(&tx),
            Err(PqAuthorizationError::GroupSpend { first: 1, failure })
                if is_unsatisfied_lock_time(&failure)
        ));
    }

    #[test]
    fn signature_operations_are_counted_once_for_a_group() {
        // Counting runs no script, so the keys and signatures need not be real.
        let single = program(&[7; crypto::PUBLIC_KEY_BYTES]);
        let threshold = threshold_program(
            2,
            &[1, 2, 3].map(|byte| [byte; crypto::PUBLIC_KEY_BYTES]),
            false,
        );
        let (to_single, to_threshold) = (pq_output(&single), pq_output(&threshold));
        let signature = vec![0; crypto::SIGNATURE_BYTES + 1];
        let single_spend = revealing(&[&signature], &single);
        let two = slots(&[Some(&signature), Some(&signature), None]);

        let legacy = legacy_output();
        let mut tx = v7_spending(&[&to_single, &legacy, &to_single, &to_single, &to_threshold]);
        set_groups(&mut tx, &[&[0, 2, 3]]);
        set_script_sig(&mut tx, 0, single_spend.clone());
        set_script_sig(&mut tx, 4, [two, pushed(&threshold.0)].concat());
        // The threshold body has three checking opcodes, and its `scriptSig` pays for
        // two checks.
        assert_eq!(
            pq_sig_op_counts(&tx),
            Ok(vec![Some(1), None, Some(0), Some(0), Some(2)])
        );

        // The group of three counts what one input of its script counts.
        let mut alone = v7_spending(&[&to_single]);
        set_script_sig(&mut alone, 0, single_spend);
        assert_eq!(pq_sig_op_counts(&alone), Ok(vec![Some(1)]));
    }

    #[test]
    fn the_signing_functions_produce_spends_that_verify() {
        let (alice, bob) = (key(3), key(4));
        let (alice_body, bob_body) = (program(&alice.public_key()), program(&bob.public_key()));
        let (to_alice, to_bob) = (pq_output(&alice_body), pq_output(&bob_body));
        let mut tx = v7_spending(&[&to_alice, &to_alice, &to_bob]);

        let modes = pq_signing_modes(tx.transparent_bundle().unwrap(), &[&[0, 1]]).unwrap();
        tx.v7.as_mut().unwrap().transparent_signing_modes = modes;
        let messages = pq_signing_messages(&tx).unwrap();
        assert_eq!(
            messages,
            vec![
                PqSigningMessage {
                    position: 0,
                    authorizes: vec![0, 1],
                    digest: group_message(&tx, &[0, 1]),
                },
                PqSigningMessage {
                    position: 2,
                    authorizes: vec![2],
                    digest: input_message(&tx, 2),
                },
            ]
        );

        for (message, (key, body)) in messages
            .iter()
            .zip([(&alice, &alice_body), (&bob, &bob_body)])
        {
            let signature = sign(key, &message.digest);
            let script_sig = pq_script_sig(&[&signature], body).unwrap();
            set_script_sig(&mut tx, message.position, script_sig.0.0);
        }
        assert_eq!(
            verify(&tx),
            Ok(vec![Group { first: 0 }, Group { first: 0 }, Individual])
        );
    }

    #[test]
    fn the_signing_functions_refuse_inputs_that_cannot_form_a_group() {
        let body = open_body();
        let spent = pq_output(&body);
        let other = pq_output(&Code([&[OP_NOP][..], &body.0].concat()));
        let legacy = legacy_output();
        let mut tx = v7_spending(&[&spent, &spent, &other, &legacy, &legacy]);
        let modes_for = |tx: &Tx, groups: &[&[usize]]| {
            pq_signing_modes(tx.transparent_bundle().unwrap(), groups)
        };

        // The first two inputs can form a group.
        let modes = modes_for(&tx, &[&[0, 1]]).unwrap();
        let grouped = TransparentSigningMode::Group { first: 0 };
        let expected = [
            grouped,
            grouped,
            TransparentSigningMode::Individual,
            TransparentSigningMode::Individual,
            TransparentSigningMode::Individual,
        ];
        for (position, mode) in expected.into_iter().enumerate() {
            assert_eq!(modes.get(position), mode, "input {position}");
        }

        // Inputs that spend outputs with different scripts, or that are not PQ outputs.
        assert_eq!(
            modes_for(&tx, &[&[0, 2]]),
            Err(PqSigningError::Rejected(
                PqAuthorizationError::GroupScriptMismatch {
                    position: 2,
                    first: 0,
                }
            ))
        );
        assert_eq!(
            modes_for(&tx, &[&[3, 4]]),
            Err(PqSigningError::Rejected(
                PqAuthorizationError::GroupNotPqOutput { first: 3 }
            ))
        );

        // A choice that is not a list of two or more inputs in increasing order, each
        // in one group.
        let invalid: [(&[&[usize]], usize); 5] = [
            (&[&[0]], 0),
            (&[&[1, 0]], 0),
            (&[&[0, 0]], 0),
            (&[&[0, 5]], 0),
            (&[&[0, 1], &[1, 2]], 1),
        ];
        for (groups, group) in invalid {
            assert_eq!(
                modes_for(&tx, groups),
                Err(PqSigningError::InvalidGroup { group }),
                "{groups:?}"
            );
        }

        // Inputs with different sequence numbers.
        set_sequence(&mut tx, 1, 1);
        let unequal = PqSigningError::Rejected(PqAuthorizationError::InputGroups(
            TransparentGroupError::SequenceMismatch {
                position: 1,
                first: 0,
            },
        ));
        assert_eq!(modes_for(&tx, &[&[0, 1]]), Err(unequal.clone()));
        // The messages are refused too, for a transaction that declares such a group.
        set_groups(&mut tx, &[&[0, 1]]);
        assert_eq!(pq_signing_messages(&tx), Err(unequal));

        // Only a v7 transaction is signed this way.
        let v5 = spending(TxVersion::V5, BranchId::Nu5, &[&spent]);
        assert_eq!(pq_signing_messages(&v5), Err(PqSigningError::NotV7));
    }

    #[test]
    fn an_assembled_script_sig_uses_the_shortest_push_of_each_item() {
        let body = open_body();
        let items: [&[u8]; 9] = [
            &[],
            &[0x81],
            &[1],
            &[16],
            &[0],
            &[17],
            &[7; 0x4b],
            &[7; 0x4c],
            &[7; 0x100],
        ];
        assert_eq!(
            pq_script_sig(&items, &body).unwrap().0.0,
            revealing(&items, &body)
        );
        // What the assembled `scriptSig` reveals is the body.
        let (mut tx, _) = authorized_open_pair();
        set_script_sig(&mut tx, 0, pq_script_sig(&[], &body).unwrap().0.0);
        assert_eq!(verify(&tx), Ok(vec![Group { first: 0 }; 2]));

        let too_long = vec![0; pq_script::MAX_PUSH_BYTES + 1];
        assert_eq!(
            pq_script_sig(&[&too_long], &body),
            Err(PqSigningError::PushTooLarge {
                len: too_long.len()
            })
        );
        let too_long = Code(vec![OP_1; pq_script::MAX_SCRIPT_BYTES + 1]);
        assert_eq!(
            pq_script_sig(&[], &too_long),
            Err(PqSigningError::PushTooLarge {
                len: too_long.0.len()
            })
        );
    }

    /// One signature, and one signature verification, authorize a group that covers two
    /// thousand inputs besides its first.
    #[cfg(feature = "std")]
    #[test]
    fn a_group_of_two_thousand_and_one_inputs_takes_one_signature_verification() {
        use crate::transaction::pq_authorization::DIGESTS_GIVEN_TO_SIGNATURE_CHECKS;

        const INPUTS: usize = 2001;
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let positions: Vec<usize> = (0..INPUTS).collect();
        let mut tx = v7_spending(&vec![&spent; INPUTS]);
        set_groups(&mut tx, &[&positions]);
        let signature = sign(&key, &group_message(&tx, &positions));
        set_script_sig(&mut tx, 0, revealing(&[&signature], &body));

        DIGESTS_GIVEN_TO_SIGNATURE_CHECKS.with(|count| count.set(0));
        assert_eq!(verify(&tx), Ok(vec![Group { first: 0 }; INPUTS]));
        // Each message given to a signature check is followed by one verification.
        assert_eq!(
            DIGESTS_GIVEN_TO_SIGNATURE_CHECKS.with(|count| count.get()),
            1
        );

        let counts = pq_sig_op_counts(&tx).unwrap();
        assert_eq!(counts.len(), INPUTS);
        assert_eq!(counts.into_iter().flatten().sum::<u32>(), 1);
    }

    #[test]
    fn a_v5_or_v6_spend_is_individual_and_signs_the_digest_of_its_hash_type() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        // SIGHASH_NONE with ANYONECANPAY: a hash type that only these versions accept.
        let selector = 0x82;
        for (version, branch) in [
            (TxVersion::V5, BranchId::Nu5),
            (TxVersion::V6, BranchId::Nu6_3),
        ] {
            let mut tx = spending(version, branch, &[&legacy_output(), &spent]);
            let message = input_digest(&tx, 1, selector, &Script(body.clone()))
                .expect("the hash type can be stated")
                .expect("ZIP 244 defines a digest for the hash type");
            let signature = sign_as(&key, &message, selector);
            set_script_sig(&mut tx, 1, revealing(&[&signature], &body));
            assert_eq!(verify(&tx), Ok(vec![NotPq, Individual]), "{version:?}");

            // The same signature under the hash type it was not made for.
            let mut renamed = signature.clone();
            *renamed.last_mut().unwrap() = sighash::SIGHASH_ALL;
            set_script_sig(&mut tx, 1, revealing(&[&renamed], &body));
            assert_eq!(
                verify(&tx),
                Err(PqAuthorizationError::IndividualSpend {
                    position: 1,
                    failure: signature_does_not_verify(),
                }),
                "{version:?}"
            );
        }
    }

    #[test]
    fn a_v5_sighash_single_signature_needs_an_output_at_its_position() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let selector = sighash::SIGHASH_SINGLE;
        // The digest function gives a digest for the second input although the
        // transaction has one output, so the signature below is valid for it.
        let single_digest = |tx: &Tx| {
            let bundle = tx.transparent_bundle().unwrap();
            let script_code = Script(body.clone());
            let signable = sighash::SignableInput::from_parts(
                bundle,
                SighashType::SINGLE,
                1,
                &script_code,
                &bundle.authorization.input_scriptpubkeys[1],
                bundle.authorization.input_amounts[1],
            )
            .unwrap();
            *signature_hash(
                tx,
                &SignableInput::Transparent(signable),
                &tx.digest(TxIdDigester),
            )
            .unwrap()
            .as_ref()
        };

        let mut tx = spending(TxVersion::V5, BranchId::Nu5, &[&legacy_output(), &spent]);
        assert_eq!(tx.transparent_bundle().unwrap().vout.len(), 1);
        let signature = sign_as(&key, &single_digest(&tx), selector);
        set_script_sig(&mut tx, 1, revealing(&[&signature], &body));
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::IndividualSpend {
                position: 1,
                failure: signature_does_not_verify(),
            })
        );

        // With an output at the input's position, a signature made the same way spends.
        let outputs = &mut tx.transparent_bundle.as_mut().unwrap().vout;
        outputs.push(outputs[0].clone());
        let signature = sign_as(&key, &single_digest(&tx), selector);
        set_script_sig(&mut tx, 1, revealing(&[&signature], &body));
        assert_eq!(verify(&tx), Ok(vec![NotPq, Individual]));
    }

    #[test]
    fn a_pq_output_cannot_be_spent_before_v5() {
        let body = open_body();
        let v4_spending = |spent: &Code| {
            let v5 = spending(TxVersion::V5, BranchId::Nu5, &[&legacy_output(), spent]);
            let mut tx: Tx = TransactionData::from_parts(
                TxVersion::V4,
                BranchId::Canopy,
                0,
                100u32.into(),
                v5.transparent_bundle,
                None,
                None,
                None,
            );
            set_script_sig(&mut tx, 1, revealing(&[], &body));
            tx
        };

        let tx = v4_spending(&pq_output(&body));
        let refused = Err(PqAuthorizationError::PqSpendBeforeV5 { position: 1 });
        assert_eq!(verify(&tx), refused);
        assert_eq!(pq_sig_op_counts(&tx), refused.map(|_| Vec::new()));

        // The same transaction spending no PQ output is left to the caller's rules.
        let tx = v4_spending(&legacy_output());
        assert_eq!(verify(&tx), Ok(vec![NotPq, NotPq]));
        assert_eq!(pq_sig_op_counts(&tx), Ok(vec![None, None]));
    }
}
