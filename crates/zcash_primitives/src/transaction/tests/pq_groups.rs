// Tests of the PQ authorization of all the transparent inputs of a transaction, and of one
// authorization for a group of inputs that spend one output script. This file is included
// after `pq.rs`, in the test module of the one parameter set, and uses its fixtures.
// `cargo fmt` does not reach it: format it with `rustfmt --edition 2024`.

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
    /// The versions whose PQ spends sign the ZIP 244 digest, each with a branch it is
    /// valid in.
    const ZIP_244_VERSIONS: [(TxVersion, BranchId); 2] = [
        (TxVersion::V5, BranchId::Nu5),
        (TxVersion::V6, BranchId::Nu6_3),
    ];
    /// A lock time, a sequence number for every input, and whether a script locked until
    /// 100 is satisfied by them.
    const LOCK_TIME_CASES: [(u32, u32, bool); 5] = [
        (99, 0, false),
        (100, 0, true),
        (101, 0, true),
        (100, u32::MAX - 1, true),
        // A final sequence number disables the lock time, so the check fails.
        (100, u32::MAX, false),
    ];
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

    fn set_spent_value(tx: &mut Tx, position: usize, value: u64) {
        tx.transparent_bundle
            .as_mut()
            .unwrap()
            .authorization
            .input_amounts[position] = Zatoshis::const_from_u64(value);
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

    /// A signature by `key` over `message` for `network`, followed by the hash type byte
    /// `selector`.
    fn sign_on(
        network: NetworkType,
        key: &SigningKey,
        message: &[u8; 32],
        selector: u8,
    ) -> Vec<u8> {
        let mut signature = key
            .sign(message, output::signing_context(network, PARAMETERS))
            .unwrap();
        signature.push(selector);
        signature
    }

    /// A signature by `key` over `message` followed by the hash type byte `selector`.
    fn sign_as(key: &SigningKey, message: &[u8; 32], selector: u8) -> Vec<u8> {
        sign_on(NETWORK, key, message, selector)
    }

    /// A signature by `key` over `message` followed by the hash type byte `SIGHASH_ALL`.
    fn sign(key: &SigningKey, message: &[u8; 32]) -> Vec<u8> {
        sign_as(key, message, sighash::SIGHASH_ALL)
    }

    /// A signature for each of `requests` (the seed of a key, a message and a hash type
    /// byte), in their order. Each is made on a thread of its own, because a signature
    /// is slow to make in a test build.
    fn sign_each(requests: &[(u8, [u8; 32], u8)]) -> Vec<Vec<u8>> {
        std::thread::scope(|scope| {
            let signing: Vec<_> = requests
                .iter()
                .map(|&(seed, message, selector)| {
                    scope.spawn(move || sign_as(&key(seed), &message, selector))
                })
                .collect();
            signing
                .into_iter()
                .map(|thread| {
                    thread
                        .join()
                        .expect("a key signs any message, so the thread returns its signature")
                })
                .collect()
        })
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

    /// The failure of a run that `opcode` aborted with `error`.
    fn aborted_at(
        opcode: zcash_script::opcode::PossiblyBad,
        error: InterpreterError,
    ) -> SpendFailure {
        SpendFailure::Rejected(output::Error::Pq(pq_script::Error::Script(
            script::Error::Interpreter(Some(opcode), error),
        )))
    }

    /// The failure of a run whose `OP_CHECKSIG` aborted with `error`.
    fn checksig_aborted(error: InterpreterError) -> SpendFailure {
        aborted_at(
            zcash_script::opcode::PossiblyBad::Good(zcash_script::op::CHECKSIG),
            error,
        )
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

    /// Grouping is a choice: five inputs that could form one group are authorized as two
    /// groups and one input that signs individually, each by its own `scriptSig`.
    #[test]
    fn one_script_may_be_spent_by_two_groups_and_an_individual_input() {
        let body = open_body();
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent; 5]);
        set_groups(&mut tx, &[&[0, 3], &[1, 4]]);
        for position in [0, 1, 2] {
            set_script_sig(&mut tx, position, revealing(&[], &body));
        }
        assert_eq!(
            verify(&tx),
            Ok(vec![
                Group { first: 0 },
                Group { first: 1 },
                Individual,
                Group { first: 0 },
                Group { first: 1 },
            ])
        );

        // Each needs its own: without the second group's `scriptSig` that group is not
        // one at all, since its first input reveals nothing.
        set_script_sig(&mut tx, 1, Vec::new());
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::InputGroups(
                TransparentGroupError::FirstInputHasNoScriptSig { first: 1 }
            ))
        );
    }

    /// The same two outputs are spent as a group and input by input, with the same
    /// arguments made from each message. The group is authorized exactly when the inputs
    /// are, and a failure is the same failure, the one expected of the case, for a
    /// single-key script, a two-of-three script and a script with a lock time.
    ///
    /// There is one test for each script and lock time, so that they run side by side:
    /// the cases of one test share its signatures, and every signature is slow to make.
    mod a_group_is_authorized_exactly_when_its_inputs_signed_one_by_one_are {
        use super::*;
        use alloc::collections::BTreeMap;
        use core::cell::RefCell;

        /// What both ways of spending are expected to do.
        enum Expected {
            Authorized,
            Fails(SpendFailure),
        }
        use Expected::{Authorized, Fails};

        /// The arguments of a `scriptSig`, in the order they are pushed, made from a
        /// signer and the message of the input or group.
        type Arguments = fn(&dyn Fn(u8, &[u8; 32]) -> Vec<u8>, &[u8; 32]) -> Vec<Vec<u8>>;

        /// The script of one key, the key of seed 3.
        fn single() -> Code {
            program(&key(3).public_key())
        }

        /// `<100> OP_CHECKLOCKTIMEVERIFY OP_DROP <key> OP_CHECKSIG`, for the key of seed
        /// 3.
        fn timelocked() -> Code {
            let mut bytes = pushed(&zcash_script::num::serialize(100));
            bytes.extend_from_slice(&[0xb1, 0x75]);
            bytes.extend_from_slice(&single().0);
            Code(bytes)
        }

        /// Spends two outputs that commit to `body` in a transaction with `lock_time`,
        /// once as a group and once input by input, with the arguments of each of
        /// `cases`, and checks that both do what the case expects. `seeds` are the seeds
        /// of the keys whose signatures the cases use.
        fn check(
            body: &Code,
            lock_time: u32,
            seeds: &[u8],
            cases: Vec<(&str, Arguments, Expected)>,
        ) {
            let spent = pq_output(body);
            // The same outputs spent twice: once as a group, once input by input.
            let unsigned = || {
                let mut grouped = v7_spending(&[&spent, &spent]);
                grouped.lock_time = lock_time;
                set_groups(&mut grouped, &[&[0, 1]]);
                let mut one_by_one = v7_spending(&[&spent, &spent]);
                one_by_one.lock_time = lock_time;
                (grouped, one_by_one)
            };
            let (grouped, one_by_one) = unsigned();

            // Each key signs each message once, however many cases use the signature.
            // No message covers a `scriptSig`, so all three are known before any case
            // runs, and the signatures are made together.
            let messages = [
                group_message(&grouped, &[0, 1]),
                input_message(&one_by_one, 0),
                input_message(&one_by_one, 1),
            ];
            let requests: Vec<(u8, [u8; 32], u8)> = seeds
                .iter()
                .flat_map(|seed| messages.map(|message| (*seed, message, sighash::SIGHASH_ALL)))
                .collect();
            let signatures = RefCell::new(
                requests
                    .iter()
                    .map(|(seed, message, _)| (*seed, *message))
                    .zip(sign_each(&requests))
                    .collect::<BTreeMap<_, _>>(),
            );
            // A signature that was not made above is made when a case first asks for it.
            let signed = |seed: u8, message: &[u8; 32]| {
                signatures
                    .borrow_mut()
                    .entry((seed, *message))
                    .or_insert_with(|| sign(&key(seed), message))
                    .clone()
            };

            for (case, arguments, expected) in cases {
                let script_sig = |message: &[u8; 32]| {
                    let arguments = arguments(&signed, message);
                    let arguments: Vec<&[u8]> = arguments.iter().map(Vec::as_slice).collect();
                    revealing(&arguments, body)
                };
                let (mut grouped, mut one_by_one) = unsigned();
                let for_group = script_sig(&group_message(&grouped, &[0, 1]));
                set_script_sig(&mut grouped, 0, for_group);
                for position in [0, 1] {
                    let for_input = script_sig(&input_message(&one_by_one, position));
                    set_script_sig(&mut one_by_one, position, for_input);
                }

                match (verify(&grouped), verify(&one_by_one), expected) {
                    (Ok(as_group), Ok(as_inputs), Authorized) => {
                        assert_eq!(as_group, vec![Group { first: 0 }; 2], "{case}");
                        assert_eq!(as_inputs, vec![Individual; 2], "{case}");
                    }
                    (
                        Err(PqAuthorizationError::GroupSpend {
                            first: 0,
                            failure: as_group,
                        }),
                        Err(PqAuthorizationError::IndividualSpend {
                            position: 0,
                            failure: as_inputs,
                        }),
                        Fails(failure),
                    ) => {
                        assert_eq!(as_group, failure, "{case}");
                        assert_eq!(as_inputs, failure, "{case}");
                    }
                    (as_group, as_inputs, _) => {
                        panic!(
                            "{case}: the group gave {as_group:?} and the inputs gave {as_inputs:?}"
                        )
                    }
                }
            }
        }

        #[test]
        fn for_a_script_of_one_key() {
            check(
                &single(),
                0,
                &[3],
                vec![
                    (
                        "one key, the signature as made",
                        |sign, message| vec![sign(3, message)],
                        Authorized,
                    ),
                    (
                        "one key, a changed signature",
                        |sign, message| {
                            let mut signature = sign(3, message);
                            signature[0] ^= 1;
                            vec![signature]
                        },
                        Fails(signature_does_not_verify()),
                    ),
                    (
                        "one key, a hash type other than SIGHASH_ALL",
                        |sign, message| {
                            let mut signature = sign(3, message);
                            *signature.last_mut().unwrap() = sighash::SIGHASH_NONE;
                            vec![signature]
                        },
                        Fails(checksig_aborted(InterpreterError::SigHashNotAll)),
                    ),
                    (
                        "one key, a signature without its hash type byte",
                        |sign, message| {
                            let mut signature = sign(3, message);
                            signature.truncate(signature.len() - 1);
                            vec![signature]
                        },
                        Fails(checksig_aborted(InterpreterError::PqSignatureSize)),
                    ),
                    (
                        "one key, no signature",
                        |_, _| vec![Vec::new()],
                        Fails(SpendFailure::EvaluatedFalse),
                    ),
                ],
            );
        }

        #[test]
        fn for_a_script_of_two_of_three_keys() {
            let two_of_three =
                threshold_program(2, &[3, 4, 5].map(|seed| key(seed).public_key()), false);
            check(
                &two_of_three,
                0,
                &[3, 4],
                // The arguments of the two-of-three script are pushed last key first.
                vec![
                    (
                        "two of three keys, two signatures",
                        |sign, message| vec![Vec::new(), sign(4, message), sign(3, message)],
                        Authorized,
                    ),
                    (
                        "two of three keys, one signature",
                        |sign, message| vec![Vec::new(), Vec::new(), sign(3, message)],
                        Fails(SpendFailure::EvaluatedFalse),
                    ),
                    // The first key's signature verifies, and the second key's check
                    // aborts the run: a signature that does not verify is not counted as
                    // one that was declined.
                    (
                        "two of three keys, two signatures, one of them changed",
                        |sign, message| {
                            let mut second = sign(4, message);
                            second[0] ^= 1;
                            vec![Vec::new(), second, sign(3, message)]
                        },
                        Fails(aborted_at(
                            zcash_script::opcode::PossiblyBad::Bad(
                                zcash_script::opcode::Bad::Unknown(pq_script::OP_CHECKSIGADD),
                            ),
                            InterpreterError::PqNullFail,
                        )),
                    ),
                ],
            );
        }

        #[test]
        fn for_a_script_whose_lock_time_is_reached() {
            check(
                &timelocked(),
                100,
                &[3],
                vec![(
                    "a lock time that is reached",
                    |sign, message| vec![sign(3, message)],
                    Authorized,
                )],
            );
        }

        #[test]
        fn for_a_script_whose_lock_time_is_not_reached() {
            check(
                &timelocked(),
                99,
                &[3],
                // The signature is valid, so only the lock time fails the spend.
                vec![(
                    "a lock time that is not reached",
                    |sign, message| vec![sign(3, message)],
                    Fails(aborted_at(
                        zcash_script::opcode::PossiblyBad::Good(
                            zcash_script::op::CHECKLOCKTIMEVERIFY,
                        ),
                        InterpreterError::UnsatisfiedLockTime,
                    )),
                )],
            );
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
    fn a_group_signature_does_not_authorize_a_group_of_some_of_its_positions() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        // A signature for the group of all three inputs.
        let mut signed = v7_spending(&[&spent; 3]);
        set_groups(&mut signed, &[&[0, 1, 2]]);
        let message = group_message(&signed, &[0, 1, 2]);
        let for_all_three = revealing(&[&sign(&key, &message)], &body);
        set_script_sig(&mut signed, 0, for_all_three.clone());
        assert_eq!(verify(&signed), Ok(vec![Group { first: 0 }; 3]));

        // Two of the three in a group with the same first input. The group's run comes
        // first, so the input left out, which has no `scriptSig`, is not reached.
        for positions in [&[0, 1][..], &[0, 2]] {
            let mut moved = v7_spending(&[&spent; 3]);
            set_groups(&mut moved, &[positions]);
            assert_ne!(group_message(&moved, positions), message, "{positions:?}");
            set_script_sig(&mut moved, 0, for_all_three.clone());
            assert_eq!(
                verify(&moved),
                Err(PqAuthorizationError::GroupSpend {
                    first: 0,
                    failure: signature_does_not_verify(),
                }),
                "{positions:?}"
            );
        }

        // The last two in a group. The first input signs individually and is
        // authorized, so that the group's run is reached.
        let mut moved = v7_spending(&[&spent; 3]);
        set_groups(&mut moved, &[&[1, 2]]);
        assert_ne!(group_message(&moved, &[1, 2]), message);
        let for_first = sign(&key, &input_message(&moved, 0));
        set_script_sig(&mut moved, 0, revealing(&[&for_first], &body));
        set_script_sig(&mut moved, 1, for_all_three);
        assert_eq!(
            verify(&moved),
            Err(PqAuthorizationError::GroupSpend {
                first: 1,
                failure: signature_does_not_verify(),
            })
        );
    }

    #[test]
    fn two_groups_of_one_script_cannot_exchange_their_script_sigs() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        // Two groups in one transaction, of inputs that spend outputs with one script.
        let mut tx = v7_spending(&[&spent; 4]);
        set_groups(&mut tx, &[&[0, 2], &[1, 3]]);
        let (earlier, later) = (group_message(&tx, &[0, 2]), group_message(&tx, &[1, 3]));
        assert_ne!(earlier, later);
        let for_earlier = revealing(&[&sign(&key, &earlier)], &body);
        let for_later = revealing(&[&sign(&key, &later)], &body);
        set_script_sig(&mut tx, 0, for_earlier.clone());
        set_script_sig(&mut tx, 1, for_later.clone());
        assert_eq!(
            verify(&tx),
            Ok(vec![
                Group { first: 0 },
                Group { first: 1 },
                Group { first: 0 },
                Group { first: 1 },
            ])
        );

        // Each group with the other's `scriptSig`.
        set_script_sig(&mut tx, 0, for_later);
        set_script_sig(&mut tx, 1, for_earlier.clone());
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::GroupSpend {
                first: 0,
                failure: signature_does_not_verify(),
            })
        );
        // With the first group's own `scriptSig` back, the second group's run is
        // reached, and fails for the `scriptSig` it took from the first.
        set_script_sig(&mut tx, 0, for_earlier);
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::GroupSpend {
                first: 1,
                failure: signature_does_not_verify(),
            })
        );
    }

    #[test]
    fn two_individual_inputs_of_one_script_and_value_cannot_exchange_their_signatures() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        // Two inputs that sign individually and spend outputs with one script and one
        // value, so their messages differ only in what names the input.
        let mut tx = v7_spending(&[&spent, &spent]);
        let context = &tx.transparent_bundle().unwrap().authorization;
        assert_eq!(context.input_amounts[0], context.input_amounts[1]);
        assert_eq!(
            context.input_scriptpubkeys[0],
            context.input_scriptpubkeys[1]
        );
        let (first, second) = (input_message(&tx, 0), input_message(&tx, 1));
        assert_ne!(first, second);
        let for_first = revealing(&[&sign(&key, &first)], &body);
        let for_second = revealing(&[&sign(&key, &second)], &body);
        set_script_sig(&mut tx, 0, for_first.clone());
        set_script_sig(&mut tx, 1, for_second.clone());
        assert_eq!(verify(&tx), Ok(vec![Individual; 2]));

        // Each input with the other's signature.
        set_script_sig(&mut tx, 0, for_second);
        set_script_sig(&mut tx, 1, for_first.clone());
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::IndividualSpend {
                position: 0,
                failure: signature_does_not_verify(),
            })
        );
        // With the first input's own signature back, the second input is reached, and
        // fails for the signature it took from the first.
        set_script_sig(&mut tx, 0, for_first);
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::IndividualSpend {
                position: 1,
                failure: signature_does_not_verify(),
            })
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

    /// The outputs that a group spends must have one script, and need not have one
    /// value. The group's message commits to the value of each of them.
    #[test]
    fn a_group_may_spend_outputs_of_different_values_and_its_signature_commits_to_each() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent, &spent]);
        set_spent_value(&mut tx, 1, 250);
        let values = &tx.transparent_bundle().unwrap().authorization.input_amounts;
        assert_eq!(
            values
                .iter()
                .map(|value| value.into_u64())
                .collect::<Vec<_>>(),
            [100, 250]
        );
        set_groups(&mut tx, &[&[0, 1]]);
        let message = group_message(&tx, &[0, 1]);
        set_script_sig(&mut tx, 0, revealing(&[&sign(&key, &message)], &body));
        assert_eq!(verify(&tx), Ok(vec![Group { first: 0 }; 2]));

        // The same signature, with the value of one spent output changed afterwards:
        // the output of the covered input, and then the output of the first input.
        for (position, signed_value) in [(1, 250), (0, 100)] {
            set_spent_value(&mut tx, position, signed_value + 1);
            assert_eq!(
                verify(&tx),
                Err(PqAuthorizationError::GroupSpend {
                    first: 0,
                    failure: signature_does_not_verify(),
                }),
                "the value of the output that input {position} spends"
            );
            set_spent_value(&mut tx, position, signed_value);
        }
        assert_eq!(verify(&tx), Ok(vec![Group { first: 0 }; 2]));
    }

    /// The budget of signature checks of a group is the budget of its first input's
    /// `scriptSig`. The inputs that the group covers add nothing to it, however many
    /// they are.
    #[test]
    fn a_group_has_the_check_budget_of_its_first_script_sig_whatever_its_size() {
        let key = key(3);
        let public_key = key.public_key();
        // `OP_DUP <key> OP_CHECKSIGVERIFY <key> OP_CHECKSIG`: one signature, checked
        // twice.
        let body = {
            let mut bytes = vec![0x76];
            bytes.extend(pushed(&public_key));
            bytes.push(0xad);
            bytes.extend(pushed(&public_key));
            bytes.push(0xac);
            Code(bytes)
        };
        let spent = pq_output(&body);
        for inputs in [2, 40] {
            let positions: Vec<usize> = (0..inputs).collect();
            let mut tx = v7_spending(&vec![&spent; inputs]);
            set_groups(&mut tx, &[&positions]);
            // The signature is valid for the group's message, so the first check
            // passes, and the `scriptSig` that carries it pays for that check alone.
            let signature = sign(&key, &group_message(&tx, &positions));
            set_script_sig(&mut tx, 0, revealing(&[&signature], &body));
            assert_eq!(
                verify(&tx),
                Err(PqAuthorizationError::GroupSpend {
                    first: 0,
                    failure: checksig_aborted(InterpreterError::PqCheckBudget),
                }),
                "{inputs} inputs"
            );
            // The body has two checking opcodes, and the count is the one check that
            // the first input pays for.
            let mut counts = vec![Some(0); inputs];
            counts[0] = Some(1);
            assert_eq!(pq_sig_op_counts(&tx), Ok(counts), "{inputs} inputs");
        }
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

        // The same commitment under a scheme that nothing defines: the covered input's
        // script differs from the first input's in the scheme byte alone. The scripts
        // of a group are compared byte for byte before a covered script is read, so the
        // group is refused for the mismatch, not for the undefined output it covers.
        let (mut tx, body) = authorized_open_pair();
        let undefined_scheme = (1..=16u8)
            .find(|scheme| pq::ParameterSet::from_scheme(*scheme).is_none())
            .expect("some scheme is undefined");
        let mut other = pq_output(&body);
        other.0[1] = 0x50 + undefined_scheme; // `OP_1` to `OP_16` push 1 to 16
        assert_eq!(
            output::parse_output(&other),
            Err(output::Error::UnsupportedScheme(undefined_scheme))
        );
        set_spent_script(&mut tx, 1, &other);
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

        // The first input's script is read before the others are compared with it, so
        // a group that also covers an output with another script is refused for the
        // first input's.
        let (mut tx, _) = authorized_open_pair();
        set_spent_script(&mut tx, 0, &legacy_output());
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
            assert_eq!(
                pq_sig_op_counts(&tx),
                miscounted.clone().map(|_| Vec::new())
            );
            // The signer is refused its messages for the same reason.
            assert_eq!(
                pq_signing_messages(&tx),
                miscounted
                    .map(|_| Vec::new())
                    .map_err(PqSigningError::Rejected)
            );
        }
    }

    /// The rules on the groups and on the outputs that the inputs spend are applied to
    /// every input before any script runs. So an input that breaks one of them is the
    /// one reported, although the script of an earlier input fails.
    #[test]
    fn a_rule_on_the_spent_outputs_is_reported_before_the_failed_run_of_an_earlier_input() {
        let body = open_body();
        let spent = pq_output(&body);
        let mut undefined = spent.clone();
        undefined.0[1] = 0x53; // OP_3: scheme 3
        // The first input spends a PQ output and reveals nothing, so its run fails.
        let failed_run = PqAuthorizationError::IndividualSpend {
            position: 0,
            failure: reveals_nothing(),
        };

        // After it, an input in no group that spends an undefined PQ output.
        let versions = ZIP_244_VERSIONS
            .into_iter()
            .chain([(TxVersion::V7, BranchId::Nu7_1)]);
        for (version, branch) in versions {
            let mut tx = spending(version, branch, &[&spent, &undefined]);
            assert_eq!(
                verify(&tx),
                Err(PqAuthorizationError::UndefinedPqOutput {
                    position: 1,
                    error: output::Error::UnsupportedScheme(3),
                }),
                "{version:?}"
            );
            // With a defined output in its place, the failed run is what is reported.
            set_spent_script(&mut tx, 1, &spent);
            assert_eq!(verify(&tx), Err(failed_run.clone()), "{version:?}");
        }

        // After it, a group whose inputs spend outputs with different scripts.
        let other = pq_output(&Code([&[OP_NOP][..], &body.0].concat()));
        let mut tx = v7_spending(&[&spent, &spent, &other]);
        set_groups(&mut tx, &[&[1, 2]]);
        set_script_sig(&mut tx, 1, revealing(&[], &body));
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::GroupScriptMismatch {
                position: 2,
                first: 1,
            })
        );
        set_spent_script(&mut tx, 2, &spent);
        assert_eq!(verify(&tx), Err(failed_run));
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
        for (lock_time, sequence, satisfied) in LOCK_TIME_CASES {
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

    /// Signing modes can outlive the inputs they were chosen for: the data keeps its v7
    /// fields when its transparent bundle is replaced. The verifier rejects modes that
    /// put an input in a group at a position with no input, and the signer refuses them
    /// with the same error, whether the bundle was cut short or removed.
    #[test]
    fn signing_modes_for_inputs_that_the_transaction_does_not_have_are_refused() {
        let body = open_body();
        let spent = pq_output(&body);
        let no_such_input =
            PqAuthorizationError::InputGroups(TransparentGroupError::NoSuchInput { position: 2 });
        // Three inputs, the last two in a group, and then the bundle as `replace` leaves
        // it.
        let replaced = |replace: fn(Bundle<TestTransparentAuth>) -> Option<_>| -> Tx {
            let mut tx = v7_spending(&[&spent; 3]);
            set_groups(&mut tx, &[&[1, 2]]);
            // The first input signs individually and is authorized, so nothing but the
            // modes can fail the transaction.
            set_script_sig(&mut tx, 0, revealing(&[], &body));
            assert_eq!(
                pq_signing_messages(&tx).map(|messages| messages.len()),
                Ok(2)
            );
            tx.map_bundles(
                |bundle| bundle.and_then(replace),
                |sapling| sapling,
                |orchard| orchard,
            )
        };
        let cut_to_one_input = replaced(|mut bundle| {
            bundle.vin.truncate(1);
            bundle.authorization.input_amounts.truncate(1);
            bundle.authorization.input_scriptpubkeys.truncate(1);
            Some(bundle)
        });
        let removed = replaced(|_| None);
        assert!(removed.transparent_bundle().is_none());

        for (case, tx) in [
            ("cut to one input", &cut_to_one_input),
            ("removed", &removed),
        ] {
            assert_eq!(verify(tx), Err(no_such_input.clone()), "{case}");
            assert_eq!(pq_sig_op_counts(tx), Err(no_such_input.clone()), "{case}");
            assert_eq!(
                pq_signing_messages(tx),
                Err(PqSigningError::Rejected(no_such_input.clone())),
                "{case}"
            );
        }

        // With modes for the one input that is left, the same data is signed and
        // authorized.
        let mut one_input = cut_to_one_input;
        set_groups(&mut one_input, &[]);
        assert_eq!(
            pq_signing_messages(&one_input).map(|messages| messages.len()),
            Ok(1)
        );
        assert_eq!(verify(&one_input), Ok(vec![Individual]));
    }

    #[test]
    fn an_input_that_spends_a_legacy_output_has_no_signing_message() {
        let (spent, legacy) = (pq_output(&open_body()), legacy_output());
        let tx = v7_spending(&[&legacy, &spent, &legacy]);
        assert_eq!(
            pq_signing_messages(&tx),
            Ok(vec![PqSigningMessage {
                position: 1,
                authorizes: vec![1],
                digest: input_message(&tx, 1),
            }])
        );
        // A transaction that spends no PQ output has nothing to sign here.
        assert_eq!(
            pq_signing_messages(&v7_spending(&[&legacy, &legacy])),
            Ok(Vec::new())
        );
    }

    /// The first position of a group is stored in two bytes, so a group cannot start
    /// above 65,535. The inputs are unsigned placeholders: choosing modes signs nothing.
    #[test]
    fn a_group_whose_first_position_does_not_fit_two_bytes_is_refused() {
        const INPUTS: usize = 0x1_0002;
        let spent = pq_output(&open_body());
        let tx = v7_spending(&vec![&spent; INPUTS]);
        let bundle = tx.transparent_bundle().unwrap();
        assert_eq!(
            pq_signing_modes(bundle, &[&[0x1_0000, 0x1_0001]]),
            Err(PqSigningError::InvalidGroup { group: 0 })
        );
        // A group that starts at the last position that fits is not refused as a choice.
        // The rules on groups refuse it, since the position of every input of a group
        // must fit, and the input it covers is above that too.
        assert_eq!(
            pq_signing_modes(bundle, &[&[0xffff, 0x1_0000]]),
            Err(PqSigningError::Rejected(PqAuthorizationError::InputGroups(
                TransparentGroupError::PositionOutOfRange { position: 0x1_0000 }
            )))
        );
        // The last two positions that fit form a group.
        let modes = pq_signing_modes(bundle, &[&[0xfffe, 0xffff]]).unwrap();
        assert_eq!(
            modes.get(0xffff),
            TransparentSigningMode::Group { first: 0xfffe }
        );
    }

    /// The message of a v7 input that signs individually has two bytes for the input's
    /// position, and it is computed before the script runs. So an input at position
    /// 65,536 has no message and is refused, although its script checks no signature and
    /// would never ask for one. Counting signature operations computes no message, and
    /// still gives the input its count.
    #[test]
    fn a_v7_pq_input_at_a_position_that_does_not_fit_two_bytes_is_refused() {
        let body = open_body();
        let (spent, legacy) = (pq_output(&body), legacy_output());
        // Inputs that spend legacy outputs, and then at `position`, the last, one that
        // spends a PQ output that anyone can spend.
        let with_last_input_at = |position: usize| -> Tx {
            let mut scripts = vec![&legacy; position];
            scripts.push(&spent);
            let mut tx = v7_spending(&scripts);
            set_script_sig(&mut tx, position, revealing(&[], &body));
            tx
        };

        // The last position that fits.
        const LAST: usize = 0xffff;
        let fits = with_last_input_at(LAST);
        let report = verify(&fits).expect("every position fits, and the script returns true");
        assert_eq!(report.len(), LAST + 1);
        assert_eq!(report[LAST], Individual);
        assert!(report[..LAST].iter().all(|input| *input == NotPq));
        assert_eq!(
            pq_signing_messages(&fits),
            Ok(vec![PqSigningMessage {
                position: LAST,
                authorizes: vec![LAST],
                digest: input_message(&fits, LAST),
            }])
        );

        // One position further.
        let beyond = with_last_input_at(LAST + 1);
        let no_message = PqAuthorizationError::Digest {
            position: LAST + 1,
            error: SighashError::IndexOutOfRange,
        };
        assert_eq!(verify(&beyond), Err(no_message.clone()));
        assert_eq!(
            pq_signing_messages(&beyond),
            Err(PqSigningError::Rejected(no_message))
        );
        let counts = pq_sig_op_counts(&beyond).expect("counting computes no message");
        assert_eq!(counts.len(), LAST + 2);
        assert_eq!(counts[LAST + 1], Some(0));
        assert!(counts[..=LAST].iter().all(Option::is_none));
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

    /// One signature authorizes a group that covers two thousand inputs besides its
    /// first, and the run asks for one message. The count is of the messages that the
    /// digest callback hands to signature checks, not of signature verifications: the
    /// evaluator verifies one signature for each message it asks for.
    #[cfg(feature = "std")]
    #[test]
    fn a_group_of_two_thousand_and_one_inputs_asks_for_one_message_to_check() {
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
        assert_eq!(
            DIGESTS_GIVEN_TO_SIGNATURE_CHECKS.with(|count| count.get()),
            1
        );

        let counts = pq_sig_op_counts(&tx).unwrap();
        assert_eq!(counts.len(), INPUTS);
        assert_eq!(counts.into_iter().flatten().sum::<u32>(), 1);
    }

    /// One test for each version, so that the two run side by side: every signature is
    /// slow to make.
    mod a_v5_or_v6_spend_is_individual_and_signs_the_digest_of_its_hash_type {
        use super::*;

        fn check(version: TxVersion, branch: BranchId) {
            assert!(ZIP_244_VERSIONS.contains(&(version, branch)));
            let seed = 3;
            let body = program(&key(seed).public_key());
            let spent = pq_output(&body);
            // The six hash types of ZIP 244. The input is the first, so that the
            // transaction's one output is at its position for the two that sign a single
            // output.
            let selectors = [0x01, 0x02, 0x03, 0x81, 0x82, 0x83];
            let mut tx = spending(version, branch, &[&spent, &legacy_output()]);
            let messages = selectors.map(|selector| {
                input_digest(&tx, 0, selector, &Script(body.clone()))
                    .expect("the hash type can be stated")
                    .expect("ZIP 244 defines a digest for the hash type")
            });
            // No digest covers a `scriptSig`, so the six signatures are made together.
            let requests: Vec<(u8, [u8; 32], u8)> = messages
                .into_iter()
                .zip(selectors)
                .map(|(message, selector)| (seed, message, selector))
                .collect();
            let signatures = sign_each(&requests);
            for (index, (selector, signature)) in selectors.into_iter().zip(signatures).enumerate()
            {
                let case = format!("{version:?}, hash type {selector:#04x}");
                // Each hash type has its own digest.
                for other in &messages[..index] {
                    assert_ne!(messages[index], *other, "{case}");
                }
                set_script_sig(&mut tx, 0, revealing(&[&signature], &body));
                assert_eq!(verify(&tx), Ok(vec![Individual, NotPq]), "{case}");

                // The same signature under a hash type it was not made for.
                let mut renamed = signature;
                *renamed.last_mut().unwrap() = selectors[(index + 1) % selectors.len()];
                set_script_sig(&mut tx, 0, revealing(&[&renamed], &body));
                assert_eq!(
                    verify(&tx),
                    Err(PqAuthorizationError::IndividualSpend {
                        position: 0,
                        failure: signature_does_not_verify(),
                    }),
                    "{case}"
                );
            }
        }

        #[test]
        fn in_v5() {
            check(TxVersion::V5, BranchId::Nu5);
        }

        #[test]
        fn in_v6() {
            check(TxVersion::V6, BranchId::Nu6_3);
        }
    }

    #[test]
    fn a_v5_or_v6_sighash_single_signature_needs_an_output_at_its_position() {
        let seed = 3;
        let body = program(&key(seed).public_key());
        let spent = pq_output(&body);
        // What the digest function returns for the second input. It gives a digest
        // although the transaction has one output, so each signature below is valid for
        // it, and only the rule can refuse the spend.
        let single_digest = |tx: &Tx, hash_type: SighashType| {
            let bundle = tx.transparent_bundle().unwrap();
            let script_code = Script(body.clone());
            let signable = sighash::SignableInput::from_parts(
                bundle,
                hash_type,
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

        // Each version, with and without SIGHASH_ANYONECANPAY.
        let cases: Vec<(TxVersion, SighashType, Tx, Tx)> = ZIP_244_VERSIONS
            .into_iter()
            .flat_map(|(version, branch)| {
                [SighashType::SINGLE, SighashType::SINGLE_ANYONECANPAY].map(|hash_type| {
                    let unsigned = || spending(version, branch, &[&legacy_output(), &spent]);
                    let tx = unsigned();
                    assert_eq!(tx.transparent_bundle().unwrap().vout.len(), 1);
                    // The same transaction with an output at the input's position.
                    let mut with_output = unsigned();
                    let outputs = &mut with_output.transparent_bundle.as_mut().unwrap().vout;
                    outputs.push(outputs[0].clone());
                    (version, hash_type, tx, with_output)
                })
            })
            .collect();
        // No digest covers a `scriptSig`, so the signatures are made together: for each
        // case, one for the transaction as it is and one for it with the output.
        let requests: Vec<(u8, [u8; 32], u8)> = cases
            .iter()
            .flat_map(|(_, hash_type, tx, with_output)| {
                [tx, with_output]
                    .map(|tx| (seed, single_digest(tx, *hash_type), hash_type.encode()))
            })
            .collect();
        let mut signatures = sign_each(&requests).into_iter();

        for (version, hash_type, mut tx, mut with_output) in cases {
            let case = format!("{version:?}, hash type {:#04x}", hash_type.encode());
            let signature = signatures.next().unwrap();
            set_script_sig(&mut tx, 1, revealing(&[&signature], &body));
            assert_eq!(
                verify(&tx),
                Err(PqAuthorizationError::IndividualSpend {
                    position: 1,
                    failure: signature_does_not_verify(),
                }),
                "{case}"
            );

            // With an output at the input's position, a signature made the same way
            // spends.
            let signature = signatures.next().unwrap();
            set_script_sig(&mut with_output, 1, revealing(&[&signature], &body));
            assert_eq!(verify(&with_output), Ok(vec![NotPq, Individual]), "{case}");
        }
    }

    #[test]
    fn a_timelocked_script_in_a_v5_or_v6_spend_follows_the_lock_time_and_the_sequence_number() {
        let body = timelocked_body(100);
        let spent = pq_output(&body);
        for (version, branch) in ZIP_244_VERSIONS {
            for (lock_time, sequence, satisfied) in LOCK_TIME_CASES {
                let case =
                    format!("{version:?}, lock time {lock_time}, sequence number {sequence}");
                let mut tx = spending(version, branch, &[&spent]);
                tx.lock_time = lock_time;
                set_sequence(&mut tx, 0, sequence);
                set_script_sig(&mut tx, 0, revealing(&[], &body));
                if satisfied {
                    assert_eq!(verify(&tx), Ok(vec![Individual]), "{case}");
                } else {
                    assert!(
                        matches!(
                            verify(&tx),
                            Err(PqAuthorizationError::IndividualSpend { position: 0, failure })
                                if is_unsatisfied_lock_time(&failure)
                        ),
                        "{case}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_signature_made_for_another_network_does_not_authorize() {
        let signed_for = NetworkType::Test;
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let does_not_verify = signature_does_not_verify;

        // An input that signs individually.
        let mut alone = v7_spending(&[&spent]);
        let signature = sign_on(
            signed_for,
            &key,
            &input_message(&alone, 0),
            sighash::SIGHASH_ALL,
        );
        set_script_sig(&mut alone, 0, revealing(&[&signature], &body));
        assert_eq!(
            verify_pq_authorization(&alone, NETWORK),
            Err(PqAuthorizationError::IndividualSpend {
                position: 0,
                failure: does_not_verify(),
            })
        );
        assert_eq!(
            verify_pq_authorization(&alone, signed_for),
            Ok(vec![Individual])
        );

        // A group.
        let mut grouped = v7_spending(&[&spent, &spent]);
        set_groups(&mut grouped, &[&[0, 1]]);
        let signature = sign_on(
            signed_for,
            &key,
            &group_message(&grouped, &[0, 1]),
            sighash::SIGHASH_ALL,
        );
        set_script_sig(&mut grouped, 0, revealing(&[&signature], &body));
        assert_eq!(
            verify_pq_authorization(&grouped, NETWORK),
            Err(PqAuthorizationError::GroupSpend {
                first: 0,
                failure: does_not_verify(),
            })
        );
        assert_eq!(
            verify_pq_authorization(&grouped, signed_for),
            Ok(vec![Group { first: 0 }; 2])
        );
    }

    #[test]
    fn a_pq_output_cannot_be_spent_before_v5() {
        let body = open_body();
        let spending_before_v5 = |version: TxVersion, branch: BranchId, spent: &Code| {
            let v5 = spending(TxVersion::V5, BranchId::Nu5, &[&legacy_output(), spent]);
            let mut tx: Tx = TransactionData::from_parts(
                version,
                branch,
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

        for (version, branch) in [
            (TxVersion::Sprout(1), BranchId::Sprout),
            (TxVersion::Sprout(2), BranchId::Sprout),
            (TxVersion::V3, BranchId::Overwinter),
            (TxVersion::V4, BranchId::Canopy),
        ] {
            let tx = spending_before_v5(version, branch, &pq_output(&body));
            let refused = Err(PqAuthorizationError::PqSpendBeforeV5 { position: 1 });
            assert_eq!(verify(&tx), refused, "{version:?}");
            assert_eq!(
                pq_sig_op_counts(&tx),
                refused.map(|_| Vec::new()),
                "{version:?}"
            );

            // The same transaction spending no PQ output is left to the caller's rules.
            let tx = spending_before_v5(version, branch, &legacy_output());
            assert_eq!(verify(&tx), Ok(vec![NotPq, NotPq]), "{version:?}");
            assert_eq!(pq_sig_op_counts(&tx), Ok(vec![None, None]), "{version:?}");
        }
    }

    #[test]
    fn an_input_in_no_group_that_spends_an_undefined_pq_output_is_rejected() {
        let body = open_body();
        let spent = pq_output(&body);
        // Scripts in the PQ namespace that no rule defines: another format, another
        // scheme, and a commitment of another length.
        let mut other_format = spent.clone();
        other_format.0[0] = OP_1;
        let mut other_scheme = spent.clone();
        other_scheme.0[1] = 0x53; // OP_3: scheme 3
        let mut shorter_commitment = spent.clone();
        shorter_commitment.0.pop();
        shorter_commitment.0[2] = 31;
        let cases = [
            (other_format, output::Error::UnsupportedFormat(OP_1)),
            (other_scheme, output::Error::UnsupportedScheme(3)),
            (
                shorter_commitment,
                output::Error::UnsupportedCommitmentLength(31),
            ),
        ];
        for (undefined, error) in cases {
            assert!(undefined.is_pq_namespace(), "{error:?}");
            let rejected = PqAuthorizationError::UndefinedPqOutput {
                position: 3,
                error: error.clone(),
            };

            // A group that is authorized, an input that is not a PQ output, and the
            // input in question, which no group has.
            let mut tx = v7_spending(&[&spent, &spent, &legacy_output(), &undefined]);
            // The signer refuses to choose modes for the transaction, and to give
            // messages for it once it has them.
            assert_eq!(
                pq_signing_modes(tx.transparent_bundle().unwrap(), &[&[0, 1]]),
                Err(PqSigningError::Rejected(rejected.clone())),
                "{error:?}"
            );
            set_groups(&mut tx, &[&[0, 1]]);
            assert_eq!(
                pq_signing_messages(&tx),
                Err(PqSigningError::Rejected(rejected.clone())),
                "{error:?}"
            );
            set_script_sig(&mut tx, 0, revealing(&[], &body));
            set_script_sig(&mut tx, 3, revealing(&[], &body));
            assert_eq!(verify(&tx), Err(rejected.clone()), "{error:?}");
            assert_eq!(pq_sig_op_counts(&tx), Err(rejected), "{error:?}");

            // With a defined output in its place, the same transaction is authorized.
            set_spent_script(&mut tx, 3, &spent);
            assert_eq!(
                verify(&tx),
                Ok(vec![
                    Group { first: 0 },
                    Group { first: 0 },
                    NotPq,
                    Individual
                ]),
                "{error:?}"
            );

            // The versions without groups refuse it too.
            for (version, branch) in ZIP_244_VERSIONS {
                let mut tx = spending(version, branch, &[&legacy_output(), &undefined]);
                set_script_sig(&mut tx, 1, revealing(&[], &body));
                let rejected = PqAuthorizationError::UndefinedPqOutput {
                    position: 1,
                    error: error.clone(),
                };
                assert_eq!(verify(&tx), Err(rejected.clone()), "{version:?}, {error:?}");
                assert_eq!(
                    pq_sig_op_counts(&tx),
                    Err(rejected),
                    "{version:?}, {error:?}"
                );
            }
        }
    }

    #[test]
    fn a_transaction_with_no_transparent_bundle_has_an_empty_report() {
        let v5: Tx = TransactionData::from_parts(
            TxVersion::V5,
            BranchId::Nu5,
            0,
            100u32.into(),
            None,
            None,
            None,
            None,
        );
        let v7: Tx = TransactionData::from_parts_v7(
            BranchId::Nu7_1,
            0,
            100u32.into(),
            None,
            None,
            None,
            None,
            V7Fields::default(),
        )
        .expect("data with no bundle and no value delta meets the v7 bundle rules");
        for tx in [&v5, &v7] {
            assert_eq!(verify(tx), Ok(Vec::new()));
            assert_eq!(pq_sig_op_counts(tx), Ok(Vec::new()));
        }
        assert_eq!(pq_signing_messages(&v7), Ok(Vec::new()));
    }

    #[test]
    fn the_input_of_a_coinbase_transaction_before_v7_is_not_a_pq_spend() {
        let spent = pq_output(&open_body());
        // A transaction of a version before v7 whose one input spends a legacy output.
        let with_one_input = |version: TxVersion, branch: BranchId| -> Tx {
            if ZIP_244_VERSIONS.contains(&(version, branch)) {
                return spending(version, branch, &[&legacy_output()]);
            }
            // A version before v5, with the transparent bundle of a v5 transaction.
            let v5 = spending(TxVersion::V5, BranchId::Nu5, &[&legacy_output()]);
            TransactionData::from_parts(
                version,
                branch,
                0,
                100u32.into(),
                v5.transparent_bundle,
                None,
                None,
                None,
            )
        };
        let before_v5 = [
            (TxVersion::Sprout(1), BranchId::Sprout),
            (TxVersion::Sprout(2), BranchId::Sprout),
            (TxVersion::V3, BranchId::Overwinter),
            (TxVersion::V4, BranchId::Canopy),
        ];
        for (version, branch) in before_v5.into_iter().chain(ZIP_244_VERSIONS) {
            // What a node has for a coinbase transaction: one input with a null previous
            // output, and no spent output to describe.
            let mut coinbase = with_one_input(version, branch);
            let bundle = coinbase.transparent_bundle.as_mut().unwrap();
            bundle.vin[0] =
                TxIn::from_parts(OutPoint::NULL, Script(Code(vec![0x01, 0x64])), u32::MAX);
            bundle.authorization.input_amounts.clear();
            bundle.authorization.input_scriptpubkeys.clear();
            assert!(coinbase.is_coinbase(), "{version:?}");
            assert_eq!(verify(&coinbase), Ok(vec![NotPq]), "{version:?}");
            assert_eq!(pq_sig_op_counts(&coinbase), Ok(vec![None]), "{version:?}");

            // Whatever a context says the input spends, it spends nothing, so nothing
            // is run for it, and before v5 it is not refused as a PQ spend.
            let bundle = coinbase.transparent_bundle.as_mut().unwrap();
            bundle.authorization.input_amounts = vec![Zatoshis::const_from_u64(100)];
            bundle.authorization.input_scriptpubkeys = vec![Script(spent.clone())];
            assert_eq!(verify(&coinbase), Ok(vec![NotPq]), "{version:?}");
            assert_eq!(pq_sig_op_counts(&coinbase), Ok(vec![None]), "{version:?}");

            // An input that is not a coinbase input still needs its spent output.
            let mut spending_one = with_one_input(version, branch);
            let authorization = &mut spending_one
                .transparent_bundle
                .as_mut()
                .unwrap()
                .authorization;
            authorization.input_amounts.clear();
            authorization.input_scriptpubkeys.clear();
            assert_eq!(
                verify(&spending_one),
                Err(PqAuthorizationError::PreviousOutputCount {
                    inputs: 1,
                    amounts: 0,
                    script_pubkeys: 0,
                }),
                "{version:?}"
            );
        }
    }

    #[test]
    fn a_v7_coinbase_transaction_has_no_transparent_input_to_report() {
        use crate::transaction::v7::CoinbaseBundle;

        // A v7 coinbase transaction has a coinbase bundle in place of the coinbase input
        // of earlier versions, and its transparent bundle only pays outputs.
        let paid = Zatoshis::const_from_u64(90);
        let mut fields = V7Fields {
            coinbase_bundle: Some(
                CoinbaseBundle::new(100u32.into(), paid, Zatoshis::ZERO, Vec::new(), None)
                    .expect("a height and a subsidy in range, and no lockbox deposit"),
            ),
            ..Default::default()
        };
        fields.value_deltas.coinbase = ZatBalance::const_from_i64(90);
        fields.value_deltas.transparent = ZatBalance::const_from_i64(-90);
        let coinbase: Tx = TransactionData::from_parts_v7(
            BranchId::Nu7_1,
            0,
            100u32.into(),
            Some(Bundle {
                vin: Vec::new(),
                vout: vec![TxOut::new(paid, Script(legacy_output()))],
                authorization: TestTransparentAuth {
                    input_amounts: Vec::new(),
                    input_scriptpubkeys: Vec::new(),
                },
            }),
            None,
            None,
            None,
            fields,
        )
        .expect("a coinbase bundle and a transparent bundle that spends nothing");
        assert!(coinbase.is_coinbase());
        assert_eq!(verify(&coinbase), Ok(Vec::new()));
        assert_eq!(pq_sig_op_counts(&coinbase), Ok(Vec::new()));
        assert_eq!(pq_signing_messages(&coinbase), Ok(Vec::new()));

        // A null previous output does not make a v7 input a coinbase input: the input is
        // classified by the output that the context says it spends, like any other.
        let body = open_body();
        let mut tx = v7_spending(&[&pq_output(&body)]);
        let vin = &mut tx.transparent_bundle.as_mut().unwrap().vin;
        vin[0] = TxIn::from_parts(OutPoint::NULL, Script::default(), u32::MAX);
        assert!(!tx.is_coinbase());
        assert_eq!(
            verify(&tx),
            Err(PqAuthorizationError::IndividualSpend {
                position: 0,
                failure: reveals_nothing(),
            })
        );
        set_script_sig(&mut tx, 0, revealing(&[], &body));
        assert_eq!(verify(&tx), Ok(vec![Individual]));
    }

    /// A transaction with a group and an input that signs individually is written, read
    /// back by a reader that accepts groups, given the outputs it spends, and verified.
    /// The outputs are attached the way the module documentation tells a node to attach
    /// them: by mapping the authorization of the decoded data.
    #[test]
    fn a_grouped_transaction_that_is_written_and_read_back_is_authorized() {
        use crate::transaction::{
            Authorized as AuthorizedTransaction, Transaction, v7::GroupedAuthorization,
        };
        use transparent::bundle::{Authorized, MapAuth};

        /// Replaces the authorization of a decoded bundle by the description of the
        /// outputs that its inputs spend, and keeps each `scriptSig` as it is.
        struct WithSpentOutputs {
            amounts: Vec<Zatoshis>,
            script_pubkeys: Vec<Script>,
        }

        impl MapAuth<Authorized, TestTransparentAuth> for WithSpentOutputs {
            fn map_script_sig(&self, script_sig: Script) -> Script {
                script_sig
            }

            fn map_authorization(&self, _: Authorized) -> TestTransparentAuth {
                TestTransparentAuth {
                    input_amounts: self.amounts.clone(),
                    input_scriptpubkeys: self.script_pubkeys.clone(),
                }
            }
        }

        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent, &spent, &spent]);
        set_groups(&mut tx, &[&[0, 2]]);
        let for_group = sign(&key, &group_message(&tx, &[0, 2]));
        let for_input = sign(&key, &input_message(&tx, 1));
        set_script_sig(&mut tx, 0, revealing(&[&for_group], &body));
        set_script_sig(&mut tx, 1, revealing(&[&for_input], &body));
        let report = vec![Group { first: 0 }, Individual, Group { first: 0 }];
        assert_eq!(verify(&tx), Ok(report.clone()));

        /// The same inputs for a bundle with another authorization.
        fn inputs<A, B>(vin: &[TxIn<A>]) -> Vec<TxIn<B>>
        where
            A: transparent::bundle::Authorization<ScriptSig = Script>,
            B: transparent::bundle::Authorization<ScriptSig = Script>,
        {
            vin.iter()
                .map(|txin| {
                    TxIn::from_parts(
                        txin.prevout().clone(),
                        txin.script_sig().clone(),
                        txin.sequence(),
                    )
                })
                .collect()
        }

        // The transaction as it is sent: without the outputs it spends.
        let bundle = tx.transparent_bundle().unwrap();
        let sent = TransactionData::<AuthorizedTransaction>::from_parts_v7(
            tx.consensus_branch_id(),
            tx.lock_time(),
            tx.expiry_height(),
            Some(Bundle {
                vin: inputs(&bundle.vin),
                vout: bundle.vout.clone(),
                authorization: Authorized,
            }),
            None,
            None,
            None,
            tx.v7_fields().cloned().unwrap(),
        )
        .unwrap()
        .freeze()
        .unwrap();
        let mut wire = Vec::new();
        sent.write(&mut wire).unwrap();

        // A reader that was not asked to accept groups refuses it.
        assert!(Transaction::read(&wire[..], BranchId::Nu7_1).is_err());
        let received = Transaction::read_with_grouped_authorization(
            &wire[..],
            BranchId::Nu7_1,
            GroupedAuthorization::Accepted,
        )
        .unwrap();
        assert_eq!(received.txid(), sent.txid());

        // The verifier pairs what it read with the outputs it looked up. Mapping the
        // authorization keeps the signing modes, and the `scriptSig`s because this
        // mapping returns each one unchanged.
        let verifying: Tx = received.into_data().map_authorization(
            WithSpentOutputs {
                amounts: bundle.authorization.input_amounts.clone(),
                script_pubkeys: bundle.authorization.input_scriptpubkeys.clone(),
            },
            (),
            (),
        );
        assert_eq!(verify(&verifying), Ok(report));
        assert_eq!(
            pq_sig_op_counts(&verifying),
            Ok(vec![Some(1), Some(1), Some(0)])
        );
    }

    /// The part of a v7 signature digest that every signature of a transaction shares is
    /// computed only once an input reveals a script, and then once for the transaction.
    /// This counts that shared part alone. The digest of the transaction ID, which is
    /// computed in the same step, is not counted.
    #[cfg(all(feature = "std", feature = "circuits", feature = "transparent-inputs"))]
    #[test]
    fn the_shared_part_of_the_v7_signature_digests_is_computed_only_for_a_pq_input() {
        use crate::transaction::sighash_v7::PREFIXES_COMPUTED;

        let computed_by = |tx: &Tx, report: Vec<PqInputAuthorization>| {
            let before = PREFIXES_COMPUTED.get();
            assert_eq!(verify(tx), Ok(report));
            PREFIXES_COMPUTED.get() - before
        };

        let legacy = legacy_output();
        let without = v7_spending(&[&legacy, &legacy, &legacy]);
        assert_eq!(computed_by(&without, vec![NotPq; 3]), 0);

        // With a group and an input that signs individually, they are computed once
        // and shared.
        let body = open_body();
        let spent = pq_output(&body);
        let mut with = v7_spending(&[&legacy, &spent, &spent, &spent]);
        set_groups(&mut with, &[&[1, 3]]);
        set_script_sig(&mut with, 1, revealing(&[], &body));
        set_script_sig(&mut with, 2, revealing(&[], &body));
        assert_eq!(
            computed_by(
                &with,
                vec![NotPq, Group { first: 1 }, Individual, Group { first: 1 }]
            ),
            1
        );
    }

    /// A context that counts how often it is read, and that describes the spent outputs
    /// truthfully only the first time: every later reading gives other scripts.
    #[derive(Debug)]
    struct UnsteadyContext {
        amount_reads: core::cell::Cell<usize>,
        script_reads: core::cell::Cell<usize>,
        amounts: Vec<Zatoshis>,
        script_pubkeys: Vec<Script>,
    }

    impl transparent::bundle::Authorization for UnsteadyContext {
        type ScriptSig = Script;
    }

    impl sighash::TransparentAuthorizingContext for UnsteadyContext {
        fn input_amounts(&self) -> Vec<Zatoshis> {
            self.amount_reads.set(self.amount_reads.get() + 1);
            self.amounts.clone()
        }

        fn input_scriptpubkeys(&self) -> Vec<Script> {
            self.script_reads.set(self.script_reads.get() + 1);
            if self.script_reads.get() == 1 {
                self.script_pubkeys.clone()
            } else {
                vec![Script(legacy_output()); self.script_pubkeys.len()]
            }
        }
    }

    struct UnsteadyUnauthorized;

    impl crate::transaction::Authorization for UnsteadyUnauthorized {
        type TransparentAuth = UnsteadyContext;
        type SaplingAuth = ::sapling::bundle::Authorized;
        type OrchardAuth = ::orchard::bundle::Authorized;
    }

    /// The v5 or v7 transaction `tx` with a context that has not been read yet.
    fn with_unsteady_context(tx: &Tx) -> TransactionData<UnsteadyUnauthorized> {
        let bundle = tx.transparent_bundle().unwrap();
        let bundle = Some(Bundle {
            vin: bundle
                .vin
                .iter()
                .map(|txin| {
                    TxIn::from_parts(
                        txin.prevout().clone(),
                        txin.script_sig().clone(),
                        txin.sequence(),
                    )
                })
                .collect(),
            vout: bundle.vout.clone(),
            authorization: UnsteadyContext {
                amount_reads: Default::default(),
                script_reads: Default::default(),
                amounts: bundle.authorization.input_amounts.clone(),
                script_pubkeys: bundle.authorization.input_scriptpubkeys.clone(),
            },
        });
        match tx.v7_fields() {
            Some(fields) => TransactionData::from_parts_v7(
                tx.consensus_branch_id(),
                tx.lock_time(),
                tx.expiry_height(),
                bundle,
                None,
                None,
                None,
                fields.clone(),
            )
            .unwrap(),
            None => TransactionData::from_parts(
                tx.version(),
                tx.consensus_branch_id(),
                tx.lock_time(),
                tx.expiry_height(),
                bundle,
                None,
                None,
                None,
            ),
        }
    }

    /// The scripts that the rules compare and the scripts that the signatures commit to
    /// come from one reading of the context, so a context that would answer differently
    /// the second time cannot make them differ.
    #[test]
    fn a_v7_transaction_is_verified_and_signed_from_one_reading_of_the_spent_outputs() {
        let key = key(3);
        let body = program(&key.public_key());
        let spent = pq_output(&body);
        let mut tx = v7_spending(&[&spent, &spent, &spent]);
        set_groups(&mut tx, &[&[0, 1]]);
        let messages = [group_message(&tx, &[0, 1]), input_message(&tx, 2)];
        let reads = |tx: &TransactionData<UnsteadyUnauthorized>| {
            let context = &tx.transparent_bundle().unwrap().authorization;
            (context.amount_reads.get(), context.script_reads.get())
        };

        // The signer's messages are those of the outputs as first read.
        let unsigned = with_unsteady_context(&tx);
        let signing: Vec<_> = pq_signing_messages(&unsigned)
            .unwrap()
            .into_iter()
            .map(|message| message.digest)
            .collect();
        assert_eq!(signing, messages);
        assert_eq!(reads(&unsigned), (1, 1));

        set_script_sig(&mut tx, 0, revealing(&[&sign(&key, &messages[0])], &body));
        set_script_sig(&mut tx, 2, revealing(&[&sign(&key, &messages[1])], &body));
        let signed = with_unsteady_context(&tx);
        assert_eq!(
            verify_pq_authorization(&signed, NETWORK),
            Ok(vec![Group { first: 0 }, Group { first: 0 }, Individual])
        );
        assert_eq!(reads(&signed), (1, 1));
    }

    /// A v5 spend reads the context once for the rules and again for each digest. With a
    /// context that answers differently the second time, the digest that is checked is
    /// not the one that was signed, and the spend is refused: nothing is authorized on
    /// the strength of the first answer alone.
    #[test]
    fn a_v5_spend_fails_when_the_context_answers_differently_on_a_second_reading() {
        let key = key(3);
        let body = program(&key.public_key());
        let mut tx = spending(TxVersion::V5, BranchId::Nu5, &[&pq_output(&body)]);
        let message = input_digest(&tx, 0, sighash::SIGHASH_ALL, &Script(body.clone()))
            .expect("SIGHASH_ALL is a hash type")
            .expect("ZIP 244 defines its digest");
        set_script_sig(&mut tx, 0, revealing(&[&sign(&key, &message)], &body));
        // With a context that always gives the same answer the spend is authorized.
        assert_eq!(verify(&tx), Ok(vec![Individual]));

        let unsteady = with_unsteady_context(&tx);
        assert_eq!(
            verify_pq_authorization(&unsteady, NETWORK),
            Err(PqAuthorizationError::IndividualSpend {
                position: 0,
                failure: signature_does_not_verify(),
            })
        );
        let context = &unsteady.transparent_bundle().unwrap().authorization;
        assert!(context.script_reads.get() > 1);
    }

    /// The verifier's own reading of an assembled `scriptSig`: the committed body is
    /// revealed, by pushes that it accepts as the shortest.
    fn reveals_to_the_verifier(script_sig: &Script, body: &Code) -> Result<(), output::Error> {
        let output = output::parse_output(&pq_output(body))
            .unwrap()
            .expect("the output commits to the body");
        let spend = output.authenticate_spend(&script_sig.0.0)?;
        assert_eq!(spend.body(), &body.0[..]);
        Ok(())
    }

    #[test]
    fn the_verifier_reads_back_every_item_that_an_assembled_script_sig_pushes() {
        use sha2::{Digest, Sha256};

        // `OP_SIZE <length> OP_EQUALVERIFY <item> OP_EQUAL` for an item short enough to
        // be in a body. A longer one is compared by its hash:
        // `OP_SIZE <length> OP_EQUALVERIFY OP_SHA256 <hash> OP_EQUAL`.
        let expecting = |item: &[u8]| {
            let length = i64::try_from(item.len()).unwrap();
            let mut bytes = vec![0x82];
            bytes.extend(pushed(&zcash_script::num::serialize(length)));
            bytes.push(0x88);
            if item.len() <= 520 {
                bytes.extend(pushed(item));
            } else {
                bytes.push(0xa8);
                bytes.extend(pushed(&Sha256::digest(item)));
            }
            bytes.push(0x87);
            Code(bytes)
        };
        // Every item of one byte, and items around each change of push encoding.
        let mut items: Vec<Vec<u8>> = (0..=u8::MAX).map(|byte| vec![byte]).collect();
        for length in [
            0,
            2,
            0x4b,
            0x4c,
            0xff,
            0x100,
            520,
            521,
            pq_script::MAX_PUSH_BYTES,
        ] {
            // Bytes that differ along the item, so that an item read back cut short or
            // out of order would not compare equal. The remainder is below 251, so the
            // cast keeps it.
            items.push((0..length).map(|index| (index % 251) as u8).collect());
        }
        for item in items {
            let case = format!(
                "an item of {} bytes starting {:?}",
                item.len(),
                item.first()
            );
            let body = expecting(&item);
            let script_sig = pq_script_sig(&[&item], &body).unwrap();
            // The verifier's scan accepts each push as the shortest for its item.
            assert_eq!(
                reveals_to_the_verifier(&script_sig, &body),
                Ok(()),
                "{case}"
            );
            // And its evaluator finds the item itself on the stack.
            let mut tx = v7_spending(&[&pq_output(&body)]);
            set_script_sig(&mut tx, 0, script_sig.0.0);
            assert_eq!(verify(&tx), Ok(vec![Individual]), "{case}");
        }
    }

    #[test]
    fn a_script_sig_larger_than_the_verifier_accepts_is_not_assembled() {
        let body = open_body();
        let refused_as = |script_sig: Result<Script, PqSigningError>| match script_sig {
            Err(PqSigningError::ScriptSigRefused(error)) => output::Error::Pq(error),
            other => panic!("expected a scriptSig that is refused for its size, got {other:?}"),
        };

        // The evaluator's stack holds a thousand items, the revealed script included.
        const MOST_PUSHES: usize = 1000;
        let most_arguments: Vec<&[u8]> = vec![&[]; MOST_PUSHES - 1];
        let fits = pq_script_sig(&most_arguments, &body).unwrap();
        assert_eq!(reveals_to_the_verifier(&fits, &body), Ok(()));
        let one_more: Vec<&[u8]> = vec![&[]; MOST_PUSHES];
        // The verifier refuses the same `scriptSig` assembled by hand, for the same
        // reason.
        let by_hand = Script(Code(revealing(&one_more, &body)));
        let refusal = reveals_to_the_verifier(&by_hand, &body).unwrap_err();
        assert_eq!(refused_as(pq_script_sig(&one_more, &body)), refusal);

        // The most bytes: full arguments, then one that fills what is left.
        let full = vec![0; pq_script::MAX_PUSH_BYTES];
        let pushed_body = pushed(&body.0).len();
        let mut arguments: Vec<&[u8]> = Vec::new();
        let mut len = pushed_body;
        while len + pushed(&full).len() + 3 < pq_script::MAX_INPUT_BYTES {
            arguments.push(&full);
            len += pushed(&full).len();
        }
        // The last argument is long enough for a three-byte push prefix.
        let last = vec![0; pq_script::MAX_INPUT_BYTES - len - 3];
        assert!(last.len() >= 0x100 && last.len() <= pq_script::MAX_PUSH_BYTES);
        arguments.push(&last);
        let fits = pq_script_sig(&arguments, &body).unwrap();
        assert_eq!(fits.0.0.len(), pq_script::MAX_INPUT_BYTES);
        assert_eq!(reveals_to_the_verifier(&fits, &body), Ok(()));

        let one_byte_more = vec![0; last.len() + 1];
        *arguments.last_mut().unwrap() = &one_byte_more;
        let by_hand = Script(Code(revealing(&arguments, &body)));
        assert_eq!(by_hand.0.0.len(), pq_script::MAX_INPUT_BYTES + 1);
        let refusal = reveals_to_the_verifier(&by_hand, &body).unwrap_err();
        assert_eq!(refusal, output::Error::Pq(pq_script::Error::InputSize));
        assert_eq!(refused_as(pq_script_sig(&arguments, &body)), refusal);
    }
}
