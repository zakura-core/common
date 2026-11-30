mod sha2_192s {
    use super::super::*;
    use crate::pq::sha2_192s as crypto;
    const PARAMETERS: ParameterSet = ParameterSet::Sha2_192s;
    include!("cases.rs");
}

#[test]
fn schemes_bind_parameters_context_and_exact_encodings() {
    use super::*;
    use crate::pq::{ParameterSet, sha2_192s};
    use zcash_protocol::consensus::NetworkType;

    /// A public key from this seed byte and its signature, with the mode byte, over the
    /// fixed digest below.
    fn signed(seed: u8, context: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let key = sha2_192s::SigningKey::from_seed(&[seed; sha2_192s::SEED_BYTES]);
        let mut signature = key.sign(&[42; 32], context).unwrap();
        signature.push(1);
        (key.public_key().to_vec(), signature)
    }
    /// The shortest encoding of this payload, which PQ inputs are required to use.
    fn push(value: &[u8]) -> Vec<u8> {
        let mut bytes = if value.len() < 0x4c {
            vec![value.len() as u8]
        } else if value.len() < 0x100 {
            vec![0x4c, value.len() as u8]
        } else {
            let mut prefix = vec![0x4d];
            prefix.extend(u16::try_from(value.len()).unwrap().to_le_bytes());
            prefix
        };
        bytes.extend(value);
        bytes
    }
    /// The canonical output of this scheme committing to this body.
    fn output_of(set: ParameterSet, body: &Code) -> Code {
        output_script(set, body).unwrap()
    }
    /// The serialized input spending that output with this signature.
    fn input_for(body: &Code, signature: &[u8]) -> Vec<u8> {
        let mut input = push(signature);
        input.extend(push(&body.0));
        input
    }
    /// Verifies a spend of this scheme's output for this body.
    fn verify(
        network: NetworkType,
        set: ParameterSet,
        body: &Code,
        signature: &[u8],
        checker: &CallbackTransactionSignatureChecker<'_>,
    ) -> Result<bool, Error> {
        parse_output(&output_of(set, body))
            .unwrap()
            .unwrap()
            .verify_spend(
                network,
                SignedHashTypes::Zip244,
                &input_for(body, signature),
                checker,
            )
    }
    /// `PUSH(key) OP_CHECKSIG`.
    fn key_body(key: &[u8]) -> Code {
        let mut body = push(key);
        body.push(0xac);
        Code(body)
    }
    const NETWORK: NetworkType = NetworkType::Main;
    let set = ParameterSet::Sha2_192s;
    let (key, signature) = signed(8, signing_context(NETWORK, set));
    let (other_key, other_signature) = signed(7, signing_context(NETWORK, set));
    let body = key_body(&key);
    let previous_output = output_of(set, &body);
    // The scheme is in the output and only there; the body is the committed script.
    assert_eq!(previous_output.0[1], set.scheme_opcode());
    assert_eq!(previous_output.0[HEADER_BYTES..], sha256::hash(&body.0));
    let sighash = |program: &Code, _: &zcash_script::signature::HashType| {
        assert_eq!(program.0, body.0);
        Some([42; 32])
    };
    let checker = CallbackTransactionSignatureChecker {
        sighash: &sighash,
        lock_time: 0,
        is_final: false,
    };
    let parsed = parse_output(&previous_output).unwrap().unwrap();
    let serialized = input_for(&body, &signature);
    assert_eq!(
        parsed.verify_spend(NETWORK, SignedHashTypes::Zip244, &serialized, &checker),
        Ok(true)
    );
    let selected = parsed.authenticate_spend(&serialized).unwrap();
    assert_eq!(selected.parameters(), set);
    assert_eq!(selected.body(), body.0);
    assert_eq!(selected.sig_op_count(), 1);
    assert_eq!(verify(NETWORK, set, &body, &[], &checker), Ok(false));
    // A signature that does not verify fails the spend; only an empty one is false.
    let null_fail = Err(Error::Pq(zcash_script::pq::Error::Script(
        zcash_script::script::Error::Interpreter(
            Some(zcash_script::opcode::PossiblyBad::Good(
                zcash_script::op::CHECKSIG,
            )),
            zcash_script::interpreter::Error::PqNullFail,
        ),
    )));
    // Another key's signature over the same digest and context does not verify.
    assert_eq!(
        verify(NETWORK, set, &body, &other_signature, &checker),
        null_fail
    );
    let (_, wrong_context) = signed(8, b"wrong-protocol-context");
    assert_eq!(
        verify(NETWORK, set, &body, &wrong_context, &checker),
        null_fail
    );
    // The context binds the network, which no transaction digest separates.
    for network in [NetworkType::Test, NetworkType::Regtest] {
        assert_ne!(signing_context(network, set), signing_context(NETWORK, set));
        assert_eq!(
            verify(network, set, &body, &signature, &checker),
            null_fail,
            "a signature for one network must not verify on another"
        );
    }
    // Nothing in the body says which scheme committed to it, so the output's scheme is the
    // only thing selecting the parameter set. Naming any other scheme for this body gives an
    // output no rules define, so there is nothing to spend it with.
    for scheme in (1..=16u8).filter(|scheme| ParameterSet::from_scheme(*scheme).is_none()) {
        let mut crossed = previous_output.clone();
        crossed.0[1] = 0x50 + scheme;
        assert_eq!(
            parse_output(&crossed),
            Err(Error::UnsupportedScheme(scheme))
        );
    }
    // A different body is a different commitment, whatever its contents.
    let other_key_body = key_body(&other_key);
    assert_eq!(
        parsed.verify_spend(
            NETWORK,
            SignedHashTypes::Zip244,
            &input_for(&other_key_body, &signature),
            &checker
        ),
        Err(Error::CommitmentMismatch)
    );
    // Committed to on its own, that body asks for the other key's signature.
    let any_sighash = |_: &Code, _: &zcash_script::signature::HashType| Some([42; 32]);
    let any_checker = CallbackTransactionSignatureChecker {
        sighash: &any_sighash,
        lock_time: 0,
        is_final: false,
    };
    assert_eq!(
        verify(NETWORK, set, &other_key_body, &signature, &any_checker),
        null_fail
    );
    assert_eq!(
        verify(
            NETWORK,
            set,
            &other_key_body,
            &other_signature,
            &any_checker
        ),
        Ok(true)
    );
    // One byte past a signature and its mode byte is past the per-argument bound, which is
    // sized to exactly that, so the input is refused before anything executes.
    let mut extended = signature.clone();
    extended.push(0);
    assert_eq!(
        verify(NETWORK, set, &body, &extended, &checker),
        Err(Error::Pq(pq::Error::PushSize))
    );
    let mut bad_selector = signature.clone();
    *bad_selector.last_mut().unwrap() = 0;
    assert!(verify(NETWORK, set, &body, &bad_selector, &checker).is_err());
}
