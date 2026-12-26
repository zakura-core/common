//! The canonical single-signer body that an address commits to.
//!
//! A PQ output commits to a body and nothing else, so the same thirty-two bytes could stand
//! for any script at all. That is fine for a receiver who keeps its script, and wrong for an
//! address: an address a wallet hands out should be reproducible from the wallet's seed and the
//! key's mode, so that restoring them finds the funds without a separate copy of the script.
//! This module fixes the one body shape that makes that true — a single public key and a
//! signature check — so an address is a function of the derived key alone:
//!
//! ```text
//! seed + mode -> derived key -> body -> commitment -> address
//! ```
//!
//! Restoring the seed in the other mode gives a different key, and so a different address.
//!
//! The body is `PUSH<n>(public key) OP_CHECKPQSIG`, forty-two bytes for Bonsai. It carries no
//! format or scheme of its own: the output names both and the signature digest commits to
//! them, so the same body under a different scheme is a different output that a signature
//! for one cannot authorize.
//!
//! Nothing here restricts what a body may be. Multiple signers, timelocks and recovery branches
//! remain ordinary bodies, indistinguishable from this one in an output or an address, and the
//! wallet that commits to one of those owns its backup. This module only makes the simple case
//! derivable.

use alloc::vec::Vec;
use core::fmt;

use zcash_script::{pq::OP_CHECKPQSIG, script::Code};

use super::{ParameterSet, output::commitment_to};

/// The largest number of bytes a single byte can push directly.
///
/// A public key of at most this length is pushed by the byte naming its length, so the body
/// needs no `OP_PUSHDATA` prefix and has one minimal encoding.
const MAX_DIRECT_PUSH: usize = 0x4b;

const _: () = assert!(ParameterSet::Bonsai.public_key_bytes() <= MAX_DIRECT_PUSH);

/// A public key that is not the length its parameter set defines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The key length does not match the parameter set's.
    PublicKeyLength {
        /// The length this parameter set's keys have.
        expected: usize,
        /// The length supplied.
        actual: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::PublicKeyLength { expected, actual } => write!(
                f,
                "public key is {actual} bytes, but keys for this parameter set are {expected} bytes"
            ),
        }
    }
}

impl core::error::Error for Error {}

/// The canonical body for a single signer holding `public_key`.
///
/// The key must be exactly the parameter set's public-key length. A key of any other length is
/// rejected here rather than committed to, because the evaluator aborts a spend whose key is
/// the wrong length for the output's parameter set: committing to one would make an output that
/// looks ordinary and can never be spent.
pub fn body(parameters: ParameterSet, public_key: &[u8]) -> Result<Code, Error> {
    let expected = parameters.public_key_bytes();
    if public_key.len() != expected {
        return Err(Error::PublicKeyLength {
            expected,
            actual: public_key.len(),
        });
    }

    let mut bytes = Vec::with_capacity(expected + 2);
    // The key's length, at most `MAX_DIRECT_PUSH`, is also its minimal push opcode.
    bytes.push(expected as u8);
    bytes.extend_from_slice(public_key);
    bytes.push(OP_CHECKPQSIG);
    Ok(Code(bytes))
}

/// The commitment an output carries for a single signer holding `public_key`.
pub fn commitment(parameters: ParameterSet, public_key: &[u8]) -> Result<[u8; 32], Error> {
    body(parameters, public_key).map(|body| commitment_to(&body.0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pq::bonsai;
    use crate::pq::output;
    use crate::pq::tests::bonsai_key;
    use zcash_address::unified::{
        Address, Container, Encoding, PQ_COMMITMENT_BYTES, PQ_FORMAT_0, PqReceiver, PqScheme,
        Receiver, Revision, Uitem,
    };
    use zcash_protocol::consensus::NetworkType;

    #[test]
    fn body_is_a_minimal_push_and_a_signature_check() {
        let (parameters, key) = (ParameterSet::Bonsai, bonsai_key());
        let body = body(parameters, &key).expect("key length matches");
        assert_eq!(body.0.len(), 42);
        assert_eq!(usize::from(body.0[0]), key.len());
        assert_eq!(&body.0[1..body.0.len() - 1], &key[..]);
        assert_eq!(*body.0.last().expect("body is not empty"), OP_CHECKPQSIG);
    }

    /// The draft ZIP's worked example: a Bonsai key, its single-key body and the commitment
    /// a PQ output paying it carries.
    #[test]
    fn the_draft_zip_worked_example() {
        let key = hex::decode(
            "c7dafd90b356690c2fc2e5f89bbe5174172acde077a719deace0852d8a65eec1bbb72d4c40759d07",
        )
        .unwrap();
        let body = body(ParameterSet::Bonsai, &key).expect("key length matches");
        assert_eq!(
            hex::encode(&body.0),
            "28c7dafd90b356690c2fc2e5f89bbe5174172acde077a719deace0852d8a65eec1bbb72d4c40759d07ba"
        );
        assert_eq!(
            hex::encode(commitment(ParameterSet::Bonsai, &key).expect("key length matches")),
            "40ea1dc25507b3479d9b268a47f3fd5b69abab599f6291780fb799d9ea5f1303"
        );
    }

    #[test]
    fn commitment_hashes_the_body_alone() {
        let key = bonsai_key();
        let body = body(ParameterSet::Bonsai, &key).expect("key length matches");
        assert_eq!(
            commitment(ParameterSet::Bonsai, &key).expect("key length matches"),
            commitment_to(&body.0)
        );
    }

    #[test]
    fn the_commitment_is_the_output_committing_to_the_body() {
        let (parameters, key) = (ParameterSet::Bonsai, bonsai_key());
        let output = output::PqOutput::committing_to(
            parameters,
            &body(parameters, &key).expect("key length matches"),
        )
        .expect("the body is within the size bound");
        assert_eq!(output.parameters(), parameters);
        assert_eq!(
            output.commitment(),
            &commitment(parameters, &key).expect("key length matches")
        );
    }

    #[test]
    fn address_schemes_and_parameter_sets_map_both_ways() {
        let (parameters, scheme) = (ParameterSet::Bonsai, PqScheme::Bonsai);
        assert_eq!(parameters.address_scheme(), scheme);
        assert_eq!(ParameterSet::from_address_scheme(scheme), Some(parameters));
        // A receiver may name a scheme this crate does not define; a sender cannot pay it.
        assert_eq!(
            ParameterSet::from_address_scheme(PqScheme::Unknown(2)),
            None
        );
        // The output bytes the address layer documents for the receiver are the ones the
        // output rules write and read: format 0, this parameter set's scheme number, and a
        // commitment of format 0's length.
        assert_eq!(PQ_FORMAT_0, 0);
        assert_eq!(parameters.scheme(), scheme.byte());
        assert_eq!(ParameterSet::from_scheme(scheme.byte()), Some(parameters));
        assert_eq!(PQ_COMMITMENT_BYTES, output::COMMITMENT_BYTES);
    }

    #[test]
    fn a_public_key_reaches_its_output_through_a_unified_address() {
        // Key, body, commitment, address, and then the output a payer writes from the decoded
        // address. Each step is a function of the one before, so a wallet that rederives the
        // key rederives the address and recognizes what was paid to it.
        let (parameters, key) = (ParameterSet::Bonsai, bonsai_key());
        let ua = Address::try_from_items(
            Revision::R2,
            alloc::vec![Uitem::Data(Receiver::PqTransparent(PqReceiver::new(
                parameters.address_scheme(),
                commitment(parameters, &key).expect("key length matches"),
            )))],
        )
        .expect("a PQ receiver alone is a valid Revision 2 address");

        let (_, _, decoded) =
            Address::decode(&ua.encode(&NetworkType::Main)).expect("the address decodes");
        let paid = decoded
            .items()
            .into_iter()
            .find_map(|receiver| match receiver {
                Receiver::PqTransparent(receiver) => Some(output::PqOutput::new(
                    ParameterSet::from_address_scheme(receiver.scheme())
                        .expect("the receiver names Bonsai"),
                    *receiver.commitment(),
                )),
                _ => None,
            })
            .expect("the decoded address offers the PQ receiver");

        let body = body(parameters, &key).expect("key length matches");
        assert_eq!(
            paid,
            output::PqOutput::committing_to(parameters, &body)
                .expect("the body is within the size bound")
        );
    }

    #[test]
    fn a_key_of_another_length_is_rejected() {
        // One byte short, one byte long, a 32-byte key, and none at all.
        let key = bonsai_key();
        let mut long = key.to_vec();
        long.push(0);
        for wrong in [&key[..key.len() - 1], &long[..], &key[..32], &[]] {
            assert_eq!(
                body(ParameterSet::Bonsai, wrong).unwrap_err(),
                Error::PublicKeyLength {
                    expected: bonsai::PUBLIC_KEY_BYTES,
                    actual: wrong.len(),
                }
            );
        }
    }

    /// The shared lookup vectors that start from a public key: the published Bonsai key's
    /// commitment is the one this crate computes, and the address carries it as a Bonsai
    /// receiver on its network, alone or beside Orchard.
    #[test]
    fn the_public_key_vectors_match_the_commitment() {
        use zcash_address::unified::pq_lookup::{self, TEST_VECTORS_JSON};

        let vectors: serde_json::Value =
            serde_json::from_str(TEST_VECTORS_JSON).expect("the vector file is valid JSON");
        let mut checked = 0;
        for case in vectors["cases"].as_array().expect("cases is an array") {
            let Some(public_key) = case["public_key_hex"].as_str() else {
                continue;
            };
            let name = case["name"].as_str().unwrap();
            let net = match case["network"].as_str().unwrap() {
                "main" => NetworkType::Main,
                "test" => NetworkType::Test,
                "regtest" => NetworkType::Regtest,
                other => panic!("unknown network {other}"),
            };
            let public_key = hex::decode(public_key).unwrap();
            // The vectors use the published known-answer key.
            assert_eq!(public_key, bonsai_key(), "{name}");
            let parameters = ParameterSet::from_scheme(case["scheme"].as_u64().unwrap() as u8)
                .expect("a public-key case names a defined scheme");
            let expected = commitment(parameters, &public_key).expect("key length matches");
            assert_eq!(
                case["commitment_hex"].as_str().unwrap(),
                hex::encode(expected),
                "{name} ({net:?})"
            );

            let (found, address) = Address::decode(case["address"].as_str().unwrap())
                .map(|(found, _, address)| (found, address))
                .expect("a public-key case is a valid address");
            assert_eq!(found, net, "{name}");
            assert!(
                address
                    .items()
                    .contains(&Receiver::PqTransparent(PqReceiver::new(
                        parameters.address_scheme(),
                        expected
                    ))),
                "{name} ({net:?}) does not carry the key's receiver"
            );
            if case["lookup_eligible"].as_bool().unwrap() {
                let lookup = pq_lookup::parse(case["address"].as_str().unwrap(), net).unwrap();
                assert_eq!(lookup.commitment(), &expected, "{name}");
                assert_eq!(
                    ParameterSet::from_address_scheme(lookup.scheme()),
                    Some(parameters)
                );
            }
            checked += 1;
        }
        // The lookup string and the Orchard pair, on each of three networks.
        assert_eq!(checked, 6);
    }
}
