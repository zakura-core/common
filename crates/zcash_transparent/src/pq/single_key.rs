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
//! The body is `PUSH<n>(public key) OP_CHECKBONSAISIG`, forty-two bytes for Bonsai. It carries no
//! format or scheme of its own: the output names both and binds them into the signing context, so the same body under a different scheme is a different output
//! that a signature for one cannot authorize.
//!
//! Nothing here restricts what a body may be. Multiple signers, timelocks and recovery branches
//! remain ordinary bodies, indistinguishable from this one in an output or an address, and the
//! wallet that commits to one of those owns its backup. This module only makes the simple case
//! derivable.

use alloc::vec::Vec;
use core::fmt;

use zcash_script::{pq::OP_CHECKBONSAISIG, script::Code};

use crate::util::sha256;

use super::ParameterSet;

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
    bytes.push(OP_CHECKBONSAISIG);
    Ok(Code(bytes))
}

/// Returns the public key in a canonical single-key [`body`] for the spent output's
/// parameter set. Other scripts return `None`.
pub fn public_key(parameters: ParameterSet, script: &[u8]) -> Option<&[u8]> {
    match parameters {
        ParameterSet::Bonsai => {
            let [push_len, key @ .., OP_CHECKBONSAISIG] = script else {
                return None;
            };
            (usize::from(*push_len) == key.len() && key.len() == parameters.public_key_bytes())
                .then_some(key)
        }
    }
}

/// The commitment an output carries for a single signer holding `public_key`.
pub fn commitment(parameters: ParameterSet, public_key: &[u8]) -> Result<[u8; 32], Error> {
    body(parameters, public_key).map(|body| sha256::hash(&body.0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pq::bonsai;
    use crate::pq::output;
    use zcash_address::unified::{
        Address, Container, Encoding, PqScheme, Receiver, Revision, Uitem,
    };
    use zcash_protocol::consensus::NetworkType;

    /// The bundled reference vector's public key.
    fn bonsai_key() -> [u8; bonsai::PUBLIC_KEY_BYTES] {
        *include_bytes!("test_vectors/bonsai_ledger.pk")
    }

    #[test]
    fn body_is_a_minimal_push_and_a_signature_check() {
        let (parameters, key) = (ParameterSet::Bonsai, bonsai_key());
        let body = body(parameters, &key).expect("key length matches");
        assert_eq!(public_key(parameters, &body.0), Some(key.as_slice()));
        assert_eq!(body.0.len(), 42);
        assert_eq!(usize::from(body.0[0]), key.len());
        assert_eq!(&body.0[1..body.0.len() - 1], &key[..]);
        assert_eq!(
            *body.0.last().expect("body is not empty"),
            OP_CHECKBONSAISIG
        );
    }

    #[test]
    fn public_key_requires_the_canonical_single_key_body() {
        let parameters = ParameterSet::Bonsai;
        let key = bonsai_key();
        let mut script = body(parameters, &key).unwrap().0;
        script.pop();
        assert_eq!(public_key(parameters, &script), None);
        script.push(zcash_script::pq::OP_CHECKBONSAISIGVERIFY);
        assert_eq!(public_key(parameters, &script), None);

        let mut script = body(parameters, &key).unwrap().0;
        script[0] -= 1;
        assert_eq!(public_key(parameters, &script), None);
        script.remove(1);
        assert_eq!(public_key(parameters, &script), None);
    }

    #[test]
    fn commitment_hashes_the_body_alone() {
        let key = bonsai_key();
        let body = body(ParameterSet::Bonsai, &key).expect("key length matches");
        assert_eq!(
            commitment(ParameterSet::Bonsai, &key).expect("key length matches"),
            sha256::hash(&body.0)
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
        assert_eq!(ParameterSet::from_address_scheme(scheme), parameters);
        // The output bytes the address layer documents for the scheme are the ones the output
        // rules write and read: format 0, this parameter set's scheme number, and a commitment
        // of format 0's length.
        assert_eq!(scheme.format(), 0);
        assert_eq!(parameters.scheme(), scheme.scheme());
        assert_eq!(ParameterSet::from_scheme(scheme.scheme()), Some(parameters));
        assert_eq!(scheme.commitment_bytes(), output::COMMITMENT_BYTES);
    }

    #[test]
    fn a_public_key_reaches_its_output_through_a_unified_address() {
        // Key, body, commitment, address, and then the output a payer writes from the decoded
        // address. Each step is a function of the one before, so a wallet that rederives the
        // key rederives the address and recognizes what was paid to it.
        let (parameters, key) = (ParameterSet::Bonsai, bonsai_key());
        let ua = Address::try_from_items(
            Revision::R2,
            alloc::vec![Uitem::Data(Receiver::PqTransparent {
                scheme: parameters.address_scheme(),
                commitment: commitment(parameters, &key).expect("key length matches"),
            })],
        )
        .expect("a PQ receiver alone is a valid Revision 2 address");

        let (_, _, decoded) =
            Address::decode(&ua.encode(&NetworkType::Main)).expect("the address decodes");
        let paid = decoded
            .items()
            .into_iter()
            .find_map(|receiver| match receiver {
                Receiver::PqTransparent { scheme, commitment } => Some(output::PqOutput::new(
                    ParameterSet::from_address_scheme(scheme),
                    commitment,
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
}
