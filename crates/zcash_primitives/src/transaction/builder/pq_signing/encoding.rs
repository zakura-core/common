//! A byte encoding of post-quantum signing requests and of the signatures that answer them.
//!
//! An exchange signs its post-quantum inputs in a hardware security module, often behind an
//! approval pipeline that is not written in Rust. This module gives the requests that
//! [`PqUnsignedTransaction::pq_signing_requests`] lists, and the signatures that
//! [`PqUnsignedTransaction::apply_pq_signatures`] takes, a fixed byte layout that such a
//! pipeline can carry and parse without this crate. The layout is specified here and does
//! not depend on serde or any other serialization framework.
//!
//! The flow is:
//!
//! 1. The wallet calls [`PqUnsignedTransaction::encode_signing_requests`] and sends the bytes
//!    to the signer.
//! 2. The signer calls [`decode_signing_requests`] (or parses the layout below itself), signs
//!    each request's digest under its context, and calls [`encode_signatures`].
//! 3. The wallet calls [`decode_signatures`] and passes the result to
//!    [`PqUnsignedTransaction::apply_pq_signatures`], which verifies each signature.
//!
//! Decoding checks only the encoding. It does not verify signatures, and it does not check
//! that a request belongs to any transaction: `apply_pq_signatures` does both.
//!
//! # Layout
//!
//! Integers are little-endian. Every field has a fixed length, or a length that an earlier
//! field or the scheme fixes, so there is no padding and no optional field.
//!
//! ## Request batch
//!
//! | Offset | Bytes | Field                                                         |
//! |--------|-------|---------------------------------------------------------------|
//! | 0      | 4     | Magic: the ASCII bytes `ZPQR`                                 |
//! | 4      | 1     | Version: `0x01`                                               |
//! | 5      | 4     | Count: the number of entries, a `u32`                         |
//! | 9      | ...   | `count` request entries, one after another                    |
//!
//! Each request entry:
//!
//! | Bytes   | Field                                                                  |
//! |---------|------------------------------------------------------------------------|
//! | 4       | Request identifier, a `u32`: the input's index among the transaction's post-quantum inputs |
//! | 1       | Scheme: the parameter set's scheme number ([`ParameterSet::scheme`]; Bonsai is `0x01`) |
//! | `pk`    | Public key, exactly [`ParameterSet::public_key_bytes`] bytes for the scheme |
//! | 32      | Digest to sign                                                         |
//! | 1       | Context length, `c`, at most 255                                       |
//! | `c`     | Signing context                                                        |
//!
//! For Bonsai, `pk` is 40 bytes, and every request's context is the six ASCII bytes
//! `ZcashT` ([`PqSigningRequest::signing_context`]), so a Bonsai entry is
//! 4 + 1 + 40 + 32 + 1 + 6 = 84 bytes.
//!
//! ## Signature batch
//!
//! | Offset | Bytes | Field                                                         |
//! |--------|-------|---------------------------------------------------------------|
//! | 0      | 4     | Magic: the ASCII bytes `ZPQG`                                 |
//! | 4      | 1     | Version: `0x01`                                               |
//! | 5      | 4     | Count: the number of entries, a `u32`                         |
//! | 9      | ...   | `count` signature entries, one after another                  |
//!
//! Each signature entry:
//!
//! | Bytes   | Field                                                                  |
//! |---------|------------------------------------------------------------------------|
//! | 4       | Request identifier, a `u32`, copied from the request                   |
//! | 1       | Scheme, copied from the request                                        |
//! | `sig`   | Bare signature, exactly [`ParameterSet::signature_bytes`] bytes for the scheme, with no hash-type byte |
//!
//! For Bonsai, `sig` is 7,812 bytes.
//!
//! ## Decoding rules
//!
//! A decoder refuses the whole batch, rather than skipping an entry, when:
//!
//! - the magic or the version differs from the values above;
//! - the input ends inside the header or an entry;
//! - bytes follow the last entry;
//! - an entry names a scheme with no parameter set;
//! - a request's context is not the signing context its scheme uses;
//! - two entries carry the same request identifier.
//!
//! An encoder refuses a signature whose length is not its scheme's signature length.
//!
//! A later version of this layout takes a new version byte. A decoder of this version
//! refuses it rather than guessing.
//!
//! [`PqUnsignedTransaction::pq_signing_requests`]: super::PqUnsignedTransaction::pq_signing_requests
//! [`PqUnsignedTransaction::apply_pq_signatures`]: super::PqUnsignedTransaction::apply_pq_signatures
//! [`PqUnsignedTransaction::encode_signing_requests`]: super::PqUnsignedTransaction::encode_signing_requests

use alloc::vec::Vec;
use core::fmt;

use ::transparent::pq::{ParameterSet, output::SIGNING_CONTEXT};

use super::{PqSigningRequest, PqSigningRequestId};

/// The magic that begins a request batch.
pub const REQUESTS_MAGIC: [u8; 4] = *b"ZPQR";

/// The magic that begins a signature batch.
pub const SIGNATURES_MAGIC: [u8; 4] = *b"ZPQG";

/// The layout version this module writes and reads.
pub const VERSION: u8 = 1;

/// Why a batch could not be encoded or decoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqEncodingError {
    /// The batch does not begin with the expected magic.
    Magic,
    /// The batch is in a layout version this module does not read.
    Version(u8),
    /// The input ends before the header or an entry is complete.
    Truncated,
    /// Bytes follow the last entry the count announces.
    TrailingBytes,
    /// An entry names a scheme that selects no parameter set.
    UnknownScheme(u8),
    /// A request's context is not the signing context its scheme uses.
    Context(PqSigningRequestId),
    /// Two entries carry the same request identifier.
    Duplicate(PqSigningRequestId),
    /// A signature to encode is not its scheme's signature length.
    Length {
        /// The request the signature answers.
        id: PqSigningRequestId,
        /// The scheme's signature length.
        expected: usize,
        /// The signature's length.
        actual: usize,
    },
    /// The batch holds more entries than a `u32` count can announce.
    TooManyEntries,
}

impl fmt::Display for PqEncodingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Magic => f.write_str("the batch does not begin with the expected magic"),
            Self::Version(version) => write!(f, "layout version {version} is not supported"),
            Self::Truncated => f.write_str("the batch ends inside its header or an entry"),
            Self::TrailingBytes => f.write_str("bytes follow the batch's last entry"),
            Self::UnknownScheme(scheme) => {
                write!(f, "scheme {scheme} selects no post-quantum parameter set")
            }
            Self::Context(id) => write!(f, "{id} does not carry its scheme's signing context"),
            Self::Duplicate(id) => write!(f, "{id} appears twice in the batch"),
            Self::Length {
                id,
                expected,
                actual,
            } => write!(
                f,
                "the signature for {id} is {actual} bytes, but its scheme's signatures are {expected} bytes"
            ),
            Self::TooManyEntries => f.write_str("the batch holds more than 2^32 - 1 entries"),
        }
    }
}

impl core::error::Error for PqEncodingError {}

/// Encodes signing requests as a request batch.
///
/// [`PqUnsignedTransaction::encode_signing_requests`] encodes the requests of a transaction.
/// This function encodes any list, such as the requests a signer received, in the order
/// given.
///
/// Returns [`PqEncodingError::Duplicate`] if two requests carry the same identifier, and
/// [`PqEncodingError::TooManyEntries`] past `u32::MAX` requests.
///
/// [`PqUnsignedTransaction::encode_signing_requests`]: super::PqUnsignedTransaction::encode_signing_requests
pub fn encode_signing_requests(requests: &[PqSigningRequest]) -> Result<Vec<u8>, PqEncodingError> {
    let mut out = header(REQUESTS_MAGIC, requests.len())?;
    let mut seen = Vec::with_capacity(requests.len());
    for request in requests {
        note_unique(&mut seen, request.id)?;
        out.extend_from_slice(&request.id.0.to_le_bytes());
        out.push(request.parameters.scheme());
        out.extend_from_slice(&request.public_key);
        out.extend_from_slice(&request.digest);
        let context = request.signing_context();
        out.push(u8::try_from(context.len()).expect("a signing context is at most 255 bytes"));
        out.extend_from_slice(context);
    }
    Ok(out)
}

/// Decodes a request batch, refusing it whole if any part breaks the layout.
///
/// The requests come back in batch order. Each one's public key has its scheme's length and
/// its context is the scheme's signing context, so [`PqSigningRequest::signing_context`]
/// returns the bytes the batch carried.
pub fn decode_signing_requests(bytes: &[u8]) -> Result<Vec<PqSigningRequest>, PqEncodingError> {
    let (count, mut reader) = read_header(bytes, REQUESTS_MAGIC)?;
    let mut requests = Vec::new();
    let mut seen = Vec::new();
    for _ in 0..count {
        let id = PqSigningRequestId(reader.u32()?);
        let parameters = reader.scheme()?;
        let public_key = reader.take(parameters.public_key_bytes())?.to_vec();
        let digest = reader.take(32)?.try_into().expect("take returned 32 bytes");
        let context_len = usize::from(reader.u8()?);
        let context = reader.take(context_len)?;
        if context != SIGNING_CONTEXT {
            return Err(PqEncodingError::Context(id));
        }
        note_unique(&mut seen, id)?;
        requests.push(PqSigningRequest {
            id,
            parameters,
            public_key,
            digest,
        });
    }
    reader.finish()?;
    Ok(requests)
}

/// Encodes signatures as a signature batch, each with the request it answers.
///
/// The signer passes each request it signed, as [`decode_signing_requests`] returned it,
/// with the bare signature. The entry copies the request's identifier and scheme.
///
/// Returns [`PqEncodingError::Length`] if a signature is not its scheme's signature length,
/// [`PqEncodingError::Duplicate`] if two signatures answer the same identifier, and
/// [`PqEncodingError::TooManyEntries`] past `u32::MAX` signatures.
pub fn encode_signatures<'a>(
    signatures: impl IntoIterator<Item = (&'a PqSigningRequest, &'a [u8])>,
) -> Result<Vec<u8>, PqEncodingError> {
    let signatures: Vec<_> = signatures.into_iter().collect();
    let mut out = header(SIGNATURES_MAGIC, signatures.len())?;
    let mut seen = Vec::with_capacity(signatures.len());
    for (request, signature) in signatures {
        let expected = request.parameters.signature_bytes();
        if signature.len() != expected {
            return Err(PqEncodingError::Length {
                id: request.id,
                expected,
                actual: signature.len(),
            });
        }
        note_unique(&mut seen, request.id)?;
        out.extend_from_slice(&request.id.0.to_le_bytes());
        out.push(request.parameters.scheme());
        out.extend_from_slice(signature);
    }
    Ok(out)
}

/// Decodes a signature batch, refusing it whole if any part breaks the layout.
///
/// The result is what [`PqUnsignedTransaction::apply_pq_signatures`] takes. That call, not
/// this one, checks that each identifier names a request of the transaction, that the
/// scheme's signature length is the request's, and that each signature verifies.
///
/// [`PqUnsignedTransaction::apply_pq_signatures`]: super::PqUnsignedTransaction::apply_pq_signatures
pub fn decode_signatures(
    bytes: &[u8],
) -> Result<Vec<(PqSigningRequestId, Vec<u8>)>, PqEncodingError> {
    let (count, mut reader) = read_header(bytes, SIGNATURES_MAGIC)?;
    let mut signatures = Vec::new();
    let mut seen = Vec::new();
    for _ in 0..count {
        let id = PqSigningRequestId(reader.u32()?);
        let parameters = reader.scheme()?;
        let signature = reader.take(parameters.signature_bytes())?.to_vec();
        note_unique(&mut seen, id)?;
        signatures.push((id, signature));
    }
    reader.finish()?;
    Ok(signatures)
}

/// The magic, version and count that begin a batch.
fn header(magic: [u8; 4], count: usize) -> Result<Vec<u8>, PqEncodingError> {
    let count = u32::try_from(count).map_err(|_| PqEncodingError::TooManyEntries)?;
    let mut out = Vec::new();
    out.extend_from_slice(&magic);
    out.push(VERSION);
    out.extend_from_slice(&count.to_le_bytes());
    Ok(out)
}

/// Checks a batch's magic and version, and returns its count and a reader after the header.
fn read_header(bytes: &[u8], magic: [u8; 4]) -> Result<(u32, Reader<'_>), PqEncodingError> {
    let mut reader = Reader(bytes);
    if reader.take(4)? != magic {
        return Err(PqEncodingError::Magic);
    }
    let version = reader.u8()?;
    if version != VERSION {
        return Err(PqEncodingError::Version(version));
    }
    let count = reader.u32()?;
    Ok((count, reader))
}

/// Records `id`, or refuses it if the batch already carried it.
fn note_unique(
    seen: &mut Vec<PqSigningRequestId>,
    id: PqSigningRequestId,
) -> Result<(), PqEncodingError> {
    match seen.binary_search(&id) {
        Ok(_) => Err(PqEncodingError::Duplicate(id)),
        Err(at) => {
            seen.insert(at, id);
            Ok(())
        }
    }
}

/// Reads a batch front to back.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8], PqEncodingError> {
        if self.0.len() < len {
            return Err(PqEncodingError::Truncated);
        }
        let (head, rest) = self.0.split_at(len);
        self.0 = rest;
        Ok(head)
    }

    fn u8(&mut self) -> Result<u8, PqEncodingError> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, PqEncodingError> {
        Ok(u32::from_le_bytes(
            self.take(4)?.try_into().expect("take returned 4 bytes"),
        ))
    }

    fn scheme(&mut self) -> Result<ParameterSet, PqEncodingError> {
        let scheme = self.u8()?;
        ParameterSet::from_scheme(scheme).ok_or(PqEncodingError::UnknownScheme(scheme))
    }

    fn finish(self) -> Result<(), PqEncodingError> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(PqEncodingError::TrailingBytes)
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use ::transparent::pq::ParameterSet;

    use super::{
        PqEncodingError, PqSigningRequest, PqSigningRequestId, decode_signatures,
        decode_signing_requests, encode_signatures, encode_signing_requests,
    };

    const BONSAI_PK: usize = ParameterSet::Bonsai.public_key_bytes();
    const BONSAI_SIG: usize = ParameterSet::Bonsai.signature_bytes();
    /// The bytes of one Bonsai request entry: id, scheme, key, digest, context length, context.
    const REQUEST_ENTRY: usize = 4 + 1 + BONSAI_PK + 32 + 1 + 6;

    fn request(id: u32) -> PqSigningRequest {
        PqSigningRequest {
            id: PqSigningRequestId(id),
            parameters: ParameterSet::Bonsai,
            public_key: vec![id as u8; BONSAI_PK],
            digest: [0x80 | id as u8; 32],
        }
    }

    fn requests() -> Vec<PqSigningRequest> {
        vec![request(0), request(2)]
    }

    fn request_bytes() -> Vec<u8> {
        encode_signing_requests(&requests()).unwrap()
    }

    fn signature_bytes() -> Vec<u8> {
        let requests = requests();
        let signatures = [vec![7; BONSAI_SIG], vec![9; BONSAI_SIG]];
        encode_signatures(
            requests
                .iter()
                .zip(&signatures)
                .map(|(r, s)| (r, s.as_slice())),
        )
        .unwrap()
    }

    #[test]
    fn the_request_layout_is_as_documented() {
        // The Bonsai figures the module documentation quotes.
        assert_eq!((BONSAI_PK, REQUEST_ENTRY), (40, 84));
        let bytes = request_bytes();
        assert_eq!(bytes.len(), 9 + 2 * REQUEST_ENTRY);
        assert_eq!(&bytes[..9], b"ZPQR\x01\x02\x00\x00\x00");
        let second = &bytes[9 + REQUEST_ENTRY..];
        assert_eq!(&second[..5], &[2, 0, 0, 0, 1]);
        assert_eq!(&second[5..5 + BONSAI_PK], &[2; BONSAI_PK]);
        assert_eq!(&second[5 + BONSAI_PK..5 + BONSAI_PK + 32], &[0x82; 32]);
        assert_eq!(&second[5 + BONSAI_PK + 32..], b"\x06ZcashT");
        assert_eq!(decode_signing_requests(&bytes).unwrap(), requests());
    }

    #[test]
    fn the_signature_layout_is_as_documented() {
        assert_eq!(BONSAI_SIG, 7_812);
        let bytes = signature_bytes();
        assert_eq!(bytes.len(), 9 + 2 * (5 + BONSAI_SIG));
        assert_eq!(&bytes[..9], b"ZPQG\x01\x02\x00\x00\x00");
        assert_eq!(&bytes[9..14], &[0, 0, 0, 0, 1]);
        assert_eq!(&bytes[14 + BONSAI_SIG..19 + BONSAI_SIG], &[2, 0, 0, 0, 1]);
        assert_eq!(
            decode_signatures(&bytes).unwrap(),
            vec![
                (PqSigningRequestId(0), vec![7; BONSAI_SIG]),
                (PqSigningRequestId(2), vec![9; BONSAI_SIG]),
            ]
        );
    }

    #[test]
    fn empty_batches_round_trip() {
        let bytes = encode_signing_requests(&[]).unwrap();
        assert_eq!(bytes, b"ZPQR\x01\x00\x00\x00\x00");
        assert_eq!(decode_signing_requests(&bytes).unwrap(), vec![]);
        let bytes = encode_signatures([]).unwrap();
        assert_eq!(bytes, b"ZPQG\x01\x00\x00\x00\x00");
        assert_eq!(decode_signatures(&bytes).unwrap(), vec![]);
    }

    #[test]
    fn a_wrong_magic_is_refused() {
        // Each batch's magic is the other's mistake, too.
        assert_eq!(
            decode_signing_requests(&signature_bytes()),
            Err(PqEncodingError::Magic)
        );
        assert_eq!(
            decode_signatures(&request_bytes()),
            Err(PqEncodingError::Magic)
        );
        let mut bytes = request_bytes();
        bytes[0] = b'X';
        assert_eq!(decode_signing_requests(&bytes), Err(PqEncodingError::Magic));
    }

    #[test]
    fn a_wrong_version_is_refused() {
        for version in [0, 2, 0xff] {
            let mut bytes = request_bytes();
            bytes[4] = version;
            assert_eq!(
                decode_signing_requests(&bytes),
                Err(PqEncodingError::Version(version))
            );
            let mut bytes = signature_bytes();
            bytes[4] = version;
            assert_eq!(
                decode_signatures(&bytes),
                Err(PqEncodingError::Version(version))
            );
        }
    }

    #[test]
    fn trailing_bytes_are_refused() {
        let mut bytes = request_bytes();
        bytes.push(0);
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::TrailingBytes)
        );
        let mut bytes = signature_bytes();
        bytes.push(0);
        assert_eq!(
            decode_signatures(&bytes),
            Err(PqEncodingError::TrailingBytes)
        );
        // A count one too low leaves a whole entry trailing.
        let mut bytes = request_bytes();
        bytes[5] = 1;
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::TrailingBytes)
        );
    }

    #[test]
    fn truncated_input_is_refused_at_every_length() {
        let bytes = request_bytes();
        for len in 0..bytes.len() {
            assert_eq!(
                decode_signing_requests(&bytes[..len]),
                Err(PqEncodingError::Truncated),
                "request batch cut to {len} bytes"
            );
        }
        let bytes = signature_bytes();
        for len in 0..bytes.len() {
            assert_eq!(
                decode_signatures(&bytes[..len]),
                Err(PqEncodingError::Truncated),
                "signature batch cut to {len} bytes"
            );
        }
        // A count one too high runs past the end.
        let mut bytes = request_bytes();
        bytes[5] = 3;
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::Truncated)
        );
        // A huge count fails on the missing bytes, without first allocating for it.
        let mut bytes = request_bytes();
        bytes[5..9].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::Truncated)
        );
    }

    #[test]
    fn an_unknown_scheme_is_refused() {
        for scheme in [0, 2, 0xff] {
            let mut bytes = request_bytes();
            bytes[9 + 4] = scheme;
            assert_eq!(
                decode_signing_requests(&bytes),
                Err(PqEncodingError::UnknownScheme(scheme))
            );
            let mut bytes = signature_bytes();
            bytes[9 + 4] = scheme;
            assert_eq!(
                decode_signatures(&bytes),
                Err(PqEncodingError::UnknownScheme(scheme))
            );
        }
    }

    #[test]
    fn a_context_other_than_the_signing_context_is_refused() {
        let id = PqSigningRequestId(0);
        let context_at = 9 + 4 + 1 + BONSAI_PK + 32;
        // A different context of the same length.
        let mut bytes = request_bytes();
        bytes[context_at + 1] = b'X';
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::Context(id))
        );
        // A context length that disagrees with the context: one byte short reads the
        // first five bytes, then misreads the rest of the batch.
        let mut bytes = request_bytes();
        bytes[context_at] = 5;
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::Context(id))
        );
        // An empty context.
        let mut bytes = request_bytes();
        bytes.drain(context_at + 1..context_at + 7);
        bytes[context_at] = 0;
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::Context(id))
        );
    }

    #[test]
    fn a_signature_of_the_wrong_length_is_not_encoded() {
        let request = request(4);
        for len in [0, BONSAI_SIG - 1, BONSAI_SIG + 1] {
            let signature = vec![0; len];
            assert_eq!(
                encode_signatures([(&request, signature.as_slice())]),
                Err(PqEncodingError::Length {
                    id: PqSigningRequestId(4),
                    expected: BONSAI_SIG,
                    actual: len,
                })
            );
        }
    }

    #[test]
    fn a_duplicate_id_is_refused() {
        let id = PqSigningRequestId(0);
        // Rewrite the second entry's identifier to the first's.
        let mut bytes = request_bytes();
        bytes[9 + REQUEST_ENTRY] = 0;
        assert_eq!(
            decode_signing_requests(&bytes),
            Err(PqEncodingError::Duplicate(id))
        );
        let mut bytes = signature_bytes();
        bytes[9 + 5 + BONSAI_SIG] = 0;
        assert_eq!(
            decode_signatures(&bytes),
            Err(PqEncodingError::Duplicate(id))
        );
        // The encoders refuse them too.
        assert_eq!(
            encode_signing_requests(&[request(0), request(0)]),
            Err(PqEncodingError::Duplicate(id))
        );
        let request = request(0);
        let signature = vec![0; BONSAI_SIG];
        assert_eq!(
            encode_signatures([
                (&request, signature.as_slice()),
                (&request, signature.as_slice()),
            ]),
            Err(PqEncodingError::Duplicate(id))
        );
    }
}
