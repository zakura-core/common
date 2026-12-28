//! The threshold body: k of n keys must sign.
//!
//! ZIP 273 lets a PQ output commit to any body, and writes a k-of-n threshold with
//! `OP_CHECKPQSIGADD`, as BIP 342 does with `OP_CHECKSIGADD`:
//!
//! ```text
//! <K1> OP_CHECKPQSIG <K2> OP_CHECKPQSIGADD ... <Kn> OP_CHECKPQSIGADD <k> OP_NUMEQUAL
//! ```
//!
//! Each key is paired with one argument by position, so a spend runs exactly one check per
//! signature it carries, and a key that does not sign gets an empty item. The arguments go in
//! reverse key order, the first key's on top of the stack.
//!
//! [`Threshold::sorted`] builds the body with its keys in ascending byte order, the
//! `sortedmulti_a` of BIP 387, so that every cosigner who holds the same keys computes the same
//! body, commitment and address without agreeing on an order first.
//! [`Threshold::from_body`] recognizes the template with its keys in any order, so a wallet can
//! spend a body that another tool wrote unsorted.
//!
//! A threshold body is not derivable from one seed the way the single-key body is: the wallet
//! that commits to one keeps every cosigner's key for each address, and without them the
//! output cannot be spent.

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::fmt;

use zcash_script::{
    pq::{MAX_INPUT_CHECKS, OP_CHECKPQSIG, OP_CHECKPQSIGADD},
    script::Code,
};

use super::{ParameterSet, output::commitment_to};

/// The fewest keys a threshold body has. One key is the single-key body instead.
pub const MIN_KEYS: usize = 2;

/// The most keys a threshold body created by [`Threshold::sorted`] has.
///
/// Consensus and [ZIP 374] admit up to [`MAX_BODY_KEYS`] candidate keys in this template
/// (each costs one operation), while a spend may run at most [`MAX_INPUT_CHECKS`] checks.
/// Twenty keys matches the key limit of a legacy `sortedmulti` descriptor and ZIP 48
/// Revision 1, and keeps newly constructed bodies short enough for a signer to show every
/// key.
///
/// [ZIP 374]: https://zips.z.cash/zip-0374
pub const MAX_KEYS: usize = 20;

/// The most candidate keys a [ZIP 374] threshold body recognized by [`Threshold::from_body`]
/// may contain.
///
/// [ZIP 374]: https://zips.z.cash/zip-0374
pub const MAX_BODY_KEYS: usize = 200;

const _: () = assert!(MAX_KEYS <= MAX_INPUT_CHECKS);
const _: () = assert!(MAX_KEYS <= MAX_BODY_KEYS);

/// `OP_NUMEQUAL`.
const OP_NUMEQUAL: u8 = 0x9c;

/// `OP_0`, the empty item a key that does not sign gets.
const OP_0: u8 = 0x00;

/// A threshold body that cannot be built, or a spend that cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A key is not the length its parameter set defines.
    PublicKeyLength {
        /// The length this parameter set's keys have.
        expected: usize,
        /// The length supplied.
        actual: usize,
    },
    /// A supplied signature is not the length its parameter set defines.
    SignatureLength {
        /// The length this parameter set's signatures have.
        expected: usize,
        /// The length supplied.
        actual: usize,
    },
    /// The number of keys is outside [`MIN_KEYS`]..=[`MAX_KEYS`].
    KeyCount(usize),
    /// The required number of signatures is zero or larger than the number of keys.
    Required {
        /// The required number of signatures.
        required: usize,
        /// The number of keys.
        keys: usize,
    },
    /// The same key appears twice. Its signature could not be told apart by key.
    DuplicateKey,
    /// Fewer keys have a signature than the body requires.
    NotEnoughSignatures {
        /// The required number of signatures.
        required: usize,
        /// The number of keys that have one.
        found: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::PublicKeyLength { expected, actual } => write!(
                f,
                "public key is {actual} bytes, but keys for this parameter set are {expected} bytes"
            ),
            Error::SignatureLength { expected, actual } => write!(
                f,
                "signature is {actual} bytes, but signatures for this parameter set are {expected} bytes"
            ),
            Error::KeyCount(keys) => write!(
                f,
                "a threshold body has {MIN_KEYS} to {MAX_KEYS} keys, not {keys}"
            ),
            Error::Required { required, keys } => write!(
                f,
                "a threshold of {required} is not between 1 and the {keys} keys"
            ),
            Error::DuplicateKey => f.write_str("a key appears twice in the threshold body"),
            Error::NotEnoughSignatures { required, found } => write!(
                f,
                "the body requires {required} signatures, but {found} keys have one"
            ),
        }
    }
}

impl core::error::Error for Error {}

/// A k-of-n threshold over keys of one parameter set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Threshold {
    parameters: ParameterSet,
    required: usize,
    /// The keys in the order the body names them.
    keys: Vec<Vec<u8>>,
}

impl Threshold {
    /// The threshold of `required` signatures over `keys`, with the keys sorted in ascending
    /// byte order so that the body does not depend on the order they were supplied in.
    pub fn sorted<'a>(
        parameters: ParameterSet,
        required: usize,
        keys: impl IntoIterator<Item = &'a [u8]>,
    ) -> Result<Self, Error> {
        let mut keys: Vec<Vec<u8>> = keys.into_iter().map(<[u8]>::to_vec).collect();
        keys.sort();
        Self::new(parameters, required, keys, MIN_KEYS, MAX_KEYS)
    }

    fn new(
        parameters: ParameterSet,
        required: usize,
        keys: Vec<Vec<u8>>,
        min_keys: usize,
        max_keys: usize,
    ) -> Result<Self, Error> {
        let expected = parameters.public_key_bytes();
        if let Some(key) = keys.iter().find(|key| key.len() != expected) {
            return Err(Error::PublicKeyLength {
                expected,
                actual: key.len(),
            });
        }
        if !(min_keys..=max_keys).contains(&keys.len()) {
            return Err(Error::KeyCount(keys.len()));
        }
        let max_required = keys.len().min(MAX_INPUT_CHECKS);
        if required == 0 || required > max_required {
            return Err(Error::Required {
                required,
                keys: keys.len(),
            });
        }
        let mut seen = BTreeSet::new();
        if keys.iter().any(|key| !seen.insert(key.as_slice())) {
            return Err(Error::DuplicateKey);
        }
        Ok(Self {
            parameters,
            required,
            keys,
        })
    }

    /// The threshold that `body` writes, if it is this module's template over 1 to
    /// [`MAX_BODY_KEYS`] distinct keys of `parameters` with `1 <= k <= min(n, MAX_INPUT_CHECKS)`,
    /// in any key order ([ZIP 374]).
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub fn from_body(parameters: ParameterSet, body: &[u8]) -> Option<Self> {
        let key_bytes = parameters.public_key_bytes();
        let mut rest = body;
        let mut keys = Vec::new();
        loop {
            let (&push, after) = rest.split_first()?;
            if usize::from(push) != key_bytes {
                break;
            }
            let (key, after) = after.split_at_checked(key_bytes)?;
            let (&opcode, after) = after.split_first()?;
            let expected = if keys.is_empty() {
                OP_CHECKPQSIG
            } else {
                OP_CHECKPQSIGADD
            };
            if opcode != expected {
                return None;
            }
            keys.push(key.to_vec());
            rest = after;
        }
        let threshold =
            Self::new(parameters, decode_required(rest)?, keys, 1, MAX_BODY_KEYS).ok()?;
        // Comparing with the encoding rules out every non-minimal spelling of the template.
        (threshold.body().0 == body).then_some(threshold)
    }

    /// The parameter set of every key.
    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The number of signatures a spend needs.
    pub fn required(&self) -> usize {
        self.required
    }

    /// The keys, in the order the body names them.
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        self.keys.iter().map(Vec::as_slice)
    }

    /// Returns `true` if `public_key` is one of the keys.
    pub fn contains(&self, public_key: &[u8]) -> bool {
        self.keys.iter().any(|key| key == public_key)
    }

    /// The body an output commits to.
    pub fn body(&self) -> Code {
        let key_bytes = self.parameters.public_key_bytes();
        let mut bytes = Vec::with_capacity(self.keys.len() * (key_bytes + 2) + 3);
        for (index, key) in self.keys.iter().enumerate() {
            // The key's length, at most 75, is also its minimal push opcode.
            bytes.push(key_bytes as u8);
            bytes.extend_from_slice(key);
            bytes.push(if index == 0 {
                OP_CHECKPQSIG
            } else {
                OP_CHECKPQSIGADD
            });
        }
        encode_required(&mut bytes, self.required);
        bytes.push(OP_NUMEQUAL);
        Code(bytes)
    }

    /// The commitment an output carries for this threshold.
    pub fn commitment(&self) -> [u8; 32] {
        commitment_to(&self.body().0)
    }

    /// The input script that spends this threshold: one argument per key in reverse key order,
    /// then the body.
    ///
    /// `signature_of` returns a key's signature, if the spender has one. Exactly
    /// [`Self::required`] of them are used, taken in key order, and every other key gets an
    /// empty item: one signature too many would make the count exceed the threshold and fail
    /// the spend. Each key is queried at most once. A selected signature with the wrong
    /// length returns [`Error::SignatureLength`]. Its cryptographic validity is the
    /// caller's responsibility.
    pub fn script_sig<'s>(
        &self,
        mut signature_of: impl FnMut(&[u8]) -> Option<&'s [u8]>,
    ) -> Result<Code, Error> {
        let mut chosen = Vec::with_capacity(self.keys.len());
        let mut found = 0;
        let expected = self.parameters.signature_bytes();
        for key in &self.keys {
            let signature = if found < self.required {
                signature_of(key)
            } else {
                None
            };
            if let Some(bytes) = signature {
                if bytes.len() != expected {
                    return Err(Error::SignatureLength {
                        expected,
                        actual: bytes.len(),
                    });
                }
                found += 1;
            }
            chosen.push(signature);
        }
        if found < self.required {
            return Err(Error::NotEnoughSignatures {
                required: self.required,
                found,
            });
        }

        let mut bytes = Vec::with_capacity(self.script_sig_len());
        for signature in chosen.iter().rev() {
            match signature {
                Some(signature) => push(&mut bytes, signature),
                None => bytes.push(OP_0),
            }
        }
        push(&mut bytes, &self.body().0);
        Ok(Code(bytes))
    }

    /// The length of the input script that [`Self::script_sig`] writes with signatures of the
    /// parameter set's length, without its length prefix. A wallet sizes the fee from it.
    pub fn script_sig_len(&self) -> usize {
        let signatures = self.required * push_len(self.parameters.signature_bytes());
        let empty = self.keys.len() - self.required;
        signatures + empty + push_len(self.body().0.len())
    }
}

/// The minimal encoding of the threshold number: `OP_1` to `OP_16`, or a one-byte push
/// for 17 to [`MAX_INPUT_CHECKS`].
fn encode_required(bytes: &mut Vec<u8>, required: usize) {
    debug_assert!((1..=MAX_INPUT_CHECKS).contains(&required));
    if required <= 16 {
        bytes.push(0x50 + required as u8);
    } else {
        bytes.extend_from_slice(&[0x01, required as u8]);
    }
}

/// The threshold number at the start of `rest`, if `rest` is that number and
/// `OP_NUMEQUAL` and nothing else.
fn decode_required(rest: &[u8]) -> Option<usize> {
    match rest {
        [small @ 0x51..=0x60, OP_NUMEQUAL] => Some(usize::from(small - 0x50)),
        [0x01, number, OP_NUMEQUAL] => Some(usize::from(*number)),
        _ => None,
    }
}

/// Appends the shortest push of `value`, which PQ inputs must use. The values pushed here
/// are a signature and a body, each longer than one byte.
fn push(bytes: &mut Vec<u8>, value: &[u8]) {
    debug_assert!(value.len() > 1, "only multi-byte values are pushed here");
    if value.len() < 0x4c {
        bytes.push(value.len() as u8);
    } else if value.len() < 0x100 {
        bytes.extend_from_slice(&[0x4c, value.len() as u8]);
    } else {
        let len = u16::try_from(value.len()).expect("PQ pushes fit in two length bytes");
        bytes.push(0x4d);
        bytes.extend_from_slice(&len.to_le_bytes());
    }
    bytes.extend_from_slice(value);
}

/// The length of the shortest push of a value of `len` bytes, `len > 1`.
fn push_len(len: usize) -> usize {
    len + if len < 0x4c {
        1
    } else if len < 0x100 {
        2
    } else {
        3
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use alloc::collections::BTreeMap;
    use alloc::vec;
    use std::sync::OnceLock;

    use zcash_script::interpreter::CallbackTransactionSignatureChecker;

    use super::*;
    use crate::pq::{
        bonsai,
        output::{self, PqOutput, SIGNING_CONTEXT},
        single_key,
    };

    const PARAMETERS: ParameterSet = ParameterSet::Bonsai;
    const DIGEST: [u8; 32] = [42; 32];

    fn signing_key(id: u8) -> bonsai::SigningKey {
        bonsai::SigningKey::from_seed(bonsai::KeyMode::Regular, &[id; bonsai::SEED_BYTES])
    }

    /// The public keys shared by the template and construction tests.
    fn three_public_keys() -> &'static [Vec<u8>] {
        static KEYS: OnceLock<[Vec<u8>; 3]> = OnceLock::new();
        KEYS.get_or_init(|| [1, 2, 3].map(|id| signing_key(id).public_key().to_vec()))
    }

    fn fixed_digest(_: &Code, _: &zcash_script::signature::HashType) -> Option<[u8; 32]> {
        Some(DIGEST)
    }

    /// Runs `script_sig` against the output committing to `threshold`.
    fn verify(threshold: &Threshold, script_sig: &Code) -> Result<bool, output::Error> {
        let checker = CallbackTransactionSignatureChecker {
            sighash: &fixed_digest,
            lock_time: 0,
            is_final: false,
        };
        PqOutput::new(PARAMETERS, threshold.commitment()).verify_spend(&script_sig.0, &checker)
    }

    /// Verifies `script_sig` against the output committing to `threshold`.
    fn spends(threshold: &Threshold, script_sig: &Code) -> bool {
        verify(threshold, script_sig).expect("the spend is well formed")
    }

    /// Signatures keyed by the public key that made each.
    type Signatures = BTreeMap<Vec<u8>, Vec<u8>>;

    /// `count` keys and a signature over [`DIGEST`] by each, keyed by public key.
    fn signers(count: u8) -> (Vec<Vec<u8>>, Signatures) {
        let keys: Vec<_> = (1..=count).map(signing_key).collect();
        let public: Vec<Vec<u8>> = keys.iter().map(|key| key.public_key().to_vec()).collect();
        let signatures = keys
            .iter()
            .map(|key| {
                (
                    key.public_key().to_vec(),
                    key.sign(&DIGEST, SIGNING_CONTEXT).unwrap(),
                )
            })
            .collect();
        (public, signatures)
    }

    fn threshold(required: usize, keys: &[Vec<u8>]) -> Threshold {
        Threshold::sorted(PARAMETERS, required, keys.iter().map(Vec::as_slice)).unwrap()
    }

    #[test]
    fn the_body_is_the_zip_273_template_over_sorted_keys() {
        let keys = three_public_keys();
        let threshold = threshold(2, keys);
        let mut sorted = keys.to_vec();
        sorted.sort();
        let mut expected = Vec::new();
        for (index, key) in sorted.iter().enumerate() {
            expected.push(0x28);
            expected.extend_from_slice(key);
            expected.push(if index == 0 { 0xba } else { 0xbc });
        }
        expected.extend_from_slice(&[0x52, 0x9c]); // OP_2 OP_NUMEQUAL
        assert_eq!(threshold.body().0, expected);
        assert_eq!(threshold.body().0.len(), 128);

        // Every order of the same keys gives the same body.
        let mut reversed = keys.to_vec();
        reversed.reverse();
        assert_eq!(super::tests::threshold(2, &reversed), threshold);
    }

    #[test]
    fn from_body_reads_the_template_in_any_key_order() {
        let keys = three_public_keys();
        let sorted = threshold(2, keys);
        assert_eq!(
            Threshold::from_body(PARAMETERS, &sorted.body().0),
            Some(sorted.clone())
        );

        // An unsorted body, as another tool might write it, keeps its order.
        let mut unsorted = sorted.clone();
        unsorted.keys.swap(0, 2);
        let read = Threshold::from_body(PARAMETERS, &unsorted.body().0).unwrap();
        assert_eq!(
            read.keys().collect::<Vec<_>>(),
            unsorted.keys().collect::<Vec<_>>()
        );
        assert_ne!(read.body().0, sorted.body().0);
    }

    #[test]
    fn from_body_refuses_everything_else() {
        let keys = three_public_keys();
        let body = threshold(2, keys).body().0;
        let single = single_key::body(PARAMETERS, &keys[0]).unwrap().0;
        let mut duplicate = threshold(2, keys);
        duplicate.keys[1] = duplicate.keys[0].clone();
        let mut zero = body.clone();
        zero[body.len() - 2] = 0x00; // OP_0 OP_NUMEQUAL
        let mut too_many = body.clone();
        too_many[body.len() - 2] = 0x54; // OP_4 over three keys
        let mut non_minimal = body[..body.len() - 2].to_vec();
        non_minimal.extend_from_slice(&[0x01, 0x02, 0x9c]); // a one-byte push of 2
        let mut verify = body.clone();
        verify[41] = 0xbb; // CHECKPQSIGVERIFY where CHECKPQSIG belongs
        let mut trailing = body.clone();
        trailing.push(0x51);
        for refused in [
            single,
            duplicate.body().0,
            zero,
            too_many,
            non_minimal,
            verify,
            trailing,
            body[..body.len() - 1].to_vec(),
            vec![],
        ] {
            assert_eq!(
                Threshold::from_body(PARAMETERS, &refused),
                None,
                "{refused:02x?}"
            );
        }
    }

    #[test]
    fn construction_checks_the_counts_and_keys() {
        let keys = three_public_keys();
        let sorted = |required, keys: &[Vec<u8>]| {
            Threshold::sorted(PARAMETERS, required, keys.iter().map(Vec::as_slice))
        };
        assert_eq!(sorted(1, &keys[..1]), Err(Error::KeyCount(1)));
        assert_eq!(
            sorted(0, keys),
            Err(Error::Required {
                required: 0,
                keys: 3
            })
        );
        assert_eq!(
            sorted(4, keys),
            Err(Error::Required {
                required: 4,
                keys: 3
            })
        );
        let twice = [keys[0].clone(), keys[0].clone()];
        assert_eq!(sorted(1, &twice), Err(Error::DuplicateKey));
        let short = [keys[0].clone(), keys[1][1..].to_vec()];
        assert_eq!(
            sorted(1, &short),
            Err(Error::PublicKeyLength {
                expected: bonsai::PUBLIC_KEY_BYTES,
                actual: bonsai::PUBLIC_KEY_BYTES - 1,
            })
        );
        let many: Vec<Vec<u8>> = (0..=MAX_KEYS as u8)
            .map(|id| {
                let mut key = keys[0].clone();
                key[0] = id;
                key
            })
            .collect();
        assert_eq!(sorted(1, &many), Err(Error::KeyCount(MAX_KEYS + 1)));
        assert!(sorted(1, &many[..MAX_KEYS]).is_ok());
    }

    #[test]
    fn script_sig_rejects_malformed_signature_lengths() {
        let keys = [
            vec![1; PARAMETERS.public_key_bytes()],
            vec![2; PARAMETERS.public_key_bytes()],
        ];
        let threshold = threshold(1, &keys);
        let expected = PARAMETERS.signature_bytes();
        for actual in [0, 1, expected - 1, expected + 1, usize::from(u16::MAX) + 1] {
            let signature = vec![0; actual];
            assert_eq!(
                threshold.script_sig(|_| Some(&signature)).unwrap_err(),
                Error::SignatureLength { expected, actual }
            );
        }
    }

    #[test]
    fn script_sig_queries_each_key_once_when_signatures_are_missing() {
        let keys = [
            vec![1; PARAMETERS.public_key_bytes()],
            vec![2; PARAMETERS.public_key_bytes()],
        ];
        let threshold = threshold(2, &keys);
        let signature = vec![0; PARAMETERS.signature_bytes()];
        let mut available = Some(signature.as_slice());
        let mut queried = Vec::new();
        let error = threshold
            .script_sig(|key| {
                queried.push(key.to_vec());
                available.take()
            })
            .unwrap_err();

        assert_eq!(queried, keys);
        assert_eq!(
            error,
            Error::NotEnoughSignatures {
                required: 2,
                found: 1
            }
        );
    }

    #[test]
    fn any_two_of_three_signers_spend_with_exactly_two_signatures() {
        let (keys, signatures) = signers(3);
        let threshold = threshold(2, &keys);
        for absent in &keys {
            let script_sig = threshold
                .script_sig(|key| (key != absent.as_slice()).then(|| signatures[key].as_slice()))
                .unwrap();
            assert!(spends(&threshold, &script_sig));
            // ZIP 273's size for a 2-of-3 spend.
            assert_eq!(script_sig.0.len(), 15_761);
            assert_eq!(script_sig.0.len(), threshold.script_sig_len());
        }

        // With all three available, only two are used: a third would make the count 3.
        let script_sig = threshold
            .script_sig(|key| Some(signatures[key].as_slice()))
            .unwrap();
        assert!(spends(&threshold, &script_sig));
        assert_eq!(script_sig.0.len(), threshold.script_sig_len());

        // One signature is not enough.
        assert_eq!(
            threshold
                .script_sig(|key| (key == keys[0].as_slice()).then(|| signatures[key].as_slice()))
                .map(|script_sig| script_sig.0),
            Err(Error::NotEnoughSignatures {
                required: 2,
                found: 1
            })
        );
    }

    /// Consensus holds the spend to the threshold exactly: one signature too many leaves
    /// the count above it, and a signature in another key's slot does not verify.
    #[test]
    fn a_signature_too_many_or_in_the_wrong_slot_fails() {
        let (keys, signatures) = signers(3);
        let threshold = threshold(2, &keys);
        let signature = |index: usize| Some(signatures[&threshold.keys[index]].as_slice());
        // One argument per key, given in key order and pushed in reverse.
        let script_sig = |arguments: [Option<&[u8]>; 3]| {
            let mut bytes = Vec::new();
            for argument in arguments.iter().rev() {
                match argument {
                    Some(signature) => push(&mut bytes, signature),
                    None => bytes.push(OP_0),
                }
            }
            push(&mut bytes, &threshold.body().0);
            Code(bytes)
        };

        let exact = script_sig([signature(0), None, signature(2)]);
        assert_eq!(
            exact.0,
            threshold
                .script_sig(|key| (key != threshold.keys[1]).then(|| signatures[key].as_slice()))
                .unwrap()
                .0
        );
        assert_eq!(verify(&threshold, &exact), Ok(true));
        assert_eq!(
            verify(
                &threshold,
                &script_sig([signature(0), signature(1), signature(2)])
            ),
            Ok(false)
        );
        assert!(verify(&threshold, &script_sig([signature(2), None, signature(0)])).is_err());
    }

    #[test]
    fn twenty_of_twenty_spends_with_a_pushed_threshold() {
        let (keys, signatures) = signers(MAX_KEYS as u8);
        let threshold = threshold(MAX_KEYS, &keys);
        // 17 and above are pushed as one byte, not written as a small-number opcode.
        let body = threshold.body().0;
        assert_eq!(&body[body.len() - 3..], &[0x01, 20, 0x9c]);
        assert_eq!(
            Threshold::from_body(PARAMETERS, &body),
            Some(threshold.clone())
        );
        let script_sig = threshold
            .script_sig(|key| Some(signatures[key].as_slice()))
            .unwrap();
        assert!(spends(&threshold, &script_sig));
        assert_eq!(script_sig.0.len(), threshold.script_sig_len());
    }

    #[test]
    fn from_body_accepts_full_zip374_key_and_threshold_range() {
        let key_with_id = |id: u16| {
            let mut key = vec![0u8; bonsai::PUBLIC_KEY_BYTES];
            key[..2].copy_from_slice(&id.to_le_bytes());
            key
        };
        let build_body = |keys: &[Vec<u8>], required: usize| {
            let mut body = Vec::new();
            for (index, key) in keys.iter().enumerate() {
                body.push(bonsai::PUBLIC_KEY_BYTES as u8);
                body.extend_from_slice(key);
                body.push(if index == 0 {
                    OP_CHECKPQSIG
                } else {
                    OP_CHECKPQSIGADD
                });
            }
            if required <= 16 {
                body.push(0x50 + required as u8);
            } else {
                body.extend_from_slice(&[0x01, required as u8]);
            }
            body.push(OP_NUMEQUAL);
            body
        };

        // 1-of-1 threshold body (`<pk> OP_CHECKPQSIG OP_1 OP_NUMEQUAL`), distinct from
        // the 42-byte single-key body.
        let (real_keys, real_sigs) = signers(2);
        let one_of_one = build_body(&real_keys[..1], 1);
        let parsed = Threshold::from_body(PARAMETERS, &one_of_one).unwrap();
        assert_eq!(parsed.required(), 1);
        assert_eq!(parsed.keys().len(), 1);
        let script = parsed
            .script_sig(|key| Some(real_sigs[key].as_slice()))
            .unwrap();
        assert!(spends(&parsed, &script));

        // 2-of-25 threshold body (above ZIP 48's 20-key policy cap, within ZIP 374's 200).
        let mut keys_25: Vec<Vec<u8>> = (2..25).map(key_with_id).collect();
        keys_25.push(real_keys[0].clone());
        keys_25.push(real_keys[1].clone());
        let body_25 = build_body(&keys_25, 2);
        let parsed_25 = Threshold::from_body(PARAMETERS, &body_25).unwrap();
        assert_eq!(parsed_25.required(), 2);
        assert_eq!(parsed_25.keys().len(), 25);
        let script_25 = parsed_25
            .script_sig(|key| real_sigs.get(key).map(Vec::as_slice))
            .unwrap();
        assert!(spends(&parsed_25, &script_25));

        // 20-of-200 is the ZIP 374 upper bound; 21-of-200 and 1-of-201 are refused.
        let keys_200: Vec<Vec<u8>> = (0..MAX_BODY_KEYS as u16).map(key_with_id).collect();
        let parsed_200 = Threshold::from_body(PARAMETERS, &build_body(&keys_200, 20)).unwrap();
        assert_eq!(parsed_200.required(), 20);
        assert_eq!(parsed_200.keys().len(), MAX_BODY_KEYS);
        assert_eq!(
            Threshold::from_body(PARAMETERS, &build_body(&keys_200, 21)),
            None
        );

        let keys_201: Vec<Vec<u8>> = (0..=(MAX_BODY_KEYS as u16)).map(key_with_id).collect();
        assert_eq!(
            Threshold::from_body(PARAMETERS, &build_body(&keys_201, 1)),
            None
        );
    }
}
