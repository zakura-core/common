//! The tags that let a recipient find its outputs without trying to decrypt each one.
use orchard::bundle::opaque_payloads::OpaquePayload;

use super::kemeleon;
use crate::hybrid::{EK_LEN, PQHybridIronwood, blake2b};

fn discovery_hash(parts: &[&[u8]]) -> [u8; 32] {
    blake2b(b"ZakuraIwDiscTag1", parts)
}

/// The length of a tag, which ends each payload.
pub const TAG_LEN: usize = 32;
const _: () = assert!(
    kemeleon::COMPACT_LEN + TAG_LEN == orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN
);
/// The part of a tag that a wallet looks up. In a tag with a counter, the rest binds it to its
/// output.
const LOOKUP_LEN: usize = 16;

/// The last bytes of a payload. Those of an output that is not hybrid are random.
pub type Tag = [u8; TAG_LEN];
pub type Lookup = [u8; LOOKUP_LEN];

/// The discovery tag at the end of a hybrid payload.
pub fn tag(payload: &OpaquePayload) -> Tag {
    split(payload).1
}

pub fn split(payload: &OpaquePayload) -> (&[u8; kemeleon::COMPACT_LEN], Tag) {
    let (encoded, tag) = (payload.as_bytes().split_first_chunk()).expect("a payload is longer");
    (encoded, tag.try_into().expect("a tag is the rest"))
}

pub fn lookup(tag: &Tag) -> Lookup {
    *tag.first_chunk().expect("a tag is longer")
}

/// The digest of an ML-KEM public key.
pub fn key_digest(genesis: &[u8; 32], ek: &[u8; EK_LEN]) -> [u8; 32] {
    let domain = b"zcash/ironwood/registry/v1/ek\0";
    discovery_hash(&[domain, genesis, ek])
}

/// The tag of a first payment to `to`, which anyone who has the address can compute.
pub fn first_tag(genesis: &[u8; 32], to: &PQHybridIronwood) -> Tag {
    discovery_hash(&[
        b"zcash/ironwood/discovery/v1/first-contact\0",
        genesis,
        &to.ironwood().to_raw_address_bytes(),
        &key_digest(genesis, to.encapsulation_key()),
    ])
}

/// The secret of the channel that a first payment opens. Its recipient learns the key of the note
/// by reading the payment, and its sender by recovering it.
pub fn channel_secret(note_key: &[u8; 32]) -> [u8; 32] {
    blake2b(b"ZakuraIwChanSec1", &[note_key])
}

/// Outputs that a counter tells apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sequence {
    /// The payments of a sender to an address after the first.
    Channel,
    /// The change of an account.
    Change,
}

impl Sequence {
    /// The counter of its first output.
    pub fn start(self) -> u64 {
        match self {
            Self::Channel => 1,
            Self::Change => 0,
        }
    }

    fn domains(self) -> [&'static [u8]; 2] {
        match self {
            Self::Channel => [
                b"zcash/ironwood/discovery/v1/channel\0",
                b"zcash/ironwood/discovery/v1/channel-bind\0",
            ],
            Self::Change => [
                b"zcash/ironwood/discovery/v1/change\0",
                b"zcash/ironwood/discovery/v1/change-bind\0",
            ],
        }
    }

    pub fn lookup(self, genesis: &[u8; 32], secret: &[u8; 32], counter: u64) -> Lookup {
        let [domain, _] = self.domains();
        lookup(&discovery_hash(&[
            domain,
            genesis,
            secret,
            &counter.to_le_bytes(),
        ]))
    }

    /// The tag of the output with `counter`. Its second half binds it to the output, so that
    /// whoever copies the tag of a payment onto another payment that is mined first does not take
    /// its place.
    pub fn tag(self, genesis: &[u8; 32], secret: &[u8; 32], counter: u64, cmx: &[u8; 32]) -> Tag {
        let [_, domain] = self.domains();
        let count = counter.to_le_bytes();
        let bind = discovery_hash(&[domain, genesis, secret, &count, cmx]);
        let mut tag = [0; TAG_LEN];
        tag[..LOOKUP_LEN].copy_from_slice(&self.lookup(genesis, secret, counter));
        tag[LOOKUP_LEN..].copy_from_slice(&bind[..TAG_LEN - LOOKUP_LEN]);
        tag
    }
}
