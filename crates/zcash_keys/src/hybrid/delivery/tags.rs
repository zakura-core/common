//! The tags that let a recipient find its outputs without trying to decrypt each one.
#[cfg(feature = "hybrid-delivery")]
use orchard::bundle::opaque_payloads::OpaquePayload;

#[cfg(feature = "hybrid-delivery")]
use super::kemeleon;
#[cfg(feature = "hybrid-kem")]
use crate::hybrid::PQHybridIronwood;
use crate::hybrid::{EK_LEN, blake2b};

fn discovery_hash(parts: &[&[u8]]) -> [u8; 32] {
    blake2b(b"ZakuraIwDiscTag1", parts)
}

/// The length of a tag, which ends each payload.
pub const TAG_LEN: usize = 32;
#[cfg(feature = "hybrid-delivery")]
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
#[cfg(feature = "hybrid-delivery")]
pub fn tag(payload: &OpaquePayload) -> Tag {
    split(payload).1
}

#[cfg(feature = "hybrid-delivery")]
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

/// The tag of a first payment from raw 43-byte Ironwood address bytes and 1,568-byte ML-KEM key.
pub fn first_tag_from_raw(genesis: &[u8; 32], ironwood_raw: &[u8; 43], ek: &[u8; EK_LEN]) -> Tag {
    discovery_hash(&[
        b"zcash/ironwood/discovery/v1/first-contact\0",
        genesis,
        ironwood_raw,
        &key_digest(genesis, ek),
    ])
}

/// The tag of a first payment to `to`, which anyone who has the address can compute.
#[cfg(feature = "hybrid-kem")]
pub fn first_tag(genesis: &[u8; 32], to: &PQHybridIronwood) -> Tag {
    first_tag_from_raw(
        genesis,
        &to.ironwood().to_raw_address_bytes(),
        to.encapsulation_key(),
    )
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hybrid_tags_feature_compiles_and_matches_frozen_vectors() {
        let v: serde_json::Value =
            serde_json::from_str(include_str!("../hybrid-delivery-vectors.json")).unwrap();
        let d32 = |s: &str| -> [u8; 32] { hex::decode(s).unwrap().try_into().unwrap() };
        let genesis = d32(v["genesis_hash"].as_str().unwrap());

        assert_eq!(
            channel_secret(&d32(v["output"]["note_key"].as_str().unwrap())),
            d32(v["output"]["channel_secret"].as_str().unwrap())
        );
        for (seq, key) in [(Sequence::Change, "change"), (Sequence::Channel, "channel")] {
            for case in v["tags"][key].as_array().unwrap() {
                let secret = d32(case["secret"].as_str().unwrap());
                let cmx = d32(case["cmx"].as_str().unwrap());
                let counter = case["counter"].as_u64().unwrap();
                let expected = d32(case["tag"].as_str().unwrap());
                let actual = seq.tag(&genesis, &secret, counter, &cmx);
                assert_eq!(actual, expected);
                assert_eq!(lookup(&actual), seq.lookup(&genesis, &secret, counter));
            }
        }
        let ek = [0x11; EK_LEN];
        let kd = key_digest(&genesis, &ek);
        assert_eq!(
            first_tag_from_raw(&genesis, &[0x22; 43], &ek),
            discovery_hash(&[
                b"zcash/ironwood/discovery/v1/first-contact\0",
                &genesis,
                &[0x22; 43],
                &kd,
            ])
        );
    }
}
