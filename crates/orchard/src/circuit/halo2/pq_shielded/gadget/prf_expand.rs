//! `PRF^expand` over the BLAKE2b chip.
//!
//! `PRF^expand_key(t) = BLAKE2b-512("Zcash_ExpandSeed", key || t)`, as defined in
//! [Zcash Protocol Spec § 5.4.2: Pseudo Random Functions][concreteprfs]. This module
//! holds the Zcash side of the derivations that the circuit constrains: the
//! personalization and the domain separators. The hash lives in the BLAKE2b gadget.
//!
//! [concreteprfs]: https://zips.z.cash/protocol/protocol.pdf#concreteprfs

use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::{Blake2bHasher, CheckedNibble, DIGEST_WORDS, NIBBLES_PER_BYTE},
    reduction::CheckedWord,
};
use crate::backend::halo2_proofs::plonk::Error;

use crate::{hardware_wallet::KEY_BYTES, note::PRF_EXPAND_PERSONALIZATION};

/// Byte length of a PRF input with just its key and domain separator.
pub(in crate::pq_shielded) const KEY_PREIMAGE_BYTES: usize = KEY_BYTES + 1;

// The domain separators of the `PRF^expand` calls that the circuit constrains.
//
// `zcash_spec::PrfExpand` keeps its domain separators private, so that every domain is
// defined in one place. The circuit lays out the preimages itself and needs the bytes,
// so it restates the ones it uses here and nowhere else. The tests check each of them
// against the crate's own derivations, which go through `PrfExpand`.

/// The domain of `PrfExpand::ORCHARD_RCM`.
pub(crate) const RCM_DOMAIN: u8 = 0x05;
/// The domain of `PrfExpand::ORCHARD_ASK`.
pub(crate) const ASK_DOMAIN: u8 = 0x06;
/// The domain of `PrfExpand::ORCHARD_NK`.
pub(crate) const NK_DOMAIN: u8 = 0x07;
/// The domain of `PrfExpand::ORCHARD_RIVK`.
pub(crate) const LEGACY_RIVK_DOMAIN: u8 = 0x08;
/// The domain of `PrfExpand::PSI`.
pub(crate) const PSI_DOMAIN: u8 = 0x09;
/// The domain of `PrfExpand::ORCHARD_RIVK_INTERNAL`.
pub(crate) const INTERNAL_RIVK_DOMAIN: u8 = 0x83;

/// `PRF^expand_key(domain || inputs)`, over the nibbles of `key` and of each input.
/// Returns the digest as eight 64-bit words.
pub(crate) fn prf_expand(
    hasher: &mut Blake2bHasher<'_, '_>,
    key: &[CheckedNibble],
    domain: u8,
    inputs: &[&[CheckedNibble]],
) -> Result<[CheckedWord; DIGEST_WORDS], Error> {
    // Every key that the circuit expands is 32 bytes: `sk`, `rseed` or a `rivk`.
    assert_eq!(key.len(), KEY_BYTES * NIBBLES_PER_BYTE);
    let mut message = key.to_vec();
    message.extend_from_slice(&hasher.constant_byte(domain));
    for input in inputs {
        message.extend_from_slice(input);
    }
    hasher.hash(PRF_EXPAND_PERSONALIZATION, &message)
}
