//! The standalone post-quantum (PQ) transparent address: a string that names one PQ receiver.
//!
//! This encoding is provisional. No ZIP defines it yet, and this module is the only place in
//! this crate that does. Zakura and [ztreamer#402](https://github.com/zcashlabs/ztreamer/pull/402)
//! produce the same strings.
//!
//! A PQ transparent address is Bech32m ([BIP 350]), like a [ZIP 320] TEX address. Its data
//! part is:
//!
//! 1. the output format byte, as one 5-bit word;
//! 2. the scheme byte, as one 5-bit word;
//! 3. the 32-byte commitment, regrouped from 8-bit bytes into 52 5-bit words, with 4 zero
//!    padding bits at the end;
//! 4. the 6-word Bech32m checksum.
//!
//! So a PQ transparent address has 60 characters after its `1` separator. A parser rejects
//! non-zero padding bits, a `(format, scheme)` pair that names no [`PqScheme`], a string of
//! mixed case, and a string longer than 90 characters, the BIP 350 limit.
//!
//! The human-readable part names the network:
//!
//! | Network | Human-readable part |
//! | ------- | ------------------- |
//! | Mainnet | `tpq`               |
//! | Testnet | `tpqtest`           |
//! | Regtest | `tpqregtest`        |
//!
//! [BIP 350]: https://github.com/bitcoin/bips/blob/master/bip-0350.mediawiki
//! [ZIP 320]: https://zips.z.cash/zip-0320

use alloc::string::String;
use alloc::vec::Vec;

use bech32::{Bech32m, ByteIterExt, Fe32, Fe32IterExt, Hrp, primitives::decode::CheckedHrpstring};
use zcash_protocol::consensus::NetworkType;
use zcash_protocol::constants::{mainnet, regtest, testnet};

use super::unified::PqScheme;

/// The length of the commitment a standalone PQ transparent address carries.
const COMMITMENT_BYTES: usize = 32;

/// The number of 5-bit words that hold a commitment: 256 bits and 4 padding bits.
const COMMITMENT_WORDS: usize = (COMMITMENT_BYTES * 8).div_ceil(5);

/// The number of padding bits at the end of the last commitment word.
const PADDING_BITS: usize = COMMITMENT_WORDS * 5 - COMMITMENT_BYTES * 8;

/// The number of 5-bit words in the data part, without the checksum: the format word, the
/// scheme word, then the commitment words.
const DATA_WORDS: usize = 2 + COMMITMENT_WORDS;

/// The maximum length of a Bech32m string, from BIP 350.
///
/// The `bech32` crate accepts Bech32m strings of up to 1023 characters, so the parser checks
/// this limit itself.
const MAX_LENGTH: usize = 90;

/// Returns the network whose standalone PQ transparent addresses have the human-readable part
/// `hrp`, in either case.
pub(crate) fn network(hrp: &Hrp) -> Option<NetworkType> {
    // `Hrp` equality ignores case.
    [
        (mainnet::HRP_PQ_TRANSPARENT_ADDRESS, NetworkType::Main),
        (testnet::HRP_PQ_TRANSPARENT_ADDRESS, NetworkType::Test),
        (regtest::HRP_PQ_TRANSPARENT_ADDRESS, NetworkType::Regtest),
    ]
    .into_iter()
    .find(|(prefix, _)| Hrp::parse_unchecked(prefix) == *hrp)
    .map(|(_, net)| net)
}

/// Decodes the data part of `parsed`, the checked Bech32m form of `encoded`.
///
/// Returns `None` if `encoded` is too long, the data part has the wrong length, the padding bits
/// are not zero, or the format and scheme words name no [`PqScheme`].
pub(crate) fn decode(
    encoded: &str,
    parsed: &CheckedHrpstring<'_>,
) -> Option<(PqScheme, [u8; COMMITMENT_BYTES])> {
    if encoded.len() > MAX_LENGTH {
        return None;
    }

    let words: Vec<Fe32> = parsed.fe32_iter::<core::iter::Empty<u8>>().collect();
    let [format, scheme, commitment_words @ ..]: [Fe32; DATA_WORDS] = words.try_into().ok()?;

    if commitment_words[COMMITMENT_WORDS - 1].to_u8() & ((1 << PADDING_BITS) - 1) != 0 {
        return None;
    }

    let scheme = PqScheme::from_header(format.to_u8(), scheme.to_u8())?;

    let commitment = commitment_words
        .into_iter()
        .fes_to_bytes()
        .collect::<Vec<u8>>()
        .try_into()
        .expect("52 words hold exactly 32 bytes");

    Some((scheme, commitment))
}

/// Encodes `scheme` and `commitment` as a standalone PQ transparent address with the
/// human-readable part `hrp`.
pub(crate) fn encode(hrp: &str, scheme: PqScheme, commitment: &[u8; COMMITMENT_BYTES]) -> String {
    let hrp = Hrp::parse_unchecked(hrp);
    let header = [scheme.format(), scheme.scheme()].map(|word| {
        Fe32::try_from(word).expect("every defined format and scheme fits in a 5-bit word")
    });

    header
        .into_iter()
        .chain(commitment.iter().copied().bytes_to_fes())
        .with_checksum::<Bech32m>(&hrp)
        .chars()
        .collect()
}
