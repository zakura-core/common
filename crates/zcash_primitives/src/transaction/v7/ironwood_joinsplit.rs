//! Historical variant-one records remain identifiable by envelope digest only.
use super::{BundleData, BundleId};
use orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;
const RECORD_LEN: usize = 32 * 3 + 580 + 80;
pub(super) fn valid_effect_length(effect: &BundleData) -> bool {
    match effect.bundle {
        BundleId::SAPLING_RECOVERY | BundleId::ORCHARD_RECOVERY => effect.data.len() == 96,
        BundleId::IRONWOOD_JOINSPLIT => Layout::parse(&effect.data).is_some(),
        _ => false,
    }
}
/// The count frames both arrays. Check it before slicing untrusted effects.
pub(super) struct Layout<'a> {
    pub(super) header: &'a [u8],
    pub(super) records: &'a [[u8; RECORD_LEN]],
    pub(super) payloads: &'a [[u8; OPAQUE_PAYLOAD_LEN]],
}

impl<'a> Layout<'a> {
    pub(super) fn parse(data: &'a [u8]) -> Option<Self> {
        let n = usize::from(*data.first()?);
        if !matches!(n, 2 | 5) || data.len() != 33 + n * (RECORD_LEN + OPAQUE_PAYLOAD_LEN) {
            return None;
        }
        let (header, body) = data.split_at(33);
        let (records, payloads) = body.split_at(n * RECORD_LEN);
        Some(Self {
            header,
            records: records.as_chunks().0,
            payloads: payloads.as_chunks().0,
        })
    }
}
