//! Unified Addresses with a PQ receiver, from ZIP 316 Revision 2 and ZIP 273's "Unified
//! Address receiver" section, and lookup strings, the stricter rule that names one key.
//!
//! The encoder works from items to string in the spec's steps (raw items, HRP padding,
//! F4Jumble, Bech32m) and exposes each step, so the harness can break one at a time: a
//! non-canonical CompactSize, wrong padding, non-zero Bech32m padding bits, an extra 5-bit
//! group, mixed case.
//!
//! The Regtest prefixes are not in ZIP 316; they follow the Testnet pattern with `regtest`
//! in place of `test`, as Zcash's other Regtest prefixes do.

use crate::planted::{self, Plant};

/// ZIP 273: the PQ receiver's typecode and data length.
pub const PQ_TYPECODE: u64 = 0x04;
pub const PQ_RECEIVER_BYTES: usize = 33;
/// The longest lookup string a server decodes: a rule of the lookup string, not of ZIP 316.
pub const LOOKUP_MAX_LENGTH: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Network {
    Main,
    Test,
    Regtest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Revision 0, `u`.
    R0,
    /// Revision 2 shielded-only, `zu`.
    Zu,
    /// Revision 2 transparent-including, `tu`.
    Tu,
}

pub fn hrp(network: Network, kind: Kind) -> &'static str {
    match (kind, network) {
        (Kind::R0, Network::Main) => "u",
        (Kind::R0, Network::Test) => "utest",
        (Kind::R0, Network::Regtest) => "uregtest",
        (Kind::Zu, Network::Main) => "zu",
        (Kind::Zu, Network::Test) => "zutest",
        (Kind::Zu, Network::Regtest) => "zuregtest",
        (Kind::Tu, Network::Main) => "tu",
        (Kind::Tu, Network::Test) => "tutest",
        (Kind::Tu, Network::Regtest) => "turegtest",
    }
}

fn parse_hrp(s: &str) -> Option<(Network, Kind)> {
    [Network::Main, Network::Test, Network::Regtest]
        .into_iter()
        .flat_map(|n| [Kind::R0, Kind::Zu, Kind::Tu].map(|k| (n, k)))
        .find(|(n, k)| hrp(*n, *k) == s)
}

// --- Bech32m (BIP 173 and BIP 350), with no length limit, as ZIP 316 requires ---

const CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
const BECH32M_CONST: u32 = 0x2bc8_30a3;

fn polymod(values: impl Iterator<Item = u8>) -> u32 {
    const GEN: [u32; 5] = [
        0x3b6a_57b2,
        0x2650_8e6d,
        0x1ea1_19fa,
        0x3d42_33dd,
        0x2a14_62b3,
    ];
    let mut chk: u32 = 1;
    for v in values {
        let top = chk >> 25;
        chk = ((chk & 0x01ff_ffff) << 5) ^ u32::from(v);
        for (i, g) in GEN.iter().enumerate() {
            if (top >> i) & 1 == 1 {
                chk ^= g;
            }
        }
    }
    chk
}

fn hrp_expand(hrp: &str) -> Vec<u8> {
    let b = hrp.as_bytes();
    b.iter()
        .map(|c| c >> 5)
        .chain([0])
        .chain(b.iter().map(|c| c & 31))
        .collect()
}

/// Splits bytes into 5-bit groups; the last group's padding bits are `pad_bits` (zero in a
/// valid string), and `extra_group` appends a further zero group, which BIP 350 forbids.
pub fn to_groups(bytes: &[u8], pad_bits: u8, extra_group: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let (mut acc, mut bits) = (0u32, 0u32);
    for b in bytes {
        acc = (acc << 8) | u32::from(*b);
        bits += 8;
        while bits >= 5 {
            bits -= 5;
            out.push(((acc >> bits) & 31) as u8);
        }
    }
    if bits > 0 {
        let pad = 5 - bits;
        out.push((((acc << pad) & 31) as u8) | (pad_bits & ((1 << pad) - 1)));
    }
    if extra_group {
        out.push(0);
    }
    out
}

/// Bech32m-encodes 5-bit groups under `hrp`.
pub fn bech32m(hrp: &str, groups: &[u8]) -> String {
    let mut values = hrp_expand(hrp);
    values.extend_from_slice(groups);
    values.extend_from_slice(&[0; 6]);
    let pm = polymod(values.into_iter()) ^ BECH32M_CONST;
    let mut s = String::from(hrp);
    s.push('1');
    for g in groups
        .iter()
        .copied()
        .chain((0..6).map(|i| ((pm >> (5 * (5 - i))) & 31) as u8))
    {
        s.push(char::from(CHARSET[usize::from(g)]));
    }
    s
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    TooLong,
    MixedCase,
    NotBech32m,
    UnknownPrefix,
    WrongNetwork,
    NotRevision2,
    Padding,
    Jumble,
    HrpPadding,
    Items(&'static str),
    NotSinglePq,
}

/// Decodes a Bech32m string: its lowercase HRP and its bytes. `lax_padding` skips the BIP 350
/// padding-bit rule, which Revision 0 strings do not follow.
fn decode_bech32m(s: &str) -> Result<(String, Vec<u8>, bool), Reject> {
    let upper = s.bytes().any(|c| c.is_ascii_uppercase());
    let lower = s.bytes().any(|c| c.is_ascii_lowercase());
    if upper && lower {
        return Err(Reject::MixedCase);
    }
    if s.bytes().any(|c| !(33..=126).contains(&c)) {
        return Err(Reject::NotBech32m);
    }
    let s = s.to_ascii_lowercase();
    let at = s.rfind('1').ok_or(Reject::NotBech32m)?;
    let (hrp, data) = (&s[..at], &s[at + 1..]);
    if hrp.is_empty() || data.len() < 6 {
        return Err(Reject::NotBech32m);
    }
    let groups: Vec<u8> = data
        .bytes()
        .map(|c| CHARSET.iter().position(|x| *x == c).map(|p| p as u8))
        .collect::<Option<_>>()
        .ok_or(Reject::NotBech32m)?;
    if polymod(hrp_expand(hrp).into_iter().chain(groups.iter().copied())) != BECH32M_CONST {
        return Err(Reject::NotBech32m);
    }
    let groups = &groups[..groups.len() - 6];
    let (mut acc, mut bits) = (0u32, 0u32);
    let mut bytes = Vec::new();
    for g in groups {
        acc = ((acc << 5) | u32::from(*g)) & 0xfff;
        bits += 5;
        if bits >= 8 {
            bits -= 8;
            bytes.push((acc >> bits) as u8);
        }
    }
    let padding_ok = bits < 5 && acc & ((1 << bits) - 1) == 0;
    Ok((hrp.to_string(), bytes, padding_ok))
}

// --- F4Jumble (ZIP 316, "Jumbling") ---

const L_H: usize = 64;

fn h(i: u8, u: &[u8], len: usize) -> Vec<u8> {
    let mut personal = *b"UA_F4Jumble_H\0\0\0";
    personal[13] = i;
    blake2b_simd::Params::new()
        .hash_length(len)
        .personal(&personal)
        .hash(u)
        .as_bytes()
        .to_vec()
}

fn g(i: u8, u: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..len.div_ceil(L_H) {
        let mut personal = *b"UA_F4Jumble_G\0\0\0";
        personal[13] = i;
        personal[14..].copy_from_slice(&(j as u16).to_le_bytes());
        out.extend_from_slice(
            blake2b_simd::Params::new()
                .hash_length(64)
                .personal(&personal)
                .hash(u)
                .as_bytes(),
        );
    }
    out.truncate(len);
    out
}

fn xor(a: &mut [u8], b: &[u8]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
}

fn jumble_lengths(m: usize) -> Option<(usize, usize)> {
    if !(38..=(65536 + 1) * L_H).contains(&m) {
        return None;
    }
    let l = L_H.min(m / 2);
    Some((l, m - l))
}

pub fn f4jumble(m: &[u8]) -> Option<Vec<u8>> {
    let (l, r) = jumble_lengths(m.len())?;
    let (mut a, mut b) = (m[..l].to_vec(), m[l..].to_vec());
    xor(&mut b, &g(0, &a, r)); // x
    xor(&mut a, &h(0, &b, l)); // y
    xor(&mut b, &g(1, &a, r)); // d
    xor(&mut a, &h(1, &b, l)); // c
    Some([a, b].concat())
}

pub fn f4jumble_inv(m: &[u8]) -> Option<Vec<u8>> {
    let (l, r) = jumble_lengths(m.len())?;
    let (mut c, mut d) = (m[..l].to_vec(), m[l..].to_vec());
    xor(&mut c, &h(1, &d, l)); // y
    xor(&mut d, &g(1, &c, r)); // x
    xor(&mut c, &h(0, &d, l)); // a
    xor(&mut d, &g(0, &c, r)); // b
    Some([c, d].concat())
}

// --- Raw items ---

/// Bitcoin's CompactSize, shortest form.
pub fn compact_size(n: u64) -> Vec<u8> {
    match n {
        0..=0xfc => vec![n as u8],
        0xfd..=0xffff => [&[0xfd][..], &(n as u16).to_le_bytes()].concat(),
        0x1_0000..=0xffff_ffff => [&[0xfe][..], &(n as u32).to_le_bytes()].concat(),
        _ => [&[0xff][..], &n.to_le_bytes()].concat(),
    }
}

fn read_compact_size(raw: &[u8]) -> Option<(u64, &[u8])> {
    let (&first, rest) = raw.split_first()?;
    let (n, rest, min) = match first {
        0xfd => (
            u64::from(u16::from_le_bytes(rest.get(..2)?.try_into().ok()?)),
            &rest[2..],
            0xfd,
        ),
        0xfe => (
            u64::from(u32::from_le_bytes(rest.get(..4)?.try_into().ok()?)),
            &rest[4..],
            0x1_0000,
        ),
        0xff => (
            u64::from_le_bytes(rest.get(..8)?.try_into().ok()?),
            &rest[8..],
            0x1_0000_0000,
        ),
        b => return Some((u64::from(b), rest)),
    };
    // Bitcoin's reader refuses a CompactSize that has a shorter encoding.
    (n >= min).then_some((n, rest))
}

/// One parsed item: its typecode and data.
pub type Item = (u64, Vec<u8>);

fn parse_items(mut raw: &[u8]) -> Result<Vec<Item>, Reject> {
    let mut items = Vec::new();
    while !raw.is_empty() {
        let (typecode, rest) = read_compact_size(raw).ok_or(Reject::Items("typecode"))?;
        let (len, rest) = read_compact_size(rest).ok_or(Reject::Items("length"))?;
        if typecode > 0x200_0000 || len > 0x200_0000 {
            return Err(Reject::Items("field over 0x2000000"));
        }
        let data = rest.get(..len as usize).ok_or(Reject::Items("truncated"))?;
        items.push((typecode, data.to_vec()));
        raw = &rest[len as usize..];
    }
    Ok(items)
}

fn is_metadata(typecode: u64) -> bool {
    (0xc0..=0xfc).contains(&typecode)
}

/// Checks a Revision 2 address's items. Typecodes 0xC0 to 0xC2 are viewing-key metadata;
/// the harness never puts them in an address, because ZIP 316 does not say whether an
/// address consumer recognises them.
fn check_items(kind: Kind, items: &[Item]) -> Result<(), Reject> {
    let typecodes: Vec<u64> = items.iter().map(|i| i.0).collect();
    if typecodes.windows(2).any(|w| w[0] >= w[1]) {
        return Err(Reject::Items("not in strictly ascending typecode order"));
    }
    for (typecode, data) in items {
        let expected = match typecode {
            0x00 | 0x01 => Some(20),
            0x02 | 0x03 => Some(43),
            0x04 => Some(PQ_RECEIVER_BYTES),
            0xe0 => Some(4),
            0xe1 => Some(8),
            _ => None,
        };
        if expected.is_some_and(|n| n != data.len()) {
            return Err(Reject::Items("item of the wrong length"));
        }
        if (0xe2..=0xfc).contains(typecode) {
            return Err(Reject::Items("unknown MUST-understand metadata"));
        }
    }
    let has = |t: u64| typecodes.contains(&t);
    if !typecodes.iter().any(|t| !is_metadata(*t)) {
        return Err(Reject::Items("no data item"));
    }
    if has(0x00) && has(0x01) {
        return Err(Reject::Items("both P2PKH and P2SH"));
    }
    // ZIP 316 ties the prefix to the items: `zu` holds no transparent item and `tu` holds
    // at least one (the `tu` half is the rule proposed in zcash/zips#1541). ZIP 273: the
    // PQ receiver is a transparent item, and it may not stand beside P2PKH, P2SH or
    // Sapling. A consumer cannot tell whether a data item of a typecode it does not
    // recognise is transparent, so it rejects a `tu` address only when it recognises
    // every data item and none is transparent; with such an item either prefix stands.
    let transparent = has(0x00) || has(0x01) || has(PQ_TYPECODE);
    let all_data_recognised = typecodes
        .iter()
        .all(|t| is_metadata(*t) || (0x00..=0x04).contains(t));
    if kind == Kind::Zu && transparent {
        return Err(Reject::Items("transparent item in a zu address"));
    }
    if kind == Kind::Tu && !transparent && all_data_recognised {
        return Err(Reject::Items(
            "only recognised shielded items in a tu address",
        ));
    }
    if has(PQ_TYPECODE) && (has(0x00) || has(0x01) || has(0x02)) {
        return Err(Reject::Items("PQ receiver beside P2PKH, P2SH or Sapling"));
    }
    Ok(())
}

/// Encodes items as a Revision 2 address: raw items, padding, F4Jumble, Bech32m.
pub fn encode_raw(hrp: &str, raw: &[u8], pad_bits: u8, extra_group: bool) -> Option<String> {
    let mut padded = raw.to_vec();
    let mut padding = [0u8; 16];
    padding[..hrp.len()].copy_from_slice(hrp.as_bytes());
    padded.extend_from_slice(&padding);
    let jumbled = f4jumble(&padded)?;
    Some(bech32m(hrp, &to_groups(&jumbled, pad_bits, extra_group)))
}

pub fn raw_items(items: &[Item]) -> Vec<u8> {
    items
        .iter()
        .flat_map(|(t, d)| [compact_size(*t), compact_size(d.len() as u64), d.clone()].concat())
        .collect()
}

/// The canonical lookup string for a PQ receiver.
pub fn lookup_string(network: Network, receiver: &[u8; PQ_RECEIVER_BYTES]) -> String {
    let raw = raw_items(&[(PQ_TYPECODE, receiver.to_vec())]);
    encode_raw(hrp(network, Kind::Tu), &raw, 0, false).expect("in the F4Jumble range")
}

/// Decodes a Revision 2 address: its network, kind and items. Revision 0 strings are
/// refused, since they follow older case and padding rules.
pub fn decode_r2(s: &str) -> Result<(Network, Kind, Vec<Item>), Reject> {
    let (hrp_s, bytes, padding_ok) = decode_bech32m(s)?;
    let (network, kind) = parse_hrp(&hrp_s).ok_or(Reject::UnknownPrefix)?;
    if kind == Kind::R0 {
        return Err(Reject::NotRevision2);
    }
    if !padding_ok && !planted::is(Plant::AddressLaxPadding) {
        return Err(Reject::Padding);
    }
    decode_body(&hrp_s, &bytes).map(|items| (network, kind, items))
}

fn decode_body(hrp_s: &str, bytes: &[u8]) -> Result<Vec<Item>, Reject> {
    let padded = f4jumble_inv(bytes).ok_or(Reject::Jumble)?;
    let mut padding = [0u8; 16];
    padding[..hrp_s.len()].copy_from_slice(hrp_s.as_bytes());
    let raw = padded
        .strip_suffix(&padding[..])
        .ok_or(Reject::HrpPadding)?;
    parse_items(raw)
}

/// Checks a decoded Revision 2 address.
pub fn validate(kind: Kind, items: &[Item]) -> Result<(), Reject> {
    check_items(kind, items)
}

/// Parses a lookup string for `network`: the receiver it names.
pub fn parse_lookup(s: &str, network: Network) -> Result<[u8; PQ_RECEIVER_BYTES], Reject> {
    if s.len() > LOOKUP_MAX_LENGTH {
        return Err(Reject::TooLong);
    }
    let (hrp_s, bytes, padding_ok) = decode_bech32m(s)?;
    let (found, kind) = parse_hrp(&hrp_s).ok_or(Reject::UnknownPrefix)?;
    if found != network && !planted::is(Plant::AddressAnyNetwork) {
        return Err(Reject::WrongNetwork);
    }
    if kind == Kind::R0 {
        return Err(Reject::NotRevision2);
    }
    if !padding_ok && !planted::is(Plant::AddressLaxPadding) {
        return Err(Reject::Padding);
    }
    let items = decode_body(&hrp_s, &bytes)?;
    check_items(kind, &items)?;
    let data: Vec<&Item> = items.iter().filter(|(t, _)| !is_metadata(*t)).collect();
    match data.as_slice() {
        [(PQ_TYPECODE, d)] => Ok(d.as_slice().try_into().expect("checked length")),
        _ => Err(Reject::NotSinglePq),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The lookup vectors that Common's own tests read, written by another independent
    /// encoder: this reference must agree with every one.
    #[test]
    fn agrees_with_the_shared_lookup_vectors() {
        let json: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../zcash_address/src/kind/unified/pq_ua_lookup_vectors.json"
        ))
        .unwrap();
        for case in json["cases"].as_array().unwrap() {
            let name = case["name"].as_str().unwrap();
            let address = case["address"].as_str().unwrap();
            let network = match case["network"].as_str().unwrap() {
                "main" => Network::Main,
                "test" => Network::Test,
                _ => Network::Regtest,
            };
            if !address.to_ascii_lowercase().starts_with('u') {
                // `ua_valid` means valid as an address of the case's network.
                let valid = decode_r2(address)
                    .and_then(|(n, k, items)| validate(k, &items).map(|_| n == network))
                    .unwrap_or(false);
                assert_eq!(
                    valid,
                    case["ua_valid"].as_bool().unwrap(),
                    "{name}: {valid:?}"
                );
            }
            let lookup = parse_lookup(address, network);
            assert_eq!(
                lookup.is_ok(),
                case["lookup_eligible"].as_bool().unwrap(),
                "{name}: {lookup:?}"
            );
            if let Ok(receiver) = lookup {
                assert_eq!(
                    u64::from(receiver[0]),
                    case["scheme"].as_u64().unwrap(),
                    "{name}"
                );
                let commitment: String = receiver[1..].iter().map(|b| format!("{b:02x}")).collect();
                assert_eq!(
                    commitment,
                    case["commitment_hex"].as_str().unwrap(),
                    "{name}"
                );
                assert_eq!(
                    lookup_string(network, &receiver),
                    case["canonical"].as_str().unwrap(),
                    "{name}"
                );
            }
        }
    }
}
