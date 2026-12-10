//! `pq_address`: Unified Addresses that carry a PQ receiver, and lookup strings.
//!
//! The harness builds an address from items, then breaks one encoding step at a time (item
//! order and lengths, CompactSize encodings, HRP padding, Bech32m padding bits, case, a
//! character) and compares, against the reference in `reference/address.rs`:
//!
//! - `pq_lookup::parse`: same verdict; on accept, the same receiver, and a canonical string
//!   equal to the reference's encoding of that receiver;
//! - `pq_lookup::encode` and `UnifiedAddress::from_pq_transparent_receiver(..).encode`: the
//!   reference's canonical string, for every receiver, known scheme or not;
//! - the general decoder `unified::Address::decode` on every Revision 2 string: same
//!   verdict; on accept, the same network and PQ receiver, and re-encoding gives back the
//!   lowercase input, so no address has two spellings;
//! - `UnifiedAddress::decode` (the wallet's decoder) on every string the general decoder
//!   accepts: the same PQ receiver, and the same round trip.

use zcash_address::unified::{self, Container, Encoding, PqReceiver, PqScheme, Uitem, pq_lookup};
use zcash_keys::address::UnifiedAddress;
use zcash_protocol::consensus::{Network as Params, NetworkType};

use crate::input::Input;
use crate::reference::address::{self as ra, Item, Kind, Network, PQ_TYPECODE};
use crate::soak::Stats;

pub static STATS: Stats = Stats::new(
    "pq_address",
    [
        "cases",
        "both_accept",
        "both_reject",
        "general_compared",
        "round_trip_checked",
        "wallet_compared",
        "encode_compared",
    ],
);

fn network_type(n: Network) -> NetworkType {
    match n {
        Network::Main => NetworkType::Main,
        Network::Test => NetworkType::Test,
        Network::Regtest => NetworkType::Regtest,
    }
}

fn params(n: Network) -> Option<Params> {
    match n {
        Network::Main => Some(Params::MainNetwork),
        Network::Test => Some(Params::TestNetwork),
        Network::Regtest => None,
    }
}

fn network(input: &mut Input<'_>) -> Network {
    [Network::Main, Network::Test, Network::Regtest][input.below(3)]
}

/// A typecode for an added item, from every class ZIP 316 and ZIP 273 treat differently.
fn typecode(input: &mut Input<'_>) -> u64 {
    match input.below(12) {
        0 => 0x00,
        1 => 0x01,
        2 => 0x02,
        3 => 0x03,
        4 => PQ_TYPECODE,
        5 => 0x05 + input.below(0xbb) as u64, // unknown data
        6 => 0xc3 + input.below(0x1d) as u64, // unknown metadata, may be ignored
        7 => 0xe0,                            // expiry height
        8 => 0xe1,                            // expiry time
        9 => 0xe2 + input.below(0x1b) as u64, // unknown MUST-understand
        10 => 0xfd + input.below(0xfffa - 0xfd) as u64, // unassigned
        _ => 0xfffa + input.below(6) as u64,  // experimental
    }
}

fn item_len(typecode: u64) -> usize {
    match typecode {
        0x00 | 0x01 => 20,
        0x02 | 0x03 => 43,
        PQ_TYPECODE => ra::PQ_RECEIVER_BYTES,
        0xe0 => 4,
        0xe1 => 8,
        _ => 0,
    }
}

/// The reference's canonical spelling of a Revision 2 address: lowercase, zero padding
/// bits, and the prefix its items imply.
fn canonical_spelling(s: &str) -> Option<String> {
    let (network, _, items) = ra::decode_r2(s).ok()?;
    let transparent = items
        .iter()
        .any(|i| matches!(i.0, 0x00 | 0x01 | PQ_TYPECODE));
    let kind = if transparent { Kind::Tu } else { Kind::Zu };
    ra::encode_raw(ra::hrp(network, kind), &ra::raw_items(&items), 0, false)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let net = network(&mut input);
    let asked = if input.one_in(6) {
        network(&mut input)
    } else {
        net
    };
    let mut receiver = [0u8; ra::PQ_RECEIVER_BYTES];
    receiver[0] = if input.one_in(5) { input.u8() } else { 1 };
    receiver[1..].copy_from_slice(&input.array::<32>());

    // The canonical string of the receiver, three ways.
    let canonical = ra::lookup_string(net, &receiver);
    let pq = PqReceiver::new(
        PqScheme::from_byte(receiver[0]),
        receiver[1..].try_into().expect("32 bytes"),
    );
    let produced = pq_lookup::encode(network_type(net), pq);
    if produced != canonical {
        panic!("encode: production {produced}, reference {canonical}");
    }
    if let Some(p) = params(net) {
        let wallet = UnifiedAddress::from_pq_transparent_receiver(
            PqScheme::from_byte(receiver[0]),
            receiver[1..].try_into().expect("32 bytes"),
            None,
            None,
        )
        .encode(&p);
        if wallet != canonical {
            panic!("wallet encode: production {wallet}, reference {canonical}");
        }
    }
    STATS.bump(6);

    // Items, then their edits.
    let mut items: Vec<Item> = vec![(PQ_TYPECODE, receiver.to_vec())];
    for _ in 0..input.below(4) {
        let t = typecode(&mut input);
        let len = if input.one_in(8) {
            input.below(50)
        } else if item_len(t) == 0 {
            input.below(12)
        } else {
            item_len(t)
        };
        items.push((t, input.bytes(len)));
    }
    if input.one_in(10) {
        items.remove(0);
    }
    if input.one_in(10) {
        // Toward the lookup string's length limit.
        let t = 0xc3 + input.below(0x1d) as u64;
        let len = input.length_near(&[100, 110]);
        items.push((t, input.bytes(len)));
    }
    if !input.one_in(8) {
        items.sort_by_key(|i| i.0);
    }
    if input.one_in(12) && !items.is_empty() {
        let dup = items[input.below(items.len())].clone();
        items.push(dup);
        items.sort_by_key(|i| i.0);
    }
    if input.one_in(12) && !items.is_empty() {
        let at = input.below(items.len());
        items[at].1.pop();
    }
    let mut raw = ra::raw_items(&items);
    let mut edits = Vec::new();
    if input.one_in(10) && !raw.is_empty() {
        // A non-canonical CompactSize for the first typecode.
        let t = items[0].0;
        if t < 0xfd {
            raw.splice(0..1, [0xfd, t as u8, 0]);
            edits.push("non-canonical typecode");
        }
    }
    if input.one_in(12) {
        raw.push(input.u8());
        edits.push("trailing byte");
    }
    let kind = match input.below(10) {
        0 => Kind::Zu,
        1 => Kind::R0,
        _ => Kind::Tu,
    };
    let hrp = ra::hrp(net, kind);
    let mut padded = raw.clone();
    let mut padding = [0u8; 16];
    padding[..hrp.len()].copy_from_slice(hrp.as_bytes());
    if input.one_in(12) {
        padding[input.below(16)] ^= 1 << input.below(8);
        edits.push("HRP padding");
    }
    padded.extend_from_slice(&padding);
    let Some(jumbled) = ra::f4jumble(&padded) else {
        return;
    };
    let pad_bits = if input.one_in(8) { input.u8() } else { 0 };
    let extra_group = input.one_in(12);
    let mut s = ra::bech32m(hrp, &ra::to_groups(&jumbled, pad_bits, extra_group));
    match input.below(16) {
        0 => s = s.to_ascii_uppercase(),
        1 => {
            let at = input.below(s.len());
            s.replace_range(at..=at, &s[at..=at].to_ascii_uppercase());
        }
        2 => {
            let at = input.below(s.len());
            let c = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l1B "[input.below(35)];
            s.replace_range(at..=at, &char::from(c).to_string());
        }
        _ => {}
    }

    let dump = |why: &str| {
        format!(
            "{why}\nstring {s}\nnetwork {net:?} asked {asked:?} kind {kind:?}\nitems {:?}\nraw {}\nedits {edits:?} pad_bits {pad_bits:#x} extra_group {extra_group}",
            items
                .iter()
                .map(|(t, d)| (format!("{t:#x}"), hex(d)))
                .collect::<Vec<_>>(),
            hex(&raw),
        )
    };

    // Lookup strings.
    let reference = ra::parse_lookup(&s, asked);
    let production = pq_lookup::parse(&s, network_type(asked));
    match (&reference, &production) {
        (Ok(r), Ok(p)) => {
            STATS.bump(1);
            if p.receiver().as_bytes() != r {
                panic!(
                    "{}",
                    dump("lookup: production and reference name different receivers")
                );
            }
            let expected = ra::lookup_string(asked, r);
            if p.canonical() != expected {
                panic!(
                    "{}",
                    dump(&format!(
                        "lookup canonical: production {}, reference {expected}",
                        p.canonical()
                    ))
                );
            }
        }
        (Err(_), Err(_)) => STATS.bump(2),
        _ => panic!(
            "{}",
            dump(&format!(
                "lookup verdict: reference {reference:?}, production {production:?}"
            ))
        ),
    }

    // The general decoder, on Revision 2 strings.
    // Revision 0 prefixes all start with `u`, and Revision 0 keeps older case and padding
    // rules that the reference does not model.
    let reference =
        ra::decode_r2(&s).and_then(|(n, k, items)| ra::validate(k, &items).map(|_| (n, items)));
    let is_r2 = !s.to_ascii_lowercase().starts_with('u');
    let production = unified::Address::decode(&s);
    if is_r2 {
        STATS.bump(3);
        match (&reference, &production) {
            (Ok((n, r_items)), Ok((pn, _, addr))) => {
                if network_type(*n) != *pn {
                    panic!("{}", dump("general decode: networks differ"));
                }
                let r_pq = r_items
                    .iter()
                    .find(|i| i.0 == PQ_TYPECODE)
                    .map(|i| i.1.clone());
                let p_pq = addr.items_as_parsed().iter().find_map(|i| match i {
                    Uitem::Data(unified::Receiver::PqTransparent(r)) => Some(r.as_bytes().to_vec()),
                    _ => None,
                });
                if r_pq != p_pq {
                    panic!("{}", dump("general decode: PQ receivers differ"));
                }
            }
            (Err(_), Err(_)) => {}
            _ => panic!(
                "{}",
                dump(&format!(
                    "general verdict: reference {reference:?}, production {production:?}"
                ))
            ),
        }
    }
    if let Ok((pn, unified::Revision::R2, addr)) = &production {
        // One spelling per address: re-encoding gives back the input, up to case and up to
        // the Revision 2 prefix. ZIP 316 names `tu` for an address with a transparent item
        // and `zu` for one without, so the expected string uses the prefix the items imply.
        STATS.bump(4);
        let again = addr.encode(pn);
        let expected = canonical_spelling(&s);
        if Some(&again) != expected.as_ref() {
            panic!(
                "{}",
                dump(&format!(
                    "round trip: re-encoded as {again}, expected {expected:?}"
                ))
            );
        }
        let p_pq = addr.items_as_parsed().iter().find_map(|i| match i {
            Uitem::Data(unified::Receiver::PqTransparent(r)) => Some(*r),
            _ => None,
        });
        let wallet_params = match pn {
            NetworkType::Main => Some(Params::MainNetwork),
            NetworkType::Test => Some(Params::TestNetwork),
            NetworkType::Regtest => None,
        };
        if let Some(p) = wallet_params {
            STATS.bump(5);
            match UnifiedAddress::decode(&p, &s) {
                Err(e) => panic!("{}", dump(&format!("wallet decoder refused: {e:?}"))),
                Ok(ua) => {
                    let w_pq = ua
                        .pq_transparent()
                        .map(|(scheme, c)| PqReceiver::new(scheme, *c));
                    if w_pq != p_pq {
                        panic!("{}", dump("wallet decoder: PQ receiver differs"));
                    }
                    let again = ua
                        .encode_revision(&p, unified::Revision::R2)
                        .expect("every address has a Revision 2 encoding");
                    if Some(&again) != expected.as_ref() {
                        panic!(
                            "{}",
                            dump(&format!("wallet round trip: re-encoded as {again}"))
                        );
                    }
                }
            }
        }
    }

    STATS.case_done();
}
