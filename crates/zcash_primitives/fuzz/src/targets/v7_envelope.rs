//! `v7_envelope`: fuzz `Envelope::read`, canonical round-trip `write`/`read`,
//! `txid`, `auth_digest`, `value_pool_delta`, and `recovery_bundles`.

use zcash_primitives::transaction::v7::{BundleType, Envelope};

const FIXTURES: &[&[u8]] = &[
    include_bytes!("../../../src/transaction/v7/tests/signed/ironwood-joinsplit-2x2.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/ironwood-joinsplit-5x5.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/sapling-recovery.bin"),
    include_bytes!("../../../src/transaction/v7/tests/signed/orchard-recovery.bin"),
    include_bytes!("../../../src/transaction/v7/tests/nu8/ironwood.bin"),
    include_bytes!("../../../src/transaction/v7/tests/nu8/mixed.bin"),
    include_bytes!("../../../src/transaction/v7/tests/nu8/coinbase.bin"),
    include_bytes!("../../../src/transaction/v7/tests/nu8/v7.bin"),
];

/// Apply compact edit-script mutations to a valid v7 wire buffer so libFuzzer
/// reaches deep into the delta/effect/auth maps past the 8-byte v7 header.
pub(crate) fn apply_edits(buf: &mut Vec<u8>, script: &[u8]) {
    let mut i = 0;
    while i < script.len() && !buf.is_empty() {
        let op = script[i] % 5;
        i += 1;
        match op {
            // Single-byte XOR flip
            0 if i + 3 <= script.len() => {
                let pos = u16::from_le_bytes([script[i], script[i + 1]]) as usize % buf.len();
                let mask = script[i + 2].max(1);
                buf[pos] ^= mask;
                i += 3;
            }
            // Overwrite short slice (1..=16 bytes)
            1 if i + 3 <= script.len() => {
                let pos = u16::from_le_bytes([script[i], script[i + 1]]) as usize % buf.len();
                let len = 1 + (script[i + 2] as usize % 16);
                i += 3;
                for k in 0..len {
                    if i >= script.len() || pos + k >= buf.len() {
                        break;
                    }
                    buf[pos + k] = script[i];
                    i += 1;
                }
            }
            // Truncate tail (1..=64 bytes)
            2 if i < script.len() => {
                let drop = 1 + (script[i] as usize % 64);
                let new_len = buf.len().saturating_sub(drop);
                buf.truncate(new_len);
                i += 1;
            }
            // Append bytes (1..=16 bytes)
            3 if i < script.len() => {
                let add = 1 + (script[i] as usize % 16);
                i += 1;
                let end = (i + add).min(script.len());
                buf.extend_from_slice(&script[i..end]);
                i = end;
            }
            // Flip a bit in header / map counts (first 64 bytes) or payload tail
            4 if i + 2 <= script.len() => {
                let len = buf.len();
                let target_head = script[i] & 1 == 0;
                let offset = usize::from(script[i + 1]);
                let pos = if target_head {
                    offset % len.min(64)
                } else {
                    len.saturating_sub(1 + offset % len.min(256))
                };
                buf[pos] ^= 1 << (offset % 8);
                i += 2;
            }
            _ => break,
        }
    }
}

fn check_envelope(raw: &[u8]) {
    let mut reader = raw;
    let Ok(envelope) = Envelope::read(&mut reader) else {
        return;
    };

    // Re-encoding must succeed and decode back to the exact same envelope.
    let mut encoded = Vec::with_capacity(raw.len());
    envelope
        .write(&mut encoded)
        .expect("decoded Envelope::write must succeed");

    let consumed = &raw[..raw.len() - reader.len()];
    assert_eq!(encoded, consumed, "Envelope round-trip bytes mismatch");

    let mut rereader = encoded.as_slice();
    let reparsed = Envelope::read(&mut rereader).expect("re-encoded Envelope::read must succeed");
    assert!(rereader.is_empty(), "trailing bytes after re-read");
    assert_eq!(reparsed, envelope, "Envelope round-trip value mismatch");

    // Digest and accessor calls must never panic on any structurally valid envelope.
    let _ = envelope.is_coinbase();
    let _ = envelope.value_pool_delta(BundleType::TRANSPARENT);
    let _ = envelope.value_pool_delta(BundleType::SAPLING);
    let _ = envelope.value_pool_delta(BundleType::ORCHARD);
    let _ = envelope.value_pool_delta(BundleType::IRONWOOD);
    let _ = envelope.value_pool_delta(BundleType::FEE);
    let _ = envelope.txid(|_| None);
    let _ = envelope.auth_digest(|_| None);
    let _ = envelope.effect_bundles();
    let _ = envelope.auth_bundles();
}

pub fn run(data: &[u8]) {
    let (&selector, rest) = data.split_first().unwrap_or((&0, &[]));
    if selector & 1 == 0 {
        check_envelope(rest);
    } else {
        let fixture = FIXTURES[usize::from(selector >> 1) % FIXTURES.len()];
        let mut mutated = fixture.to_vec();
        apply_edits(&mut mutated, rest);
        check_envelope(&mutated);
    }
}
