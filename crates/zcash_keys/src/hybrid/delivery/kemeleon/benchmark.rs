//! Experimental variable-time codecs for comparing the two Kemeleon formats.
//! Run the ignored test in release mode. See crates/zcash_keys/KEMELEON.md.
use super::super::{Candidate, encryption::encrypt_with, tags};
use super::{
    BLOCK_LEN, DU, DV, ENCODED_LEN, N, Q, RAW_LEN, bits, compress, pack, sample_preimage, unpack,
};
use crate::hybrid::HybridViewingKey;
use alloc::vec::Vec;
use libcrux_ml_kem::mlkem1024;
use num_bigint::BigUint;
use orchard::{
    Note,
    keys::{DiversifierIndex, FullViewingKey, OutgoingViewingKey, Scope, SpendingKey},
    note::{NoteVersion, RandomSeed, Rho},
    value::NoteValue,
};
use rand::{CryptoRng, RngExt, SeedableRng};
use rand_chacha::ChaCha12Rng;
use std::{hint::black_box, println, time::Instant};

mod radix;

const FIRST: usize = 4 * N * DU as usize / 8;
const VECTOR: usize = 1498;
const COMPACT: usize = VECTOR + RAW_LEN - FIRST;

#[derive(Clone, Copy, Debug)]
enum Format {
    Standard,
    Compact,
}

impl Format {
    fn decode(self, b: &[u8; ENCODED_LEN]) -> [u8; RAW_LEN] {
        radix::decode(b, self)
    }

    // Sections 4.3 and 5.1 of draft-irtf-cfrg-kemeleon-02.
    // None requires a fresh encapsulation, including a new shared secret.
    fn attempt(self, ct: &[u8; RAW_LEN], rng: &mut impl CryptoRng) -> Option<Vec<u8>> {
        let sample = |i: usize, rng: &mut _| {
            let d = bits(i);
            unpack(d, &ct[i * N * DU as usize / 8..])
                .into_iter()
                .map(|y| sample_preimage(d, y, rng))
                .collect::<Vec<_>>()
        };
        match self {
            Self::Standard => {
                let mut result = Vec::with_capacity(ENCODED_LEN);
                for i in 0..5 {
                    let residues = sample(i, rng);
                    loop {
                        let m = rng.random::<u128>() >> 51;
                        if let Some(block) = radix::encode(&residues, BLOCK_LEN, m) {
                            result.extend(block);
                            break;
                        }
                    }
                }
                Some(result)
            }
            Self::Compact => {
                let residues: Vec<_> = (0..4).flat_map(|i| sample(i, rng)).collect();
                let mut b = radix::encode(&residues, VECTOR, 0)?;
                // Keep 11,981 bits, then randomize the three unused bits.
                if b[0] >= 32 {
                    return None;
                }
                b[0] |= rng.random::<u8>() & 224;
                for y in unpack(DV, &ct[FIRST..]) {
                    if y == 0 && rng.random_range(0..Q.div_ceil(1 << DV)) == 0 {
                        return None;
                    }
                }
                b.extend_from_slice(&ct[FIRST..]);
                assert_eq!(b.len(), COMPACT);
                // The existing note API hashes a fixed-length payload, including this padding.
                b.resize(ENCODED_LEN, 0);
                Some(b)
            }
        }
    }
}

// Independent exact-integer reference for the compact radix conversion.
fn reference(bytes: &[u8; ENCODED_LEN]) -> Vec<u8> {
    let mut b = bytes[..VECTOR].to_vec();
    b[0] &= 31;
    let mut x = BigUint::from_bytes_be(&b);
    let mut out = Vec::new();
    for _ in 0..4 {
        let digits: Vec<_> = (0..N)
            .map(|_| {
                let r = u32::try_from(&x % Q).unwrap();
                x /= Q;
                compress(DU, r)
            })
            .collect();
        out.extend(pack(DU, &digits));
    }
    out.extend_from_slice(&bytes[VECTOR..COMPACT]);
    out
}

#[test]
fn compare_codecs() {
    let mut rng = ChaCha12Rng::seed_from_u64(937);
    let mut b = [0; ENCODED_LEN];
    for i in 0..32 {
        rng.fill(&mut b[..]);
        if i < 2 {
            b.fill(if i == 0 { 0 } else { 255 });
        }
        let raw = super::decode(&b);
        assert_eq!(Format::Standard.decode(&b), raw);
        assert_eq!(Format::Compact.decode(&b).as_slice(), reference(&b));
        let mut other = rng.clone();
        assert_eq!(
            Format::Standard.attempt(&raw, &mut other).unwrap(),
            super::encode(&raw, &mut rng)
        );
        if let Some(encoded) = Format::Compact.attempt(&raw, &mut rng) {
            assert_eq!(reference(&encoded.try_into().unwrap()), raw);
        }
    }
}

#[test]
fn compact_carry_boundaries() {
    // Exercise each split just below, at and above a base-Q carry.
    for n in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1023] {
        let power = BigUint::from(Q).pow(n);
        for x in [&power - 1u8, power.clone(), &power + 1u8] {
            let bytes = x.to_bytes_be();
            let mut b = [0; ENCODED_LEN];
            b[VECTOR - bytes.len()..VECTOR].copy_from_slice(&bytes);
            assert_eq!(Format::Compact.decode(&b).as_slice(), reference(&b));
        }
    }
}

#[derive(Default)]
struct Samples {
    attempts: u64,
    send: Vec<u64>,
    hit: Vec<u64>,
    decode: Vec<u64>,
    misses: [Vec<u64>; 3],
}
const WINDOWS: [usize; 3] = [10, 50, 100];
const WARMUP: usize = 8;

impl Samples {
    fn report(&mut self, format: Format) {
        println!("{format:?}  samples  median_us  p95_us  mean_us");
        let total = self.attempts;
        println!("{} attempts for {} sends", total, self.send.len());
        let row = |name: &str, values: &mut [u64]| {
            values.sort_unstable();
            let n = values.len();
            let median = (values[n / 2 - 1] + values[n / 2]) as f64 / 2000.;
            let p95 = values[(95 * n).div_ceil(100) - 1] as f64 / 1000.;
            let mean = values.iter().sum::<u64>() as f64 / n as f64 / 1000.;
            println!("{name} {n} {median:.2} {p95:.2} {mean:.2}");
        };
        row("send", &mut self.send);
        row("hit", &mut self.hit);
        row("decode", &mut self.decode);
        for (n, values) in WINDOWS.into_iter().zip(&mut self.misses) {
            row(&alloc::format!("miss_{n}"), values);
        }
    }
}

#[test]
#[ignore = "manual release benchmark"]
fn compare_delivery() {
    let recipient = HybridViewingKey::new(FullViewingKey::from(
        &SpendingKey::from_bytes([7; 32]).unwrap(),
    ));
    let ivk = recipient.prepare(Scope::External);
    let keys = (0..=100u32)
        .map(|i| recipient.derive((Scope::External, DiversifierIndex::from(i))))
        .collect::<Vec<_>>();
    let (to, kem) = &keys[0];
    let ovk = OutgoingViewingKey::from([13; 32]);
    let tag = tags::first_tag(&[4; 32], to);
    let rho = Rho::from_bytes(&[1; 32]).unwrap();
    let mut cases = [
        (Format::Standard, Samples::default()),
        (Format::Compact, Samples::default()),
    ];
    for round in 0..4 {
        cases.reverse();
        for (format, samples) in &mut cases {
            let mut rng = ChaCha12Rng::seed_from_u64(5000 + round);
            for i in 0..WARMUP + 300 {
                let seed = RandomSeed::from_bytes(rng.random(), &rho).unwrap();
                let note = Note::from_parts(
                    *to.ironwood(),
                    NoteValue::from_raw(123),
                    rho,
                    seed,
                    NoteVersion::V3,
                )
                .unwrap();
                let mut attempts = 0;
                let start = Instant::now();
                let (out, payload, nk) = black_box(
                    encrypt_with(&note, &[3; 512], to, &ovk, tag, || {
                        loop {
                            attempts += 1;
                            let (ct, ss) = mlkem1024::encapsulate(
                                &(*to.encapsulation_key()).into(),
                                rng.random(),
                            );
                            if let Some(b) = format.attempt(ct.as_slice(), &mut rng) {
                                break (b, ss);
                            }
                        }
                    })
                    .unwrap(),
                );
                let send = start.elapsed();
                let start = Instant::now();
                let candidate = Candidate::new(&out, rho, &payload);
                assert_eq!(candidate.tag(), tag);
                let read = black_box(
                    candidate.receive_with(&ivk, kem, to.ironwood(), |b| format.decode(b)),
                );
                let hit = start.elapsed();
                assert_eq!(read, Some((note, [3; 512], nk)));
                let b = tags::split(&payload).0;
                let start = Instant::now();
                black_box(format.decode(black_box(b)));
                let decode = start.elapsed();
                if i >= WARMUP {
                    samples.send.push(send.as_nanos() as u64);
                    samples.hit.push(hit.as_nanos() as u64);
                    samples.decode.push(decode.as_nanos() as u64);
                    samples.attempts += attempts;
                }
                if i < WARMUP + 40 {
                    for (n, times) in WINDOWS.into_iter().zip(&mut samples.misses) {
                        let start = Instant::now();
                        let candidate = Candidate::new(&out, rho, &payload);
                        let found = keys[1..=n].iter().find_map(|(a, k)| {
                            candidate.receive_with(&ivk, k, a.ironwood(), |b| format.decode(b))
                        });
                        let miss = start.elapsed();
                        assert!(found.is_none());
                        if i >= WARMUP {
                            times.push(miss.as_nanos() as u64);
                        }
                    }
                }
            }
        }
    }
    for (format, samples) in &mut cases {
        samples.report(*format);
    }
}
