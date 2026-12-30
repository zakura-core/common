//! Time the compact wire format through the wallet delivery API.
use super::{decode_compact, encode_compact};
use crate::hybrid::{
    HybridViewingKey,
    delivery::{Candidate, encrypt, tags},
};
use alloc::vec::Vec;
use libcrux_ml_kem::mlkem1024;
use orchard::{
    Note,
    keys::{DiversifierIndex, FullViewingKey, OutgoingViewingKey, Scope, SpendingKey},
    note::{NoteVersion, RandomSeed, Rho},
    value::NoteValue,
};
use rand::{RngExt, SeedableRng};
use rand_chacha::ChaCha12Rng;
use std::{hint::black_box, println, time::Instant};

const ROUNDS: u64 = 3;
const WARMUP: usize = 8;
const SENDS_PER_ROUND: usize = 400;
const MISSES_PER_ROUND: usize = 50;
const WINDOWS: [usize; 3] = [10, 50, 100];

#[derive(Default)]
struct Samples {
    encode: Vec<u64>,
    send: Vec<u64>,
    hit: Vec<u64>,
    decode: Vec<u64>,
    misses: [Vec<u64>; WINDOWS.len()],
}

impl Samples {
    fn report(&mut self) {
        println!("Compact  samples  median_us  p95_us  mean_us");
        let row = |name: &str, values: &mut [u64]| {
            values.sort_unstable();
            let n = values.len();
            let median = (values[(n - 1) / 2] + values[n / 2]) as f64 / 2000.;
            let p95 = values[(95 * n).div_ceil(100) - 1] as f64 / 1000.;
            let mean = values.iter().sum::<u64>() as f64 / n as f64 / 1000.;
            println!("{name} {n} {median:.2} {p95:.2} {mean:.2}");
        };
        row("encode_attempt", &mut self.encode);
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
    let keys = (0..=*WINDOWS.iter().max().unwrap() as u32)
        .map(|i| recipient.derive((Scope::External, DiversifierIndex::from(i))))
        .collect::<Vec<_>>();
    let (to, kem) = &keys[0];
    let ovk = OutgoingViewingKey::from([13; 32]);
    let tag = tags::first_tag(&[4; 32], to);
    let rho = Rho::from_bytes(&[1; 32]).unwrap();
    let mut samples = Samples::default();
    for round in 0..ROUNDS {
        let mut rng = ChaCha12Rng::seed_from_u64(5000 + round);
        // Time one raw call separately. Keep the measurement RNG independent of delivery retries.
        let mut inputs = ChaCha12Rng::seed_from_u64(6000 + round);
        let mut encoder = ChaCha12Rng::seed_from_u64(7000 + round);
        for i in 0..WARMUP + SENDS_PER_ROUND {
            let (ct, _) =
                mlkem1024::encapsulate(&(*to.encapsulation_key()).into(), inputs.random());
            let raw = black_box(ct.as_slice());
            let start = Instant::now();
            let _ = black_box(encode_compact(raw, &mut encoder));
            if i >= WARMUP {
                samples.encode.push(start.elapsed().as_nanos() as u64);
            }

            let seed = RandomSeed::from_bytes(rng.random(), &rho).unwrap();
            let note = Note::from_parts(
                *to.ironwood(),
                NoteValue::from_raw(123),
                rho,
                seed,
                NoteVersion::V3,
            )
            .unwrap();
            let start = Instant::now();
            let (out, payload, nk) =
                black_box(encrypt(&note, &[3; 512], to, &ovk, tag, &mut rng).unwrap());
            let send = start.elapsed();
            let start = Instant::now();
            let candidate = Candidate::new(&out, rho, &payload);
            assert_eq!(candidate.tag(), tag);
            let read = black_box(candidate.receive(&ivk, kem, to.ironwood()));
            let hit = start.elapsed();
            assert_eq!(read, Some((note, [3; 512], nk)));
            let b = tags::split(&payload).0;
            let start = Instant::now();
            black_box(decode_compact(black_box(b)));
            let decode = start.elapsed();
            if i >= WARMUP {
                samples.send.push(send.as_nanos() as u64);
                samples.hit.push(hit.as_nanos() as u64);
                samples.decode.push(decode.as_nanos() as u64);
            }
            if i < WARMUP + MISSES_PER_ROUND {
                for (n, times) in WINDOWS.into_iter().zip(&mut samples.misses) {
                    let start = Instant::now();
                    let candidate = Candidate::new(&out, rho, &payload);
                    let found = keys[1..=n]
                        .iter()
                        .find_map(|(a, k)| candidate.receive(&ivk, k, a.ironwood()));
                    let miss = start.elapsed();
                    assert!(found.is_none());
                    if i >= WARMUP {
                        times.push(miss.as_nanos() as u64);
                    }
                }
            }
        }
    }
    samples.report();
}
