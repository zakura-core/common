#![allow(dead_code)]

extern crate alloc;

#[path = "../crates/hinoki/src/binary_field.rs"]
mod binary_field;

use binary_field::F128;
use std::{hint::black_box, time::Instant};

fn main() {
    assert!(std::arch::is_x86_feature_detected!("pclmulqdq"));
    assert!(!cfg!(target_feature = "pclmulqdq"));

    const COUNT: usize = 1 << 16;
    const REPEATS: usize = 64;
    let a: Vec<_> = (0..COUNT)
        .map(|i| {
            F128::from_bits(
                (i as u128 + 13).wrapping_mul(0x9021_fca9_31f5_c701_8db7_2440_5136_fef9),
            )
        })
        .collect();
    let b: Vec<_> = (0..COUNT)
        .map(|i| {
            F128::from_bits(
                (i as u128 + 29).wrapping_mul(0x5412_0bad_8b05_7902_f543_9d51_bb6e_5dab),
            )
        })
        .collect();

    fn batch(a: &[F128], b: &[F128]) -> F128 {
        a.iter()
            .zip(b)
            .fold(F128::ZERO, |sum, (&a, &b)| sum + a * b)
    }

    let checksum = batch(&a, &b);
    let start = Instant::now();
    for _ in 0..REPEATS {
        black_box(batch(black_box(&a), black_box(&b)));
    }
    let ns = start.elapsed().as_secs_f64() * 1e9 / (COUNT * REPEATS) as f64;
    println!("{ns:.3},{:032x}", checksum.bits());
}
