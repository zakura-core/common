use orchard::circuit::RecoveryBenchmarkFixture;
use std::{hint::black_box, time::Instant};

fn main() {
    let fixture = RecoveryBenchmarkFixture::<2>::build();
    assert_eq!(fixture.packed_words(), 65536);
    let warm = fixture.prove().unwrap().to_bytes();
    assert!(fixture.decode_and_verify(&warm));

    for _ in 0..4 {
        let start = Instant::now();
        let proof = black_box(fixture.prove().unwrap());
        println!("{:.3}", start.elapsed().as_secs_f64() * 1e3);
        assert!(fixture.decode_and_verify(&proof.to_bytes()));
    }
}
