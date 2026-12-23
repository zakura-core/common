//! Identical timing boundaries for host and device. Index zero warms up the key.
use orchard::circuit::RecoveryBenchmarkFixture;
use std::{fs, io::Write, path::Path, time::Instant};

fn measure(dir: &Path, samples: usize, workers: usize, verify: bool) {
    #[cfg(multicore)]
    assert_eq!(rayon::current_num_threads(), workers);
    #[cfg(not(multicore))]
    assert_eq!(workers, 1);

    let fixture = RecoveryBenchmarkFixture::build();
    let name = if verify { "verify.csv" } else { "prove.csv" };
    let mut csv = fs::File::create_new(dir.join(name)).unwrap();
    writeln!(csv, "index,ms,bytes,packed_words").unwrap();
    for index in 0..=samples {
        let path = dir.join(format!("{index}.proof"));
        let (elapsed, bytes) = if verify {
            let data = fs::read(path).unwrap();
            let start = Instant::now();
            let accepted = fixture.decode_and_verify(&data);
            let elapsed = start.elapsed();
            assert!(accepted, "proof {index} failed verification");
            (elapsed, data.len())
        } else {
            let start = Instant::now();
            let proof = fixture.prove().unwrap();
            let elapsed = start.elapsed();
            let data = proof.to_bytes();
            fs::write(path, &data).unwrap();
            (elapsed, data.len())
        };
        writeln!(
            csv,
            "{index},{:.4},{bytes},{}",
            elapsed.as_secs_f64() * 1000.0,
            fixture.packed_words()
        )
        .unwrap();
    }
}

#[cfg(not(target_os = "ios"))]
fn main() {
    let mut args = std::env::args().skip(1);
    let verify = match args.next().as_deref() {
        Some("verify") => true,
        Some("prove") => false,
        _ => panic!("expected verify or prove"),
    };
    let dir = args.next().unwrap();
    let samples = args.next().unwrap().parse().unwrap();
    let workers = args.next().unwrap().parse().unwrap();
    measure(Path::new(&dir), samples, workers, verify);
}

#[cfg(target_os = "ios")]
#[no_mangle]
extern "C" fn prove_recovery(path: *const std::ffi::c_char, samples: usize, workers: usize) {
    // SAFETY: The app keeps the NSString alive for this synchronous call.
    let dir = unsafe { std::ffi::CStr::from_ptr(path) }.to_str().unwrap();
    measure(Path::new(dir), samples, workers, false);
}
