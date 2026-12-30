// Generate the fixed Kemeleon tables on the host, including for no_std targets.
#[cfg(feature = "hybrid-delivery")]
fn main() -> std::io::Result<()> {
    use num_bigint::BigUint;
    use std::{env, fs::File, io::Write, path::PathBuf};

    println!("cargo:rerun-if-changed=build.rs");
    let mut file = File::create(PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("radix.rs"))?;
    let q = BigUint::from(3329u32);
    writeln!(file, "static SPLITS: [Split; 8] = [")?;
    for i in 0..8 {
        let power = q.pow(4 << i);
        let bits = (power.bits() + 12).next_multiple_of(64);
        let quarter = (BigUint::from(1u8) << (bits - 2)) / &power;
        writeln!(
            file,
            "Split {{ power: &{:?}, quarter: &{:?} }},",
            power.to_u64_digits(),
            quarter.to_u64_digits()
        )?;
    }
    writeln!(file, "];")?;

    // Round 2^(input bits + fractional precision) / Q^n upward.
    for (n, words) in [(256, 48 + 47), (1024, 188 + 188)] {
        let den = q.pow(n);
        let numerator = BigUint::from(1u8) << (64usize * words);
        let reciprocal = (numerator + &den - 1u8) / den;
        writeln!(
            file,
            "static RECIP{n}: &[u64] = &{:?};",
            reciprocal.to_u64_digits()
        )?;
    }
    Ok(())
}

#[cfg(not(feature = "hybrid-delivery"))]
fn main() {}
