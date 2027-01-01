use std::env;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");

    // The target's resolved features describe the release binary's CPU
    // baseline, including when Cargo is cross-compiling.
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let little_endian = env::var("CARGO_CFG_TARGET_ENDIAN").as_deref() == Ok("little");
    let features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    let has = |feature| features.split(',').any(|enabled| enabled == feature);
    let std = cfg!(feature = "std");
    let aarch64_neon = arch == "aarch64" && little_endian && has("neon");
    let x86_64 = arch == "x86_64";
    let x86_avx2 = x86_64 && has("avx2");

    for (name, enabled) in [
        ("hinoki_aarch64_neon", aarch64_neon),
        ("hinoki_aarch64_pmull", aarch64_neon && has("aes")),
        ("hinoki_x86_pclmul", x86_64 && has("pclmulqdq")),
        ("hinoki_x86_avx2", x86_avx2 && std),
        // The legacy Merkle opt-in permits runtime AVX2 detection.
        (
            "hinoki_x86_hash_batches",
            x86_64 && std && (x86_avx2 || cfg!(feature = "merkle-batches")),
        ),
        ("hinoki_arm_firmware", arch == "arm" && !std),
    ] {
        println!("cargo:rustc-check-cfg=cfg({name})");
        if enabled && !cfg!(feature = "portable") {
            println!("cargo:rustc-cfg={name}");
        }
    }
}
