use std::env;

const X86_64_ASM_CFG: &str = "pasta_curves_x86_64_asm";
const AARCH64_ASM_CFG: &str = "pasta_curves_aarch64_asm";
const AVX2_CFG: &str = "pasta_curves_avx2";
const X86_64_PREFETCH_CFG: &str = "pasta_curves_x86_64_prefetch";
const REQUIRED_X86_64_FEATURES: [&str; 2] = ["adx", "bmi2"];

fn main() {
    println!("cargo:rustc-check-cfg=cfg({X86_64_ASM_CFG})");
    println!("cargo:rustc-check-cfg=cfg({AARCH64_ASM_CFG})");
    println!("cargo:rustc-check-cfg=cfg({AVX2_CFG})");
    println!("cargo:rustc-check-cfg=cfg({X86_64_PREFETCH_CFG})");
    println!("cargo:rerun-if-changed=src/asm/pasta_mul-armv8.S");

    // Cargo unifies features across dependents. The portable override
    // disables every specialized Pasta CPU backend, including forced ones.
    if cfg!(feature = "portable") {
        return;
    }

    let x86_64_asm = use_x86_64_asm();
    if x86_64_asm {
        println!("cargo:rustc-cfg={X86_64_ASM_CFG}");
    }
    // The AVX2 batch square root runs when the target enables AVX2, or when
    // the `x86_64-asm` feature forces the backend: that feature's contract is
    // that the CPU supports the backend, and every Intel and AMD CPU with BMI2
    // and ADX also implements AVX2. Automatic selection from ADX and BMI2
    // alone does not enable it, so a target that leaves out (or explicitly
    // disables) AVX2 never runs AVX2 code.
    let forced_x86_64_asm = x86_64_asm && cfg!(feature = "x86_64-asm");
    if is_x86_64() && (target_has_feature("avx2") || forced_x86_64_asm) {
        println!("cargo:rustc-cfg={AVX2_CFG}");
    }
    // Keep prepared-table prefetch within the measured x86 CPU profile.
    // The target must guarantee AVX-512 register support for this profile.
    if forced_x86_64_asm
        && ["avx512f", "avx512ifma", "avx512vl"]
            .into_iter()
            .all(target_has_feature)
    {
        println!("cargo:rustc-cfg={X86_64_PREFETCH_CFG}");
    }

    #[cfg(feature = "aarch64-asm")]
    build_aarch64_asm();
}

fn is_x86_64() -> bool {
    env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64")
        && env::var("CARGO_CFG_TARGET_POINTER_WIDTH").as_deref() == Ok("64")
}

fn target_has_feature(feature: &str) -> bool {
    env::var("CARGO_CFG_TARGET_FEATURE")
        .unwrap_or_default()
        .split(',')
        .any(|f| f == feature)
}

fn use_x86_64_asm() -> bool {
    if !is_x86_64() {
        return false;
    }

    if cfg!(feature = "x86_64-asm") {
        return true;
    }

    // Use the compiler's resolved target features, not the build CPU. Equal
    // HOST and TARGET triples do not imply an implicit native target.
    let target_features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    has_required_x86_64_features(&target_features)
}

fn has_required_x86_64_features(target_features: &str) -> bool {
    REQUIRED_X86_64_FEATURES.iter().all(|required| {
        target_features
            .split(',')
            .any(|feature| feature == *required)
    })
}

#[cfg(feature = "aarch64-asm")]
fn build_aarch64_asm() {
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let target_endian = env::var("CARGO_CFG_TARGET_ENDIAN").unwrap();
    let target_family = env::var("CARGO_CFG_TARGET_FAMILY").ok();
    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    let target_pointer_width = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").unwrap();
    let target_is_unix = target_family
        .as_deref()
        .is_some_and(|families| families.split(',').any(|family| family == "unix"));

    if target_arch == "aarch64"
        && target_endian == "little"
        && (target_is_unix || target_os == "none")
        && target_pointer_width == "64"
    {
        cc::Build::new()
            .file("src/asm/pasta_mul-armv8.S")
            .compile("pasta_curves_aarch64");
        println!("cargo:rustc-cfg={AARCH64_ASM_CFG}");
    }
}
