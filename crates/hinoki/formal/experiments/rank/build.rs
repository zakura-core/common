//! Copy the Hinoki sources this experiment needs into OUT_DIR, verbatim,
//! and append one child module to three of the copies so that the
//! experiment can reach private items. The repository sources are not
//! modified.
use std::{env, fs, path::Path};

fn copy(src: &Path, dst: &Path, rel: &str, append: &str) {
    let from = src.join(rel);
    println!("cargo:rerun-if-changed={}", from.display());
    let mut text = fs::read_to_string(&from).unwrap();
    text.push_str(append);
    let to = dst.join(rel);
    fs::create_dir_all(to.parent().unwrap()).unwrap();
    fs::write(to, text).unwrap();
}

fn main() {
    let here = env::var("CARGO_MANIFEST_DIR").unwrap();
    let here = Path::new(&here);
    let src = here.join("../../../src").canonicalize().unwrap();
    let out = env::var("OUT_DIR").unwrap();
    let dst = Path::new(&out).join("h");
    let child = |name: &str, file: &str| {
        let path = here.join("src").join(file);
        println!("cargo:rerun-if-changed={}", path.display());
        format!("\n#[path = {:?}]\npub(crate) mod {name};\n", path.display().to_string())
    };
    for rel in [
        "binary_field.rs",
        "suite.rs",
        "multicore.rs",
        "transcript/mod.rs",
        "transcript/blake2s_avx2.rs",
        "transcript/blake2s_neon.rs",
    ] {
        copy(&src, &dst, rel, "");
    }
    copy(&src, &dst, "pcs/commitment.rs", &child("exp_access", "commitment_access.rs"));
    copy(&src, &dst, "pcs/beep/compact_mask.rs", &child("exp_access", "mask_access.rs"));
    copy(&src, &dst, "pcs/beep/mod.rs", &child("rank_experiment", "experiment.rs"));
    fs::write(dst.join("pcs/mod.rs"), "pub(crate) mod beep;\npub(crate) mod commitment;\n").unwrap();
    fs::write(
        dst.join("root.rs"),
        "extern crate alloc;\n\
         mod binary_field;\nmod multicore;\nmod pcs;\nmod suite;\nmod transcript;\n\
         mod lowmem { pub(crate) fn active() -> bool { false } }\n\
         use std::sync::LazyLock;\n",
    )
    .unwrap();
}
