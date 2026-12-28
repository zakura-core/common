use std::{env, fs, path::Path};
fn main() {
    println!("cargo:rerun-if-env-changed=HYB_SRC");
    println!("cargo:rerun-if-env-changed=HYB_KIND");
    println!("cargo::rustc-check-cfg=cfg(hyb_c)");
    if env::var("HYB_KIND").as_deref() == Ok("c") { println!("cargo:rustc-cfg=hyb_c"); }
    let here = env::var("CARGO_MANIFEST_DIR").unwrap();
    let here = Path::new(&here);
    let src = Path::new(&env::var("HYB_SRC").unwrap()).canonicalize().unwrap();
    let out = env::var("OUT_DIR").unwrap();
    let dst = Path::new(&out).join("h");
    for rel in ["binary_field.rs","suite.rs","multicore.rs","transcript/mod.rs","transcript/blake2s_avx2.rs","transcript/blake2s_neon.rs","pcs/commitment.rs","pcs/beep/compact_mask.rs","pcs/beep/mod.rs"] {
        let from = src.join(rel);
        println!("cargo:rerun-if-changed={}", from.display());
        let mut text = fs::read_to_string(&from).unwrap();
        if rel == "pcs/beep/mod.rs" {
            let p = here.join("src/exp.rs");
            println!("cargo:rerun-if-changed={}", p.display());
            text.push_str(&format!("\n#[path = {:?}]\npub(crate) mod exp;\n", p.display().to_string()));
        }
        let to = dst.join(rel);
        fs::create_dir_all(to.parent().unwrap()).unwrap();
        fs::write(to, text).unwrap();
    }
    fs::write(dst.join("pcs/mod.rs"), "pub(crate) mod beep;\npub(crate) mod commitment;\n").unwrap();
    fs::write(dst.join("root.rs"), "extern crate alloc;\nmod binary_field;\nmod multicore;\nmod pcs;\nmod suite;\nmod transcript;\nmod lowmem { pub(crate) fn active() -> bool { std::env::var_os(\"HYB_LOWMEM\").is_some() } }\nuse std::sync::LazyLock;\n").unwrap();
}
