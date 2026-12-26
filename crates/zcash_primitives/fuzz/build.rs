fn main() {
    // Apple's libFuzzer looks up this optional callback with dlsym. Retain it even when
    // no linked object references it, so the coordinator can initialize its workers.
    if std::env::var("CARGO_CFG_TARGET_VENDOR").as_deref() == Ok("apple") {
        for target in ["pq_script", "pq_spend", "pq_address", "pq_wallet"] {
            println!("cargo::rustc-link-arg-bin={target}=-Wl,-u,_LLVMFuzzerInitialize");
        }
    }
}
