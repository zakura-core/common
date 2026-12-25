//! Select batched BLAKE2s operations at build time.

pub(crate) const fn enabled() -> bool {
    cfg!(feature = "experimental-hash")
}

pub(crate) const fn neon_enabled() -> bool {
    cfg!(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))
}
