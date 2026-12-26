//! Select batched BLAKE2s operations at build time.

pub(crate) const fn enabled() -> bool {
    cfg!(feature = "experimental-hash")
}

/// Whether the build target supports the little-endian AArch64 hash kernel.
pub(crate) const NEON_ENABLED: bool = cfg!(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
));
