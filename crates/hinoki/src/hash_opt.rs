//! Select batched BLAKE2s operations at build time.

pub(crate) const fn enabled() -> bool {
    cfg!(feature = "experimental-hash")
}
