//! The input encoding shared by the key digest and fixture export.

pub(crate) trait DigestInput {
    fn update(&mut self, bytes: &[u8]);
}

impl DigestInput for blake2s_simd::State {
    fn update(&mut self, bytes: &[u8]) {
        blake2s_simd::State::update(self, bytes);
    }
}

#[cfg(feature = "verifier-fingerprint")]
impl DigestInput for alloc::vec::Vec<u8> {
    fn update(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}
