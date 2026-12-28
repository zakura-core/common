# Build tree c = hybrid (b) with the reduction's simulated oracles:
#   H'_B(tag || row) := BLAKE2s_A1((tag xor K) || row)
#   H'_S(label, body) := BLAKE2s_S1(label header || phi(body))
import pathlib
B=pathlib.Path('c/crates/hinoki/src')
def rep(path, old, new, count=1):
    p=B/path; s=p.read_text()
    assert s.count(old)==count, (path, old[:70], s.count(old))
    p.write_text(s.replace(old,new))
C='pcs/commitment.rs'
rep(C, 'const BOUND_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiB1";',
       'const BOUND_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiA1";\n'
       'pub(crate) const PHI_K: Seed = *b"us-proof reduction key k 0123456";')
rep(C, '''    tag[..size_of::<u64>()].copy_from_slice(&(position as u64).to_le_bytes());
    tag''', '''    tag[..size_of::<u64>()].copy_from_slice(&(position as u64).to_le_bytes());
    for (t, k) in tag.iter_mut().zip(PHI_K) { *t ^= k; }
    tag''')
T='transcript/mod.rs'
rep(T, 'pub(super) struct Blake2sTranscript(blake2s_simd::State);', '''pub(super) struct Blake2sTranscript(pub(crate) Logged);

/// The transcript oracle of the reduction: the label and every byte written
/// after it. A digest is BLAKE2s_S1 of the header and phi(body).
pub(crate) struct Logged { label: alloc::string::String, pub(crate) body: Vec<u8> }
impl Logged {
    fn update(&mut self, bytes: &[u8]) -> &mut Self { self.body.extend_from_slice(bytes); self }
    fn real(&self) -> blake2s_simd::State {
        let mut state = crate::suite::domain(&self.label);
        state.update(&crate::pcs::beep::exp::phi(&self.label, &self.body));
        state
    }
    fn finalize(&self) -> blake2s_simd::Hash { self.real().finalize() }
}''')
rep(T, '        Self(crate::suite::domain(domain))', '        Self(Logged { label: domain.into(), body: Vec::new() })')
rep(T, '        super::suite::expand(&self.0).fill(bytes);', '        super::suite::expand(&self.0.real()).fill(bytes);')
M='pcs/beep/mod.rs'
rep(M, '''        let indices = transcript.positions(security.queries, security.positions);''',
'''        if level == 0 { exp::record_a(transcript.challenger.0.body.len()); }
        let indices = transcript.positions(security.queries, security.positions);''')
rep(M, '''        // The first tree's leaves bind their positions and carry no salts.''',
'''        if level == 0 {
            exp::record_wire(match &transcript.wire { Wire::Prove(b) => b.len(), Wire::Verify(b) => b.len() }, &indices);
        }
        // The first tree's leaves bind their positions and carry no salts.''')
