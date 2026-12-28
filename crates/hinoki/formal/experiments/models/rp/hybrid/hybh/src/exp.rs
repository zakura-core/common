//! rp-hybrid: P_h (level-0 leaf unsalted, `hybrid.clean.diff`) ON TOP OF rule P_80 (scratch copy): prove and
//! verify with the crate's own code at a pinned geometry; check on the crate's own `extend_weights` that
//! every sampled data word has its pad at or above RESERVE_WORDS; sample corruptions.
//! args: packed_log r0 r1 query_work data_words s0 s1 trials
use super::*;

fn seed(i: u64, label: &str) -> Seed {
    let mut h = crate::suite::domain("rp-hybrid harness");
    h.update(&i.to_le_bytes());
    h.update(label.as_bytes());
    *h.finalize().as_array()
}

pub(crate) fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (pl, r0, r1, qw, dw, s0, s1, trials) = (a[0], a[1], a[2], a[3], a[4], a[5] as u8, a[6] as u8, a[7] as u64);
    let policy = Policy::new(pl, [r0, r1], qw, 3, dw, Some([s0, s1])).unwrap();
    let code0 = policy.initial_params();
    let sec0 = policy.security(&code0, 0);
    let code1 = policy.params(1, policy.packed_log - policy.levels[0].lanes_log);
    let sec1 = policy.security(&code1, 1);
    let layout = policy.mask_layout();
    println!("kind=hybrid+P80 N=2^{} data={} pads={} reserve={} frame={:02x?} q0={} q1={} lanes={}/{} rows={}/{}",
        policy.packed_log, dw, compact_mask::PAD_WORDS, compact_mask::RESERVE_WORDS, policy.frame(), sec0.queries, sec1.queries,
        code0.lanes(), code1.lanes(), code0.positions(), code1.positions());
    for t in 0..trials {
        let mut rng = crate::suite::masks(&seed(t, "data"));
        let data: Vec<F> = (0..dw).map(|_| random_field(&mut rng)).collect();
        let q: Vec<F> = (0..dw).map(|_| random_field(&mut rng)).collect();
        let target = dot(&q, &data);
        let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
        // the pad of sampled data words, read off the crate's own weight extension
        let mut minpad = usize::MAX;
        let mut checked = 0;
        for i in (0..dw).step_by((dw / 600).max(1)) {
            let mut w = vec![F::ZERO; dw];
            w[i] = F::ONE;
            let ext = layout.extend_weights(&w, &mixer_seed).unwrap();
            let pads: Vec<usize> = (0..compact_mask::PAD_WORDS).filter(|&p| ext[p] != F::ZERO).collect();
            assert_eq!(pads.len(), 1);
            minpad = minpad.min(pads[0]);
            checked += 1;
        }
        assert!(minpad >= compact_mask::RESERVE_WORDS, "a data word uses a private pad");
        let oracle = commit(code0, &message, false).unwrap();
        let root = oracle.root();
        let binding = policy.bind(root, &message, mixer_seed);
        let context = seed(t, "context");
        let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
        let proof = prove(&policy, claim(), &message, &oracle).expect("prove");
        assert!(verify(&policy, claim(), &proof), "verifier rejects an honest proof");
        assert!(policy.accepts_proof_len(proof.len()));
        let mut rejected = 0;
        let step = proof.len() / 61;
        for off in (0..proof.len()).step_by(step) {
            let mut bad = proof.clone();
            bad[off] ^= 1;
            assert!(!verify(&policy, claim(), &bad), "corruption at {off} accepted");
            rejected += 1;
        }
        assert!(!verify(&policy, claim(), &proof[..proof.len() - 32]));
        let mut longer = proof.clone(); longer.extend_from_slice(&[0; 32]);
        assert!(!verify(&policy, claim(), &longer));
        println!("trial {t}: proof {} bytes; verified; {} single-bit corruptions, truncation and extension rejected; {} data words checked, smallest pad index {}",
            proof.len(), rejected, checked, minpad);
    }
}
