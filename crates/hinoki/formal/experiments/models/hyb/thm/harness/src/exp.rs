//! Prove and verify the Recovery stand-in opening with the crate's own code
//! and report proof sizes. `HYBRID` is set by the build for the patched tree.
use super::*;

fn seed(i: u64, label: &str) -> Seed {
    let mut h = crate::suite::domain("hyb-thm harness");
    h.update(&i.to_le_bytes());
    h.update(label.as_bytes());
    *h.finalize().as_array()
}

pub(crate) fn main() {
    let hybrid = option_env!("HYB_KIND") == Some("b");
    let policy = Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10])).unwrap();
    let code0 = policy.initial_params();
    let sec0 = policy.security(&code0, 0);
    let code1 = policy.params(1, 11);
    let sec1 = policy.security(&code1, 1);
    println!("kind={} frame={:02x?} q0={} q1={} lanes={}/{} rows={}/{}",
        if hybrid {"hybrid"} else {"salted"}, policy.frame(), sec0.queries, sec1.queries,
        code0.lanes(), code1.lanes(), code0.positions(), code1.positions());
    let trials: u64 = std::env::args().nth(1).map_or(4, |s| s.parse().unwrap());
    for t in 0..trials {
        let mut rng = crate::suite::masks(&seed(t, "data"));
        let data: Vec<F> = (0..30_100).map(|_| random_field(&mut rng)).collect();
        let q: Vec<F> = (0..30_100).map(|_| random_field(&mut rng)).collect();
        let target = dot(&q, &data);
        let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
        let oracle = exp_commit(code0, &message);
        let root = oracle.root();
        let binding = policy.bind(root, &message, mixer_seed);
        let context = seed(t, "context");
        let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
        let proof = prove(&policy, claim(), &message, &oracle).expect("prove");
        assert!(verify(&policy, claim(), &proof), "verifier rejects an honest proof");
        assert!(policy.accepts_proof_len(proof.len()));
        // Sibling counts are a function of the positions; recover them from the length.
        let fields = policy.view_count() - BINDING_SAMPLES;
        let salts = if hybrid { sec1.queries } else { sec0.queries + sec1.queries };
        let fixed = fields * 16 + 18 * 8 + 32 + salts * 32;
        let siblings = (proof.len() - fixed) / 32;
        assert_eq!(fixed + siblings * 32, proof.len());
        // Every single-byte corruption of a sample of offsets must be rejected.
        let mut rejected = 0;
        let step = proof.len() / 257;
        for off in (0..proof.len()).step_by(step) {
            let mut bad = proof.clone();
            bad[off] ^= 1;
            assert!(!verify(&policy, claim(), &bad), "corruption at {off} accepted");
            rejected += 1;
        }
        // Truncation and extension are rejected.
        assert!(!verify(&policy, claim(), &proof[..proof.len() - 32]));
        let mut longer = proof.clone(); longer.extend_from_slice(&[0; 32]);
        assert!(!verify(&policy, claim(), &longer));
        println!("trial {t}: proof {} bytes = fixed {} ({} fields, 18 nonces, 1 root, {} salts) + {} siblings; verified; {} corruptions rejected",
            proof.len(), fixed, fields, salts, siblings, rejected);
    }
}

#[cfg(hyb_b)]
fn exp_commit(code: Code, message: &[F]) -> Oracle { commit(code, message, false).unwrap() }
#[cfg(not(hyb_b))]
fn exp_commit(code: Code, message: &[F]) -> Oracle { commit(code, message).unwrap() }
