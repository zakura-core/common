//! Executable check of the reduction of us-proof.md (Theorem R).
//! Kind c: the hybrid code with the simulated oracles H'_B, H'_S; proves, verifies,
//! converts each proof to a salted proof and writes it out.
//! Kind a: the unmodified salted code; reads the converted proofs and verifies them.
use super::*;
use std::io::{Read, Write};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn seed(i: u64, label: &str) -> Seed {
    let mut h = crate::suite::domain("us-proof harness");
    h.update(&i.to_le_bytes());
    h.update(label.as_bytes());
    *h.finalize().as_array()
}

fn geometry(name: &str) -> (Policy, usize) {
    let (p, d) = match name {
        "standin" => (Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10])), 30_100),
        "rec16" => (Policy::new(16, [6, 8], 18, 3, 30_916, Some([14, 10])), 30_916),
        "rec17" => (Policy::new(17, [6, 8], 18, 3, 70_000, Some([14, 10])), 70_000),
        "ks13" => (Policy::new(13, [4, 7], 13, 3, 3_692, Some([12, 11])), 3_692),
        _ => panic!("geometry"),
    };
    (p.unwrap(), d)
}

fn statement(policy: &Policy, d: usize, t: u64) -> (Vec<F>, Vec<F>, F) {
    let _ = policy;
    let mut rng = crate::suite::masks(&seed(t, "data"));
    let data: Vec<F> = (0..d).map(|_| random_field(&mut rng)).collect();
    let q: Vec<F> = (0..d).map(|_| random_field(&mut rng)).collect();
    let target = dot(&q, &data);
    (data, q, target)
}

// ---- constants of the injection iota (set by the harness, read by phi) ----
static PHI_A: AtomicUsize = AtomicUsize::new(usize::MAX);
static PHI_N0: AtomicUsize = AtomicUsize::new(0);
static PHI_Q0: AtomicUsize = AtomicUsize::new(0);
static PHI_W: AtomicUsize = AtomicUsize::new(0);
static MEASURED_A: AtomicUsize = AtomicUsize::new(usize::MAX);
static WIRE: Mutex<Option<(usize, Vec<usize>)>> = Mutex::new(None);
static CTRL: AtomicUsize = AtomicUsize::new(0); // 1: no iota, 2: no psi

#[cfg(hyb_c)]
pub(crate) fn record_a(len: usize) { MEASURED_A.store(len, Relaxed); }
#[cfg(hyb_c)]
pub(crate) fn record_wire(len: usize, indices: &[usize]) {
    *WIRE.lock().unwrap() = Some((len, indices.to_vec()));
}

const OPENING: &str = "Halo2 BEEP opening v1";
const BINDING: &str = "Halo2 BEEP witness binding v1";
// Offset, after the label header, of the first frame byte: the root record
// (9 + 32 bytes) and the header of the frame record (9 bytes).
const FRAME_OFFSET: usize = 50;

/// phi = iota o psi. A function of the label, the bytes and the constants
/// (K, A, n0, q0, width) only: no oracle call.
#[cfg(hyb_c)]
pub(crate) fn phi(label: &str, body: &[u8]) -> Vec<u8> {
    let mut out = body.to_vec();
    let ctrl = CTRL.load(Relaxed);
    if (label == OPENING || label == BINDING) && out.len() > FRAME_OFFSET && ctrl != 2 {
        out[FRAME_OFFSET] ^= 0x20;
    }
    let a = PHI_A.load(Relaxed);
    if label != OPENING || a == usize::MAX || ctrl == 1 {
        return out;
    }
    let (n0, q0, w) = (PHI_N0.load(Relaxed), PHI_Q0.load(Relaxed), PHI_W.load(Relaxed));
    // 25-byte sampling records [1][16 as u64][16 bytes] until q0 distinct indices.
    let mut indices = alloc::collections::BTreeSet::new();
    let mut off = a;
    while indices.len() < q0 {
        let Some(block) = body.get(off..off + 25) else { return out };
        let v = u128::from_le_bytes(block[9..].try_into().unwrap());
        indices.insert(v as usize & (n0 - 1));
        off += 25;
    }
    let indices: Vec<usize> = indices.into_iter().collect();
    let o = off + q0 * w * 25 + 41 * commitment::sibling_count(&indices, n0);
    if body.len() < o {
        return out;
    }
    let mut salts = Vec::with_capacity(41 * q0);
    for &i in &indices {
        salts.push(0u8);
        salts.extend_from_slice(&32u64.to_le_bytes());
        salts.extend_from_slice(&salt_of(i));
    }
    out.splice(o..o, salts);
    out
}

#[cfg(hyb_c)]
fn salt_of(i: usize) -> Seed {
    let mut tag = [0u8; 32];
    tag[..8].copy_from_slice(&(i as u64).to_le_bytes());
    for (t, k) in tag.iter_mut().zip(commitment::PHI_K) { *t ^= k; }
    tag
}

/// The offset A by formula: every absorption and squeeze before the level-0
/// position samples has a length fixed by the policy.
#[cfg(hyb_c)]
fn formula_a(policy: &Policy) -> usize {
    let mut log = policy.packed_log;
    let params = policy.params(0, log);
    let sec = policy.security(&params, 0);
    let pins0 = BINDING_SAMPLES;
    // root, frame, data words, seed, binding values, context, weights, target
    let mut a = 41 + 15 + 17 + 41 + (9 + BINDING_BYTES) + 41 + 25 * (1 << policy.packed_log) + 25;
    a += 17 + 25 * (pins0 + 1); // batch work nonce, gamma
    for _ in 0..policy.levels[0].lanes_log {
        log -= 1;
        let s = sec.fold_samples(log);
        a += 25 * s + 25 * 2 * s + 25 * 2 + 17 + 25 + 17 + 25 * (s + 1);
    }
    let next = policy.security(&policy.params(1, log), 1);
    let b = next.binding_samples(log);
    a += 41 + 25 * b + 25 * b; // new root, pin points, pin claims
    a + 17 // query work nonce
}

#[cfg(hyb_c)]
pub(crate) fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (policy, d) = geometry(&args[1]);
    let trials: u64 = args[2].parse().unwrap();
    let mut out = std::fs::File::create(&args[3]).unwrap();
    match std::env::var("HYB_CTRL").as_deref() { Ok("noiota") => CTRL.store(1, Relaxed), Ok("nopsi") => CTRL.store(2, Relaxed), _ => {} }
    let code0 = policy.initial_params();
    let sec0 = policy.security(&code0, 0);
    let l1log = policy.packed_log - policy.levels[0].lanes_log;
    let code1 = policy.params(1, l1log);
    let sec1 = policy.security(&code1, 1);
    println!("kind=c geometry={} frame={:02x?} q0={} q1={} lanes={}/{} rows={}/{} ctrl={}",
        args[1], policy.frame(), sec0.queries, sec1.queries, code0.lanes(), code1.lanes(),
        code0.positions(), code1.positions(), CTRL.load(Relaxed));
    let a = formula_a(&policy);
    PHI_A.store(a, Relaxed);
    PHI_N0.store(code0.positions(), Relaxed);
    PHI_Q0.store(sec0.queries, Relaxed);
    PHI_W.store(code0.lanes(), Relaxed);
    for t in 0..trials {
        let (data, q, target) = statement(&policy, d, t);
        let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
        let oracle = commit(code0, &message, false).unwrap();
        let root = oracle.root();
        let binding = policy.bind(root, &message, mixer_seed);
        let context = seed(t, "context");
        let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
        let proof = prove(&policy, claim(), &message, &oracle).expect("prove");
        assert_eq!(MEASURED_A.load(Relaxed), a, "A by formula differs from the transcript length measured");
        // B runs V_h with the simulated oracles and learns the indices.
        assert!(verify(&policy, claim(), &proof), "V_h with simulated oracles rejects");
        assert_eq!(MEASURED_A.load(Relaxed), a);
        let (remaining, indices) = WIRE.lock().unwrap().take().unwrap();
        let at = proof.len() - remaining;
        // conv: insert the salts tag(i) xor K after the level-0 siblings.
        let mut conv = proof[..at].to_vec();
        for &i in &indices { conv.extend_from_slice(&salt_of(i)); }
        conv.extend_from_slice(&proof[at..]);
        assert_eq!(conv.len(), proof.len() + 32 * sec0.queries);
        out.write_all(&root).unwrap();
        out.write_all(&binding.mixer_seed).unwrap();
        out.write_all(&binding.values).unwrap();
        out.write_all(&(conv.len() as u64).to_le_bytes()).unwrap();
        out.write_all(&conv).unwrap();
        println!("trial {t}: A={a} hybrid proof {} bytes, V_h^(H') accepts, converted {} bytes, {} level-0 indices, siblings0={}",
            proof.len(), conv.len(), indices.len(), commitment::sibling_count(&indices, code0.positions()));
    }
}

#[cfg(not(hyb_c))]
pub(crate) fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (policy, d) = geometry(&args[1]);
    let trials: u64 = args[2].parse().unwrap();
    let mut input = std::fs::File::open(&args[3]).unwrap();
    println!("kind=a (unmodified salted verifier) geometry={} frame={:02x?}", args[1], policy.frame());
    let (mut accepted, mut flipped_rejected) = (0, 0);
    for t in 0..trials {
        let (_, q, target) = statement(&policy, d, t);
        let mut root = [0u8; 32]; input.read_exact(&mut root).unwrap();
        let mut mixer_seed = [0u8; 32]; input.read_exact(&mut mixer_seed).unwrap();
        let mut values = [0u8; BINDING_BYTES]; input.read_exact(&mut values).unwrap();
        let mut len = [0u8; 8]; input.read_exact(&mut len).unwrap();
        let mut proof = vec![0u8; u64::from_le_bytes(len) as usize]; input.read_exact(&mut proof).unwrap();
        let binding = Binding { mixer_seed, values };
        let context = seed(t, "context");
        let claim = || PackedClaim { root, binding: &binding, context, weights: q.clone(), target };
        let ok = policy.accepts_proof_len(proof.len()) && verify(&policy, claim(), &proof);
        accepted += usize::from(ok);
        // Control: a wrong target must be rejected.
        let wrong = PackedClaim { root, binding: &binding, context, weights: q.clone(), target: target + F::ONE };
        flipped_rejected += usize::from(!verify(&policy, wrong, &proof));
        println!("trial {t}: salted verifier on converted proof ({} bytes): {}", proof.len(), if ok {"ACCEPT"} else {"REJECT"});
    }
    println!("accepted {accepted}/{trials}; wrong-target rejected {flipped_rejected}/{trials}");
}
