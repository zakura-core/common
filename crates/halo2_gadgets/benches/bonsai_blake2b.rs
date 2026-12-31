//! BLAKE2b portion of the Bonsai Short circuit in valargroup/orchard#31.
//! The outputs of the BLAKE2s stages are synthetic inputs. This measures
//! the hash workload alone and does not verify a Bonsai signature.
//!
//! Pass `--include-whole` to also build the original whole-message circuit.
//! Its long chains of XOR expressions can make setup take many minutes.

use std::time::Instant;

use halo2_gadgets::utilities::hinoki::blake2b::binary::{BlockPrefix, hash, message_bits};
use hinoki::{
    BinaryCircuitBuilder as Builder, BinaryWire as Wire, HinokiKey, HinokiProof, OpeningProfile,
};
#[path = "../src/utilities/hinoki/blake2b_digests.rs"]
mod digests;
use digests::Digests;
use pasta_curves::pallas::Base as Fp;

const NODE: usize = 20;
const ADDRESS: usize = 22;
const BLOCK: usize = 128;
const INNER: &[u8; 16] = b"ZPQMSGv1\0\0\0\0\0\0\0\0";
const OUTER: &[u8; 16] = b"ZPQDGSv1\0\0\0\0\0\0\0\0";
const REGISTRATION: &[u8; 16] = b"IWTestBonsaiReg1";

#[derive(Clone, Copy, Debug)]
enum Layout {
    // Hash each complete message as before the prefix API.
    Whole,
    // Rebuild the prefix each time to isolate the effect of sharing.
    Repeated,
    Shared,
    Aligned,
}

struct Workload {
    key: HinokiKey,
    claims: Digests,
    inputs: Vec<bool>,
}

fn input(g: &mut Builder, values: &mut Vec<bool>, bytes: &[u8]) -> Vec<Wire> {
    values.extend(message_bits(bytes));
    (0..bytes.len() * 8).map(|_| g.input().unwrap()).collect()
}

fn claim(
    g: &mut Builder,
    claims: &mut Digests,
    words: &[[Wire; 64]],
    personal: &[u8; 16],
    data: &[u8],
) -> Vec<u8> {
    let digest = blake2b_simd::Params::new().personal(personal).hash(data);
    for (bits, bytes) in words.iter().zip(digest.as_bytes().chunks_exact(8)) {
        g.bind((0, claims.0.len()), bits).unwrap();
        claims
            .0
            .push(Fp::from(u64::from_le_bytes(bytes.try_into().unwrap())));
    }
    digest.as_bytes().to_vec()
}

fn build(layout: Layout) -> Workload {
    println!("Building {layout:?}");
    let start = Instant::now();
    let mut g = Builder::new().with_constant_folding();
    if matches!(layout, Layout::Aligned) {
        g = g.require_aligned_projection();
    }
    let mut inputs = vec![];
    let mut claims = Digests(vec![]);
    let mut stream = (0..=u8::MAX).cycle();
    let mut bytes = |n: usize| stream.by_ref().take(n).collect::<Vec<_>>();
    let pk = bytes(2 * NODE);
    let randomizer = bytes(NODE);
    let tx = bytes(32);
    let pk_bits = input(&mut g, &mut inputs, &pk);
    let seed = &pk_bits[..NODE * 8];
    let r = input(&mut g, &mut inputs, &randomizer);
    let tx_bits = input(&mut g, &mut inputs, &tx);
    let header = b"\0\x06ZcashT";
    let header_bits: Vec<_> = message_bits(header).map(Wire::constant).collect();
    let message = [r.as_slice(), &pk_bits, &header_bits, &tx_bits].concat();
    let inner = hash(&mut g, INNER, &message).unwrap();
    let digest = claim(
        &mut g,
        &mut claims,
        &inner,
        INNER,
        &[randomizer.as_slice(), &pk, header, &tx].concat(),
    );
    let outer = hash(
        &mut g,
        OUTER,
        &[r.as_slice(), seed, inner.as_flattened()].concat(),
    )
    .unwrap();
    claim(
        &mut g,
        &mut claims,
        &outer,
        OUTER,
        &[randomizer.as_slice(), &pk[..NODE], &digest].concat(),
    );

    let mut prefix = seed.to_vec();
    prefix.resize(BLOCK * 8, Wire::constant(false));
    let mut prefix_bytes = pk[..NODE].to_vec();
    prefix_bytes.resize(BLOCK, 0);
    let shared = matches!(layout, Layout::Shared | Layout::Aligned)
        .then(|| BlockPrefix::new(&mut g, &[0; 16], &prefix).unwrap());
    // One FORS root aggregation and two WOTS public key aggregations.
    for nodes in [20, 160, 160] {
        let data = bytes(ADDRESS + nodes * NODE);
        let suffix = input(&mut g, &mut inputs, &data);
        let output = match &shared {
            None if matches!(layout, Layout::Whole) => {
                hash(&mut g, &[0; 16], &[prefix.as_slice(), &suffix].concat())
            }
            None => BlockPrefix::new(&mut g, &[0; 16], &prefix)
                .unwrap()
                .hash(&mut g, &suffix),
            Some(p) if matches!(layout, Layout::Aligned) => p.hash_aligned(&mut g, &suffix),
            Some(p) => p.hash(&mut g, &suffix),
        }
        .unwrap();
        claim(
            &mut g,
            &mut claims,
            &output,
            &[0; 16],
            &[prefix_bytes.as_slice(), &data].concat(),
        );
    }

    let sk = bytes(32);
    let key_bits = input(&mut g, &mut inputs, &sk);
    let tag = hash(&mut g, REGISTRATION, &[key_bits, pk_bits].concat()).unwrap();
    claim(&mut g, &mut claims, &tag, REGISTRATION, &[sk, pk].concat());
    let binary = g.build().unwrap();
    let bits = binary.bit_count();
    let grouped = binary.aligned_projection().map_or(0, |a| a.grouped_blocks);
    // The 53 non-final suffix blocks form groups of 32 and 16.
    if matches!(layout, Layout::Aligned) {
        assert_eq!(grouped, 48);
    }
    let key = HinokiKey::from_circuit_with_separated_binary(
        7,
        &claims,
        b"bonsai-blake2b-benchmark",
        hinoki::InstanceShape::new([vec![
            hinoki::InstanceValue::Unsigned(u64::BITS as u8);
            claims.0.len()
        ]]),
        binary,
        OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8~14-10",
            recursive_k: 3,
            query_grinding: 18,
            row_log: Some(16),
            final_log: 0,
            fold_raise: 0,
        },
    )
    .unwrap();
    println!(
        "{layout:?} slots={bits} grouped={grouped} packed_words={} setup_ms={:.3}",
        key.packed_words(),
        start.elapsed().as_secs_f64() * 1000.
    );
    Workload {
        key,
        claims,
        inputs,
    }
}

fn main() {
    let mut layouts = vec![Layout::Repeated, Layout::Shared, Layout::Aligned];
    if std::env::args().any(|arg| arg == "--include-whole") {
        layouts.push(Layout::Whole);
    }
    let jobs: Vec<_> = layouts.iter().copied().map(build).collect();
    for (a, b) in jobs.iter().zip(jobs.iter().skip(1)) {
        assert_eq!(a.claims.0, b.claims.0);
        assert_eq!(a.inputs, b.inputs);
    }
    // Warm each key once, then rotate which layout runs first.
    let runs = if jobs.len() == 4 { 8 } else { 9 };
    for run in 0..=runs {
        for offset in 0..jobs.len() {
            let i = (run + offset) % jobs.len();
            let Workload {
                key,
                claims,
                inputs,
            } = &jobs[i];
            let public = [claims.0.as_slice()];
            let start = Instant::now();
            let bytes = key
                .prove_circuit_with_binary(claims, &public, inputs)
                .unwrap()
                .to_bytes();
            let prove = start.elapsed().as_secs_f64() * 1000.;
            let start = Instant::now();
            let proof = HinokiProof::from_bytes(key, &bytes).unwrap();
            assert!(key.verify(&public, &proof));
            let verify = start.elapsed().as_secs_f64() * 1000.;
            println!(
                "{:?} run={run} bytes={} prove_ms={prove:.3} verify_ms={verify:.3}",
                layouts[i],
                bytes.len()
            );
        }
    }
}
