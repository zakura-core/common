//! BLAKE2b portion of the Bonsai Short circuit in valargroup/orchard#31.
//! The outputs of the BLAKE2s stages are synthetic inputs. This measures
//! the hash workload alone and does not verify a Bonsai signature.

use std::time::Instant;

use halo2_gadgets::blake2b::binary::{BlockPrefix, hash, message_bits};
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Error, Instance,
        hinoki::{
            BinaryCircuitBuilder as Builder, BinaryWire as Wire, HinokiKey, HinokiProof,
            OpeningProfile,
        },
    },
};
use pasta_curves::pallas::Base as Fp;

const NODE: usize = 20;
const ADDRESS: usize = 22;
const BLOCK: usize = 128;
const INNER: &[u8; 16] = b"ZPQMSGv1\0\0\0\0\0\0\0\0";
const OUTER: &[u8; 16] = b"ZPQDGSv1\0\0\0\0\0\0\0\0";
const REGISTRATION: &[u8; 16] = b"IWTestBonsaiReg1";

// Expose the six digests so every timed proof checks the native results.
#[derive(Clone)]
struct Digests(Vec<Fp>);

impl Circuit<Fp> for Digests {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(vec![Fp::from(0); self.0.len()])
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let words = meta.advice_column();
        let public = meta.instance_column();
        meta.enable_equality(words);
        meta.enable_equality(public);
        (words, public)
    }

    fn synthesize(
        &self,
        (words, public): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let cells = layouter.assign_region(
            || "digest words",
            |mut region| {
                self.0
                    .iter()
                    .enumerate()
                    .map(|(i, word)| {
                        Ok(region
                            .assign_advice(|| "word", words, i, || Value::known(*word))?
                            .cell())
                    })
                    .collect::<Result<Vec<_>, Error>>()
            },
        )?;
        for (row, cell) in cells.into_iter().enumerate() {
            layouter.constrain_instance(cell, public, row)?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
enum Layout {
    // Use the same bounded chaining expressions in both unaligned cases.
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
    let shared = (!matches!(layout, Layout::Repeated))
        .then(|| BlockPrefix::new(&mut g, &[0; 16], &prefix).unwrap());
    // One FORS root aggregation and two WOTS public key aggregations.
    for nodes in [20, 160, 160] {
        let data = bytes(ADDRESS + nodes * NODE);
        let suffix = input(&mut g, &mut inputs, &data);
        let output = match &shared {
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
        None,
        binary,
        OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8~14-10",
            recursive_k: 3,
            query_grinding: 18,
            row_log: Some(16),
            final_log: 0,
        },
    )
    .unwrap();
    println!(
        "{layout:?} slots={bits} grouped={grouped} packed_words={}",
        key.packed_words()
    );
    Workload {
        key,
        claims,
        inputs,
    }
}

fn main() {
    let layouts = [Layout::Repeated, Layout::Shared, Layout::Aligned];
    let jobs = layouts.map(build);
    for (a, b) in jobs.iter().zip(jobs.iter().skip(1)) {
        assert_eq!(a.claims.0, b.claims.0);
        assert_eq!(a.inputs, b.inputs);
    }
    // Warm each key once, then rotate which layout runs first.
    for run in 0..=9 {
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
