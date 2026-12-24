//! Joint 2×2 Recovery and Bonsai Lite benchmark with an external registration tag.
//! With the bench-bonsai-lite feature, run the ignored compare_commitment_sizes test
//! without a packet. For compare_proofs, set BONSAI_LITE_PACKET to a synthetic public
//! key, transaction digest and compact signature concatenated in that order.
//! Use release mode and one Rayon worker for timing.

use super::super::super::super::{Config, testing::join_split_fixture};
use super::super::super::*;
use super::{Bits, Builder, KEY, Layout, SIG_BYTES, signature};
use crate::backend::ff::{Field, PrimeField};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error},
};
use hinoki::{CellAddress, CircuitLayout};
use std::{println, time::Instant};

const REG: &[u8; 16] = b"IWTestBonsaiReg1";
const REGION: &str = "Bonsai bindings";
struct Joined {
    base: IronwoodJoinSplit<true>,
}

impl Circuit<Fp> for Joined {
    type Config = (Config, Column<Advice>);
    type FloorPlanner = SimpleFloorPlanner;
    fn without_witnesses(&self) -> Self {
        Self {
            base: self.base.without_witnesses(),
        }
    }
    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let cfg = Config::configure::<true>(meta);
        let col = meta.advice_column();
        meta.enable_equality(col);
        meta.require_binary_binding(col);
        (cfg, col)
    }
    fn synthesize(
        &self,
        (cfg, col): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let tx = cfg.sighash;
        self.base
            .synthesize(cfg, layouter.namespace(|| "recovery"))?;
        layouter.assign_region(
            || REGION,
            |mut region| {
                for i in 0..4 {
                    region.assign_advice_from_instance(
                        || "digest or fixture registration",
                        tx,
                        i,
                        col,
                        i,
                    )?;
                }
                region.assign_advice_from_constant(|| "signature accepted", col, 4, Fp::ZERO)?;
                Ok(())
            },
        )
    }
}

fn compile(layout: Layout, joined: &Joined) -> RecoveryKey {
    let mut cells: Vec<CellAddress> = vec![];
    CircuitLayout::from_circuit(ROW_LOG, joined, |_, name, cell| {
        if name == REGION {
            cells.push(cell)
        }
    })
    .unwrap();
    cells.sort_unstable_by_key(|p| p.1);
    assert_eq!(cells.len(), 5);
    let recovery = layout::Layout::from_circuit(&joined.base).unwrap();
    // Match the joint fixture's projection boundaries. The signature and
    // registration are appended to the same builder as the two paths.
    let builder = super::super::bind_paths(
        Builder::new()
            .with_constant_folding()
            .with_private_advice_inlining(),
        recovery.leaves,
        recovery.roots,
    )
    .unwrap();
    let mut circuit = builder.circuit.with_word_additions(0, PRF_WORD_BUDGET);
    let mut sk = Vec::new();
    let mut hash_bytes = Vec::new();
    for (i, hash) in recovery.hashes.iter().enumerate() {
        circuit.projection_boundary();
        let msg = hash.bind_and_return_input(&mut circuit).unwrap();
        if i == 0 {
            // The first delegated hash is PRFexpand(sk, ASK_DOMAIN).
            sk.extend_from_slice(&msg[..256]);
        }
        hash_bytes.push(hash.message_bytes());
    }
    circuit.projection_boundary();
    let g = &mut circuit;
    let mut inputs = |size: usize| (0..size).map(|_| g.input()).collect::<Result<Bits, _>>();
    let tx = inputs(256).unwrap();
    let pk = inputs(KEY * 8).unwrap();
    let sig = inputs(8 * SIG_BYTES).unwrap();
    for (cell, limb) in cells[..2].iter().zip(tx.as_chunks::<128>().0) {
        g.bind(*cell, limb).unwrap();
    }
    let invalid = signature(layout, g, &tx, &pk, &sig);
    g.bind(cells[4], &[invalid]).unwrap();

    // External expected tag is fixed independently of the proof at fixture setup.
    // This benchmark has no authenticated enrollment tree or privacy mechanism.
    let digest = layout
        .assignment()
        .hash(g, REG, &[sk.as_slice(), pk.as_slice()].concat())
        .unwrap();
    let tag = digest[..256]
        .iter()
        .map(|b| g.assign(b.clone(), None))
        .collect::<Result<Bits, _>>()
        .unwrap();
    for (cell, limb) in cells[2..4].iter().zip(tag.as_chunks::<128>().0) {
        g.bind(*cell, limb).unwrap();
    }
    let binary = circuit.build().unwrap();
    let recipe = super::super::Recipe {
        input_count: binary.input_count() - tx.len() - pk.len() - sig.len(),
        hash_bytes,
    };
    let mut columns = instance_columns();
    columns[SIGHASH_COLUMN].extend(vec![InstanceValue::Unsigned(128); 2]);
    let key = HinokiKey::from_circuit_with_separated_binary(
        ROW_LOG,
        joined,
        // Preserve the original fixture domain so benchmark key digests stay comparable.
        b"Ironwood test only recovery plus Bonsai W375 v1",
        InstanceShape::new(columns),
        binary,
        PROFILE,
    )
    .unwrap();
    RecoveryKey { key, recipe }
}

fn public(base: &IronwoodJoinSplit<true>, pk: &[u8]) -> Vec<Fp> {
    let pre = preimages::capture(base).unwrap();
    let tag = blake2b_simd::Params::new()
        .personal(REG)
        .hash_length(64)
        .to_state()
        .update(&pre[0][..32])
        .update(pk)
        .finalize();
    tag.as_bytes()[..32]
        .as_chunks::<16>()
        .0
        .iter()
        .map(|word| Fp::from_u128(u128::from_le_bytes(*word)))
        .collect()
}

fn prove(
    k: &RecoveryKey,
    j: &Joined,
    ins: &[Vec<Fp>],
    tx: &[u8],
    pk: &[u8],
    sig: &[u8],
) -> Result<HinokiProof, String> {
    let cols = instance_refs(ins);
    assert!(k.check_instance(&cols));
    let mut w = witness_inputs(&k.recipe, &j.base, &paths(&j.base)?)?;
    w.extend(
        tx.iter()
            .chain(pk)
            .chain(sig)
            .flat_map(|&v| (0..8).map(move |i| v >> i & 1 != 0)),
    );
    k.key.prove_circuit_with_binary(j, &cols, &w)
}

fn compare(packet: Option<&[u8]>) {
    let (raw, instance) = join_split_fixture();
    let j = Joined {
        base: raw.with_blake2b::<true>(),
    };
    // With standard BEEP, at most 63,488 active words fit in the smaller domain.
    for (layout, words, packed, digest) in [
        (
            Layout::Baseline,
            65_341,
            1 << 17,
            [
                0x02, 0x4b, 0xdc, 0xf9, 0xec, 0xe0, 0x40, 0xd2, 0x4b, 0xf4, 0x57, 0x39, 0x03, 0x25,
                0x62, 0x51, 0xc3, 0x49, 0x52, 0x4a, 0x65, 0x8f, 0x1a, 0x8f, 0x9a, 0x62, 0xf5, 0x07,
                0x72, 0xca, 0x96, 0x84,
            ],
        ),
        (
            Layout::Group64,
            63_016,
            1 << 16,
            [
                0xe1, 0x9f, 0xfc, 0x1f, 0x65, 0x5e, 0xc0, 0x85, 0x0a, 0xbc, 0xe4, 0x88, 0xce, 0x4c,
                0x04, 0xa2, 0x47, 0x21, 0x7d, 0x5d, 0x88, 0x51, 0xb4, 0xcd, 0x88, 0xdc, 0xfb, 0xb5,
                0x72, 0xe2, 0xbe, 0x14,
            ],
        ),
    ] {
        let k = compile(layout, &j);
        println!(
            "{layout:?} active={} packed={} digest={:02x?}",
            k.key.active_words(),
            k.key.packed_words(),
            k.key_digest()
        );
        assert_eq!(k.key_digest(), digest, "{layout:?} joint key");
        assert_eq!(k.key.active_words(), words);
        assert_eq!(k.key.packed_words(), packed);
        let Some(data) = packet else { continue };
        assert_eq!(data.len(), KEY + 32 + SIG_BYTES);
        let (pk, rest) = data.split_at(KEY);
        let (tx, sig) = rest.split_at(32);
        assert_eq!(instance.sighash, tx);
        let mut ins = instance.to_halo2_instance();
        ins[SIGHASH_COLUMN].extend(public(&j.base, pk));
        let mut proofs = Vec::new();
        for i in 0..4 {
            let tick = Instant::now();
            let proof = prove(&k, &j, &ins, tx, pk, sig).unwrap().to_bytes();
            println!(
                "{layout:?} proof {i} including encoding {:?}",
                tick.elapsed()
            );
            println!("{layout:?} proof {i} bytes {}", proof.len());
            proofs.push(proof);
        }
        let key = k.key.into_verifier();
        let check = |ins: &[Vec<Fp>], b: &[u8]| {
            let cols = instance_refs(ins);
            let valid = || {
                cols[PRIMARY_COLUMN][NULLIFIER_ROW] != cols[PRIMARY_COLUMN][NULLIFIER_ROW + 1]
                    && key.accepts_instance(&cols)
            };
            valid()
                && key
                    .decode_proof(b)
                    .is_some_and(|p| valid() && key.verify(&cols, &p))
        };
        for bytes in &proofs {
            assert!(check(&ins, bytes));
            for row in 0..4 {
                let mut bad = ins.clone();
                bad[SIGHASH_COLUMN][row] += Fp::ONE;
                assert!(!check(&bad, bytes));
            }
            let mut bad = bytes.clone();
            bad[bytes.len() / 2] ^= 1;
            assert!(!check(&ins, &bad));
            assert!(!check(&ins, &bytes[..bytes.len() - 1]));
        }
        let mut times = Vec::new();
        for bytes in proofs.iter().skip(1) {
            for _ in 0..12 {
                let tick = Instant::now();
                assert!(check(&ins, bytes));
                times.push(tick.elapsed());
            }
        }
        times.sort_unstable();
        let mid = times.len() / 2;
        println!(
            "{layout:?} median decode and verify {:?}",
            (times[mid - 1] + times[mid]) / 2
        );
    }
}

#[test]
#[ignore = "compiles two integrated Recovery and Bonsai Lite keys"]
fn compare_commitment_sizes() {
    compare(None);
}

#[test]
#[ignore = "requires BONSAI_LITE_PACKET and generates full proofs"]
fn compare_proofs() {
    let path =
        std::env::var_os("BONSAI_LITE_PACKET").expect("supply a synthetic Bonsai Lite packet");
    let packet = std::fs::read(path).unwrap();
    compare(Some(&packet));
}
