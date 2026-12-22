use super::super::{HinokiKey, HinokiProof, OpeningProfile, Relation};
use crate::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Error, Instance,
        hinoki::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire},
    },
};
use ff::{Field, PrimeField};
use pasta_curves::pallas::Base as Fp;

// Halo2 only copies the third cell to the instance. The AND is enforced by BitZ.
#[derive(Default)]
struct Cells([bool; 3]);

impl Circuit<Fp> for Cells {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::default()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let advice = meta.advice_column();
        let instance = meta.instance_column();
        meta.enable_equality(advice);
        meta.enable_equality(instance);
        (advice, instance)
    }

    fn synthesize(
        &self,
        (advice, instance): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let output = layouter.assign_region(
            || "binary inputs and output",
            |mut region| {
                let assign = |region: &mut crate::circuit::Region<'_, Fp>, row: usize| {
                    region.assign_advice(
                        || "bit",
                        advice,
                        row,
                        || Value::known(Fp::from(u64::from(self.0[row]))),
                    )
                };
                assign(&mut region, 0)?;
                assign(&mut region, 1)?;
                Ok(assign(&mut region, 2)?.cell())
            },
        )?;
        layouter.constrain_instance(output, instance, 0)
    }
}

#[test]
fn separated_binary_claim_binds_halo2_cells() {
    let mut builder = BinaryCircuitBuilder::new();
    let left = builder.input().unwrap();
    let right = builder.input().unwrap();
    let output = builder.and(&left, &right).unwrap();
    for (row, bit) in [left, right, output].into_iter().enumerate() {
        builder.bind((0, row), &[bit]).unwrap();
    }
    let key = HinokiKey::from_circuit_with_separated_binary(
        4,
        &Cells::default(),
        b"test separated binary bindings",
        None,
        builder.build().unwrap(),
        OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8",
            row_log: Some(16),
            recursive_k: 3,
            query_grinding: 0,
            final_log: 0,
        },
    )
    .unwrap();
    assert_eq!(key.opening_columns(), (1, 16));
    let inputs = [true, true];
    let public = [Fp::from(1)];
    let proof = key
        .prove_circuit_with_binary(&Cells([true, true, true]), &[&public], &inputs)
        .unwrap();
    let proof = HinokiProof::from_bytes(&key, &proof.to_bytes()).unwrap();
    assert!(key.verify(&[&public], &proof));

    let zero = [Fp::from(0)];
    assert!(!key.verify(&[&zero], &proof));
    // Both witnesses satisfy their own relations, but their bound bits differ.
    // The opening has no accepting transcript for them, so the prover stops.
    // `separated_bindings_reject_mismatched_bits` checks the claim directly.
    assert!(
        key.prove_circuit_with_binary(&Cells([true, true, false]), &[&zero], &inputs)
            .is_err()
    );
}

const BYTE: usize = 8;

/// Two byte operands, their mixed byte, and a full-width field element. Halo2
/// only copies the mixed byte to the instance. BitZ enforces the gates.
#[derive(Clone, Default)]
struct Words {
    x: u8,
    y: u8,
    z: u8,
    w: Fp,
}

impl Circuit<Fp> for Words {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::default()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        Cells::configure(meta)
    }

    fn synthesize(
        &self,
        (advice, instance): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let values = [self.x, self.y, self.z]
            .map(|byte| Fp::from(u64::from(byte)))
            .into_iter()
            .chain([self.w]);
        let output = layouter.assign_region(
            || "bound words",
            |mut region| {
                let mut cells = Vec::new();
                for (row, value) in values.clone().enumerate() {
                    cells.push(region.assign_advice(
                        || "word",
                        advice,
                        row,
                        || Value::known(value),
                    )?);
                }
                Ok(cells[2].cell())
            },
        )?;
        layouter.constrain_instance(output, instance, 0)
    }
}

/// `z_i = ((x_i ^ y_{i+3}) & y_i) ^ x_{i+1} ^ 1`, with indices modulo eight.
fn mix(x: u8, y: u8) -> u8 {
    let bit = |word: u8, index: usize| (word >> (index % BYTE)) & 1;
    (0..BYTE).fold(0, |z, i| {
        z | ((((bit(x, i) ^ bit(y, i + 3)) & bit(y, i)) ^ bit(x, i + 1) ^ 1) << i)
    })
}

/// Eight product gates with a derived operand, a committed operand and an
/// affine part that has a constant. Rows 0 to 3 hold `x`, `y`, `z` and `w`.
fn word_circuit() -> BinaryCircuit {
    word_builder(false).build().unwrap()
}

fn word_builder(prepare: bool) -> BinaryCircuitBuilder {
    let mut builder = BinaryCircuitBuilder::new();
    let mut inputs = |count: usize| -> Vec<BinaryWire> {
        (0..count).map(|_| builder.input().unwrap()).collect()
    };
    let x = inputs(BYTE);
    let y = inputs(BYTE);
    let w = inputs(Fp::NUM_BITS as usize);
    let z: Vec<_> = (0..BYTE)
        .map(|i| {
            // Split the packed binding run inside a word, including a
            // block whose only work is to define a derived operand.
            if prepare && i == 3 {
                builder.projection_boundary();
            }
            let parity = builder.xor(&x[i], &y[(i + 3) % BYTE]).unwrap();
            let left = builder.derive(parity).unwrap();
            if prepare && i == 3 {
                builder.projection_boundary();
            }
            let linear = builder
                .xor(&x[(i + 1) % BYTE], &BinaryWire::constant(true))
                .unwrap();
            builder.assign(linear, Some([left, y[i].clone()])).unwrap()
        })
        .collect();
    for (row, bits) in [&x, &y, &z, &w].into_iter().enumerate() {
        builder.bind((0, row), bits).unwrap();
    }
    builder
}

/// The binary inputs in allocation order, with `w` as a 255-bit integer.
fn word_inputs(x: u8, y: u8, w: [u8; 32]) -> Vec<bool> {
    let bits = |bytes: &[u8], count: usize| {
        (0..count)
            .map(|i| (bytes[i / 8] >> (i % 8)) & 1 != 0)
            .collect::<Vec<_>>()
    };
    [
        bits(&[x], BYTE),
        bits(&[y], BYTE),
        bits(&w, Fp::NUM_BITS as usize),
    ]
    .concat()
}

/// The integer `w + p`, which fits in 255 bits and reduces to `w`.
fn modulus_alias(w: u32) -> [u8; 32] {
    let mut bytes = (-Fp::ONE).to_repr();
    let low = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    let sum = low.checked_add(u64::from(w) + 1).expect("no carry");
    bytes[..8].copy_from_slice(&sum.to_le_bytes());
    bytes
}

fn word_profile(ladder: &str, row_log: Option<usize>) -> OpeningProfile<'_> {
    OpeningProfile {
        ladder,
        row_log,
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
    }
}

/// Exercise one key with several batched gates and multi-bit bindings.
fn check_words(
    prove: impl Fn(&Words, &[Fp], &[bool]) -> Option<Vec<u8>>,
    verify: impl Fn(&[Fp], &[u8]) -> bool,
) {
    let (x, y) = (0xb5, 0x6e);
    let z = mix(x, y);
    let cells = Words {
        x,
        y,
        z,
        w: -Fp::from(7),
    };
    let public = [Fp::from(u64::from(z))];
    let inputs = word_inputs(x, y, cells.w.to_repr());
    let bytes = prove(&cells, &public, &inputs).expect("consistent words");
    assert!(verify(&public, &bytes));

    // Reject a different public output, truncation and flips at sampled byte positions.
    assert!(!verify(&[public[0] + Fp::ONE], &bytes));
    assert!(!verify(&public, &bytes[..bytes.len() - 1]));
    let last = bytes.len() - 1;
    for position in (0..=8).map(|i| i * last / 8).chain([40, 80]) {
        let mut tampered = bytes.clone();
        tampered[position] ^= 1;
        assert!(!verify(&public, &tampered), "byte {position}");
    }

    // The prover has no accepting transcript when a Halo2 cell disagrees
    // with a gate output or with the operand bits bound to it.
    let wrong_output = Words {
        z: z ^ 1,
        ..cells.clone()
    };
    let wrong_public = [Fp::from(u64::from(z ^ 1))];
    assert!(prove(&wrong_output, &wrong_public, &inputs).is_none());
    let wrong_operand = Words {
        x: x ^ 0x10,
        ..cells.clone()
    };
    assert!(prove(&wrong_operand, &public, &inputs).is_none());

    // A full-width binding accepts only the canonical 255-bit encoding.
    let small = Words {
        w: Fp::from(5),
        ..cells
    };
    let canonical = word_inputs(x, y, small.w.to_repr());
    assert!(prove(&small, &public, &canonical).is_some_and(|bytes| verify(&public, &bytes)));
    let alias = word_inputs(x, y, modulus_alias(5));
    assert!(prove(&small, &public, &alias).is_none());
}

fn separated_word_key() -> HinokiKey {
    HinokiKey::from_circuit_with_separated_binary(
        4,
        &Words::default(),
        b"test separated words",
        None,
        word_circuit(),
        word_profile("beep-mask-pallas-compact:6-8", Some(16)),
    )
    .unwrap()
}

// Generated with the BLAKE2s transcript and the first
// check_words witness (x = 0xb5, y = 0x6e, w = -7). Keep the proof fixed
// so a matching change to the prover and verifier cannot hide format drift.
#[test]
fn separated_words_verify_the_pinned_proof() {
    let mut circuit = blake2s_simd::State::new();
    word_circuit().absorb(&mut circuit);
    assert_eq!(
        circuit.finalize().to_hex().as_str(),
        "c31505b4297e70b454c87e20c166643abf48a899dfa9a46af4703204a6d7c3f1"
    );

    let key = separated_word_key();
    assert_eq!(
        blake2s_simd::Hash::from(key.key_digest()).to_hex().as_str(),
        "bd03491b78cb53df85843377060eb0dd7a79b0283498c27d1feb9cf94f57b3a1"
    );

    let bytes = include_bytes!("words.proof");
    let proof = HinokiProof::from_bytes(&key, bytes).unwrap();
    assert_eq!(proof.to_bytes().as_slice(), bytes.as_slice());
    let public = Fp::from(77);
    assert!(key.verify(&[&[public]], &proof));
    assert!(!key.verify(&[&[public + Fp::ONE]], &proof));

    // This fixed proof has room for one more sibling within the decoder's
    // size bounds. Only verification knows the exact paths for these queries.
    let mut padded = proof;
    padded.opening.opening.extend_from_slice(&padded.root.0);
    let decoded = HinokiProof::from_bytes(&key, &padded.to_bytes()).unwrap();
    assert!(!key.verify(&[&[public]], &decoded));

    let mut changed = bytes.to_vec();
    changed[bytes.len() / 2] ^= 1;
    assert!(
        !HinokiProof::from_bytes(&key, &changed)
            .is_some_and(|proof| key.verify(&[&[public]], &proof))
    );
}

#[test]
fn separated_binary_gates_bind_words_and_reject_tampering() {
    let key = separated_word_key();
    check_words(
        |cells, public, inputs| {
            let proof = key.prove_circuit_with_binary(cells, &[public], inputs);
            proof.ok().map(|proof| proof.to_bytes())
        },
        |public, bytes| {
            HinokiProof::from_bytes(&key, bytes).is_some_and(|proof| key.verify(&[public], &proof))
        },
    );
}

#[test]
fn prepared_verifier_accepts_original_proofs_and_rejects_changed_inputs() {
    let key = |circuit| {
        HinokiKey::from_circuit_with_separated_binary(
            4,
            &Words::default(),
            b"test separated words",
            None,
            circuit,
            word_profile("beep-mask-pallas-compact:6-8", Some(16)),
        )
        .unwrap()
    };
    let prover = key(word_circuit());
    let verifier = key(word_builder(true).build().unwrap());
    assert!(verifier.relation.binary.projection.is_some());
    let saved = HinokiProof::from_bytes(&verifier, include_bytes!("words.proof")).unwrap();
    assert!(verifier.verify(&[&[Fp::from(77)]], &saved));

    check_words(
        |cells, public, inputs| {
            prover
                .prove_circuit_with_binary(cells, &[public], inputs)
                .ok()
                .map(|proof| proof.to_bytes())
        },
        |public, bytes| {
            HinokiProof::from_bytes(&verifier, bytes)
                .is_some_and(|proof| verifier.verify(&[public], &proof))
        },
    );
}

#[test]
fn prepared_projection_binds_interleaved_word_and_binary_slots() {
    let key = |prepare: bool| {
        let mut builder = BinaryCircuitBuilder::new();
        let x = builder.input().unwrap();
        let y = builder.input().unwrap();
        // The word is MAX - 1 + y. Adding one wraps exactly when y is set.
        let mut word: [_; 32] = std::array::from_fn(|_| BinaryWire::constant(true));
        word[0] = y.clone();
        let one = std::array::from_fn(|i| BinaryWire::constant(i == 0));
        let sum = builder.add_words(&[&word, &one]).unwrap();
        if prepare {
            builder.projection_boundary();
        }
        let output = builder.and(&x, &sum[1]).unwrap();
        for (row, bit) in [x, y, output].into_iter().enumerate() {
            builder.bind((0, row), &[bit]).unwrap();
        }
        HinokiKey::from_circuit_with_separated_binary(
            4,
            &Cells::default(),
            b"interleaved word and binary slots",
            None,
            builder.build().unwrap(),
            word_profile("beep-mask-pallas-compact:6-8", Some(16)),
        )
        .unwrap()
    };
    let prover = key(false);
    let verifier = key(true);
    assert!(prover.relation.binary.projection.is_none());
    assert!(verifier.relation.binary.projection.is_some());
    assert_eq!(prover.key_digest(), verifier.key_digest());
    let placement = verifier.relation.separated_binary.as_ref().unwrap();
    // x and the gate output surround the word slots in allocation order.
    assert!(placement.address(0) >= placement.arithmetic_bits);
    assert!(placement.address(1) < placement.arithmetic_bits);
    let output = verifier.relation.binary.bit_count() - 1;
    assert!(placement.address(output) >= placement.arithmetic_bits);

    for y in [false, true] {
        let public = [Fp::from(u64::from(!y))];
        let proof = prover
            .prove_circuit_with_binary(&Cells([true, y, !y]), &[&public], &[true, y])
            .unwrap();
        let proof = HinokiProof::from_bytes(&verifier, &proof.to_bytes()).unwrap();
        assert!(verifier.verify(&[&public], &proof));
        assert!(!verifier.verify(&[&[Fp::ONE - public[0]]], &proof));
    }
}

#[test]
fn fp64_reserves_bridge_pads_when_the_witness_fills_the_grid() {
    let profile = word_profile("beep-mask-pallas-compact:6-8", Some(16));
    let cells = Cells([false, false, true]);
    for separated in [false, true] {
        // The one-bit public cell occupies a whole column in the separated layout.
        let prefix = if separated { 1 << 16 } else { 1 };
        let count = (1 << 20) - prefix;
        let mut builder = BinaryCircuitBuilder::new();
        for _ in 1..count {
            builder.input().unwrap();
        }
        let last = builder.input().unwrap();
        builder.bind((0, 2), &[last]).unwrap();
        let binary = builder.build().unwrap();
        let key = if separated {
            HinokiKey::from_circuit_with_separated_binary(4, &cells, b"grid", None, binary, profile)
                .unwrap()
        } else {
            let mut cs = ConstraintSystem::default();
            let config = Cells::configure(&mut cs);
            let data = crate::plonk::keygen::assembly::assemble(4, cs, config, &cells).unwrap();
            let relation = Relation::compile_with_binary(&data, None, binary, false).unwrap();
            assert_eq!(relation.bits, 1 << 20);
            HinokiKey::from_relation(relation, b"grid", profile).unwrap()
        };
        assert_eq!(key.opening_columns(), (if separated { 1 } else { 32 }, 32));
        let mut inputs = vec![false; count];
        inputs[count - 1] = true;
        let public = [Fp::ONE];
        let proof = key
            .prove_circuit_with_binary(&cells, &[&public], &inputs)
            .unwrap();
        let proof = HinokiProof::from_bytes(&key, &proof.to_bytes()).unwrap();
        assert!(key.verify(&[&public], &proof));
        assert!(!key.verify(&[&[Fp::ZERO]], &proof));
    }
}

#[test]
fn separated_fp64_sizes_only_the_actual_bridge() {
    let profile = OpeningProfile {
        recursive_k: 4,
        ..word_profile("beep-mask-pallas-compact:4-5", Some(16))
    };
    let cells = Cells([false, false, true]);
    let compile = |bits| {
        // The arithmetic prefix takes one column. Only the last input is public.
        let mut builder = BinaryCircuitBuilder::new();
        for _ in 1..bits - (1 << 16) {
            builder.input().unwrap();
        }
        let last = builder.input().unwrap();
        builder.bind((0, 2), &[last]).unwrap();
        HinokiKey::from_circuit_with_separated_binary(
            4,
            &cells,
            b"grid",
            None,
            builder.build().unwrap(),
            profile,
        )
    };
    // Sizing every column for the arithmetic opening rejected even the first of these.
    for bits in [1_710_337, 1_725_824] {
        let key = compile(bits).unwrap();
        assert_eq!(key.opening_columns(), (1, 32));
        assert_eq!(key.packed_words(), 1 << 14);
    }
    // The next bit exceeds the compact policy's actual mask budget.
    assert_eq!(compile(1_725_825).unwrap_err(), "invalid BEEP parameters");
}

#[test]
fn fp64_checks_the_final_message_length_after_sizing() {
    // A four-column witness needs eight columns to hold the bridge lanes.
    let mut profile = word_profile("beep-mask-pallas-compact:6-8", Some(18));
    let cells = Cells::default();
    let compile = |profile| {
        HinokiKey::from_circuit_with_separated_binary(
            4,
            &cells,
            b"grid",
            None,
            BinaryCircuit::default(),
            profile,
        )
    };
    // Use the final length for the grid before widening.
    let expected = compile(profile).unwrap();
    profile.final_log = expected.beep.final_log() - 1;
    assert_eq!(
        compile(profile).unwrap_err(),
        "invalid BEEP final message length"
    );
    profile.final_log += 1;
    assert_eq!(compile(profile).unwrap().opening_columns(), (8, 8));
}

#[test]
fn fp64_rejects_retired_opening_schedules() {
    for ladder in [
        "beep:6-8",
        "beep-mask:6-8",
        "beep-mask-binary:6-8",
        "beep-mask-gkr:6-8",
    ] {
        let profile = word_profile(ladder, Some(16));
        assert_eq!(
            HinokiKey::from_circuit_with_separated_binary(
                4,
                &Words::default(),
                b"test words",
                None,
                word_circuit(),
                profile,
            )
            .unwrap_err(),
            "fp64 requires the compact masked BEEP schedule",
        );
    }
}

#[test]
fn verifier_only_key_preserves_aligned_proofs_and_fallbacks() {
    for mode in 0..3 {
        let mut builder = BinaryCircuitBuilder::new();
        if mode == 2 {
            builder = builder.with_aligned_projection();
        }
        let x = builder.input().unwrap();
        let y = builder.input().unwrap();
        let mut output = x.clone();
        for _ in 0..10 {
            if mode != 0 {
                builder.projection_boundary();
            }
            for _ in 0..65 {
                output = builder.and(&output, &y).unwrap();
            }
        }
        for (row, bit) in [x, y, output].into_iter().enumerate() {
            builder.bind((0, row), &[bit]).unwrap();
        }
        let key = HinokiKey::from_circuit_with_separated_binary(
            4,
            &Cells::default(),
            b"verification only",
            None,
            builder.build().unwrap(),
            word_profile("beep-mask-pallas-compact:6-8", Some(16)),
        )
        .unwrap();
        let binary = &key.relation.binary;
        assert_eq!(
            binary.projection.as_ref().is_some_and(|p| p.is_aligned()),
            mode == 2
        );
        let mut stripped = binary.clone();
        stripped.discard_aligned_gates();
        assert_eq!(stripped.gates.is_empty(), mode == 2);
        assert_eq!(stripped.sumcheck_counts(), (650, 650));
        let public = [Fp::ONE];
        let proof = key
            .prove_circuit_with_binary(&Cells([true; 3]), &[&public], &[true; 2])
            .unwrap();
        let bytes = proof.to_bytes();
        let digest = key.key_digest();
        assert!(key.verify(&[&public], &proof));
        let verifier = key.into_verifier();
        assert_eq!(verifier.key_digest(), digest);
        let decoded = verifier.decode_proof(&bytes).unwrap();
        assert_eq!(decoded.to_bytes(), bytes);
        assert!(verifier.verify(&[&public], &decoded));
        assert!(!verifier.verify(&[&[Fp::ZERO]], &decoded));
        assert!(verifier.decode_proof(&bytes[1..]).is_none());
        let mut changed = bytes;
        changed[0] ^= 1;
        assert!(
            !verifier
                .decode_proof(&changed)
                .is_some_and(|p| verifier.verify(&[&public], &p))
        );
    }
}

fn layered_circuit(builder: BinaryCircuitBuilder, depth: usize) -> BinaryCircuit {
    let mut builder = builder;
    let x = builder.input().unwrap();
    let y = builder.input().unwrap();
    let mut output = x.clone();
    // Eight grouped blocks, a scalar tail and a dependency across each boundary.
    for _ in 0..10 {
        builder.projection_boundary();
        for _ in 0..65 {
            let a = builder.input().unwrap();
            let b = builder.input().unwrap();
            let mut carry = output.clone();
            for _ in 0..depth {
                carry = builder.transient(a.clone(), [carry, b.clone()]).unwrap();
            }
            output = builder.assign(output, Some([a, carry])).unwrap();
        }
    }
    for (row, bit) in [x, y, output].into_iter().enumerate() {
        builder.bind((0, row), &[bit]).unwrap();
    }
    builder.build().unwrap()
}

fn layered_key(circuit: BinaryCircuit, separated: bool) -> HinokiKey {
    let profile = word_profile("beep-mask-pallas-compact:6-8", Some(16));
    let mut cs = ConstraintSystem::default();
    let config = Cells::configure(&mut cs);
    let data = crate::plonk::keygen::assembly::assemble(4, cs, config, &Cells::default()).unwrap();
    let relation =
        Relation::compile_binary(&data, None, circuit, false, separated.then_some(1 << 16))
            .unwrap();
    HinokiKey::from_relation(relation, b"layered products", profile).unwrap()
}

#[test]
fn layered_products_round_trip_with_dense_and_grouped_verifiers() {
    use proptest::{
        prelude::Rng,
        test_runner::{RngAlgorithm, TestRng},
    };

    for (depth, aligned, separated) in [
        (1, true, true),
        (1, true, false),
        (1, false, true),
        (3, false, true),
    ] {
        let builder = BinaryCircuitBuilder::new();
        let circuit = layered_circuit(
            if aligned {
                builder.require_aligned_projection()
            } else if depth > 1 {
                builder.with_aligned_projection()
            } else {
                builder
            },
            depth,
        );
        assert_eq!(circuit.levels.len(), depth + 1);
        assert_eq!(circuit.hidden.len(), 650 * depth);
        assert_eq!(
            circuit.projection.as_ref().is_some_and(|p| p.is_aligned()),
            aligned
        );
        let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[depth as u8; 32]);
        let inputs: Vec<bool> = (0..circuit.input_count()).map(|_| rng.r#gen()).collect();
        let mut out = inputs[0];
        for pair in inputs[2..].chunks_exact(2) {
            let mut carry = out;
            for _ in 0..depth {
                carry = pair[0] ^ (carry & pair[1]);
            }
            out ^= pair[0] & carry;
        }
        let key = layered_key(circuit, separated);
        let public = [Fp::from(u64::from(out))];
        let proof = key
            .prove_circuit_with_binary(&Cells([inputs[0], inputs[1], out]), &[&public], &inputs)
            .unwrap();
        assert!(key.verify(&[&public], &proof));
        let bytes = proof.to_bytes();
        let digest = key.key_digest();
        let verifier = key.into_verifier();
        assert_eq!(verifier.key_digest(), digest);
        let decoded = verifier.decode_proof(&bytes).unwrap();
        assert!(verifier.verify(&[&public], &decoded));
        assert!(!verifier.verify(&[&[Fp::from(u64::from(!out))]], &decoded));
        assert!(verifier.decode_proof(&bytes[..bytes.len() - 1]).is_none());
    }
}

#[test]
fn one_temporary_product_needs_no_ordinary_product_gate() {
    let mut builder = BinaryCircuitBuilder::new();
    let left = builder.input().unwrap();
    let right = builder.input().unwrap();
    let temporary = builder
        .transient(BinaryWire::constant(false), [left.clone(), right.clone()])
        .unwrap();
    assert!(builder.wire_index(&temporary).is_err());
    let output = builder.assign(temporary, None).unwrap();
    for (row, bit) in [left, right, output].into_iter().enumerate() {
        builder.bind((0, row), &[bit]).unwrap();
    }
    let circuit = builder.build().unwrap();
    assert_eq!(circuit.bit_count(), 3);
    assert!(circuit.products.is_empty());
    let key = layered_key(circuit, true);
    let proof = key
        .prove_circuit_with_binary(&Cells([true; 3]), &[&[Fp::ONE]], &[true; 2])
        .unwrap();
    assert!(key.verify(&[&[Fp::ONE]], &proof));
    let verifier = key.into_verifier();
    let decoded = verifier.decode_proof(&proof.to_bytes()).unwrap();
    assert!(verifier.verify(&[&[Fp::ONE]], &decoded));
    assert!(!verifier.verify(&[&[Fp::ZERO]], &decoded));
}

#[test]
fn both_verifiers_reject_an_incorrect_temporary_product() {
    let circuit = layered_circuit(BinaryCircuitBuilder::new().require_aligned_projection(), 1);
    let mut inputs = vec![false; circuit.input_count()];
    inputs[0] = true;
    inputs[2] = true;
    // The first temporary uses 1 AND 0. All subsequent gates copy its output.
    assert_eq!(circuit.evaluate(&inputs).unwrap().last(), Some(&false));
    let mut key = layered_key(circuit, true);
    // Keep the verifier's digest and transcript. Change only the prover's
    // first temporary to use 1 AND 1, then bind the resulting incorrect output.
    let pair = &mut key.relation.binary.hidden[0].factors;
    let original = pair[1].clone();
    pair[1] = pair[0].clone();
    assert_eq!(
        key.relation.binary.evaluate(&inputs).unwrap().last(),
        Some(&true)
    );
    let public = [Fp::ONE];
    let proof = key
        .prove_circuit_with_binary(&Cells([true, false, true]), &[&public], &inputs)
        .unwrap();
    key.relation.binary.hidden[0].factors[1] = original;
    assert!(!key.verify(&[&public], &proof));
    let verifier = key.into_verifier();
    let decoded = verifier.decode_proof(&proof.to_bytes()).unwrap();
    assert!(!verifier.verify(&[&public], &decoded));
}

#[test]
fn nested_temporaries_explain_required_alignment_failure() {
    let circuit = layered_circuit(BinaryCircuitBuilder::new().require_aligned_projection(), 3);
    assert_eq!(
        circuit.check_alignment(),
        Err("aligned projection does not support nested temporary products")
    );
}

#[test]
fn trailing_temporary_is_rejected_during_construction() {
    let mut b = BinaryCircuitBuilder::new();
    let x = b.input().unwrap();
    let y = b.assign(x.clone(), None).unwrap();
    b.transient(BinaryWire::constant(false), [x, y]).unwrap();
    assert_eq!(
        b.build().err(),
        Some("temporary product requires a subsequent gate")
    );
}

// Captured before separating the layered reduction from the ordinary gates.
// Only input bits 0 and 2 were set. The final public bit is zero.
#[test]
fn layered_products_verify_the_pinned_proof() {
    let circuit = layered_circuit(BinaryCircuitBuilder::new().require_aligned_projection(), 1);
    let mut stripped = circuit.clone();
    stripped.discard_aligned_gates();
    assert_eq!(stripped.temporary_count(), 650);
    assert!(stripped.hidden.is_empty());
    assert!(stripped.levels.is_empty());

    let key = layered_key(circuit, true);
    assert_eq!(
        blake2s_simd::Hash::from(key.key_digest()).to_hex().as_str(),
        "424e40c38c715aed204049059112d2e16198819fcac6343adb67feec09f228d7"
    );
    let bytes = include_bytes!("layered.proof");
    let proof = HinokiProof::from_bytes(&key, bytes).unwrap();
    assert_eq!(proof.to_bytes().as_slice(), bytes.as_slice());
    assert!(key.verify(&[&[Fp::ZERO]], &proof));
    let verifier = key.into_verifier();
    let decoded = verifier.decode_proof(bytes).unwrap();
    assert!(verifier.verify(&[&[Fp::ZERO]], &decoded));
    assert!(!verifier.verify(&[&[Fp::ONE]], &decoded));
}
