//! End-to-end proofs with repeated binary blocks grouped in the sumchecks.
//!
//! The circuit is a word addition, a chain of identical mixing blocks seeded
//! by its low byte, and a final ordinary block. Eight of the nine mixing
//! blocks form one group. The ninth matches them but is left alone.

use super::super::{HinokiKey, HinokiProof, OpeningProfile, Relation};
use crate::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, InstanceShape};
use ff::Field;
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance, backend::assemble},
};
use pasta_curves::pallas::Base as Fp;
use std::ops::Range;

const WORD: usize = 32;
const STATE: usize = 8;
const ROUNDS: usize = 8;
const REPEATS: usize = 9;
const GROUP: usize = 8;

/// The mixing block whose key bits are bound to a field cell. It is a
/// member of the group, so its slots move when grouped packing succeeds.
const BOUND_KEY_BLOCK: usize = 2;
/// The grouped block whose final state is bound to a field cell.
const BOUND_STATE_BLOCK: usize = 5;

/// Field cells, one per advice row. Each is bound to binary slots, and the
/// last is also copied to the instance.
#[derive(Clone, Default)]
struct Cells(Vec<Fp>);

impl Circuit<Fp> for Cells {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(vec![Fp::ZERO; self.0.len()])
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
            || "bound cells",
            |mut region| {
                let mut last = None;
                for (row, &value) in self.0.iter().enumerate() {
                    let cell =
                        region.assign_advice(|| "cell", advice, row, || Value::known(value))?;
                    last = Some(cell.cell());
                }
                Ok(last.expect("at least one cell"))
            },
        )?;
        layouter.constrain_instance(output, instance, 0)
    }
}

/// The circuit and the slot ranges bound to advice rows 0, 1, 2 and 3.
struct Aligned {
    circuit: BinaryCircuit,
    bound: [Range<usize>; 4],
}

fn aligned(align: bool) -> Aligned {
    let mut b = BinaryCircuitBuilder::new();
    if align {
        b = b.with_aligned_projection();
    }
    mixing_circuit(b, false)
}

fn mixing_circuit(mut b: BinaryCircuitBuilder, add_words: bool) -> Aligned {
    let mut bound: [Range<usize>; 4] = Default::default();
    let mut bind = |b: &mut BinaryCircuitBuilder, row: usize, wires: &[BinaryWire]| {
        b.bind((0, row), wires).unwrap();
        let start = b.wire_index(&wires[0]).unwrap();
        bound[row] = start..start + wires.len();
    };

    // Ordinary block: a wrapping 32-bit addition kept as an arithmetic
    // word-addition interval.
    let x: [BinaryWire; WORD] = std::array::from_fn(|_| b.input().unwrap());
    let y: [BinaryWire; WORD] = std::array::from_fn(|_| b.input().unwrap());
    let sum = b.add_words(&[&x, &y]).unwrap();
    bind(&mut b, 0, &sum);

    // Each mixing block reads the previous state as committed slots, so no
    // derived wire crosses a boundary. It has 64 product gates.
    let mut state = sum[..STATE].to_vec();
    for block in 0..REPEATS {
        b.projection_boundary();
        let key: Vec<_> = (0..STATE).map(|_| b.input().unwrap()).collect();
        for round in 0..ROUNDS {
            let spread = b
                .xor(&state[0], &key[round])
                .and_then(|w| b.xor(&w, &state[STATE - 1]))
                .unwrap();
            let spread = b.derive(spread).unwrap();
            let mut next = Vec::with_capacity(STATE);
            for i in 0..STATE {
                let left = b.xor(&state[i], &key[(i + round) % STATE]).unwrap();
                let right = b.xor(&state[(i + 1) % STATE], &spread).unwrap();
                next.push(b.assign(state[i].clone(), Some([left, right])).unwrap());
            }
            state = next;
        }
        if add_words {
            // Keep the word addition inside the repeated block and feed
            // its low byte into the next block.
            let word = |bits: &[BinaryWire]| {
                std::array::from_fn::<_, WORD, _>(|i| bits[i % STATE].clone())
            };
            let sum = b.add_words(&[&word(&state), &word(&key)]).unwrap();
            state = sum[..STATE].to_vec();
        }
        if block == BOUND_KEY_BLOCK {
            bind(&mut b, 1, &key);
        }
        if block == BOUND_STATE_BLOCK {
            bind(&mut b, 2, &state);
        }
    }

    // Ordinary block: combine the final state with the high sum bits.
    b.projection_boundary();
    let output: Vec<_> = (0..STATE)
        .map(|i| {
            let linear = b.xor(&state[i], &state[(i + 3) % STATE]).unwrap();
            let product = [state[(i + 1) % STATE].clone(), sum[STATE + i].clone()];
            b.assign(linear, Some(product)).unwrap()
        })
        .collect();
    bind(&mut b, 3, &output);
    Aligned {
        circuit: b.build().unwrap(),
        bound,
    }
}

/// The binary inputs in allocation order: two words, then one key per block.
fn inputs(x: u32, y: u32, seed: u64) -> Vec<bool> {
    let bits = |value: u64, count: usize| (0..count).map(move |i| (value >> i) & 1 != 0);
    let mut keys = seed;
    bits(x.into(), WORD)
        .chain(bits(y.into(), WORD))
        .chain((0..REPEATS).flat_map(|_| {
            keys = keys
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            bits(keys >> 56, STATE)
        }))
        .collect()
}

/// The field cells implied by a witness: each bound range as an integer.
fn cells(layout: &Aligned, inputs: &[bool]) -> Cells {
    let bits = layout.circuit.evaluate(inputs).unwrap();
    Cells(
        layout
            .bound
            .iter()
            .map(|range| {
                Fp::from(
                    bits[range.clone()]
                        .iter()
                        .rev()
                        .fold(0u64, |v, &bit| (v << 1) | u64::from(bit)),
                )
            })
            .collect(),
    )
}

fn profile() -> OpeningProfile<'static> {
    OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    }
}

const DOMAIN: &[u8] = b"test aligned projection";

fn separated_key(circuit: BinaryCircuit) -> HinokiKey {
    try_separated_key(circuit).unwrap()
}

fn try_separated_key(circuit: BinaryCircuit) -> Result<HinokiKey, String> {
    HinokiKey::from_circuit_with_separated_binary(
        4,
        &Cells(vec![Fp::ZERO; 4]),
        DOMAIN,
        InstanceShape::unbounded([1]),
        circuit,
        profile(),
    )
}

/// The layout without a separated witness, where no slot order exists.
fn interleaved_key(circuit: BinaryCircuit) -> HinokiKey {
    let mut cs = ConstraintSystem::default();
    let config = Cells::configure(&mut cs);
    let data = assemble(4, cs, config, &Cells(vec![Fp::ZERO; 4])).unwrap();
    let shape = InstanceShape::unbounded([1]);
    let relation = Relation::compile_with_binary(&data, shape, circuit, false).unwrap();
    HinokiKey::from_relation(relation, DOMAIN, profile()).unwrap()
}

fn prove(key: &HinokiKey, layout: &Aligned, inputs: &[bool]) -> (Vec<u8>, Fp) {
    let cells = cells(layout, inputs);
    let public = cells.0[3];
    let proof = key
        .prove_circuit_with_binary(&cells, &[&[public]], inputs)
        .unwrap();
    (proof.to_bytes(), public)
}

fn verifies(key: &HinokiKey, public: Fp, bytes: &[u8]) -> bool {
    HinokiProof::from_bytes(key, bytes).is_some_and(|proof| key.verify(&[&[public]], &proof))
}

/// Accept the honest proof and reject a changed public input, truncation
/// and single bit flips spread over the encoding.
fn check_round_trip(key: &HinokiKey, layout: &Aligned) {
    for (x, y, seed) in [(0x89ab_cdef, 0x7654_3211, 1), (0x0123_4567, 0xfedc_ba98, 7)] {
        let witness = inputs(x, y, seed);
        let (bytes, public) = prove(key, layout, &witness);
        assert!(verifies(key, public, &bytes));
        assert!(!verifies(key, public + Fp::ONE, &bytes));
        assert!(!verifies(key, public, &bytes[..bytes.len() - 1]));
        let last = bytes.len() - 1;
        for position in (0..=8).map(|i| i * last / 8).chain([40, 80]) {
            let mut tampered = bytes.clone();
            tampered[position] ^= 1;
            assert!(!verifies(key, public, &tampered), "byte {position}");
        }

        // A cell that disagrees with its bound slots has no accepting proof.
        let mut wrong = cells(layout, &witness);
        wrong.0[1] += Fp::ONE;
        assert!(
            key.prove_circuit_with_binary(&wrong, &[&[public]], &witness)
                .is_err()
        );
    }
}

fn assert_grouped(key: &HinokiKey) {
    let plan = key.relation.binary.projection.as_ref().unwrap();
    assert!(plan.is_aligned(), "no group of repeated blocks formed");
}

#[test]
fn aligned_separated_layout_proves_and_verifies() {
    let layout = aligned(true);
    let key = separated_key(aligned(true).circuit);
    assert_grouped(&key);
    let placement = key.relation.separated_binary.as_ref().unwrap();
    let order = placement.order.as_ref().expect("grouped slots were packed");
    // Each grouped block contributes STATE key bits and 64 gate outputs.
    assert_eq!(order.prefix, GROUP * (STATE + STATE * ROUNDS));

    // The bound key and state bits of grouped blocks are interleaved with
    // their seven partners at the start of the binary-only region.
    for range in &layout.bound[1..3] {
        let addresses: Vec<_> = range.clone().map(|s| placement.address(s)).collect();
        for &address in &addresses {
            assert!(
                (placement.arithmetic_bits..placement.arithmetic_bits + order.prefix)
                    .contains(&address)
            );
        }
        for pair in addresses.windows(2) {
            assert_eq!(pair[1], pair[0] + GROUP);
        }
    }
    // The ungrouped final block keeps consecutive addresses after the prefix.
    let output: Vec<_> = layout.bound[3]
        .clone()
        .map(|s| placement.address(s))
        .collect();
    assert!(output[0] >= placement.arithmetic_bits + order.prefix);
    for pair in output.windows(2) {
        assert_eq!(pair[1], pair[0] + 1);
    }
    // The word-addition sum stays in the arithmetic prefix.
    for slot in layout.bound[0].clone() {
        assert!(placement.address(slot) < placement.arithmetic_bits);
    }

    check_round_trip(&key, &layout);
}

#[test]
fn grouped_word_additions_prove_and_verify_with_ordinary_packing() {
    let builder = BinaryCircuitBuilder::new();
    let required = mixing_circuit(builder.require_aligned_projection(), true);
    assert_eq!(
        try_separated_key(required.circuit).err().as_deref(),
        Some("aligned projection group contains a word-addition slot")
    );

    let preferred = || mixing_circuit(BinaryCircuitBuilder::new().with_aligned_projection(), true);
    let key = separated_key(preferred().circuit);
    assert_grouped(&key);
    let placement = key.relation.separated_binary.as_ref().unwrap();
    assert!(placement.order.is_none(), "expected ordinary slot packing");
    check_round_trip(&key, &preferred());
}

#[test]
fn aligned_interleaved_layout_proves_and_verifies() {
    let layout = aligned(true);
    let key = interleaved_key(aligned(true).circuit);
    assert_grouped(&key);
    assert!(key.relation.separated_binary.is_none());
    check_round_trip(&key, &layout);
}

#[test]
fn aligned_keys_reject_proofs_for_the_ungrouped_circuit() {
    let witness = inputs(0x89ab_cdef, 0x7654_3211, 1);
    for separated in [true, false] {
        let key = |align: bool| {
            let circuit = aligned(align).circuit;
            if separated {
                separated_key(circuit)
            } else {
                interleaved_key(circuit)
            }
        };
        let (grouped, plain) = (key(true), key(false));
        assert_grouped(&grouped);
        assert!(
            !plain
                .relation
                .binary
                .projection
                .as_ref()
                .unwrap()
                .is_aligned()
        );
        assert_ne!(grouped.key_digest(), plain.key_digest());
        assert_ne!(grouped.circuit_digest(), plain.circuit_digest());

        // Both prove the same statement, but neither key accepts the other's proof.
        let (old, public) = prove(&plain, &aligned(false), &witness);
        assert!(verifies(&plain, public, &old));
        assert!(!verifies(&grouped, public, &old));
        let (new, same) = prove(&grouped, &aligned(true), &witness);
        assert_eq!(public, same);
        assert!(verifies(&grouped, public, &new));
        assert!(!verifies(&plain, public, &new));
    }
}

// The saved proof uses the first separated witness. A change to grouping,
// interleaving or slot packing changes the key, so it must also update these
// digests. Keep the proof fixed so a matching change to the prover and
// verifier cannot hide format drift.
#[test]
fn aligned_key_digests_and_proof_are_fixed() {
    let digest = |circuit: &BinaryCircuit| {
        let mut h = blake2s_simd::State::new();
        circuit.absorb(&mut h);
        h.finalize().to_hex().to_string()
    };
    let key_digest = |key: &HinokiKey| {
        blake2s_simd::Hash::from(key.key_digest())
            .to_hex()
            .to_string()
    };
    assert_eq!(
        [
            digest(&aligned(true).circuit),
            key_digest(&separated_key(aligned(true).circuit)),
            key_digest(&interleaved_key(aligned(true).circuit)),
        ],
        [
            "4f163e735ed372d44b9f99190b43fe0d5c4cfa44b26888844e1a34594b6cf1c9",
            "5514308d89836b2342384dfbcc8a08370440c48464056f108f355ea6b98ce813",
            "b162305f6096f05eae048be199ca5084f87388ae0543e9d4bf59f1fc1877a2e7",
        ]
    );

    let layout = aligned(true);
    let inputs = inputs(0x89ab_cdef, 0x7654_3211, 1);
    let cells = cells(&layout, &inputs);
    let key = separated_key(layout.circuit);
    let public = Fp::from(0xc6);
    assert_eq!(public, cells.0[3]);
    let bytes =
        super::known_answers::check_stored_proof(&key, "aligned.proof", &[&[public]], || {
            key.prove_circuit_with_binary(&cells, &[&[public]], &inputs)
        });
    let proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
    assert!(key.verify(&[&[public]], &proof));
    assert!(!key.verify(&[&[public + Fp::ONE]], &proof));
    // The same bytes do not verify under the ungrouped key.
    assert!(!verifies(
        &separated_key(aligned(false).circuit),
        public,
        &bytes
    ));
    let verifier = key.into_verifier();
    let decoded = verifier.decode_proof(&bytes).unwrap();
    assert!(verifier.verify(&[&[public]], &decoded));
    assert!(!verifier.verify(&[&[public + Fp::ONE]], &decoded));
}

// A device key keeps only the ordinary sumcheck order, so it refuses a key
// that reordered them.
#[cfg(feature = "device-key")]
#[test]
#[should_panic(expected = "a device key can't use aligned projection")]
fn aligned_keys_have_no_device_form() {
    separated_key(aligned(true).circuit).into_device();
}

#[test]
fn verify_batch_preserves_order_and_rejects_only_bad_lanes() {
    let layout = aligned(true);
    let key = separated_key(aligned(true).circuit);
    assert_grouped(&key);
    let witnesses = [1, 2, 3, 4].map(|seed| inputs(0x1234_5678, 0x9abc_def0, seed));
    let cases = witnesses.map(|inputs| prove(&key, &layout, &inputs));
    let verifier = key.into_verifier();
    let proofs = cases
        .each_ref()
        .map(|(bytes, _)| verifier.decode_proof(bytes).unwrap());
    let columns = cases.each_ref().map(|(_, public)| [*public]);
    let instances = columns.each_ref().map(|column| [column.as_slice()]);
    let group = core::array::from_fn::<_, 4, _>(|i| (instances[i].as_slice(), &proofs[i]));
    // Exercise the fast path directly so a fallback cannot hide a broken projection.
    assert_eq!(verifier.verify_group(&group), Some([true; 4]));
    assert!(verifier.verify_batch(&[]).is_empty());
    for len in 1..=3 {
        assert_eq!(verifier.verify_batch(&group[..len]), vec![true; len]);
    }

    let mut corrupted = verifier.decode_proof(&cases[1].0).unwrap();
    *corrupted.opening.opening.last_mut().unwrap() ^= 1;
    let mut mixed = group;
    mixed[1].1 = &corrupted;
    assert_eq!(
        verifier.verify_group(&mixed),
        Some([true, false, true, true])
    );
    let mut block = mixed.to_vec();
    block.extend(group);
    block[4].0 = &[];
    let wrong = [Fp::from(999)];
    let wrong_instance = [wrong.as_slice()];
    block[6].0 = &wrong_instance;
    block.extend(&group[..3]);
    let expected = block
        .iter()
        .map(|&(instance, proof)| verifier.verify(instance, proof))
        .collect::<Vec<_>>();
    assert_eq!(
        expected,
        [
            true, false, true, true, false, true, false, true, true, true, true
        ]
    );
    assert_eq!(verifier.verify_batch(&block), expected);
}
