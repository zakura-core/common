use super::super::{HinokiKey, HinokiProof, OpeningProfile, Relation};
#[cfg(all(feature = "device-key", feature = "device-prover"))]
use crate::Device;
use crate::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, InstanceShape};
#[cfg(feature = "device-key")]
use crate::{
    DeviceKey,
    pcs::{with_fixed_randomness, with_image_cache},
};
use ff::{Field, PrimeField};
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance},
};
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
                let assign = |region: &mut halo2_proofs::circuit::Region<'_, Fp>, row: usize| {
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
        InstanceShape::unbounded([1]),
        builder.build().unwrap(),
        OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8",
            row_log: Some(16),
            recursive_k: 3,
            query_grinding: 0,
            final_log: 0,
            fold_raise: 0,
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
    // The opening has no accepting transcript for them, so the prover stops
    // at the ring switch, the first check that reads the binary claim.
    // `separated_bindings_reject_mismatched_bits` checks the claim directly.
    assert_eq!(
        key.prove_circuit_with_binary(&Cells([true, true, false]), &[&zero], &inputs)
            .unwrap_err(),
        "ring switch failed, as when a binary gate or cell binding does not hold"
    );
}

const BYTE: usize = 8;

/// Two byte operands, their mixed byte, and a full-width field element. Halo2
/// only copies the mixed byte to the instance. BitZ enforces the gates.
#[derive(Clone, Default)]
pub(super) struct Words {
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
pub(super) fn word_circuit() -> BinaryCircuit {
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

/// Consistent words with their public output and binary inputs.
pub(super) fn valid_words() -> (Words, [Fp; 1], Vec<bool>) {
    let (x, y) = (0xb5, 0x6e);
    let z = mix(x, y);
    let w = -Fp::from(7);
    (
        Words { x, y, z, w },
        [Fp::from(u64::from(z))],
        word_inputs(x, y, w.to_repr()),
    )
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
        fold_raise: 0,
    }
}

/// Exercise one key with several batched gates and multi-bit bindings.
fn check_words(
    prove: impl Fn(&Words, &[Fp], &[bool]) -> Option<Vec<u8>>,
    verify: impl Fn(&[Fp], &[u8]) -> bool,
) {
    let (cells, public, inputs) = valid_words();
    let Words { x, y, z, .. } = cells;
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

/// The key of [`Words`] that the word tests prove with.
/// The key of [`Words`] that the word tests prove with.
fn separated_word_key() -> HinokiKey {
    HinokiKey::from_circuit_with_separated_binary(
        4,
        &Words::default(),
        b"test separated words",
        InstanceShape::unbounded([1]),
        word_circuit(),
        word_profile("beep-mask-pallas-compact:6-8", Some(16)),
    )
    .unwrap()
}

/// The check without a proof refuses a witness that breaks the field circuit, and one
/// whose cells differ from the binary wires that they are bound to.
#[cfg(feature = "test-check")]
#[test]
fn a_check_without_a_proof_covers_both_circuits_and_their_bindings() {
    let key = separated_word_key();
    let (cells, public, inputs) = valid_words();
    let check = |cells: &Words, public: &[Fp], inputs: &[bool]| {
        crate::testing::CircuitChecker::new(&key).check(cells, &[public], inputs)
    };
    assert_eq!(check(&cells, &public, &inputs), Ok(()));
    // The field circuit alone: its public input is not its output.
    assert!(check(&cells, &[public[0] + Fp::ONE], &inputs).is_err());
    // A cell that differs from an input of the gates, and one from their output.
    let operand = Words {
        x: cells.x ^ 0x10,
        ..cells.clone()
    };
    assert!(check(&operand, &public, &inputs).is_err());
    let output = Words {
        z: cells.z ^ 1,
        ..cells.clone()
    };
    assert!(check(&output, &[Fp::from(u64::from(output.z))], &inputs).is_err());
    // Another encoding of a full-width cell.
    let small = Words {
        w: Fp::from(5),
        ..cells
    };
    let canonical = word_inputs(small.x, small.y, small.w.to_repr());
    assert_eq!(check(&small, &public, &canonical), Ok(()));
    let alias = word_inputs(small.x, small.y, modulus_alias(5));
    assert!(check(&small, &public, &alias).is_err());
    // Too few inputs.
    assert!(matches!(
        check(&small, &public, &canonical[1..]),
        Err(crate::testing::CheckError::Configuration(_))
    ));
}

// Keep the proof for the first word witness fixed
// so a matching change to the prover and verifier cannot hide format drift.
#[test]
fn separated_words_verify_the_pinned_proof() {
    let mut circuit = blake2s_simd::State::new();
    word_circuit().absorb(&mut circuit);
    assert_eq!(
        circuit.finalize().to_hex().as_str(),
        "2a7039140873f3b8f6f3b71e94fdb78fecda91320753600085025aa60785b6aa"
    );

    let key = separated_word_key();
    assert_eq!(
        blake2s_simd::Hash::from(key.key_digest()).to_hex().as_str(),
        "170b149fe78c77ecd4fbbd8550ed55d00a40a421091f6aa9d99224ed1e5eb96a"
    );

    let (cells, [public], inputs) = valid_words();
    assert_eq!(public, Fp::from(77));
    let bytes = super::known_answers::check_stored_proof(&key, "words.proof", &[&[public]], || {
        key.prove_circuit_with_binary(&cells, &[&[public]], &inputs)
    });
    let proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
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

// A key compiled from the synthesis that found its cells is the key that
// is compiled from the circuit, and that synthesis visits every advice cell.
#[test]
fn a_key_compiled_from_a_synthesis_is_the_same_key() {
    let stock = separated_word_key();
    let mut visited = Vec::new();
    let layout = crate::CircuitLayout::from_circuit(4, &Words::default(), |_, _, cell| {
        visited.push(cell);
    })
    .unwrap();
    let bindings: Vec<_> = word_circuit().bindings().collect();
    assert!(bindings.iter().all(|(cell, _)| visited.contains(cell)));
    let key = crate::KeygenOptions::default()
        .compile_synthesized(
            layout,
            b"test separated words",
            InstanceShape::unbounded([1]),
            &bindings,
            || Ok(word_circuit()),
            word_profile("beep-mask-pallas-compact:6-8", Some(16)),
        )
        .unwrap();
    assert_eq!(key.key_digest(), stock.key_digest());
    let (cells, public, inputs) = valid_words();
    let proof = stock
        .prove_circuit_with_binary(&cells, &[&public], &inputs)
        .unwrap();
    assert!(key.verify(&[&public], &proof));
}

// A key compiled while its binary circuit is built is the key that is
// compiled afterwards, whether or not the caller named the right bindings.
#[test]
fn a_key_compiled_beside_its_binary_circuit_is_the_same_key() {
    let stock = separated_word_key();
    let compile = |bindings: &[(crate::CellAddress, usize)], binary: Result<_, String>| {
        crate::KeygenOptions::default().compile_with(
            4,
            &Words::default(),
            b"test separated words",
            InstanceShape::unbounded([1]),
            bindings,
            || binary,
            word_profile("beep-mask-pallas-compact:6-8", Some(16)),
        )
    };
    let bindings: Vec<_> = word_circuit().bindings().collect();
    assert_eq!(bindings.len(), 4);
    let reversed: Vec<_> = bindings.iter().rev().copied().collect();
    let mut narrower = bindings.clone();
    narrower[0].1 -= 1;
    let mut elsewhere = bindings.clone();
    elsewhere[3].0.1 += 1;
    let mut twice = bindings.clone();
    twice.push(bindings[2]);
    let (cells, public, inputs) = valid_words();
    for expected in [
        &bindings[..],
        &reversed,
        &[],
        &bindings[1..],
        &narrower,
        &elsewhere,
        &twice,
    ] {
        let key = compile(expected, Ok(word_circuit())).unwrap();
        assert_eq!(key.key_digest(), stock.key_digest());
        // The digest does not cover how a key computes its witness.
        let proof = key.prove_circuit_with_binary(&cells, &[&public], &inputs);
        assert!(stock.verify(&[&public], &proof.unwrap()));
    }
    let failed = compile(&bindings, Err("no binary circuit".into()));
    assert_eq!(failed.err().unwrap(), "no binary circuit");
}

/// The key that seeds every random draw in the device key tests.
#[cfg(feature = "device-key")]
const FIXED_RANDOMNESS_KEY: [u8; 32] = [7; 32];

/// A stock key, its device form, and the device form written with
/// `DeviceKey::to_bytes` and read back with `DeviceKey::from_bytes`, also
/// with its schedule frames apart as a device loads it.
#[cfg(feature = "device-key")]
pub(super) struct DeviceKeys {
    stock: HinokiKey,
    device: DeviceKey,
    read_back: DeviceKey,
    #[cfg(feature = "device-prover")]
    split: DeviceKey,
    #[cfg(feature = "device-prover")]
    frames: Vec<Vec<u8>>,
}

#[cfg(feature = "device-key")]
impl DeviceKeys {
    /// Makes the stock key and the device forms with `key`.
    pub(super) fn new(key: impl Fn() -> HinokiKey) -> Self {
        let device = key().into_device();
        let read_back = DeviceKey::from_bytes(&device.to_bytes(), device.domain())
            .expect("a device key reads back");
        #[cfg(feature = "device-prover")]
        let (split, frames) = {
            let (bytes, frames) = key().into_device().into_bytes_and_frames();
            let split =
                DeviceKey::from_bytes(&bytes, device.domain()).expect("a split key reads back");
            (split, split_frames(&frames))
        };
        Self {
            stock: key(),
            device,
            read_back,
            #[cfg(feature = "device-prover")]
            split,
            #[cfg(feature = "device-prover")]
            frames,
        }
    }

    /// The stock key's proof under fixed randomness, after asserting that
    /// the device key's and the read-back key's proofs, and the split key's
    /// proof from its advice on [`TEST_DEVICE`], equal it byte for byte.
    pub(super) fn prove<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Option<Vec<u8>> {
        let fixed = |prove: &dyn Fn() -> Result<HinokiProof, String>| {
            with_fixed_randomness(FIXED_RANDOMNESS_KEY, prove)
                .ok()
                .map(|proof| proof.to_bytes())
        };
        let expected = fixed(&|| {
            self.stock
                .prove_circuit_with_binary(circuit, instance, inputs)
        });
        for key in [&self.device, &self.read_back] {
            let proof = fixed(&|| key.prove_circuit_with_binary(circuit, instance, inputs));
            assert_eq!(proof, expected);
        }
        #[cfg(feature = "device-prover")]
        {
            FRAMES.with(|frames| frames.replace(self.frames.clone()));
            let lent = self.split.synthesize(circuit, instance).and_then(|advice| {
                with_fixed_randomness(FIXED_RANDOMNESS_KEY, || {
                    self.split
                        .prove_with_device(advice, instance, inputs, TEST_DEVICE)
                })
            });
            assert_eq!(lent.ok().map(|proof| proof.to_bytes()), expected);
        }
        expected
    }

    /// Whether the stock verifier accepts `bytes` as a proof for `instance`.
    pub(super) fn verify(&self, instance: &[&[Fp]], bytes: &[u8]) -> bool {
        HinokiProof::from_bytes(&self.stock, bytes)
            .is_some_and(|proof| self.stock.verify(instance, &proof))
    }
}

/// The frames of a frames file that `DeviceKey::into_bytes_and_frames`
/// wrote.
#[cfg(all(feature = "device-key", feature = "device-prover"))]
fn split_frames(file: &[u8]) -> Vec<Vec<u8>> {
    let word = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().unwrap()) as usize;
    let count = word(0);
    let mut end = 4 + 4 * count;
    (0..count)
        .map(|frame| {
            end += word(4 + 4 * frame);
            file[end - word(4 + 4 * frame)..end].to_vec()
        })
        .collect()
}

#[cfg(all(feature = "device-key", feature = "device-prover"))]
thread_local! {
    /// The frames [`TEST_DEVICE`] lends on this thread.
    static FRAMES: core::cell::RefCell<Vec<Vec<u8>>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// A device without a generator, since the tests fix the randomness, that
/// lends row-image buffers of [`IMAGE_CACHE_CAPACITIES`] and the frames in
/// [`FRAMES`].
#[cfg(all(feature = "device-key", feature = "device-prover"))]
const TEST_DEVICE: Device = Device {
    fill_random: |_| false,
    image_cache_buffers: |_| {
        IMAGE_CACHE_CAPACITIES
            .iter()
            .map(|&capacity| Vec::with_capacity(capacity))
            .collect()
    },
    schedule_frame: |index, visit| FRAMES.with(|frames| visit(&frames.borrow()[index])),
};

/// A satisfying [`Words`] assignment with its public output and binary inputs.
#[cfg(feature = "device-key")]
fn words_witness() -> (Words, [Fp; 1], Vec<bool>) {
    words_witness_of(0xb5, 0x6e)
}

/// [`words_witness`] for the inputs `x` and `y`.
#[cfg(feature = "device-key")]
fn words_witness_of(x: u8, y: u8) -> (Words, [Fp; 1], Vec<bool>) {
    let words = Words {
        x,
        y,
        z: mix(x, y),
        w: Fp::ZERO,
    };
    let public = [Fp::from(u64::from(words.z))];
    let inputs = word_inputs(x, y, words.w.to_repr());
    (words, public, inputs)
}

// A device key's proofs, and those of a copy read back from its bytes, equal
// the stock key's byte for byte under the same randomness, so they pass the
// same checks under the stock verifier.
#[cfg(feature = "device-key")]
#[test]
fn device_key_proves_as_the_stock_key() {
    let keys = DeviceKeys::new(separated_word_key);
    check_words(
        |cells, public, inputs| keys.prove(cells, &[public], inputs),
        |public, bytes| keys.verify(&[public], bytes),
    );
}

#[cfg(all(feature = "device-key", feature = "device-prover"))]
#[test]
fn device_proofs_accept_reloaded_advice_and_report_missing_witness_cells() {
    let circuit = Cells([true, false, true]);
    let instance: &[&[Fp]] = &[&[Fp::ONE]];
    let key = |binary| {
        HinokiKey::from_circuit_with_separated_binary(
            4,
            &circuit,
            b"device advice selection",
            InstanceShape::unbounded([1]),
            binary,
            OpeningProfile {
                ladder: "beep-mask-pallas-compact:6-8",
                row_log: Some(16),
                recursive_k: 3,
                query_grinding: 0,
                final_log: 0,
                fold_raise: 0,
            },
        )
        .unwrap()
    };
    let stock = key(BinaryCircuit::default());
    let device = key(BinaryCircuit::default()).into_device();
    let reloaded = DeviceKey::from_bytes(&device.to_bytes(), device.domain()).unwrap();
    assert_eq!(device.key_digest(), reloaded.key_digest());
    let proof = with_fixed_randomness(FIXED_RANDOMNESS_KEY, || {
        let advice = reloaded.synthesize(&circuit, instance).unwrap();
        device.prove_with_device(advice, instance, &[], TEST_DEVICE)
    })
    .unwrap();
    assert!(stock.verify(instance, &proof));

    let mut builder = BinaryCircuitBuilder::new();
    let bit = builder.input().unwrap();
    builder.bind((0, 0), &[bit]).unwrap();
    let bound = key(builder.build().unwrap()).into_device();
    let advice = reloaded.synthesize(&circuit, instance).unwrap();
    let error = bound
        .prove_with_device(advice, instance, &[true], TEST_DEVICE)
        .unwrap_err();
    assert_eq!(error, "missing advice cell required by the witness");
}

// A device's generator is a device proof's only randomness: without entropy
// the proof fails, and with it the stock verifier accepts the proof.
#[cfg(all(feature = "device-key", feature = "device-prover"))]
#[test]
fn device_proof_draws_randomness_only_from_the_device() {
    use rand::{TryRng, rngs::SysRng};

    let keys = DeviceKeys::new(separated_word_key);
    let (words, public, inputs) = words_witness();
    FRAMES.with(|frames| frames.replace(keys.frames.clone()));
    let prove = |device| {
        let advice = keys.split.synthesize(&words, &[&public]).unwrap();
        keys.split
            .prove_with_device(advice, &[&public], &inputs, device)
    };
    assert!(prove(TEST_DEVICE).is_err());
    let proof = prove(Device {
        fill_random: |seed| SysRng.try_fill_bytes(seed).is_ok(),
        ..TEST_DEVICE
    })
    .unwrap();
    assert!(keys.verify(&[&public], &proof.to_bytes()));
}

// A generator stuck on one output still gives proofs without publishing
// the generator's output.
#[cfg(all(feature = "device-key", feature = "device-prover"))]
#[test]
fn a_stuck_generator_does_not_publish_its_output() {
    const STUCK: u8 = 0xa7;
    let device = Device {
        fill_random: |seed| {
            seed.fill(STUCK);
            true
        },
        ..TEST_DEVICE
    };
    let keys = DeviceKeys::new(separated_word_key);
    FRAMES.with(|frames| frames.replace(keys.frames.clone()));
    for (x, y) in [(0xb5, 0x6e), (0xb4, 0x6e)] {
        let (words, public, inputs) = words_witness_of(x, y);
        let advice = keys.split.synthesize(&words, &[&public]).unwrap();
        let proof = keys
            .split
            .prove_with_device(advice, &[&public], &inputs, device)
            .unwrap()
            .to_bytes();
        assert!(keys.verify(&[&public], &proof));
        assert!(!proof.windows(32).any(|window| window == [STUCK; 32]));
    }
}

// `DeviceKey::from_bytes` reads only bytes of its own format version, for
// the domain it is given, with nothing after the key or after its digest.
// The changed keys end with their own digests, so it is these checks that
// refuse them.
#[cfg(feature = "device-key")]
#[test]
fn device_key_bytes_reject_another_version_domain_or_a_trailing_byte() {
    let device = separated_word_key().into_device();
    let (bytes, domain) = (device.to_bytes(), device.domain());
    assert!(DeviceKey::from_bytes(&bytes, domain).is_some());
    let digest = DeviceKey::bytes_digest(&bytes).expect("a key's bytes end with their digest");
    let body = &bytes[..bytes.len() - digest.len()];
    let sealed = |body: Vec<u8>| crate::lowmem::seal(body);
    assert_eq!(sealed(body.to_vec()), bytes);
    // The first byte is the format version.
    let mut version = body.to_vec();
    version[0] = !version[0];
    assert!(DeviceKey::from_bytes(&sealed(version), domain).is_none());
    assert!(DeviceKey::from_bytes(&bytes, b"another domain").is_none());
    let trailing = sealed([body, &[0]].concat());
    assert!(DeviceKey::from_bytes(&trailing, domain).is_none());
    let trailing = [&bytes[..], &[0]].concat();
    assert!(DeviceKey::from_bytes(&trailing, domain).is_none());
}

/// The corrupted key test flips a bit in every byte this far apart, and in
/// every byte of the digest.
#[cfg(feature = "device-key")]
const FLIPPED_BYTE_STRIDE: usize = 61;

// `DeviceKey::from_bytes` reads no key whose bytes changed after
// `DeviceKey::to_bytes` wrote them, whether the change is in the version,
// the key or the digest that ends them, or cut the bytes short.
#[cfg(feature = "device-key")]
#[test]
fn device_key_bytes_reject_a_corrupted_key() {
    let device = separated_word_key().into_device();
    let (bytes, domain) = (device.to_bytes(), device.domain());
    let digest = DeviceKey::bytes_digest(&bytes).expect("a key's bytes end with their digest");
    let key_end = bytes.len() - digest.len();
    assert_eq!(digest[..], bytes[key_end..]);
    for at in (0..key_end)
        .step_by(FLIPPED_BYTE_STRIDE)
        .chain(key_end..bytes.len())
    {
        let mut flipped = bytes.clone();
        flipped[at] ^= 1 << (at % 8);
        assert!(DeviceKey::bytes_digest(&flipped).is_none(), "byte {at}");
        assert!(
            DeviceKey::from_bytes(&flipped, domain).is_none(),
            "byte {at}"
        );
    }
    for len in [0, 1, digest.len(), key_end, bytes.len() - 1] {
        assert!(
            DeviceKey::bytes_digest(&bytes[..len]).is_none(),
            "{len} bytes"
        );
        assert!(
            DeviceKey::from_bytes(&bytes[..len], domain).is_none(),
            "{len} bytes"
        );
    }
}

/// Capacities of the buffers the image cache test lends, odd and empty ones
/// among them, so the cached rows stop partway through a buffer.
#[cfg(feature = "device-key")]
const IMAGE_CACHE_CAPACITIES: &[usize] = &[3, 0, 1001, 7];

// With buffers lent for its BitZ row images, as a device build lends them,
// a device key still proves as the stock key.
#[cfg(feature = "device-key")]
#[test]
fn device_key_proves_as_the_stock_key_with_an_image_cache() {
    let keys = DeviceKeys::new(separated_word_key);
    let (words, public, inputs) = words_witness();
    let bytes = with_image_cache(IMAGE_CACHE_CAPACITIES, || {
        keys.prove(&words, &[&public], &inputs)
    })
    .expect("a proof with cached row images");
    assert!(keys.verify(&[&public], &bytes));
}

// A device that lends row-image buffers with something left in them proves
// as the stock key too: the prover empties each buffer before it fills it.
#[cfg(all(feature = "device-key", feature = "device-prover"))]
#[test]
fn device_proof_empties_the_image_buffers_it_is_lent() {
    let keys = DeviceKeys::new(separated_word_key);
    let (words, public, inputs) = words_witness();
    let expected = keys.prove(&words, &[&public], &inputs);
    assert!(expected.is_some());
    let stale = Device {
        image_cache_buffers: |_| {
            IMAGE_CACHE_CAPACITIES
                .iter()
                .map(|&capacity| {
                    let mut buffer = Vec::with_capacity(capacity);
                    buffer.resize(capacity / 2, u128::MAX);
                    buffer
                })
                .collect()
        },
        ..TEST_DEVICE
    };
    let advice = keys.split.synthesize(&words, &[&public]).unwrap();
    let proof = with_fixed_randomness(FIXED_RANDOMNESS_KEY, || {
        keys.split
            .prove_with_device(advice, &[&public], &inputs, stale)
    });
    assert_eq!(proof.ok().map(|proof| proof.to_bytes()), expected);
}

// A proof whose schedule frames don't come back fails instead of stopping
// the program: when the device lends no frame, an empty one or a cut one,
// when it lends them for the witness but not for the ring switch after it,
// and when a key that left its frames behind proves without a device.
#[cfg(all(feature = "device-key", feature = "device-prover"))]
#[test]
fn a_proof_fails_without_the_keys_schedule_frames() {
    thread_local! {
        /// Frames the device that stops lending them has been asked for.
        static ASKED: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    }
    let keys = DeviceKeys::new(separated_word_key);
    let (words, public, inputs) = words_witness();
    FRAMES.with(|frames| frames.replace(keys.frames.clone()));
    let prove = |device| {
        let advice = keys.split.synthesize(&words, &[&public]).unwrap();
        with_fixed_randomness(FIXED_RANDOMNESS_KEY, || {
            keys.split
                .prove_with_device(advice, &[&public], &inputs, device)
        })
    };
    let names_the_frame = |proof: Result<HinokiProof, String>| {
        proof.is_err_and(|error| error.contains("schedule frame"))
    };
    assert!(prove(TEST_DEVICE).is_ok());
    let none = Device {
        schedule_frame: |_, _| (),
        ..TEST_DEVICE
    };
    let empty = Device {
        schedule_frame: |_, visit| visit(&[]),
        ..TEST_DEVICE
    };
    let cut = Device {
        schedule_frame: |index, visit| {
            FRAMES.with(|frames| {
                let frame = &frames.borrow()[index];
                visit(&frame[..frame.len() - 1])
            })
        },
        ..TEST_DEVICE
    };
    for device in [none, empty, cut] {
        assert!(names_the_frame(prove(device)));
    }
    // The witness reads every frame once, then the ring switch stops at the
    // first frame it asks for.
    let once = Device {
        schedule_frame: |index, visit| {
            let asked = ASKED.with(|asked| asked.replace(asked.get() + 1));
            FRAMES.with(|frames| {
                let frames = frames.borrow();
                if asked < frames.len() {
                    visit(&frames[index]);
                }
            })
        },
        ..TEST_DEVICE
    };
    assert!(prove(once).is_err());
    assert_eq!(ASKED.with(|asked| asked.get()), keys.frames.len() + 1);
    assert!(names_the_frame(keys.split.prove_circuit_with_binary(
        &words,
        &[&public],
        &inputs
    )));
}

/// Bits per word of the word additions in [`chain_circuit`].
#[cfg(feature = "device-key")]
const WORD32: usize = u32::BITS as usize;

/// Gate counts of the [`chain_circuit`]s the device key test proves. Each
/// gate also schedules its derived operand, so the schedules span three and
/// five chunks of `lowmem::compact::CHUNK_STEPS`.
#[cfg(feature = "device-key")]
const CHAIN_GATES: [usize; 2] = [1025, 2500];

/// A binary circuit for [`Words`] that binds `w` and adds its two low 32-bit
/// words, `s = a + b`, and all three, `a + b + s`. It binds the low bytes of
/// `s` and of the three-word sum to `z` and `y`, then chains `gates` product
/// gates, each with a derived operand, over the sums and `w`.
#[cfg(feature = "device-key")]
fn chain_circuit(gates: usize) -> BinaryCircuit {
    let mut builder = BinaryCircuitBuilder::new();
    let w: Vec<_> = (0..Fp::NUM_BITS)
        .map(|_| builder.input().unwrap())
        .collect();
    let word = |i: usize| -> [BinaryWire; WORD32] {
        std::array::from_fn(|bit| w[WORD32 * i + bit].clone())
    };
    let (a, b) = (word(0), word(1));
    let s = builder.add_words(&[&a, &b]).unwrap();
    let t = builder.add_words(&[&a, &b, &s]).unwrap();
    let pool: Vec<_> = s.iter().chain(&t).chain(&w).cloned().collect();
    let mut chain = pool[0].clone();
    for i in 0..gates {
        let parity = builder.xor(&chain, &pool[(i + 1) % pool.len()]).unwrap();
        let left = builder.derive(parity).unwrap();
        let linear = builder
            .xor(
                &pool[(i + 2) % pool.len()],
                &BinaryWire::constant(i % 2 == 0),
            )
            .unwrap();
        chain = builder
            .assign(linear, Some([left, pool[(i + 3) % pool.len()].clone()]))
            .unwrap();
    }
    for (row, bits) in [(1, &t[..BYTE]), (2, &s[..BYTE]), (3, &w[..])] {
        builder.bind((0, row), bits).unwrap();
    }
    builder.build().unwrap()
}

// A device key whose schedule spans several zstd frames and holds word
// additions proves as the stock key, also after a round trip through bytes.
#[cfg(feature = "device-key")]
#[test]
fn device_key_proves_long_schedules_as_the_stock_key() {
    let (a, b) = (0xfedc_ba98u32, 0x8765_4321u32);
    let s = a.wrapping_add(b);
    let words = Words {
        x: 0,
        y: a.wrapping_add(b).wrapping_add(s) as u8,
        z: s as u8,
        w: Fp::from(u64::from(a) | (u64::from(b) << WORD32)),
    };
    let public = [Fp::from(u64::from(words.z))];
    // The chain's only inputs are `w`'s bits, which follow `x` and `y` here.
    let inputs = word_inputs(0, 0, words.w.to_repr())[2 * BYTE..].to_vec();
    for gates in CHAIN_GATES {
        let keys = DeviceKeys::new(|| {
            HinokiKey::from_circuit_with_separated_binary(
                4,
                &Words::default(),
                b"test chained words",
                InstanceShape::unbounded([1]),
                chain_circuit(gates),
                word_profile("beep-mask-pallas-compact:6-8", Some(16)),
            )
            .unwrap()
        });
        let bytes = keys
            .prove(&words, &[&public], &inputs)
            .expect("a chain proof");
        assert!(keys.verify(&[&public], &bytes), "{gates} gates");
    }
}

/// The circuit of `shape` over `w`'s bits, with eight more gates that are
/// bound to `z` and an addition after them, so the schedule ends with one.
/// Returns the circuit and the first slot bound to `z`.
#[cfg(feature = "device-key")]
fn shaped_circuit(shape: crate::lowmem::compact::tests::Shape) -> (BinaryCircuit, usize) {
    let inputs = Fp::NUM_BITS as usize;
    let (mut builder, pool) = crate::lowmem::compact::tests::schedule(inputs, shape);
    let last = pool.len() - 1;
    let z: Vec<_> = (0..BYTE)
        .map(|i| {
            let linear = builder.xor(&pool[last - i], &pool[i]).unwrap();
            let factors = [pool[last - i - BYTE].clone(), pool[i + BYTE].clone()];
            builder.assign(linear, Some(factors)).unwrap()
        })
        .collect();
    let first = builder.wire_index(&z[0]).unwrap();
    let word = |start: usize| -> [BinaryWire; WORD32] {
        std::array::from_fn(|bit| pool[start + bit].clone())
    };
    builder.add_words(&[&word(0), &word(WORD32)]).unwrap();
    builder.bind((0, 2), &z).unwrap();
    builder.bind((0, 3), &pool[..inputs]).unwrap();
    (builder.build().unwrap(), first)
}

// A device key proves as the stock key, also after a round trip through
// bytes, whichever bound closes its schedule's chunks: their steps, their
// wires or their addition operand bits. Some shapes have steps of more wires
// than the schedule's predictor holds.
#[cfg(feature = "device-key")]
#[test]
fn device_key_proves_every_schedule_shape_as_the_stock_key() {
    let w = Fp::from(0xfedc_ba98_7654_3210) * Fp::from(0x1234_5678_9abc_def1) + Fp::from(7);
    // The schedule's only inputs are `w`'s bits, which follow `x` and `y` here.
    let inputs = word_inputs(0, 0, w.to_repr())[2 * BYTE..].to_vec();
    for shape in crate::lowmem::compact::tests::SHAPES {
        let (circuit, first) = shaped_circuit(shape);
        let bits = circuit.evaluate(&inputs).unwrap();
        let z = (0..BYTE).fold(0, |z, i| z | (u8::from(bits[first + i]) << i));
        let words = Words { x: 0, y: 0, z, w };
        let public = [Fp::from(u64::from(z))];
        let keys = DeviceKeys::new(|| {
            HinokiKey::from_circuit_with_separated_binary(
                4,
                &Words::default(),
                b"test shaped schedules",
                InstanceShape::unbounded([1]),
                circuit.clone(),
                word_profile("beep-mask-pallas-compact:6-8", Some(16)),
            )
            .unwrap()
        });
        let bytes = keys
            .prove(&words, &[&public], &inputs)
            .expect("a proof of the schedule");
        assert!(keys.verify(&[&public], &bytes), "{shape:?}");
    }
}

/// Proofs the thread pool test makes at once, every third with the stock key.
#[cfg(all(feature = "device-key", feature = "multicore"))]
const POOL_PROOFS: usize = 24;

// Device and stock proofs made on the thread pool each prove in their own
// mode. A pool thread that waits on one proof's work can make another proof
// meanwhile, and the mode is read only on the thread that called the prover.
#[cfg(all(feature = "device-key", feature = "multicore"))]
#[test]
fn device_and_stock_proofs_share_the_thread_pool() {
    use crate::multicore::prelude::*;

    let (stock, device) = (separated_word_key(), separated_word_key().into_device());
    let (words, public, inputs) = words_witness();
    let rejected: Vec<_> = (0..POOL_PROOFS)
        .into_par_iter()
        .filter(|proof| {
            let proof = if proof % 3 == 0 {
                stock.prove_circuit_with_binary(&words, &[&public], &inputs)
            } else {
                device.prove_circuit_with_binary(&words, &[&public], &inputs)
            };
            !proof.is_ok_and(|proof| stock.verify(&[&public], &proof))
        })
        .collect();
    assert_eq!(rejected, []);
}

/// [`Words`] that makes and checks a stock proof of the same witness while it
/// synthesizes, so both run on the thread of the proof.
#[cfg(feature = "device-key")]
struct NestedWords<'a> {
    words: Words,
    key: &'a HinokiKey,
    public: &'a [Fp],
    inputs: &'a [bool],
}

#[cfg(feature = "device-key")]
impl Circuit<Fp> for NestedWords<'_> {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            words: Words::default(),
            ..*self
        }
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        Words::configure(meta)
    }

    fn synthesize(&self, config: Self::Config, layouter: impl Layouter<Fp>) -> Result<(), Error> {
        let proof = self
            .key
            .prove_circuit_with_binary(&self.words, &[self.public], self.inputs)
            .unwrap();
        assert!(self.key.verify(&[self.public], &proof));
        self.words.synthesize(config, layouter)
    }
}

// A stock proof and its check that run on a device proof's thread, here from
// the circuit's synthesizer, work, and the device proof still does after them.
#[cfg(feature = "device-key")]
#[test]
fn a_stock_key_works_during_a_device_proof() {
    let (key, device) = (separated_word_key(), separated_word_key().into_device());
    let (words, public, inputs) = words_witness();
    let circuit = NestedWords {
        words,
        key: &key,
        public: &public,
        inputs: &inputs,
    };
    let proof = device
        .prove_circuit_with_binary(&circuit, &[&public], &inputs)
        .unwrap();
    assert!(key.verify(&[&public], &proof));
}

#[test]
fn prepared_verifier_accepts_original_proofs_and_rejects_changed_inputs() {
    let key = |circuit| {
        HinokiKey::from_circuit_with_separated_binary(
            4,
            &Words::default(),
            b"test separated words",
            InstanceShape::unbounded([1]),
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
            InstanceShape::unbounded([1]),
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

    // Either form of the circuit accepts the other's proofs.
    for (prover, verifier) in [(&prover, &verifier), (&verifier, &prover)] {
        for y in [false, true] {
            let public = [Fp::from(u64::from(!y))];
            let proof = prover
                .prove_circuit_with_binary(&Cells([true, y, !y]), &[&public], &[true, y])
                .unwrap();
            let proof = HinokiProof::from_bytes(verifier, &proof.to_bytes()).unwrap();
            assert!(verifier.verify(&[&public], &proof));
            assert!(!verifier.verify(&[&[Fp::ONE - public[0]]], &proof));
        }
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
        let shape = InstanceShape::unbounded([1]);
        let key = if separated {
            HinokiKey::from_circuit_with_separated_binary(
                4, &cells, b"grid", shape, binary, profile,
            )
            .unwrap()
        } else {
            let mut cs = ConstraintSystem::default();
            let config = Cells::configure(&mut cs);
            let data = halo2_proofs::plonk::backend::assemble(4, cs, config, &cells).unwrap();
            let relation = Relation::compile_with_binary(&data, shape, binary, false).unwrap();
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
            InstanceShape::unbounded([1]),
            builder.build().unwrap(),
            profile,
        )
    };
    // Only the arithmetic prefix is sized for the arithmetic opening, so both
    // of these fit the smaller domain.
    for bits in [1_579_265, 1_598_720] {
        let key = compile(bits).unwrap();
        assert_eq!(key.opening_columns(), (1, 32));
        assert_eq!(key.packed_words(), 1 << 14);
    }
    // The next bit doubles the domain.
    let key = compile(1_598_721).unwrap();
    assert_eq!(key.opening_columns(), (1, 32));
    assert_eq!(key.packed_words(), 1 << 15);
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
            InstanceShape::unbounded([1]),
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
                InstanceShape::unbounded([1]),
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
            InstanceShape::unbounded([1]),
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
        stripped.discard_witness_tables();
        assert_eq!(
            (stripped.gate_count(), stripped.product_count()),
            (650, 650)
        );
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
    layered_circuit_with(builder, depth, false)
}

/// When `repeat`, the first temporary of each block multiplies its left
/// factor by itself.
fn layered_circuit_with(
    mut builder: BinaryCircuitBuilder,
    depth: usize,
    repeat: bool,
) -> BinaryCircuit {
    let x = builder.input().unwrap();
    let y = builder.input().unwrap();
    let mut output = x.clone();
    // Eight grouped blocks, a scalar tail and a dependency across each boundary.
    for _ in 0..10 {
        builder.projection_boundary();
        for lane in 0..65 {
            let a = builder.input().unwrap();
            let b = builder.input().unwrap();
            let mut carry = output.clone();
            for _ in 0..depth {
                let right = if repeat && lane == 0 { &carry } else { &b }.clone();
                carry = builder.transient(a.clone(), [carry, right]).unwrap();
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
    let data = halo2_proofs::plonk::backend::assemble(4, cs, config, &Cells::default()).unwrap();
    let relation = Relation::compile_binary(
        &data,
        InstanceShape::unbounded([1]),
        circuit,
        false,
        separated.then_some(1 << 16),
    )
    .unwrap();
    HinokiKey::from_relation(relation, b"layered products", profile).unwrap()
}

#[test]
fn layered_products_round_trip_with_full_and_stripped_keys() {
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
        assert_eq!(circuit.temporary_levels(), vec![650; depth]);
        assert_eq!(
            circuit.projection.as_ref().is_some_and(|p| p.is_aligned()),
            aligned
        );
        let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[depth as u8; 32]);
        let inputs: Vec<bool> = (0..circuit.input_count()).map(|_| rng.r#gen()).collect();
        let mut out = inputs[0];
        for pair in inputs[2..].as_chunks::<2>().0 {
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
        assert_eq!(
            verifier.verify_group(&[(&[public.as_slice()], &decoded); 4]),
            Some([true; 4])
        );
        assert!(!verifier.verify(&[&[Fp::from(u64::from(!out))]], &decoded));
        assert!(verifier.decode_proof(&bytes[..bytes.len() - 1]).is_none());
    }
}

/// Temporaries beside chains of derived wires, with a constant factor on odd
/// lanes and one temporary read across a block boundary. When `nested`, a
/// second temporary in each lane reads the first.
fn derived_layered_circuit(mut builder: BinaryCircuitBuilder, nested: bool) -> BinaryCircuit {
    let x = builder.input().unwrap();
    let y = builder.input().unwrap();
    let mut output = x.clone();
    let mut last = None;
    for _ in 0..10 {
        builder.projection_boundary();
        for lane in 0..65 {
            let a = builder.input().unwrap();
            // A temporary reads the second of two chained derived wires.
            let d = builder.derive(output.clone().xor(&a).unwrap()).unwrap();
            let d = builder.derive(d.xor(&y).unwrap()).unwrap();
            let right = if lane % 2 == 0 {
                y.clone()
            } else {
                BinaryWire::constant(true)
            };
            let mut t = builder.transient(a.clone(), [d, right]).unwrap();
            if nested {
                t = builder.transient(t.clone(), [t, a.clone()]).unwrap();
            }
            // The gate reads the temporary directly and through another chain.
            let e = builder.derive(t.clone().xor(&output).unwrap()).unwrap();
            let e = builder.derive(e.xor(&a).unwrap()).unwrap();
            output = builder.assign(t.clone(), Some([t.clone(), e])).unwrap();
            last = Some(t);
        }
    }
    builder.projection_boundary();
    let output = builder
        .assign(output.xor(&last.unwrap()).unwrap(), None)
        .unwrap();
    for (row, bit) in [x, y, output].into_iter().enumerate() {
        builder.bind((0, row), &[bit]).unwrap();
    }
    builder.build().unwrap()
}

// The prover and both verifiers substitute derived wires around each layer
// of temporaries: before it where they read a temporary, after it where a
// temporary reads them, and last first where one derived wire reads another.
#[test]
fn temporaries_round_trip_beside_derived_wires() {
    use proptest::{
        prelude::Rng,
        test_runner::{RngAlgorithm, TestRng},
    };

    for (nested, aligned, separated) in [
        (false, true, true),
        (false, true, false),
        (false, false, true),
        (true, false, true),
    ] {
        let builder = BinaryCircuitBuilder::new();
        let circuit = derived_layered_circuit(
            if aligned {
                builder.require_aligned_projection()
            } else if nested {
                builder.with_aligned_projection()
            } else {
                builder
            },
            nested,
        );
        assert_eq!(
            circuit.temporary_levels(),
            vec![650; if nested { 2 } else { 1 }]
        );
        assert_eq!(
            circuit.projection.as_ref().is_some_and(|p| p.is_aligned()),
            aligned
        );
        let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[u8::from(nested); 32]);
        let inputs: Vec<bool> = (0..circuit.input_count()).map(|_| rng.r#gen()).collect();
        let (mut out, mut last) = (inputs[0], false);
        for (step, &a) in inputs[2..].iter().enumerate() {
            let right = step % 65 % 2 == 1 || inputs[1];
            let mut t = a ^ ((out ^ a ^ inputs[1]) & right);
            if nested {
                t ^= t & a;
            }
            out = t ^ (t & (t ^ out ^ a));
            last = t;
        }
        out ^= last;
        let key = layered_key(circuit, separated);
        let public = [Fp::from(u64::from(out))];
        let proof = key
            .prove_circuit_with_binary(&Cells([inputs[0], inputs[1], out]), &[&public], &inputs)
            .unwrap();
        assert!(key.verify(&[&public], &proof));
        let verifier = key.into_verifier();
        let decoded = verifier.decode_proof(&proof.to_bytes()).unwrap();
        assert!(verifier.verify(&[&public], &decoded));
        assert_eq!(
            verifier.verify_group(&[(&[public.as_slice()], &decoded); 4]),
            Some([true; 4])
        );
        assert!(!verifier.verify(&[&[Fp::from(u64::from(!out))]], &decoded));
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
    assert_eq!(circuit.product_count(), 0);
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
fn full_and_stripped_keys_reject_an_incorrect_temporary_product() {
    let circuit = layered_circuit(BinaryCircuitBuilder::new().require_aligned_projection(), 1);
    let mut inputs = vec![false; circuit.input_count()];
    inputs[0] = true;
    inputs[2] = true;
    // The first temporary uses 1 AND 0. All subsequent gates copy its output.
    assert_eq!(circuit.evaluate(&inputs).unwrap().last(), Some(&false));
    let mut key = layered_key(circuit, true);
    // Keep the verifier's digest and transcript. Change only the prover's
    // first temporary to use 1 AND 1, then bind the resulting incorrect output.
    // The other blocks change alike so that they still form one group, and
    // their temporaries still copy the output.
    let builder = BinaryCircuitBuilder::new().require_aligned_projection();
    let mut wrong = layered_circuit_with(builder, 1, true);
    let circuit = &mut key.relation.binary;
    std::mem::swap(&mut circuit.projection, &mut wrong.projection);
    assert_eq!(circuit.evaluate(&inputs).unwrap().last(), Some(&true));
    let public = [Fp::ONE];
    let proof = key
        .prove_circuit_with_binary(&Cells([true, false, true]), &[&public], &inputs)
        .unwrap();
    std::mem::swap(&mut key.relation.binary.projection, &mut wrong.projection);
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

// Only input bits 0 and 2 were set. The final public bit is zero.
#[test]
fn layered_products_verify_the_pinned_proof() {
    let circuit = layered_circuit(BinaryCircuitBuilder::new().require_aligned_projection(), 1);
    let input_count = circuit.input_count();
    let mut stripped = circuit.clone();
    stripped.discard_witness_tables();
    assert_eq!(stripped.temporary_count(), 650);

    let key = layered_key(circuit, true);
    assert_eq!(
        blake2s_simd::Hash::from(key.key_digest()).to_hex().as_str(),
        "f2e424d595b4645f46e7673b48b3ea3a89a83a581308b17b7b61c7741b126bf1"
    );
    let public = [Fp::ZERO];
    let bytes = super::known_answers::check_stored_proof(&key, "layered.proof", &[&public], || {
        let mut inputs = vec![false; input_count];
        inputs[0] = true;
        inputs[2] = true;
        key.prove_circuit_with_binary(&Cells([true, false, false]), &[&public], &inputs)
    });
    let verifier = key.into_verifier();
    let decoded = verifier.decode_proof(&bytes).unwrap();
    assert!(verifier.verify(&[&[Fp::ZERO]], &decoded));
    assert!(!verifier.verify(&[&[Fp::ONE]], &decoded));
}

#[cfg(feature = "device-key")]
#[test]
fn fixed_randomness_proof_matches_reference_build() {
    let keys = DeviceKeys::new(separated_word_key);
    let (cells, public, inputs) = words_witness();
    let bytes = keys
        .prove(&cells, &[&public], &inputs)
        .expect("fixed-randomness proof");
    assert!(keys.verify(&[&public], &bytes));
    // Every build produces these bytes with FIXED_RANDOMNESS_KEY.
    assert_eq!(
        (bytes.len(), blake3::hash(&bytes).to_hex().as_str()),
        (
            55_306,
            "9e2607ca34fd310177ec62d7b32768bd68e304f75e0daac078d82002836741af",
        )
    );
}
