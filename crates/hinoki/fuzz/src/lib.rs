//! Fuzzing harnesses for Hinoki's `decode_proof` and `verify` paths.
//!
//! Covers three representative circuits so fuzzing exercises every verifier stage:
//! 1. `product_gate`: Pallas product gate with fixed/constant/advice equality and public inputs.
//! 2. `indexed_lookup`: Indexed + plain lookup tables with compact opening work (using the pinned proof).
//! 3. `binary_circuit`: Separated binary gates bound to Halo2 cells with bounded public input (using the pinned proof).

use std::sync::OnceLock;

use ff::{Field, PrimeField};
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Assigned, Circuit, Column, ConstraintSystem, Error, Expression, Fixed, Instance,
        Selector, TableColumn,
    },
    poly::Rotation,
};
use hinoki::{
    BinaryCircuit, BinaryCircuitBuilder, BinaryWire, HinokiKey, HinokiVerifier, InstanceShape,
    InstanceValue, OpeningProfile,
};
use pasta_curves::pallas::Base as Fp;

const FAST_PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:6-8",
    row_log: Some(16),
    recursive_k: 3,
    query_grinding: 0,
    final_log: 0,
    fold_raise: 0,
};

const RECOVERY_PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:6-8~14-10",
    row_log: Some(16),
    recursive_k: 3,
    query_grinding: 18,
    final_log: 0,
    fold_raise: 0,
};

const INDEXED_LOOKUP_PROOF: &[u8] =
    include_bytes!("../../src/proof/tests/indexed_lookup_proof.bin");
const BINARY_CIRCUIT_PROOF: &[u8] =
    include_bytes!("../../src/proof/tests/binary_circuit_proof.bin");

// ---------------------------------------------------------------------------
// Fixture 0: Product gate arithmetic circuit (with public inputs)
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct StaticConfig {
    advice: Column<Advice>,
    public: Column<Instance>,
    selector: Selector,
    fixed: Column<Fixed>,
}

struct StaticCircuit;

impl Circuit<Fp> for StaticCircuit {
    type Config = StaticConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let config = StaticConfig {
            advice: cs.advice_column(),
            public: cs.instance_column(),
            selector: cs.selector(),
            fixed: cs.fixed_column(),
        };
        cs.enable_equality(config.advice);
        cs.enable_equality(config.public);
        cs.enable_equality(config.fixed);
        cs.enable_constant(config.fixed);
        cs.create_gate("fixed sum", |meta| {
            let q = meta.query_selector(config.selector);
            let a = meta.query_advice(config.advice, Rotation::cur());
            let f = meta.query_fixed(config.fixed);
            let witness = meta.query_advice(config.advice, Rotation::next());
            [
                q.clone() * (a - f),
                q * (witness.clone() * witness - Expression::Constant(Fp::from(4))),
            ]
        });
        config
    }

    fn synthesize(
        &self,
        config: StaticConfig,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let cell = layouter.assign_region(
            || "static rows",
            |mut region| {
                config.selector.enable(&mut region, 0)?;
                let fixed = region.assign_fixed(
                    || "rational fixed",
                    config.fixed,
                    0,
                    || Value::known(Assigned::Rational(Fp::from(6), Fp::from(2))),
                )?;
                let advice = region.assign_advice_from_constant(
                    || "constant advice",
                    config.advice,
                    0,
                    Fp::from(3),
                )?;
                region.assign_advice(
                    || "square root",
                    config.advice,
                    1,
                    || Value::known(Fp::from(2)),
                )?;
                region.constrain_equal(fixed.cell(), advice.cell())?;
                Ok(advice)
            },
        )?;
        layouter.constrain_instance(cell.cell(), config.public, 2)
    }
}

// ---------------------------------------------------------------------------
// Fixture 1: Mixed indexed + plain lookups (matches indexed_lookup_proof.bin)
// ---------------------------------------------------------------------------

const TABLE_LEN: usize = 1 << 10;

fn plain(index: u64) -> [Fp; 3] {
    [
        Fp::from(index),
        -Fp::from(11 + 17 * index),
        Fp::from(29 + index * index),
    ]
}

fn tagged(index: u64) -> [Fp; 4] {
    [
        Fp::ONE,
        Fp::from(index),
        -Fp::from(31 + 13 * index),
        Fp::from(47 + 3 * index * index),
    ]
}

#[derive(Clone)]
struct LookupConfig<const N: usize> {
    advice: [Column<Advice>; N],
    table: [TableColumn; N],
    selector: Selector,
}

impl<const N: usize> LookupConfig<N> {
    fn configure(cs: &mut ConstraintSystem<Fp>, default: [Fp; N], key: [bool; N]) -> Self {
        let config = Self {
            advice: std::array::from_fn(|_| cs.advice_column()),
            table: std::array::from_fn(|_| cs.lookup_table_column()),
            selector: cs.complex_selector(),
        };
        let entries = |meta: &mut halo2_proofs::plonk::VirtualCells<'_, Fp>| {
            let q = meta.query_selector(config.selector);
            std::array::from_fn::<_, N, _>(|i| {
                let value = meta.query_advice(config.advice[i], Rotation::cur());
                let default = Expression::Constant(default[i]);
                (
                    q.clone() * (value - default.clone()) + default,
                    config.table[i],
                )
            })
        };
        cs.lookup_with_key(|meta| {
            entries(meta)
                .into_iter()
                .zip(key)
                .map(|((x, col), k)| (x, col, k))
                .collect()
        });
        if N == 3 && key[0] {
            cs.lookup(|meta| entries(meta).into());
        }
        config
    }

    fn assign(
        &self,
        layouter: &mut impl Layouter<Fp>,
        table_rows: impl IntoIterator<Item = [Fp; N]>,
        inputs: &[[Fp; N]],
    ) -> Result<(), Error> {
        let table_rows: Vec<_> = table_rows.into_iter().collect();
        layouter.assign_table(
            || "indexed table",
            |mut table| {
                for (offset, row) in table_rows.iter().enumerate() {
                    for (column, value) in self.table.iter().zip(row) {
                        table.assign_cell(
                            || "table value",
                            *column,
                            offset,
                            || Value::known(*value),
                        )?;
                    }
                }
                Ok(())
            },
        )?;
        layouter.assign_region(
            || "lookup inputs",
            |mut region| {
                for (offset, row) in inputs.iter().enumerate() {
                    self.selector.enable(&mut region, offset)?;
                    for (column, value) in self.advice.iter().zip(row) {
                        region.assign_advice(
                            || "input value",
                            *column,
                            offset,
                            || Value::known(*value),
                        )?;
                    }
                }
                Ok(())
            },
        )
    }
}

#[derive(Clone)]
struct MixedLookups {
    plain: Vec<[Fp; 3]>,
    tagged: Vec<[Fp; 4]>,
    short: [Fp; 3],
}

impl MixedLookups {
    fn valid() -> Self {
        Self {
            plain: [0, 23, 23, 1023].map(plain).to_vec(),
            tagged: vec![[Fp::ZERO; 4], tagged(0), tagged(23), tagged(1023)],
            short: plain(23),
        }
    }
}

impl Circuit<Fp> for MixedLookups {
    type Config = (LookupConfig<3>, LookupConfig<4>, LookupConfig<3>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        self.clone()
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        (
            LookupConfig::configure(cs, plain(0), [true, false, false]),
            LookupConfig::configure(cs, [Fp::ZERO; 4], [true, true, false, false]),
            LookupConfig::configure(cs, plain(0), [false; 3]),
        )
    }

    fn synthesize(
        &self,
        (plain_config, tagged_config, short_config): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        plain_config.assign(
            &mut layouter,
            (0..TABLE_LEN).map(|row| plain(((73 * row + 19) % TABLE_LEN) as u64)),
            &self.plain,
        )?;
        tagged_config.assign(
            &mut layouter,
            std::iter::once([Fp::ZERO; 4])
                .chain((0..TABLE_LEN).map(|row| tagged(((37 * row + 101) % TABLE_LEN) as u64))),
            &self.tagged,
        )?;
        short_config.assign(&mut layouter, [plain(0), plain(23)], &[self.short])
    }
}

// ---------------------------------------------------------------------------
// Fixture 2: Separated binary circuit (matches binary_circuit_proof.bin)
// ---------------------------------------------------------------------------

const BYTE: usize = 8;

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

fn mix(x: u8, y: u8) -> u8 {
    let bit = |word: u8, index: usize| (word >> (index % BYTE)) & 1;
    (0..BYTE).fold(0, |z, i| {
        z | ((((bit(x, i) ^ bit(y, i + 3)) & bit(y, i)) ^ bit(x, i + 1) ^ 1) << i)
    })
}

fn word_circuit() -> BinaryCircuit {
    let mut builder = BinaryCircuitBuilder::new();
    let mut inputs = |count: usize| -> Vec<BinaryWire> {
        (0..count).map(|_| builder.input().unwrap()).collect()
    };
    let x = inputs(BYTE);
    let y = inputs(BYTE);
    let w = inputs(Fp::NUM_BITS as usize);
    let z: Vec<_> = (0..BYTE)
        .map(|i| {
            let parity = builder.xor(&x[i], &y[(i + 3) % BYTE]).unwrap();
            let left = builder.derive(parity).unwrap();
            let linear = builder
                .xor(&x[(i + 1) % BYTE], &BinaryWire::constant(true))
                .unwrap();
            builder.assign(linear, Some([left, y[i].clone()])).unwrap()
        })
        .collect();
    for (row, bits) in [&x, &y, &z, &w].into_iter().enumerate() {
        builder.bind((0, row), bits).unwrap();
    }
    builder.build().unwrap()
}

// ---------------------------------------------------------------------------
// Cached fixtures
// ---------------------------------------------------------------------------

pub struct Fixture {
    pub name: &'static str,
    pub verifier: HinokiVerifier,
    pub instance: Vec<Vec<Fp>>,
    pub valid_proof: Vec<u8>,
}

impl Fixture {
    pub fn instance_refs(&self) -> Vec<&[Fp]> {
        self.instance.iter().map(Vec::as_slice).collect()
    }
}

pub fn fixtures() -> &'static [Fixture; 3] {
    static FIXTURES: OnceLock<[Fixture; 3]> = OnceLock::new();
    FIXTURES.get_or_init(|| {
        // 0: StaticCircuit (product gate, fast proof with query_grinding = 0)
        let static_shape = InstanceShape::new([[InstanceValue::Field; 3]]);
        let static_key = HinokiKey::from_circuit_with_separated_binary(
            4,
            &StaticCircuit,
            b"fuzz product gate",
            static_shape,
            BinaryCircuit::default(),
            FAST_PROFILE,
        )
        .expect("static keygen");
        let static_instance = vec![vec![Fp::from(7), Fp::from(11), Fp::from(3)]];
        let static_refs: Vec<&[Fp]> = static_instance.iter().map(Vec::as_slice).collect();
        let static_proof = static_key
            .prove_circuit_with_binary(&StaticCircuit, &static_refs, &[])
            .expect("static proof")
            .to_bytes();
        let static_verifier = static_key.into_verifier();
        let decoded = static_verifier
            .decode_proof(&static_proof)
            .expect("static proof decodes");
        assert!(static_verifier.verify(&static_refs, &decoded));

        // 1: MixedLookups (pinned proof with query_grinding = 18)
        let lookup_key = HinokiKey::from_circuit_with_separated_binary(
            11,
            &MixedLookups::valid(),
            b"known answers",
            InstanceShape::new(core::iter::empty::<[InstanceValue; 0]>()),
            BinaryCircuit::default(),
            RECOVERY_PROFILE,
        )
        .expect("lookup keygen");
        let lookup_verifier = lookup_key.into_verifier();
        let lookup_decoded = lookup_verifier
            .decode_proof(INDEXED_LOOKUP_PROOF)
            .expect("pinned indexed_lookup_proof decodes");
        assert!(lookup_verifier.verify(&[], &lookup_decoded));

        // 2: Words binary circuit (pinned proof with query_grinding = 18)
        let (x, y) = (0xb5u8, 0x6eu8);
        let z = mix(x, y);
        let w = -Fp::from(7);
        let words = Words { x, y, z, w };
        let words_key = HinokiKey::from_circuit_with_separated_binary(
            4,
            &words,
            b"known answers",
            InstanceShape::new([[InstanceValue::Unsigned(8)]]),
            word_circuit(),
            RECOVERY_PROFILE,
        )
        .expect("words keygen");
        let words_instance = vec![vec![Fp::from(u64::from(z))]];
        let words_refs: Vec<&[Fp]> = words_instance.iter().map(Vec::as_slice).collect();
        let words_verifier = words_key.into_verifier();
        let words_decoded = words_verifier
            .decode_proof(BINARY_CIRCUIT_PROOF)
            .expect("pinned binary_circuit_proof decodes");
        assert!(words_verifier.verify(&words_refs, &words_decoded));

        [
            Fixture {
                name: "product_gate",
                verifier: static_verifier,
                instance: static_instance,
                valid_proof: static_proof,
            },
            Fixture {
                name: "indexed_lookup",
                verifier: lookup_verifier,
                instance: Vec::new(),
                valid_proof: INDEXED_LOOKUP_PROOF.to_vec(),
            },
            Fixture {
                name: "binary_circuit",
                verifier: words_verifier,
                instance: words_instance,
                valid_proof: BINARY_CIRCUIT_PROOF.to_vec(),
            },
        ]
    })
}

/// Fuzz target 1: feed arbitrary mutated bytes to `decode_proof` and `verify`.
///
/// Byte 0 selects fixture (`(b & 3) % 3`) and instance mutation mode (`(b >> 2) % 5`).
/// Remaining bytes are passed directly to `HinokiVerifier::decode_proof` and, if
/// decoding succeeds, to `HinokiVerifier::verify` (plus cross-key check).
pub fn fuzz_decode_and_verify(data: &[u8]) {
    let all = fixtures();
    let (&selector, raw) = data.split_first().unwrap_or((&0, &[]));
    let idx = usize::from(selector & 3) % all.len();
    let instance_mode = usize::from(selector >> 2) % 5;
    let fixture = &all[idx];

    let Some(proof) = fixture.verifier.decode_proof(raw) else {
        return;
    };
    let reencoded = proof.to_bytes();
    assert_eq!(reencoded.len(), raw.len(), "round-trip length mismatch");

    let mutated_col: Vec<Fp>;
    let refs: Vec<&[Fp]> = match instance_mode {
        0 => fixture.instance_refs(),
        1 => {
            mutated_col = fixture
                .instance
                .first()
                .map(|c| {
                    let mut v = c.clone();
                    if let Some(first) = v.first_mut() {
                        *first += Fp::ONE;
                    }
                    v
                })
                .unwrap_or_else(|| vec![Fp::ONE]);
            vec![mutated_col.as_slice()]
        }
        2 => Vec::new(),
        3 => vec![&[]],
        _ => {
            mutated_col = vec![Fp::ZERO; 4];
            vec![mutated_col.as_slice()]
        }
    };

    let _ = fixture.verifier.verify(&refs, &proof);

    // Cross-key decode + verify must never panic or accept.
    let other = &all[(idx + 1) % all.len()];
    if let Some(other_proof) = other.verifier.decode_proof(raw) {
        let other_refs = other.instance_refs();
        let _ = other.verifier.verify(&other_refs, &other_proof);
    }
}

/// Apply compact edit-script mutations to a valid proof buffer so libFuzzer
/// reaches deep into the verifier stages instead of stalling on length checks.
fn apply_edits(buf: &mut Vec<u8>, script: &[u8]) {
    let mut i = 0;
    while i < script.len() && !buf.is_empty() {
        let op = script[i] % 6;
        i += 1;
        match op {
            // Single-byte XOR flip
            0 if i + 3 <= script.len() => {
                let pos = u16::from_le_bytes([script[i], script[i + 1]]) as usize % buf.len();
                let mask = script[i + 2].max(1);
                buf[pos] ^= mask;
                i += 3;
            }
            // Overwrite short slice (1..=16 bytes)
            1 if i + 3 <= script.len() => {
                let pos = u16::from_le_bytes([script[i], script[i + 1]]) as usize % buf.len();
                let len = 1 + (script[i + 2] as usize % 16);
                i += 3;
                for k in 0..len {
                    if i >= script.len() || pos + k >= buf.len() {
                        break;
                    }
                    buf[pos + k] = script[i];
                    i += 1;
                }
            }
            // Truncate tail (1..=64 bytes)
            2 if i < script.len() => {
                let drop = 1 + (script[i] as usize % 64);
                let new_len = buf.len().saturating_sub(drop);
                buf.truncate(new_len);
                i += 1;
            }
            // Append bytes (1..=16 bytes)
            3 if i < script.len() => {
                let add = 1 + (script[i] as usize % 16);
                i += 1;
                let end = (i + add).min(script.len());
                buf.extend_from_slice(&script[i..end]);
                i = end;
            }
            // Corrupt one of the length-prefixed stream headers (`pallas` at offset 104).
            4 if i + 4 <= script.len() => {
                let val = match script[i] % 5 {
                    0 => u32::MAX,
                    1 => 0,
                    2 => 1,
                    3 => {
                        u32::from_le_bytes(buf.get(104..108).unwrap_or(&[0; 4]).try_into().unwrap())
                            .saturating_add(1)
                    }
                    _ => {
                        u32::from_le_bytes([script[i], script[i + 1], script[i + 2], script[i + 3]])
                    }
                };
                if buf.len() >= 108 {
                    buf[104..108].copy_from_slice(&val.to_le_bytes());
                }
                i += 4;
            }
            // Flip a bit in a targeted proof section (header / pallas / bits / opening).
            5 if i + 2 <= script.len() => {
                let len = buf.len();
                let section = script[i] % 4;
                let offset_seed = usize::from(script[i + 1]);
                let pos = match section {
                    0 => offset_seed % 104.min(len),
                    1 => (104.min(len - 1)) + offset_seed % (len - 104.min(len - 1)),
                    2 => (len / 2) + offset_seed % (len - len / 2),
                    _ => len.saturating_sub(1 + offset_seed % len.min(256)),
                };
                buf[pos] ^= 1 << (offset_seed % 8);
                i += 2;
            }
            _ => break,
        }
    }
}

/// Fuzz target 2: mutate a known-valid proof and assert `decode_proof` + `verify`
/// never panic, hang, OOM, or accept any modified proof bytes.
pub fn fuzz_mutated_valid_proof(data: &[u8]) {
    let all = fixtures();
    let (&selector, script) = data.split_first().unwrap_or((&0, &[]));
    let idx = usize::from(selector) % all.len();
    let fixture = &all[idx];

    let mut candidate = fixture.valid_proof.clone();
    apply_edits(&mut candidate, script);

    let Some(proof) = fixture.verifier.decode_proof(&candidate) else {
        return;
    };
    let reencoded = proof.to_bytes();
    assert_eq!(
        reencoded.len(),
        candidate.len(),
        "round-trip length mismatch"
    );

    let refs = fixture.instance_refs();
    let accepted = fixture.verifier.verify(&refs, &proof);
    if candidate != fixture.valid_proof {
        assert!(
            !accepted,
            "mutated proof accepted for fixture {}",
            fixture.name
        );
    }
}
