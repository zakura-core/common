use super::super::{HinokiKey, HinokiProof, OpeningProfile, Relation};
use crate::{BinaryCircuit, InstanceShape};
use ff::{Field, PrimeField};
use halo2_proofs::plonk::backend::assemble;
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Expression, Selector, TableColumn},
    poly::Rotation,
};
use pasta_curves::pallas::Base as Fp;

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
pub(super) struct LookupConfig<const N: usize> {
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
            // Reuse the very same columns for membership without a declared key.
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
pub(super) struct MixedLookups {
    plain: Vec<[Fp; 3]>,
    tagged: Vec<[Fp; 4]>,
    table_delta: Fp,
    short: [Fp; 3],
}

impl MixedLookups {
    /// Rows that every table accepts, with a repeated and a disabled one.
    pub(super) fn valid() -> Self {
        Self {
            plain: [0, 23, 23, 1023].map(plain).to_vec(),
            tagged: vec![[Fp::ZERO; 4], tagged(0), tagged(23), tagged(1023)],
            table_delta: Fp::ZERO,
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
        // Physical table order need not agree with the ten-bit indices.
        plain_config.assign(
            &mut layouter,
            (0..TABLE_LEN).map(|row| {
                let index = ((73 * row + 19) % TABLE_LEN) as u64;
                let mut values = plain(index);
                if index == 23 {
                    values[2] += self.table_delta;
                }
                values
            }),
            &self.plain,
        )?;
        tagged_config.assign(
            &mut layouter,
            std::iter::once([Fp::ZERO; 4])
                .chain((0..TABLE_LEN).map(|row| tagged(((37 * row + 101) % TABLE_LEN) as u64))),
            &self.tagged,
        )?;
        // The same arity does not suffice: this table needs ordinary membership checks.
        short_config.assign(&mut layouter, [plain(0), plain(23)], &[self.short])
    }
}

/// The key of `circuit`'s tables, with masked gates and the binary circuit `binary`.
fn mixed_lookups_key(circuit: &MixedLookups, binary: BinaryCircuit) -> HinokiKey {
    try_mixed_lookups_key(circuit, binary).unwrap()
}

fn try_mixed_lookups_key(
    circuit: &MixedLookups,
    binary: BinaryCircuit,
) -> Result<HinokiKey, String> {
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let mut cs = ConstraintSystem::default();
    let config = MixedLookups::configure(&mut cs);
    let data = assemble(11, cs, config, circuit).unwrap();
    let relation = Relation::compile_binary(
        &data,
        InstanceShape::unbounded([]),
        binary,
        false,
        Some(128),
    )
    .unwrap();
    HinokiKey::from_relation(relation, b"test circuit", profile)
}

#[test]
fn split_indexed_tables_round_trip_with_masked_gates() {
    let circuit = MixedLookups::valid();
    let key = mixed_lookups_key(&circuit.without_witnesses(), BinaryCircuit::default());
    // Each indexed table lowers to one selection shared by its queries.
    assert_eq!(key.relation.selections.len(), 2);

    let proof = key.prove_circuit_with_binary(&circuit, &[], &[]).unwrap();
    assert!(key.verify(&[], &proof));
    let decoded = HinokiProof::from_bytes(&key, &proof.to_bytes()).unwrap();
    assert!(key.verify(&[], &decoded));

    let mut changed_table = circuit.clone();
    changed_table.table_delta = Fp::ONE;
    let other_key = mixed_lookups_key(&changed_table, BinaryCircuit::default());
    assert_ne!(key.circuit_digest(), other_key.circuit_digest());
    assert!(!other_key.verify(&[], &proof));

    let check_rejected = |candidate: &MixedLookups| {
        let proof = key.prove_circuit_with_binary(candidate, &[], &[]);
        assert!(!proof.is_ok_and(|proof| key.verify(&[], &proof)));
    };
    // Each wrong tuple uses coordinates from the other table at the same index.
    let mut wrong_plain = circuit.clone();
    wrong_plain.plain[1][1..].copy_from_slice(&tagged(23)[2..]);
    check_rejected(&wrong_plain);
    let mut wrong_tagged = circuit.clone();
    wrong_tagged.tagged[2][2..].copy_from_slice(&plain(23)[1..]);
    check_rejected(&wrong_tagged);

    let mut wrong_short = circuit.clone();
    wrong_short.short = plain(1);
    check_rejected(&wrong_short);

    let mut wrong_disabled = circuit;
    wrong_disabled.tagged[0][2] = Fp::ONE;
    check_rejected(&wrong_disabled);

    let digest = key.key_digest();
    let verifier = key.into_verifier();
    assert_eq!(verifier.key_digest(), digest);
    assert!(verifier.verify(&[], &decoded));
    let group = [(&[][..], &decoded); 4];
    assert_eq!(verifier.verify_group(&group), Some([true; 4]));
    let other = other_key.into_verifier();
    assert_eq!(other.verify_batch(&group), [false; 4]);
    let mut changed = decoded;
    changed.bits.columns[0] ^= 1;
    assert!(!verifier.verify(&[], &changed));
}

// A key with indexed and plain lookup tables proves on a device as the stock
// key, also after a round trip through bytes.
#[cfg(feature = "device-key")]
#[test]
fn device_key_proves_lookups_as_the_stock_key() {
    let circuit = MixedLookups::valid();
    let keys = super::binary_circuit::DeviceKeys::new(|| {
        mixed_lookups_key(&circuit.without_witnesses(), BinaryCircuit::default())
    });
    let bytes = keys.prove(&circuit, &[], &[]).expect("a lookup proof");
    assert!(keys.verify(&[], &bytes));
}

#[test]
fn temporary_products_round_trip_with_compact_opening_work() {
    let circuit = MixedLookups::valid();
    // Indexed tables select compact opening nonces. Exercise their byte count
    // with the extra initial field and a round of temporary products.
    let mut builder = BinaryCircuit::builder();
    let a = builder.input().unwrap();
    let b = builder.input().unwrap();
    let x = builder
        .transient(a.clone(), [a.clone(), b.clone()])
        .unwrap();
    let y = builder.transient(b.clone(), [a, b]).unwrap();
    builder.and(&x, &y).unwrap();
    let layered = mixed_lookups_key(&circuit.without_witnesses(), builder.build().unwrap());
    assert!(layered.relation.compact_opening_work());
    let proof = layered
        .prove_circuit_with_binary(&circuit, &[], &[true, false])
        .unwrap();
    let bytes = proof.to_bytes();
    let verifier = layered.into_verifier();
    let decoded = verifier.decode_proof(&bytes).unwrap();
    assert!(verifier.verify(&[], &decoded));
    assert!(verifier.decode_proof(&bytes[..bytes.len() - 1]).is_none());
}

// A compact opening keeps each work nonce in sixteen bits. With BBCGI19 triple
// batching, the largest work degree grows as `2 * (levels + 1)` with every
// nested level, so key generation stops before its nonce would often need more.
#[test]
fn compact_opening_work_bounds_nested_temporaries() {
    let circuit = MixedLookups::valid();
    let chain = |levels: usize| {
        let mut builder = BinaryCircuit::builder();
        let a = builder.input().unwrap();
        let b = builder.input().unwrap();
        let mut carry = a.clone();
        for _ in 0..levels {
            carry = builder.transient(a.clone(), [carry, b.clone()]).unwrap();
        }
        builder.assign(carry, None).unwrap();
        try_mixed_lookups_key(&circuit.without_witnesses(), builder.build().unwrap())
    };
    let key = chain(340).unwrap();
    assert!(key.relation.compact_opening_work());
    let proof = key
        .prove_circuit_with_binary(&circuit, &[], &[true, false])
        .unwrap();
    assert!(key.verify(&[], &proof));
    assert_eq!(
        chain(341).unwrap_err(),
        "temporary products nest too deeply for compact opening work"
    );
}

#[derive(Clone)]
struct BoundLookup([Fp; 3]);

impl Circuit<Fp> for BoundLookup {
    type Config = (LookupConfig<3>, Column<Advice>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(plain(0))
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let lookup = LookupConfig::configure(cs, plain(0), [true, false, false]);
        let aux = cs.advice_column();
        cs.create_gate("derive the second lookup coordinate", |meta| {
            let q = meta.query_selector(lookup.selector);
            let x = meta.query_advice(lookup.advice[0], Rotation::cur());
            let y = meta.query_advice(lookup.advice[1], Rotation::cur());
            let a = meta.query_advice(aux, Rotation::cur());
            // Use a = -(x + 1) so width inference leaves it unrestricted.
            // The table still checks y = -11 - 17*x.
            [
                q.clone() * (a.clone() + x + Expression::Constant(Fp::ONE)),
                q * (y - a * Fp::from(17) - Expression::Constant(Fp::from(6))),
            ]
        });
        (lookup, aux)
    }

    fn synthesize(
        &self,
        (lookup, aux): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        lookup.assign(&mut layouter, (0..TABLE_LEN as u64).map(plain), &[self.0])?;
        layouter.assign_region(
            || "negated incremented index",
            |mut region| {
                region.assign_advice(
                    || "negative of index plus one",
                    aux,
                    0,
                    || Value::known(-self.0[0] - Fp::ONE),
                )?;
                Ok(())
            },
        )
    }
}

#[test]
fn inlining_preserves_binary_bindings_and_indexed_lookup_membership() {
    let circuit = BoundLookup(plain(23));
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let compile = |options: crate::KeygenOptions| {
        let mut builder = BinaryCircuit::builder();
        let wires: Vec<_> = (0..10).map(|_| builder.input().unwrap()).collect();
        builder.bind((0, 0), &wires).unwrap();
        options
            .compile(
                11,
                &circuit.without_witnesses(),
                b"bound lookup",
                InstanceShape::unbounded([]),
                builder.build().unwrap(),
                profile,
            )
            .unwrap()
    };
    let original = compile(crate::KeygenOptions::default().without_private_advice_inlining());
    let key = compile(crate::KeygenOptions::default());
    // The binary section pads the arithmetic prefix to a whole column.
    // Check the actual reads before padding: only the lookup tuple remains.
    assert_eq!(original.relation.advice_cells().count(), 4);
    assert_eq!(key.relation.advice_cells().count(), 3);
    assert_eq!(
        original.relation.binary_start - key.relation.binary_start,
        Fp::NUM_BITS as usize
    );
    assert_eq!(key.relation.selections.len(), 1);
    let bits = |index: u16| std::array::from_fn::<_, 10, _>(|i| (index >> i) & 1 != 0);
    let proof = key
        .prove_circuit_with_binary(&circuit, &[], &bits(23))
        .unwrap();
    assert!(key.verify(&[], &proof));
    let rejected = |candidate: &BoundLookup, index| {
        let proof = key.prove_circuit_with_binary(candidate, &[], &bits(index));
        assert!(!proof.is_ok_and(|proof| key.verify(&[], &proof)));
    };
    rejected(&circuit, 22);
    let mut wrong = circuit.clone();
    wrong.0[2] = plain(22)[2];
    rejected(&wrong, 23);
}
