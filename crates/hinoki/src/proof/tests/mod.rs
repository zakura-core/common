mod aligned;
mod binary_circuit;
#[cfg(feature = "verifier-fingerprint")]
mod fingerprint;
mod indexed_lookup;
mod known_answers;

use super::*;
use crate::{BinaryCircuit, InstanceShape};
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value as CircuitValue},
    plonk::{
        Advice, Assigned, Circuit, Column, ConstraintSystem, Error, Expression, Instance, Selector,
    },
    poly::Rotation,
};

fn keygen(
    circuit: &impl Circuit<Fp>,
    domain: &'static [u8],
    shape: InstanceShape,
    profile: OpeningProfile<'_>,
) -> Result<HinokiKey, String> {
    HinokiKey::from_circuit_with_separated_binary(
        4,
        circuit,
        domain,
        shape,
        BinaryCircuit::default(),
        profile,
    )
}

#[derive(Clone)]
struct StaticConfig {
    advice: Column<Advice>,
    public: Column<Instance>,
    selector: Selector,
    fixed: Column<halo2_proofs::plonk::Fixed>,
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
                    || CircuitValue::known(Assigned::Rational(Fp::from(6), Fp::from(2))),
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
                    || CircuitValue::known(Fp::from(2)),
                )?;
                region.constrain_equal(fixed.cell(), advice.cell())?;
                Ok(advice)
            },
        )?;
        layouter.constrain_instance(cell.cell(), config.public, 2)
    }
}

struct PublicIncrementCircuit(Fp);

impl Circuit<Fp> for PublicIncrementCircuit {
    type Config = (Column<Advice>, Column<Instance>, Selector);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Fp::ZERO)
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let advice = cs.advice_column();
        let public = cs.instance_column();
        let selector = cs.selector();
        cs.create_gate("public increment", |meta| {
            let q = meta.query_selector(selector);
            let a = meta.query_advice(advice, Rotation::cur());
            let p = meta.query_instance(public, Rotation(1));
            [
                q.clone() * (a.clone() - p.clone() - Expression::Constant(Fp::ONE)),
                q * (a * p - Expression::Constant(Fp::from(6))),
            ]
        });
        (advice, public, selector)
    }

    fn synthesize(
        &self,
        (advice, _, selector): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "public increment",
            |mut region| {
                selector.enable(&mut region, 0)?;
                region.assign_advice(
                    || "incremented input",
                    advice,
                    0,
                    || CircuitValue::known(self.0),
                )?;
                Ok(())
            },
        )
    }
}

/// Each public cell is constrained only by a range check that the packed
/// witness discharges through its slot width.
struct PublicRangeCircuit(Fp);

#[derive(Clone)]
struct PublicRangeConfig {
    advice: Column<Advice>,
    public: Column<Instance>,
    table: halo2_proofs::plonk::TableColumn,
    bit: Selector,
    lookup: Selector,
}

impl Circuit<Fp> for PublicRangeCircuit {
    type Config = PublicRangeConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Fp::ZERO)
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let config = PublicRangeConfig {
            advice: cs.advice_column(),
            public: cs.instance_column(),
            table: cs.lookup_table_column(),
            bit: cs.selector(),
            lookup: cs.complex_selector(),
        };
        cs.enable_equality(config.advice);
        cs.enable_equality(config.public);
        cs.create_gate("public bit", |meta| {
            let q = meta.query_selector(config.bit);
            let p = meta.query_instance(config.public, Rotation::cur());
            [q * p.clone() * (Expression::Constant(Fp::ONE) - p)]
        });
        cs.lookup(|meta| {
            let q = meta.query_selector(config.lookup);
            let a = meta.query_advice(config.advice, Rotation::cur());
            vec![(q * a, config.table)]
        });
        config
    }

    fn synthesize(
        &self,
        config: PublicRangeConfig,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        layouter.assign_table(
            || "two-bit range",
            |mut table| {
                for value in 0..4 {
                    table.assign_cell(
                        || "range value",
                        config.table,
                        value,
                        || CircuitValue::known(Fp::from(value as u64)),
                    )?;
                }
                Ok(())
            },
        )?;
        let copied = layouter.assign_region(
            || "public range checks",
            |mut region| {
                config.bit.enable(&mut region, 0)?;
                config.lookup.enable(&mut region, 1)?;
                region.assign_advice(
                    || "copied public input",
                    config.advice,
                    1,
                    || CircuitValue::known(self.0),
                )
            },
        )?;
        layouter.constrain_instance(copied.cell(), config.public, 1)
    }
}

/// Compiles to no product constraint. The gate is either linear in the advice
/// or a product that no row enables.
struct NoProductCircuit<const LINEAR: bool>(Fp);

impl<const LINEAR: bool> Circuit<Fp> for NoProductCircuit<LINEAR> {
    type Config = (Column<Advice>, Selector);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Fp::ZERO)
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let advice = cs.advice_column();
        let selector = cs.selector();
        cs.create_gate("difference or product", |meta| {
            let q = meta.query_selector(selector);
            let a = meta.query_advice(advice, Rotation::cur());
            let b = meta.query_advice(advice, Rotation::next());
            let one = Expression::Constant(Fp::ONE);
            [q * if LINEAR { a - b - one } else { a * b - one }]
        });
        (advice, selector)
    }

    fn synthesize(
        &self,
        (advice, selector): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "difference or product",
            |mut region| {
                if LINEAR {
                    selector.enable(&mut region, 0)?;
                }
                region.assign_advice(|| "a", advice, 0, || CircuitValue::known(self.0))?;
                region.assign_advice(|| "b", advice, 1, || CircuitValue::known(Fp::ONE))?;
                Ok(())
            },
        )
    }
}

/// A gate with `QUERIES` distinct public queries, of which all but the first
/// and last have zero coefficients. Keeping the zero terms makes this test the
/// same shape as a circuit whose generated expression happens to cancel them.
struct ManyGateQueries<const QUERIES: usize>;

impl<const QUERIES: usize> Circuit<Fp> for ManyGateQueries<QUERIES> {
    type Config = (Column<Instance>, Selector);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let public = cs.instance_column();
        let selector = cs.selector();
        cs.create_gate("many distinct queries", |meta| {
            let q = meta.query_selector(selector);
            let mut level: Vec<_> = (0..QUERIES)
                .map(|rotation| {
                    let value = meta.query_instance(public, Rotation(rotation as i32));
                    match rotation {
                        0 => value,
                        last if last + 1 == QUERIES => -value,
                        _ => value * Fp::ZERO,
                    }
                })
                .collect();
            // Keep the expression shallow enough to traverse and drop safely.
            while level.len() > 1 {
                level = level
                    .chunks(2)
                    .map(|pair| match pair {
                        [left, right] => left.clone() + right.clone(),
                        [last] => last.clone(),
                        _ => unreachable!(),
                    })
                    .collect();
            }
            [q * level.pop().expect("at least one query")]
        });
        (public, selector)
    }

    fn synthesize(
        &self,
        (_, selector): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "enable gate",
            |mut region| selector.enable(&mut region, 0),
        )
    }
}

fn many_gate_queries_key<const QUERIES: usize>() -> Result<HinokiKey, String> {
    HinokiKey::from_circuit_with_separated_binary(
        17,
        &ManyGateQueries::<QUERIES>,
        b"gate query index boundary",
        InstanceShape::unbounded([QUERIES]),
        BinaryCircuit::default(),
        OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8",
            row_log: Some(16),
            recursive_k: 3,
            query_grinding: 0,
            final_log: 0,
            fold_raise: 0,
        },
    )
}

#[test]
fn circuit_layout_reports_assigned_advice_locations() {
    let circuit = StaticCircuit;
    let mut locations = Vec::new();
    crate::CircuitLayout::from_circuit(4, &circuit, |index, name, address| {
        locations.push((index, name.to_owned(), address));
    })
    .unwrap();
    assert_eq!(
        locations,
        [
            (0, "static rows".to_owned(), (0, 0)),
            (0, "static rows".to_owned(), (0, 1)),
        ]
    );
}

#[test]
fn largest_gate_query_set_with_representable_indices_compiles() {
    // Selector compression adds one fixed query to these public queries.
    const QUERIES: usize = u16::MAX as usize;
    assert!(many_gate_queries_key::<QUERIES>().is_ok());
}

#[test]
fn first_unrepresentable_gate_query_set_is_rejected() {
    // This many public queries plus the compressed selector need the first
    // leaf index that u16 cannot represent.
    const QUERIES: usize = u16::MAX as usize + 1;
    assert_eq!(
        many_gate_queries_key::<QUERIES>().err().as_deref(),
        Some("gate has too many distinct queries")
    );
}

#[test]
fn oversized_gate_query_set_cannot_prove_a_false_statement() {
    const QUERIES: usize = u16::MAX as usize + 2;
    match many_gate_queries_key::<QUERIES>() {
        Err(error) => assert_eq!(error, "gate has too many distinct queries"),
        Ok(key) => {
            // Native Halo 2 evaluates this gate as 0 - 1. Truncating the last
            // leaf index to u16 instead aliases it to the first query.
            let mut public = vec![Fp::ZERO; QUERIES];
            public[QUERIES - 1] = Fp::ONE;
            let instance: &[&[Fp]] = &[&public];
            if let Ok(proof) =
                key.prove_circuit_with_binary(&ManyGateQueries::<QUERIES>, instance, &[])
            {
                assert!(
                    !key.verify(instance, &proof),
                    "a false statement was accepted after a gate query index wrapped"
                );
            }
        }
    }
}

#[test]
fn opening_row_weights_match_dense_equality_table() {
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let key = keygen(
        &StaticCircuit,
        b"opening row weights",
        InstanceShape::unbounded([3]),
        profile,
    )
    .unwrap();
    let terminal = fp64_bit_sumcheck::Terminal {
        point: (0..key.shape.log_bits())
            .map(|i| Fq2::from_coordinates([i as u128 + 2, i as u128 * 3 + 1]))
            .collect(),
        weight: Fq2::from_coordinates([5, 7]),
        value: Fq2::ZERO,
        round_weights: Vec::new(),
        bridge_weights: [Fq2::ZERO; bitz::COLUMNS],
    };
    let (row, col) = terminal.point.split_at(key.shape.log_rows());
    let (rows, columns) = opening_weights(&key, &terminal, true);
    let dense = eq_table(row);
    let expected_rows: [Vec<u128>; 2] = core::array::from_fn(|coordinate| {
        dense.iter().map(|w| w.coordinates()[coordinate]).collect()
    });
    assert_eq!(rows, expected_rows);
    let expected_columns: Vec<_> = eq_table(col)
        .into_iter()
        .map(|w| w * terminal.weight)
        .collect();
    assert_eq!(columns, expected_columns);

    let (rows, columns) = opening_weights(&key, &terminal, false);
    assert!(rows.iter().all(Vec::is_empty));
    assert_eq!(columns, expected_columns);
}

#[test]
fn direct_circuit_proof_round_trip_and_invalid_input() {
    let circuit = StaticCircuit;
    let column = [Fp::ZERO, Fp::ZERO, Fp::from(3)];
    let instance: &[&[Fp]] = &[&column];
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let shape = InstanceShape::unbounded([3]);
    let key = keygen(&circuit, b"test circuit", shape.clone(), profile).unwrap();
    let other_domain_key = keygen(&circuit, b"other test circuit", shape.clone(), profile).unwrap();
    assert_eq!(key.circuit_digest(), other_domain_key.circuit_digest());
    assert_ne!(key.key_digest(), other_domain_key.key_digest());
    let proof = key
        .prove_circuit_with_binary(&circuit, instance, &[])
        .unwrap();
    assert!(!other_domain_key.verify(instance, &proof));
    assert!(key.verify(instance, &proof));
    let decoded = HinokiProof::from_bytes(&key, &proof.to_bytes()).unwrap();
    assert!(key.verify(instance, &decoded));

    let invalid = [Fp::ZERO, Fp::ZERO, Fp::from(4)];
    assert!(!key.verify(&[&invalid], &proof));
    assert!(
        key.prove_circuit_with_binary(&circuit, &[&[Fp::from(3), Fp::ZERO, Fp::ZERO]], &[])
            .is_err()
    );
    assert!(
        key.prove_circuit_with_binary(&circuit, instance, &[true])
            .is_err()
    );

    for affine in [false, true] {
        let mut builder = crate::BinaryCircuitBuilder::new();
        let input = builder.input().unwrap();
        if affine {
            builder.assign(input, None).unwrap();
        }
        let binary_key = HinokiKey::from_circuit_with_separated_binary(
            4,
            &circuit,
            b"test circuit",
            shape.clone(),
            builder.build().unwrap(),
            profile,
        )
        .unwrap();
        assert_ne!(key.circuit_digest(), binary_key.circuit_digest());
        assert!(!binary_key.verify(instance, &proof));
        assert!(
            binary_key
                .prove_circuit_with_binary(&circuit, instance, &[])
                .is_err()
        );
        assert!(
            binary_key
                .prove_circuit_with_binary(&circuit, instance, &[true, false])
                .is_err()
        );
        let binary_proof = binary_key
            .prove_circuit_with_binary(&circuit, instance, &[true])
            .unwrap();
        let binary_proof = HinokiProof::from_bytes(&binary_key, &binary_proof.to_bytes()).unwrap();
        assert!(binary_key.verify(instance, &binary_proof));
    }
    let mut extra = decoded.to_bytes();
    extra.push(0);
    assert!(HinokiProof::from_bytes(&key, &extra).is_none());
}

/// One worker weights the factors of a product as it adds them to the
/// slots. Several share a table of the weights.
#[cfg(feature = "multicore")]
#[test]
fn one_worker_and_several_agree_on_a_proof() {
    let circuit = StaticCircuit;
    let column = [Fp::ZERO, Fp::ZERO, Fp::from(3)];
    let instance: &[&[Fp]] = &[&column];
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let key = keygen(
        &circuit,
        b"test circuit",
        InstanceShape::unbounded([3]),
        profile,
    )
    .unwrap();
    let pool = |workers| {
        maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .unwrap()
    };
    let (one, several) = (pool(1), pool(4));
    let prove = || {
        key.prove_circuit_with_binary(&circuit, instance, &[])
            .unwrap()
    };
    let by_one = one.install(prove);
    let by_several = several.install(prove);
    assert!(several.install(|| key.verify(instance, &by_one)));
    assert!(one.install(|| key.verify(instance, &by_several)));
}

#[cfg(debug_assertions)]
#[test]
fn debug_checks_copy_constrained_advice() {
    struct CopyWitness([u64; 5]);

    impl Circuit<Fp> for CopyWitness {
        type Config = (Column<Advice>, Column<Instance>);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self([0; 5])
        }

        fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
            let advice = cs.advice_column();
            let instance = cs.instance_column();
            let fixed = cs.fixed_column();
            cs.enable_equality(advice);
            cs.enable_equality(instance);
            cs.enable_constant(fixed);
            (advice, instance)
        }

        fn synthesize(
            &self,
            (advice, instance): Self::Config,
            mut layouter: impl Layouter<Fp>,
        ) -> Result<(), Error> {
            let (public, padding) = layouter.assign_region(
                || "copy-constrained assignments",
                |mut region| {
                    let mut cells = Vec::new();
                    for (row, &value) in self.0.iter().enumerate() {
                        cells.push(
                            region
                                .assign_advice(
                                    || "witness",
                                    advice,
                                    row,
                                    || CircuitValue::known(Fp::from(value)),
                                )?
                                .cell(),
                        );
                    }
                    region.constrain_equal(cells[0], cells[1])?;
                    region.constrain_constant(cells[2], Fp::from(5))?;
                    Ok((cells[3], cells[4]))
                },
            )?;
            layouter.constrain_instance(public, instance, 0)?;
            layouter.constrain_instance(padding, instance, 1)
        }
    }

    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let assignments = [3, 3, 5, 7, 0];
    let circuit = CopyWitness(assignments);
    let key = keygen(
        &circuit.without_witnesses(),
        b"copy checks",
        InstanceShape::unbounded([1]),
        profile,
    )
    .unwrap();
    let instance: &[&[Fp]] = &[&[Fp::from(7)]];
    let proof = key
        .prove_circuit_with_binary(&circuit, instance, &[])
        .unwrap();
    assert!(key.verify(instance, &proof));

    for row in 1..assignments.len() {
        let mut assignments = assignments;
        assignments[row] += 1;
        let err = key
            .prove_circuit_with_binary(&CopyWitness(assignments), instance, &[])
            .unwrap_err();
        assert_eq!(
            err,
            format!("inconsistent copy-constrained advice at column 0, row {row}"),
        );
    }
}

#[test]
fn circuits_without_product_constraints_prove_and_verify() {
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    // A product gate that no row enables leaves no witness at all.
    let circuit = NoProductCircuit::<false>(Fp::from(5));
    let key = keygen(
        &circuit,
        b"no products",
        InstanceShape::unbounded([]),
        profile,
    )
    .unwrap();
    assert!(key.relation.products.is_empty());
    assert_eq!(key.relation.bits, 0);
    let proof = key.prove_circuit_with_binary(&circuit, &[], &[]).unwrap();
    assert!(key.verify(&[], &proof));

    // The default solves the sole private equation. Opt out to exercise
    // the prover's check of the original, nonempty linear witness too.
    let circuit = NoProductCircuit::<true>(Fp::from(2));
    let shape = InstanceShape::unbounded([]);
    let inlined = keygen(&circuit, b"no products", shape.clone(), profile).unwrap();
    assert_eq!(inlined.relation.bits, 0);
    let proof = inlined
        .prove_circuit_with_binary(&circuit, &[], &[])
        .unwrap();
    assert!(inlined.verify(&[], &proof));
    let key = KeygenOptions::default()
        .without_private_advice_inlining()
        .compile(
            4,
            &circuit,
            b"no products",
            shape,
            BinaryCircuit::default(),
            profile,
        )
        .unwrap();
    assert!(key.relation.products.is_empty());
    assert_ne!(key.relation.bits, 0);
    let proof = key.prove_circuit_with_binary(&circuit, &[], &[]).unwrap();
    assert!(key.verify(&[], &proof));
    let unsatisfied = NoProductCircuit::<true>(Fp::from(3));
    assert!(
        key.prove_circuit_with_binary(&unsatisfied, &[], &[])
            .is_err()
    );
}

#[test]
fn key_digest_binds_the_domain_and_opening_parameters() {
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let key = |domain, profile| {
        keygen(
            &StaticCircuit,
            domain,
            InstanceShape::unbounded([3]),
            profile,
        )
        .unwrap()
    };
    let pinned = key(b"test circuit", profile);
    assert_eq!(
        pinned.key_digest(),
        key(b"test circuit", profile).key_digest()
    );

    // A verifier pinned before the Pallas transcript change must distinguish
    // this key even when the circuit and opening parameters match.
    let mut previous = crate::suite::domain("zcash/halo2-hinoki/key/v2");
    previous.update(&(pinned.domain.len() as u64).to_le_bytes());
    previous.update(pinned.domain);
    previous.update(&pinned.circuit_digest());
    previous.update(&[pinned.shape.log_rows() as u8, pinned.shape.log_bits() as u8]);
    pinned.beep.update_key_digest(&mut previous);
    previous.update(&WORK_BITS.to_le_bytes());
    assert_ne!(&pinned.key_digest(), previous.finalize().as_array());

    // Each change keeps the relation and its digest.
    let others = [
        key(b"other test circuit", profile),
        key(
            b"test circuit",
            OpeningProfile {
                query_grinding: 18,
                ..profile
            },
        ),
        key(
            b"test circuit",
            OpeningProfile {
                recursive_k: 4,
                ..profile
            },
        ),
        key(
            b"test circuit",
            OpeningProfile {
                row_log: Some(17),
                ..profile
            },
        ),
        key(
            b"test circuit",
            OpeningProfile {
                ladder: "beep-mask-pallas-compact:5-8",
                ..profile
            },
        ),
        key(
            b"test circuit",
            OpeningProfile {
                ladder: "beep-mask-pallas-compact:6-8~14-10",
                ..profile
            },
        ),
        key(
            b"test circuit",
            OpeningProfile {
                ladder: "beep-mask-pallas-compact:6-8~14-10",
                fold_raise: 16,
                ..profile
            },
        ),
    ];
    let mut digests = vec![pinned.key_digest()];
    for other in &others {
        assert_eq!(other.circuit_digest(), pinned.circuit_digest());
        assert!(!digests.contains(&other.key_digest()));
        digests.push(other.key_digest());
    }
    // Automatic lossless raises already minimize fold_work when fold_raise == 0.
    assert!(others[6].beep_fold_work()[0] <= others[5].beep_fold_work()[0]);
    assert_eq!(others[6].beep_query_counts(), others[5].beep_query_counts());
    let instance: &[&[Fp]] = &[&[Fp::ZERO, Fp::ZERO, Fp::from(3)]];
    let proof = others[6]
        .prove_circuit_with_binary(&StaticCircuit, instance, &[])
        .unwrap();
    assert!(others[6].verify(instance, &proof));
    assert!(!others[5].verify(instance, &proof));

    // A raise needs the finite bounds of the slacks, and a key whose
    // queries it would add to is not made.
    let refused = |profile| {
        keygen(
            &StaticCircuit,
            b"test circuit",
            InstanceShape::unbounded([3]),
            profile,
        )
        .err()
    };
    assert_eq!(
        refused(OpeningProfile {
            fold_raise: 1,
            ..profile
        })
        .as_deref(),
        Some("a BEEP fold raise needs Johnson slacks"),
    );
    assert_eq!(
        refused(OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8~14-10",
            fold_raise: 1 << 10,
            ..profile
        })
        .as_deref(),
        Some("BEEP fold raise costs this key a query"),
    );
}

#[test]
fn decoding_and_verification_check_framed_stream_lengths() {
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8~14-10",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let key = keygen(
        &StaticCircuit,
        b"proof framing",
        InstanceShape::unbounded([3]),
        profile,
    )
    .unwrap();
    let instance: &[&[Fp]] = &[&[Fp::ZERO, Fp::ZERO, Fp::from(3)]];
    let proof = key
        .prove_circuit_with_binary(&StaticCircuit, instance, &[])
        .unwrap();
    let bytes = proof.to_bytes();
    assert!(key.verify(instance, &proof));
    let check = |stream: fn(&mut HinokiProof) -> &mut Vec<u8>| {
        let mut proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
        let len = stream(&mut proof).len();
        // Append a whole digest so the opening stays aligned.
        let extra_hash = proof.root.0;
        stream(&mut proof).extend_from_slice(&extra_hash);
        assert!(!key.verify(instance, &proof));

        // Re-encode the length with the payload, so the framing and EOF
        // checks alone would accept every case.
        for bad_len in [len - 1, len + 1, 0, len + (1 << 20)] {
            stream(&mut proof).resize(bad_len, 0);
            assert!(HinokiProof::from_bytes(&key, &proof.to_bytes()).is_none());
        }
    };
    check(|proof| &mut proof.pallas);
    check(|proof| &mut proof.opening.reduction);
    check(|proof| &mut proof.opening.opening);
}

#[test]
fn compact_beep_round_trips_and_binds_the_root_and_binding_values() {
    let circuit = StaticCircuit;
    let column = [Fp::ZERO, Fp::ZERO, Fp::from(3)];
    let instance: &[&[Fp]] = &[&column];
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-7",
        row_log: Some(16),
        recursive_k: 4,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let key = keygen(
        &circuit,
        b"compact BEEP test",
        InstanceShape::unbounded([3]),
        profile,
    )
    .unwrap();
    let bytes = key
        .prove_circuit_with_binary(&circuit, instance, &[])
        .unwrap()
        .to_bytes();
    let fresh = key
        .prove_circuit_with_binary(&circuit, instance, &[])
        .unwrap();
    assert_ne!(fresh.to_bytes(), bytes);
    let proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
    assert_eq!(proof.to_bytes(), bytes);
    assert!(key.verify(instance, &proof));
    // Change the last root byte and the first binding value byte independently.
    let values_start = proof.root.0.len();
    for position in [values_start - 1, values_start] {
        let mut tampered = bytes.clone();
        tampered[position] ^= 1;
        let changed = HinokiProof::from_bytes(&key, &tampered).unwrap();
        assert!(!key.verify(instance, &changed), "byte {position}");
    }
}

#[test]
fn instance_shape_reduces_widths_and_rejects_invalid_inputs() {
    use crate::InstanceValue::{Field, Signed, Unsigned};

    let circuit = PublicIncrementCircuit(Fp::from(3));
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let unbounded = keygen(
        &circuit,
        b"test circuit",
        InstanceShape::unbounded([4]),
        profile,
    )
    .unwrap();
    let key = keygen(
        &circuit,
        b"test circuit",
        InstanceShape::new([[Unsigned(0), Unsigned(2), Field, Signed(64)]]),
        profile,
    )
    .unwrap();
    let widths = |key: &HinokiKey| {
        key.relation
            .slots
            .iter()
            .map(|slot| slot.width())
            .collect::<Vec<_>>()
    };
    // With unrestricted widths, only the public input remains. With a
    // narrow input, its increment keeps the inferred three-bit bound.
    assert_eq!(widths(&unbounded), [Fp::NUM_BITS as usize]);
    let retained = KeygenOptions::default()
        .without_private_advice_inlining()
        .compile(
            4,
            &circuit,
            b"test circuit",
            InstanceShape::unbounded([4]),
            BinaryCircuit::default(),
            profile,
        )
        .unwrap();
    assert_eq!(widths(&retained), [Fp::NUM_BITS as usize; 2]);
    let mut narrow = widths(&key);
    narrow.sort_unstable();
    assert_eq!(narrow, [2, 3]);
    assert_eq!(key.relation.bits, 5);
    assert!(key.relation.bits < unbounded.relation.bits);
    assert_eq!(key.relation.products.len(), 1);

    let column = [Fp::ZERO, Fp::from(2), -Fp::ONE, -Fp::ONE];
    let instance: &[&[Fp]] = &[&column];
    let proof = key
        .prove_circuit_with_binary(&circuit, instance, &[])
        .unwrap();
    assert!(key.verify(instance, &proof));
    let decoded = HinokiProof::from_bytes(&key, &proof.to_bytes()).unwrap();
    assert!(key.verify(instance, &decoded));

    let invalid = [
        [Fp::ONE, column[1], column[2], column[3]],
        [column[0], Fp::from(4), column[2], column[3]],
        [column[0], -Fp::ONE, column[2], column[3]],
        [column[0], column[1], column[2], Fp::from(1u64 << 63)],
    ];
    for column in &invalid {
        let instance: &[&[Fp]] = &[column];
        assert!(!key.accepts_instance(instance));
        assert!(
            key.prove_circuit_with_binary(&circuit, instance, &[])
                .is_err()
        );
        assert!(!key.verify(instance, &proof));
    }
    // Padding a column with a zero states the same thing, but the transcript
    // absorbs the length. Only the declared one is accepted.
    let longer = [column[0], column[1], column[2], column[3], Fp::ZERO];
    for instance in [&[&column[..3]][..], &[&longer[..]][..], &[][..]] {
        assert!(!key.accepts_instance(instance));
        assert!(
            key.prove_circuit_with_binary(&circuit, instance, &[])
                .is_err()
        );
        assert!(!key.verify(instance, &proof));
    }
}

#[test]
fn range_checks_bind_public_cells_without_other_readers() {
    let circuit = PublicRangeCircuit(Fp::from(3));
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let key = keygen(
        &circuit,
        b"test circuit",
        InstanceShape::unbounded([2]),
        profile,
    )
    .unwrap();
    let column = [Fp::ONE, Fp::from(3)];
    let instance: &[&[Fp]] = &[&column];
    // The gate and the lookup each leave one public cell with no other
    // reader. Both still need a slot and an instance equation.
    assert_eq!(key.relation.public.len(), 2);
    let proof = key
        .prove_circuit_with_binary(&circuit, instance, &[])
        .unwrap();
    assert!(key.verify(instance, &proof));

    for invalid in [[Fp::from(2), column[1]], [column[0], Fp::from(4)]] {
        let instance: &[&[Fp]] = &[&invalid];
        assert!(
            key.prove_circuit_with_binary(&PublicRangeCircuit(invalid[1]), instance, &[])
                .is_err()
        );
        assert!(!key.verify(instance, &proof));
    }
}

#[test]
fn instance_shape_dimensions_and_descriptor_are_bound_to_key() {
    use crate::InstanceValue::{Field, Signed};

    let circuit = PublicIncrementCircuit(Fp::ONE);
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    for shape in [
        InstanceShape::new(Vec::<Vec<_>>::new()),
        InstanceShape::new([[Field], [Field]]),
        InstanceShape::new([vec![Field; 17]]),
    ] {
        assert!(keygen(&circuit, b"test circuit", shape, profile).is_err());
    }
    let key = |shape| keygen(&circuit, b"test circuit", shape, profile).unwrap();
    let field = key(InstanceShape::new([[Field, Field]]));
    // A declared column may fill the usable rows but not the rows after them.
    let usable = field.relation.usable_rows_end;
    assert!(usable < field.relation.rows);
    for (len, accepted) in [(usable, true), (usable + 1, false)] {
        let shape = InstanceShape::new([vec![Field; len]]);
        let key = keygen(&circuit, b"test circuit", shape, profile);
        assert_eq!(key.is_ok(), accepted);
    }
    // The witness layout is the same, so only the shape separates these keys.
    let longer = key(InstanceShape::new([[Field, Field, Field]]));
    let signed = key(InstanceShape::new([[Field, Signed(64)]]));
    assert_eq!(field.relation.bits, longer.relation.bits);
    assert_eq!(field.relation.bits, signed.relation.bits);
    assert_ne!(field.circuit_digest(), longer.circuit_digest());
    assert_ne!(field.circuit_digest(), signed.circuit_digest());
}

#[test]
fn private_advice_inlining_keeps_the_public_increment_constraint() {
    use crate::BinaryCircuitBuilder;

    let circuit = PublicIncrementCircuit(Fp::from(3));
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let domain = b"private advice inlining";
    let shape = InstanceShape::unbounded([2]);
    let key = keygen(&circuit, domain, shape.clone(), profile).unwrap();
    let original = KeygenOptions::default()
        .without_private_advice_inlining()
        .compile(
            4,
            &circuit,
            domain,
            shape.clone(),
            BinaryCircuit::default(),
            profile,
        )
        .unwrap();
    for builder in [
        BinaryCircuitBuilder::default(),
        BinaryCircuitBuilder::new(),
        BinaryCircuit::builder(),
    ] {
        let built = HinokiKey::from_circuit_with_separated_binary(
            4,
            &circuit,
            domain,
            shape.clone(),
            builder.build().unwrap(),
            profile,
        )
        .unwrap();
        assert_eq!(built.key_digest(), key.key_digest());
    }
    assert!(key.relation.bits < original.relation.bits);
    assert_ne!(key.key_digest(), original.key_digest());
    assert_eq!(
        key.key_digest(),
        [
            196, 23, 1, 64, 165, 209, 37, 185, 221, 159, 97, 85, 161, 213, 53, 112, 228, 179, 227,
            62, 231, 67, 161, 228, 245, 168, 193, 66, 39, 6, 212, 225
        ]
    );
    // The private value a = p + 1 disappears. The verifier still checks (p + 1) * p = 6.
    let valid = [Fp::ZERO, Fp::from(2)];
    let changed = [Fp::ZERO, Fp::from(3)];
    let proof = key
        .prove_circuit_with_binary(&circuit, &[&valid], &[])
        .unwrap();
    let bytes = proof.to_bytes();
    let proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
    assert!(HinokiProof::from_bytes(&key, &bytes[..bytes.len() - 1]).is_none());
    assert!(key.verify(&[&valid], &proof));
    assert!(!key.verify(&[&changed], &proof));
    assert!(!original.verify(&[&valid], &proof));
    assert!(
        key.prove_circuit_with_binary(&circuit, &[&changed], &[])
            .is_err()
    );
}

#[test]
fn unfactored_products_keep_the_shared_witness() {
    struct SharedProduct;
    impl Circuit<Fp> for SharedProduct {
        type Config = (Column<Advice>, Selector);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self
        }

        fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
            let x = cs.advice_column();
            let public = cs.instance_column();
            let q = cs.selector();
            cs.create_gate("reuse a product", |meta| {
                let q = meta.query_selector(q);
                let x = meta.query_advice(x, Rotation::cur());
                let [a, b, c, d] = [0, 1, 2, 3].map(|i| meta.query_instance(public, Rotation(i)));
                [
                    q.clone() * (x.clone() - a * b),
                    q.clone() * (x.clone() * c - Expression::Constant(Fp::from(6))),
                    q * (x * d - Expression::Constant(Fp::from(8))),
                ]
            });
            (x, q)
        }

        fn synthesize(
            &self,
            (x, q): Self::Config,
            mut layouter: impl Layouter<Fp>,
        ) -> Result<(), Error> {
            layouter.assign_region(
                || "product",
                |mut region| {
                    q.enable(&mut region, 0)?;
                    region.assign_advice(|| "a * b", x, 0, || CircuitValue::known(Fp::from(2)))?;
                    Ok(())
                },
            )
        }
    }
    let profile = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        row_log: Some(16),
        recursive_k: 3,
        query_grinding: 0,
        final_log: 0,
        fold_raise: 0,
    };
    let compile = |options: KeygenOptions| {
        options
            .compile(
                4,
                &SharedProduct,
                b"shared product",
                InstanceShape::unbounded([4]),
                BinaryCircuit::default(),
                profile,
            )
            .unwrap()
    };
    let key = compile(KeygenOptions::default());
    let original = compile(KeygenOptions::default().without_private_advice_inlining());
    assert!(!key.relation.factored);
    assert_eq!(key.relation.bits, original.relation.bits);
    assert_eq!(key.key_digest(), original.key_digest());
}
