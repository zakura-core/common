use super::*;
#[cfg(feature = "test-rigidity")]
use crate::pq_shielded::ironwood_joinsplit::proof::instance_refs;
#[cfg(feature = "test-rigidity")]
use crate::pq_shielded::testing::checked_verdict;

/// A wallet hears about a note that it cannot spend before it makes a proof.
#[test]
fn a_witness_takes_only_notes_that_the_proof_can_spend() {
    let mut rng = StdRng::seed_from_u64(2);
    let [fvk, stranger] = [(); 2].map(|()| FullViewingKey::from(&SpendingKey::random(&mut rng)));
    let mut action = |owner: &FullViewingKey| {
        let nullifier = Nullifier::dummy(&mut rng);
        let address = owner.address_at(0u32, Scope::External);
        fake_compact_action(&mut rng, nullifier, address, NoteValue::from_raw(5), None).0
    };
    let mut actions: [_; NOTES + 2] = core::array::from_fn(|_| action(&fvk));
    actions[NOTES + 1] = action(&stranger);
    let tree = OrchardRecoveryTree::build(&actions).unwrap();
    let elsewhere = OrchardRecoveryTree::build(&actions[..1]).unwrap();
    let paths: [_; NOTES + 2] = core::array::from_fn(|index| tree.path(index as u32).unwrap());

    let mut rng = StdRng::seed_from_u64(3);
    let mut witness = |anchor, paths: &[OrchardRecoveryPath]| {
        KeySwitchOrchardWitness::new(fvk.clone(), anchor, paths, &mut rng)
            .map(|witness| witness.value_balance())
    };
    assert_eq!(
        witness(tree.anchor(), &paths[..NOTES]),
        Ok(5 * NOTES as i64)
    );
    assert_eq!(witness(tree.anchor(), &[]), Ok(0));
    for (anchor, paths, error) in [
        (
            elsewhere.anchor(),
            &paths[..1],
            "a path does not lead to the anchor",
        ),
        (
            tree.anchor(),
            &paths[NOTES + 1..],
            "a note is not for this viewing key",
        ),
        (
            tree.anchor(),
            &paths[..=NOTES],
            "more notes than one proof spends",
        ),
    ] {
        assert_eq!(witness(anchor, paths), Err(error.into()));
    }
}

/// Something to change in an honest spend, by the index of an input.
#[cfg(feature = "test-rigidity")]
#[derive(Clone, Copy, Debug)]
enum Edit {
    Nothing,
    /// The input says that its address is under the other viewing key of the wallet.
    Scope(usize),
    /// The note was sent with another ephemeral key.
    EphemeralKey(usize),
    /// The input and the next one have each other's paths.
    Paths(usize),
    /// One sibling on the path differs.
    Sibling(usize, usize),
    /// A public input is one more than it should be: an anchor limb, what an input reveals,
    /// the balance or a word of the commitment.
    Public(usize, usize),
}

/// The constraints take a spend of any number of notes, and refuse it if one thing in it is
/// false. An input without a value needs no path.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_constraints_take_a_spend_exactly_if_it_is_true() {
    use super::super::super::super::testing::{agree, arb_closed_value, on_random_claims};
    use crate::backend::{group::CurveAffine, pasta_curves::pallas};
    use proptest::{array::uniform10, prelude::*};

    let key = KeySwitchOrchardKey::new().unwrap();
    let input = || 0..NOTES;
    let edits = [
        Just(Edit::Nothing).boxed(),
        input().prop_map(Edit::Scope).boxed(),
        input().prop_map(Edit::EphemeralKey).boxed(),
        input().prop_map(Edit::Paths).boxed(),
        (input(), 0..DEPTH)
            .prop_map(|(i, level)| Edit::Sibling(i, level))
            .boxed(),
        // The digest of the transaction is bound by the transcript, and no constraint reads it.
        (prop::sample::select(vec![0, 2, 3]), 0..NOTES + 8)
            .prop_map(|(column, row)| Edit::Public(column, row))
            .boxed(),
    ];
    let spends = edits.map(|edit| (uniform10(arb_closed_value()), edit).boxed());
    on_random_claims(6, spends.into(), |(mut values, edit)| {
        match edit {
            Edit::Scope(i) | Edit::EphemeralKey(i) => values[i] = values[i].max(1),
            // Without a value in the spend, any anchor will do.
            Edit::Public(..) => values[0] = values[0].max(1),
            _ => {}
        }
        let mut fixture = Fixture::new(values);
        let mut columns = fixture.columns();
        let inputs = &mut fixture.circuit.inputs;
        let holds = match edit {
            Edit::Nothing => true,
            Edit::Scope(i) => {
                inputs[i].scope = inputs[i].scope.map(|scope| match scope {
                    Scope::External => Scope::Internal,
                    Scope::Internal => Scope::External,
                });
                false
            }
            Edit::EphemeralKey(i) => {
                inputs[i].epk = Value::known(pallas::Affine::generator());
                false
            }
            Edit::Paths(i) => {
                let next = (i + 1) % NOTES;
                let path = inputs[i].path.take();
                inputs[i].path = inputs[next].path.take();
                inputs[next].path = path;
                values[i] == 0 && values[next] == 0
            }
            Edit::Sibling(i, level) => {
                let path = inputs[i].path.as_mut().unwrap();
                path.siblings[level].get_or_insert_default()[0] ^= 1;
                values[i] == 0
            }
            Edit::Public(column, row) => {
                let rows = columns[column].len();
                columns[column][row % rows] += Fp::ONE;
                false
            }
        };
        let bits = key.witness_bits(&fixture.circuit).unwrap();
        let columns = instance_refs(&columns);
        let verdict =
            hinoki::testing::CircuitChecker::new(&key.key).check(&fixture.circuit, &columns, &bits);
        let claim = holds.then_some(()).ok_or_else(|| format!("{edit:?}"));
        agree(&checked_verdict(verdict), &claim)
    });
}

/// Mutates assigned values. Those that the constraints accept leave the public
/// inputs as they are, or change the commitment to another one to the same keys, so the
/// honest witness says that they are true.
#[cfg(feature = "test-rigidity")]
#[test]
fn accepts_only_mutations_that_leave_the_spend_true() {
    use super::super::super::super::{
        ironwood_joinsplit::tests::reference::prf_expand,
        testing::{Statement, coverage::Coverage, preimages},
    };
    use super::super::super::statement::commitment_words;

    let key = KeySwitchOrchardKey::new().unwrap();
    let (_, hashes, _) = KeySwitchOrchardKey::bound_cells().unwrap();
    let fixture = Fixture::new(FIXTURE_INPUTS);
    let honest = fixture.columns();
    let statement = Statement {
        key: &key.key,
        row_log: ROW_LOG,
        circuit: &fixture.circuit,
        instance: honest.clone(),
        inputs: key.witness_bits(&fixture.circuit).unwrap(),
        adapter: (),
    };
    let report = statement.check_mutations(16, |site, trace, instance| {
        let calls = preimages(trace, &hashes);
        let opening = calls.last().unwrap();
        let keys = &opening[KEY_BYTES + 1..][..3 * KEY_BYTES];
        assert_eq!(*keys, fixture.fvk.to_bytes(), "{site}");
        let commitment = KeyCommitment::from_bytes(prf_expand(opening));
        let (words, rest) = instance.split_last().unwrap();
        assert_eq!(*words, commitment_words(&commitment), "{site}");
        assert_eq!(*rest, honest[..rest.len()], "{site}");
    });
    // A zero has no inverse, so any will do. The trapdoor and the extra of the commitment
    // are the prover's to choose.
    report.assert_coverage(Coverage {
        rejected_sites: &[
            "SWU zero",
            "Sinsemilla generator",
            "ak",
            "binary BLAKE2b digest word",
            "bound word",
            "canonical limb",
            "complement limb",
            "computed root limb",
            "decomposition bit",
            "diversified base",
            "encoded nibble",
            "field element",
            "inverse",
            "limb carry",
            "nk",
            "no value",
            "offset signed balance",
            "packed word",
            "quotient limb",
            "remainder limb",
            "rivk_ext",
            "running sum",
            "selected fixed point",
            "symbol",
        ],
        // Some candidate points stop synthesis. Preserve the completed checks from the 16-sample sweep.
        partially_rejected_sites: &[
            ("SWU candidate", 9),
            ("SWU first candidate", 9),
            ("SWU ratio", 7),
        ],
        accepted_sites: &["inverse of a value", "preimage nibble"],
        // These mutations always stop synthesis. The curve gadget tests cover them separately.
        untested_sites: &["SWU choice", "SWU root", "isogeny x", "isogeny y"],
    });
}

/// Anyone can put a note on the chain whose commitment is to another base than the hash of its
/// diversifier. Nobody can spend it, though everything else about it holds.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_base_of_an_address_is_the_hash_of_its_diversifier() {
    use super::super::super::super::testing::Statement;
    use crate::backend::{ff::PrimeField, halo2_gadgets::utilities::hinoki::rigidity};
    use hinoki::testing::AdviceTrace;

    let key = KeySwitchOrchardKey::new().unwrap();
    let (cells, _, _) = KeySwitchOrchardKey::bound_cells().unwrap();
    let assign = |fixture: &Fixture| {
        let columns = fixture.columns();
        AdviceTrace::from_circuit(ROW_LOG, &fixture.circuit, &instance_refs(&columns)).unwrap()
    };
    let commitment = |trace: &AdviceTrace| {
        let commitment = trace.value(cells[0].commitment_cell()).unwrap();
        commitment.to_repr()
    };
    let honest = Fixture::new(FIXTURE_INPUTS);
    let (_, sites) = rigidity::sites(|| assign(&honest));
    let base = sites.iter().position(|site| site == "diversified base");
    let base = base.expect("the first input has a base");
    let (trace, _) = rigidity::lie(base, || assign(&honest));
    let false_commitment = commitment(&trace);
    assert_ne!(false_commitment, commitment(&assign(&honest)));

    let sent = Fixture::with_leaves(FIXTURE_INPUTS, |leaves| leaves[1].cmx = false_commitment);
    let statement = Statement {
        key: &key.key,
        row_log: ROW_LOG,
        circuit: &sent.circuit,
        instance: sent.columns(),
        inputs: key.witness_bits(&sent.circuit).unwrap(),
        adapter: (),
    };
    let (assignment, verdict) = statement.check(Some(base)).into_checked();
    assert_eq!(commitment(&assignment.trace), false_commitment);
    assert!(verdict.is_err());
}
