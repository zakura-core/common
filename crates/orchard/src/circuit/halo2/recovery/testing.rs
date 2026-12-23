//! Deterministic recovery witnesses for circuit tests and benchmarks.

use alloc::{string::String, vec::Vec};
use core::fmt;

use crate::backend::group::Curve;
use crate::backend::halo2_proofs::circuit::Value;
use crate::{
    Note, NoteVersion,
    builder::testing::arb_spendable_note,
    keys::{FullViewingKey, Scope},
    note::{RandomSeed, Rho},
    value::{NoteValue, ValueSum},
};
use hinoki::HinokiProof;
#[cfg(test)]
use hinoki::OpeningProfile;
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};

use super::{
    Fp, InputNote, Instance, IronwoodJoinSplit, OutputNote, SIGHASH_BYTES,
    authorization::{Authorization, SpendAuthorization},
    key_bytes,
    key_switch_tree::{KeySwitchRoot, KeySwitchTree},
    proof::{RecoveryKey, paths},
    tree::{LegacyLeaf, RecoveryPath, RecoveryTree},
};

/// The JoinSplit size of the stored proof and of the tests that need only one size.
#[cfg(test)]
pub(super) const NOTES: usize = 2;
/// Nonzero input values under the external and internal address scopes in turn. A
/// fixture of `N` notes takes the first `N`.
pub(super) const FIXTURE_INPUTS: [u64; 5] = [9, 5, 4, 3, 2];
/// Output values, taken like the inputs. The balance of all five notes differs from that
/// of the first two, so a sum that leaves notes out is wrong.
pub(super) const FIXTURE_OUTPUTS: [u64; 5] = [7, 6, 4, 2, 1];
/// The difference between the sums of the two-note input and output values.
#[cfg(test)]
pub(super) const FIXTURE_BALANCE: i64 = 1;
/// A fixed digest: the proof binds it through the transcript.
const FIXTURE_SIGHASH: [u8; SIGHASH_BYTES] = [0x5a; SIGHASH_BYTES];

/// The root of an empty key switch tree. A software wallet's proof takes any root.
pub(super) fn key_switch_root() -> KeySwitchRoot {
    KeySwitchTree::build([]).expect("an empty tree").root()
}

/// The public columns of a fixture, with [`key_switch_root`].
pub(super) fn columns<const N: usize>(instance: &Instance<N>) -> Vec<Vec<Fp>> {
    instance.payment_columns(&key_switch_root())
}

/// The first `N` of `values`.
fn first<const N: usize>(values: [u64; 5]) -> [u64; N] {
    core::array::from_fn(|index| values[index])
}

/// The join-split of the stored proof, with an input under each address scope.
#[cfg(test)]
pub(super) fn join_split_fixture() -> (IronwoodJoinSplit<NOTES>, Instance<NOTES>) {
    sized_fixture()
}

/// The join-split of `N` notes that the benchmark proves, with inputs under both
/// address scopes.
pub(super) fn sized_fixture<const N: usize>() -> (IronwoodJoinSplit<N>, Instance<N>) {
    // The statement has each output take the nullifier of the input at its own index.
    fixture_with_rho_from(core::array::from_fn(|index| index))
}

/// [`sized_fixture`], except that output `j` takes the nullifier of input `rho_from[j]`.
pub(super) fn fixture_with_rho_from<const N: usize>(
    rho_from: [usize; N],
) -> (IronwoodJoinSplit<N>, Instance<N>) {
    let [inputs, outputs] = [first(FIXTURE_INPUTS), first(FIXTURE_OUTPUTS)];
    let [spent, created] = [inputs, outputs].map(|values: [u64; N]| values.iter().sum::<u64>());
    let balance = ValueSum::from_raw(spent as i64 - created as i64);
    fixture_with_output_rho(inputs, outputs, balance, rho_from)
}

/// A join-split with the given note values and signed public balance under one
/// spending key.
#[cfg(test)]
pub(super) fn fixture_with_values<const N: usize>(
    inputs: [u64; N],
    outputs: [u64; N],
    value_balance: ValueSum,
) -> (IronwoodJoinSplit<N>, Instance<N>) {
    // The statement has each output take the nullifier of the input at its own index.
    let rho_from = core::array::from_fn(|index| index);
    fixture_with_output_rho(inputs, outputs, value_balance, rho_from)
}

/// A join-split as [`fixture_with_values`] builds it, except that output `j` takes
/// the nullifier of input `rho_from[j]` as its `rho`. Its seed, its commitment and
/// the public inputs follow from that `rho`.
pub(super) fn fixture_with_output_rho<const N: usize>(
    inputs: [u64; N],
    outputs: [u64; N],
    value_balance: ValueSum,
    rho_from: [usize; N],
) -> (IronwoodJoinSplit<N>, Instance<N>) {
    // Keep PROPTEST_RNG_ALGORITHM from changing the notes used by the pinned proof.
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let base = |runner: &mut TestRunner, amount| {
        arb_spendable_note(NoteValue::from_raw(amount), NoteVersion::V3)
            .new_tree(runner)
            .unwrap()
            .current()
    };
    let bases: [_; N] = core::array::from_fn(|index| base(&mut runner, inputs[index]));
    // The spending key of the first note, which every input is moved under.
    let sk = bases[0].0;
    let fvk = FullViewingKey::from(&sk);
    let scope = |index: usize| [Scope::External, Scope::Internal][index % 2];
    let notes: [Note; N] = core::array::from_fn(|index| {
        let note = bases[index].1;
        Note::from_parts(
            fvk.address(note.recipient().diversifier(), scope(index)),
            note.value(),
            note.rho(),
            *note.rseed(),
            NoteVersion::V3,
        )
        .unwrap()
    });

    let tree = RecoveryTree::build(
        notes
            .iter()
            .filter(|note| note.value() != NoteValue::ZERO)
            .map(LegacyLeaf::from),
    )
    .unwrap();
    let nullifiers = notes.each_ref().map(|note| note.nullifier(&fvk));

    let input_notes = core::array::from_fn(|index| {
        let leaf = LegacyLeaf::from(&notes[index]);
        let path = if inputs[index] == 0 {
            RecoveryPath::dummy(leaf)
        } else {
            let position = inputs[..index].iter().filter(|&&value| value != 0).count() as u32;
            tree.path(position, leaf).unwrap()
        };
        InputNote {
            note: Value::known(notes[index]),
            g_d: Value::known(notes[index].recipient().g_d().to_affine()),
            path: Some(path),
            scope: Value::known(scope(index)),
        }
    });
    let notes_out: [Note; N] = core::array::from_fn(|index| {
        let (_, note, _, _) = base(&mut runner, outputs[index]);
        let rho = Rho::from_nf_old(nullifiers[rho_from[index]]);
        let seed = RandomSeed::from_bytes(*note.rseed().as_bytes(), &rho).unwrap();
        Note::from_parts(note.recipient(), note.value(), rho, seed, NoteVersion::V3).unwrap()
    });
    let output_notes = notes_out.each_ref().map(|note| {
        let g_d = note.recipient().g_d();
        let pk_d = note.recipient().pk_d().inner();
        OutputNote {
            g_d: Value::known(g_d.to_affine()),
            pk_d: Value::known(pk_d.to_affine()),
            value: Value::known(note.value()),
            rho: Value::known(note.rho()),
            rseed: Value::known(*note.rseed()),
        }
    });
    let instance = Instance {
        anchor: tree.anchor(),
        nullifiers,
        commitments: notes_out.each_ref().map(|note| note.commitment().into()),
        sighash: FIXTURE_SIGHASH,
        value_balance,
    };
    let circuit = IronwoodJoinSplit {
        keys: Value::known(key_bytes(&fvk)),
        authorization: Authorization::new(&fvk, SpendAuthorization::SpendingKey(&sk)),
        inputs: input_notes,
        outputs: output_notes,
    };
    (circuit, instance)
}

/// A recovery witness with `N` inputs and `N` outputs, where `N` is 2 or 5, and its
/// compiled key: the pinned key and profile of that size.
pub struct RecoveryBenchmarkFixture<const N: usize> {
    circuit: IronwoodJoinSplit<N, true>,
    key: RecoveryKey<N>,
    instances: Vec<Vec<Fp>>,
    paths: [RecoveryPath; N],
}

impl<const N: usize> fmt::Debug for RecoveryBenchmarkFixture<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RecoveryBenchmarkFixture")
            .finish_non_exhaustive()
    }
}

impl<const N: usize> RecoveryBenchmarkFixture<N> {
    /// Prepare the compiled key for the Recovery benchmark.
    pub fn build() -> Self {
        Self::build_with_key(RecoveryKey::from_circuit)
    }

    fn build_with_key(
        compile: impl FnOnce(&IronwoodJoinSplit<N, true>) -> Result<RecoveryKey<N>, String>,
    ) -> Self {
        let (circuit, instance) = sized_fixture::<N>();
        let circuit = circuit.with_blake2b::<true>();
        let key = compile(&circuit).expect("compile Recovery for Hinoki");
        let paths = paths(&circuit.inputs).expect("membership witness");
        Self {
            circuit,
            key,
            instances: columns(&instance),
            paths,
        }
    }

    /// Arithmetic opening columns and total columns in the commitment grid.
    pub fn opening_columns(&self) -> (usize, usize) {
        self.key.opening_columns()
    }

    /// Size of the masked BEEP commitment domain in packed words.
    pub fn packed_words(&self) -> usize {
        self.key.packed_words()
    }

    /// Synthesize the witness and generate a proof using the prepared key.
    pub fn prove(&self) -> Result<HinokiProof, String> {
        self.key.prove_with_paths(
            &self.circuit,
            &FIXTURE_SIGHASH,
            &self.instances.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            &self.paths,
        )
    }

    /// Decode a proof and verify it against the public inputs and BLAKE2b-288 anchor.
    pub fn decode_and_verify(&self, bytes: &[u8]) -> bool {
        self.key
            .decode_proof(&self.instances, bytes)
            .is_some_and(|proof| self.key.verify_instances(&self.instances, &proof))
    }
}

#[test]
fn recovery_binds_public_inputs() {
    use crate::backend::ff::Field;

    let fixture = RecoveryBenchmarkFixture::<NOTES>::build();
    let (arithmetic, total) = fixture.opening_columns();
    assert!(arithmetic < total);
    let bytes = fixture.prove().unwrap().to_bytes();
    assert!(fixture.decode_and_verify(&bytes));
    let key = &fixture.key;
    let proof = key.decode_proof(&fixture.instances, &bytes).unwrap();
    for column in 0..fixture.instances.len() {
        let mut changed = fixture.instances.clone();
        changed[column][0] += Fp::ONE;
        assert!(!key.verify_instances(&changed, &proof));
    }
    assert!(!fixture.decode_and_verify(&bytes[..bytes.len() - 1]));
}

#[test]
fn recovery_binds_the_opening_profile() {
    use super::proof::PROFILE;

    // The same commitment geometry without the Johnson slacks, which samples more rows.
    let unslacked = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8",
        ..PROFILE
    };
    let other = RecoveryBenchmarkFixture::<NOTES>::build_with_key(|circuit| {
        RecoveryKey::compile_for_test(circuit, unslacked)
    });
    let pinned = RecoveryBenchmarkFixture::<NOTES>::build();
    assert_eq!(other.packed_words(), pinned.packed_words());
    // The pinned digest covers the opening parameters as well as the relation.
    assert_ne!(other.key.key_digest(), pinned.key.key_digest());
    let other_bytes = other.prove().unwrap().to_bytes();
    let mut pinned_bytes = pinned.prove().unwrap().to_bytes();
    assert!(other.decode_and_verify(&other_bytes));
    assert!(pinned.decode_and_verify(&pinned_bytes));
    assert!(!other.decode_and_verify(&pinned_bytes));
    assert!(!pinned.decode_and_verify(&other_bytes));
    *pinned_bytes.last_mut().unwrap() ^= 1;
    assert!(!pinned.decode_and_verify(&pinned_bytes));
}

#[test]
#[ignore = "times proofs"]
fn tmp_time() {
    fn run<const N: usize>() {
        use crate::backend::halo2_proofs::plonk::Circuit;
        let fixture = RecoveryBenchmarkFixture::<N>::build_with_key(|c| {
            RecoveryKey::compile_for_test(c, crate::circuit::halo2::recovery::proof::PROFILE)
        });
        let mut prove = Vec::new();
        let mut bytes = Vec::new();
        for _ in 0..3 {
            let start = std::time::Instant::now();
            bytes = fixture.prove().unwrap().to_bytes();
            prove.push(start.elapsed().as_secs_f64());
        }
        let mut verify = Vec::new();
        for _ in 0..5 {
            let start = std::time::Instant::now();
            assert!(fixture.decode_and_verify(&bytes));
            verify.push(start.elapsed().as_secs_f64() * 1000.0);
        }
        let verifier = RecoveryKey::compile_for_test(
            &fixture.circuit.without_witnesses(),
            crate::circuit::halo2::recovery::proof::PROFILE,
        )
        .unwrap()
        .stripped();
        let refs: Vec<&[Fp]> = fixture.instances.iter().map(Vec::as_slice).collect();
        let mut stripped = Vec::new();
        for _ in 0..5 {
            let start = std::time::Instant::now();
            let proof = verifier.decode_proof(&bytes).unwrap();
            assert!(verifier.verify(&refs, &proof));
            stripped.push(start.elapsed().as_secs_f64() * 1000.0);
        }
        stripped.sort_by(f64::total_cmp);
        prove.sort_by(f64::total_cmp);
        verify.sort_by(f64::total_cmp);
        std::println!(
            "TIME n={N} stripped_verify={:.1}ms words={}",
            stripped[2],
            fixture.packed_words()
        );
        std::println!(
            "TIME n={N} prove={:.2}s verify={:.1}ms bytes={}",
            prove[1],
            verify[2],
            bytes.len()
        );
    }
    if std::env::var_os("FIVE").is_some() {
        run::<5>();
    } else {
        run::<2>();
    }
}
