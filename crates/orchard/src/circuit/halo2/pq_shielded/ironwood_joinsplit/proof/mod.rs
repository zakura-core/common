//! Hinoki parameters and the interface between the circuit and its proof.

use alloc::{string::String, vec, vec::Vec};

#[cfg(any(test, not(feature = "multicore")))]
use hinoki::BinaryCircuitBuilder;
#[cfg(feature = "multicore")]
use hinoki::PrebuiltBlocks;
use hinoki::{HinokiKey, HinokiProof, InstanceShape, InstanceValue, KeygenOptions, OpeningProfile};

#[cfg(feature = "multicore")]
use super::super::ahead::{Ahead, Early, part_builder};

use super::{
    BALANCE_COLUMN, BALANCE_ROW, Fp, INSTANCE_COLUMNS, InputNote, Instance, IronwoodJoinSplit,
    NULLIFIER_ROW, PRIMARY_COLUMN, ROOT_LIMBS, ROOT_ROW, SIGHASH_COLUMN, SIGHASH_WORD_BYTES,
    SIGHASH_WORDS, commitment_row, primary_len,
    tree::{DIGEST_BYTES, ROOT_LIMB_BYTES, RecoveryPath},
};

pub(crate) mod binary;
pub(crate) mod layout;
mod payment;
pub(crate) mod preimages;
mod signature;

pub use payment::{BonsaiAuthorization, BonsaiJoinSplitKey, BonsaiJoinSplitVerifier};

/// Preserve the domain of the original signed recovery transcript.
const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/ironwood-bitz-signed-recovery/native-pallas/v1";
/// Pin a JoinSplit of `notes` inputs and outputs: the transcript domain, compiled
/// relation with all binary bindings, witness grid, opening policy and security
/// constants, and sumcheck work threshold.
const fn pinned_digest(notes: usize) -> &'static [u8] {
    match notes {
        2 => include_bytes!("../../../../../circuit_data/circuit_description_ironwood_recovery"),
        5 => include_bytes!("../../../../../circuit_data/circuit_description_ironwood_recovery_5"),
        _ => panic!("a JoinSplit has 2 or 5 inputs and outputs"),
    }
}
/// The blocks of a Recovery key's binary circuit that are built once and
/// copied, for a JoinSplit of `notes` inputs and outputs: the list that
/// [`binary::announce`] takes. A test keeps each the list of the blocks
/// that the circuit builds, in the order that [`binary::block_list`] gives
/// them.
#[cfg(feature = "multicore")]
const fn blocks(notes: usize) -> &'static [u8] {
    match notes {
        2 => include_bytes!("../../../../../circuit_data/binary_blocks_ironwood_recovery"),
        5 => include_bytes!("../../../../../circuit_data/binary_blocks_ironwood_recovery_5"),
        _ => panic!("a JoinSplit has 2 or 5 inputs and outputs"),
    }
}
/// The net value leaving the pool uses the complete signed i64 range.
const BALANCE_BITS: u8 = i64::BITS as u8;
/// The bits of a public limit on a balance, which is not negative.
pub(crate) const LIMIT_BITS: usize = BALANCE_BITS as usize - 1;

/// Three-operand word additions for delegated BLAKE2b PRFexpand calls.
pub(crate) const PRF_WORD_BUDGET: usize = 1_400;

/// BEEP parameters for every Recovery proof: compact masking for zero knowledge,
/// with fixed Johnson slacks and 18 bits of query grinding.
pub(crate) const PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:6-8~14-10",
    recursive_k: 3,
    query_grinding: 18,
    row_log: Some(16),
    final_log: 0,
    fold_raise: 0,
};

/// [`PROFILE`] with a second fold of four variables, for the payment and key switch
/// validity proofs. Their commitments are long enough that the shorter final message
/// saves more than the wider rows of the second-stage queries cost.
pub(crate) const WIDE_FOLD_PROFILE: OpeningProfile<'static> = OpeningProfile {
    recursive_k: 4,
    ..PROFILE
};

/// [`WIDE_FOLD_PROFILE`] for a payment of 5 notes, with each fold of the first
/// level asking at least 64 more agreeing rows of its output than of its input.
///
/// Every key with Johnson slacks takes the largest raise that costs it no
/// query, at both levels, and at this key's size that is more than 64 rows. So
/// the 64 rows no longer change the schedule, and a fold's proof of work is
/// the same with or without them. They still enter the key digest and the
/// transcript, and the key is not made if a change to the circuit leaves 64
/// rows costing it a query.
pub(crate) const RAISED_FOLD_PROFILE: OpeningProfile<'static> = OpeningProfile {
    fold_raise: 64,
    ..WIDE_FOLD_PROFILE
};

/// The compiled Orchard recovery relation for `N` inputs and `N` outputs, including
/// every delegated hash.
///
/// The hash columns sit outside the arithmetic opening, and the masked fp64
/// bridge checks their bindings as bit equalities in the binary opening.
#[derive(Debug)]
pub(super) struct RecoveryKey<const N: usize> {
    key: HinokiKey,
    recipe: binary::Recipe,
}

impl<const N: usize> RecoveryKey<N> {
    /// Only the layout with both membership and PRFexpand in the binary circuit
    /// has a pinned Recovery key.
    pub(super) fn from_circuit(circuit: &IronwoodJoinSplit<N, true>) -> Result<Self, String> {
        Self::compile_circuit(circuit, PROFILE)?.pinned()
    }

    #[cfg(test)]
    fn from_layout(layout: layout::Layout<N>) -> Result<Self, String> {
        Self::compile_layout(layout, PROFILE, Self::paths)?.pinned()
    }

    /// The key, if it is the pinned one.
    fn pinned(self) -> Result<Self, String> {
        if self.key_digest() != pinned_digest(N) {
            return Err("compiled Recovery key differs from the pinned digest".into());
        }
        Ok(self)
    }

    /// The membership paths, built where they are asked for.
    #[cfg(any(test, not(feature = "multicore")))]
    fn paths() -> Result<binary::Paths, &'static str> {
        binary::paths::<N>(BinaryCircuitBuilder::new().with_constant_folding())
    }

    /// Compile `circuit` without enforcing the pinned digest.
    fn compile_circuit(
        circuit: &IronwoodJoinSplit<N, true>,
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        #[cfg(feature = "multicore")]
        {
            Self::compile_ahead(
                &PrebuiltBlocks::new(),
                const { blocks(N) },
                circuit,
                profile,
            )
        }
        #[cfg(not(feature = "multicore"))]
        Self::compile_layout(layout::Layout::from_circuit(circuit)?, profile, Self::paths)
    }

    /// [`Self::compile_circuit`], with the blocks of `list` built ahead in
    /// `blocks` on threads of their own, and the membership paths made
    /// beside the synthesis of the field circuit. Only the binary circuit
    /// waits for the paths, in an [`Early`].
    #[cfg(feature = "multicore")]
    fn compile_ahead(
        blocks: &PrebuiltBlocks,
        list: &[u8],
        circuit: &IronwoodJoinSplit<N, true>,
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        let ahead = Ahead::default();
        // A part starts when the whole list is read: a block that it came
        // to before would not be one that it waits for.
        let paths = Early::new(|| {
            ahead.wait();
            binary::paths::<N>(part_builder(blocks))
        });
        std::thread::scope(|scope| {
            ahead.build_on(scope, |announced| binary::announce(blocks, list, announced));
            let key = || {
                let layout = layout::Layout::from_circuit(circuit)?;
                Self::compile_layout(layout, profile, || paths.take())
            };
            maybe_rayon::join(key, || paths.run()).0
        })
    }

    /// Compile without enforcing the pinned digest so tests can inspect the result.
    #[cfg(test)]
    pub(super) fn compile_for_test(
        circuit: &IronwoodJoinSplit<N, true>,
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        Self::compile_circuit(circuit, profile)
    }

    /// Compile the circuit that `layout` was found in, asking `paths` for
    /// the membership paths when the binary circuit is built.
    fn compile_layout(
        layout: layout::Layout<N>,
        profile: OpeningProfile<'_>,
        paths: impl FnOnce() -> Result<binary::Paths, &'static str> + Send,
    ) -> Result<Self, String> {
        // The binary circuit takes most of the time. The field circuit needs
        // only its bindings, so compile that side while it is built.
        let bindings = binary::bindings(&layout.leaves, &layout.roots, &layout.hashes, None);
        let mut recipe = None;
        let key = KeygenOptions::default().compile_synthesized(
            layout.synthesized,
            TRANSCRIPT_DOMAIN,
            instance_shape(N),
            &bindings,
            || {
                let (binary, made) = binary::compile_after(
                    paths()?,
                    || None,
                    layout.leaves,
                    layout.roots,
                    &layout.hashes,
                    binary::Additions::Words(PRF_WORD_BUDGET),
                    None,
                )?;
                recipe = Some(made);
                Ok(binary)
            },
            profile,
        )?;
        let recipe = recipe.expect("the key has the binary circuit of this recipe");
        Ok(Self { key, recipe })
    }

    /// Prove with the protocol-derived hash preimages and membership witnesses.
    pub(super) fn prove<const BINARY_BLAKE2B: bool>(
        &self,
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
        instance: &Instance<N>,
    ) -> Result<HinokiProof, String> {
        let instances = instance.to_halo2_instance();
        let paths = paths(&circuit.inputs)?;
        self.prove_with_paths(circuit, &instance_refs(&instances), &paths)
    }

    /// Prove with the protocol-derived hash preimages and membership witnesses,
    /// preserving retryable public aborts.
    pub(super) fn prove_checked<const BINARY_BLAKE2B: bool>(
        &self,
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
        instance: &Instance<N>,
    ) -> Result<HinokiProof, hinoki::ProveError> {
        let instances = instance.to_halo2_instance();
        let paths = paths(&circuit.inputs).map_err(hinoki::ProveError::Failed)?;
        self.prove_with_paths_checked(circuit, &instance_refs(&instances), &paths)
    }

    /// Prove with prepared public columns and paths, expanding binary witnesses here.
    pub(super) fn prove_with_paths<const BINARY_BLAKE2B: bool>(
        &self,
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
        instances: &[&[Fp]],
        paths: &[RecoveryPath; N],
    ) -> Result<HinokiProof, String> {
        self.prove_with_paths_checked(circuit, instances, paths)
            .map_err(String::from)
    }

    /// Prove with prepared public columns and paths, preserving retryable public aborts.
    pub(super) fn prove_with_paths_checked<const BINARY_BLAKE2B: bool>(
        &self,
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
        instances: &[&[Fp]],
        paths: &[RecoveryPath; N],
    ) -> Result<HinokiProof, hinoki::ProveError> {
        if !self.check_instance(instances) {
            return Err(hinoki::ProveError::Failed(
                "invalid Recovery public inputs".into(),
            ));
        }
        let inputs =
            witness_inputs(&self.recipe, circuit, paths).map_err(hinoki::ProveError::Failed)?;
        self.key
            .prove_circuit_with_binary(circuit, instances, &inputs)
    }

    /// Verify all public inputs, including the anchor encoded in the primary column.
    pub(super) fn verify(&self, instance: &Instance<N>, proof: &HinokiProof) -> bool {
        self.verify_instances(&instance.to_halo2_instance(), proof)
    }

    /// Check a wire statement as well, including malformed-column rejection tests.
    pub(super) fn verify_instances(&self, instances: &[Vec<Fp>], proof: &HinokiProof) -> bool {
        let instances = instance_refs(instances);
        self.check_instance(&instances) && self.key.verify(&instances, proof)
    }

    #[cfg(test)]
    pub(super) fn verify_compact(self, instances: &[Vec<Fp>], proof: &HinokiProof) -> bool {
        let instances = instance_refs(instances);
        self.check_instance(&instances) && self.key.into_verifier().verify(&instances, proof)
    }

    /// Check the wire shape, integer bounds and every public nullifier.
    pub(super) fn accepts_instance(&self, instances: &[Vec<Fp>]) -> bool {
        self.check_instance(&instance_refs(instances))
    }

    fn check_instance(&self, instances: &[&[Fp]]) -> bool {
        distinct_nullifiers::<N>(instances) && self.key.accepts_instance(instances)
    }

    /// Validate the public columns before decoding with the compiled key.
    pub(super) fn decode_proof(&self, instances: &[Vec<Fp>], bytes: &[u8]) -> Option<HinokiProof> {
        if !self.accepts_instance(instances) {
            return None;
        }
        HinokiProof::from_bytes(&self.key, bytes)
    }

    #[cfg(all(test, feature = "recovery-fingerprint"))]
    pub(super) fn hinoki_key(&self) -> &HinokiKey {
        &self.key
    }

    /// The key as a verifier holds it, with its witness program released.
    #[cfg(all(test, feature = "recovery-fingerprint"))]
    pub(super) fn into_hinoki_verifier(self) -> hinoki::HinokiVerifier {
        self.key.into_verifier()
    }

    /// Return the digest of the complete key, which the pinned circuit description stores.
    pub(super) fn key_digest(&self) -> [u8; 32] {
        self.key.key_digest()
    }

    pub(super) fn opening_columns(&self) -> (usize, usize) {
        self.key.opening_columns()
    }

    pub(super) fn packed_words(&self) -> usize {
        self.key.packed_words()
    }
}

/// Whether the public columns hold `N` nullifiers that differ from each other.
///
/// Membership alone allows the same note in two slots. Enforce distinct
/// nullifiers here, including for zero-valued inputs. A transaction validator
/// must also check other proofs and the spent nullifier set.
pub(crate) fn distinct_nullifiers<const N: usize>(instances: &[&[Fp]]) -> bool {
    let Some(nullifiers) = instances
        .get(PRIMARY_COLUMN)
        .and_then(|column| column.get(NULLIFIER_ROW..commitment_row(N)))
    else {
        return false;
    };
    nullifiers
        .iter()
        .enumerate()
        .all(|(index, nullifier)| !nullifiers[..index].contains(nullifier))
}

fn witness_inputs<const N: usize, const BINARY_BLAKE2B: bool>(
    recipe: &binary::Recipe,
    circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
    paths: &[RecoveryPath; N],
) -> Result<Vec<bool>, String> {
    let preimages = if BINARY_BLAKE2B {
        preimages::capture(circuit)?
    } else {
        Vec::new()
    };
    recipe
        .witness_inputs(paths, &preimages, &[])
        .map_err(String::from)
}

pub(crate) fn paths<const N: usize>(inputs: &[InputNote; N]) -> Result<[RecoveryPath; N], String> {
    inputs
        .iter()
        .map(|input| {
            input
                .path
                .clone()
                .ok_or_else(|| "missing recovery path witness".into())
        })
        .collect::<Result<Vec<_>, String>>()?
        .try_into()
        .map_err(|_| "expected one recovery path per input".into())
}

pub(crate) fn instance_refs(instances: &[Vec<Fp>]) -> Vec<&[Fp]> {
    instances.iter().map(Vec::as_slice).collect()
}

/// Pin the signed statement shape of a JoinSplit of `notes` inputs and outputs,
/// independently of any particular witness.
fn instance_shape(notes: usize) -> InstanceShape {
    debug_assert_eq!(NULLIFIER_ROW, ROOT_ROW + ROOT_LIMBS);
    shape(
        1,
        primary_len(notes, notes) - ROOT_LIMBS,
        0,
        BALANCE_ROW + 1,
    )
}

/// The shape of a statement whose primary column holds `digests` digests, each in the limbs
/// of an anchor, then `fields` field elements, and then `limits` limits on a balance, with the
/// value balances of `pools` pools.
pub(crate) fn shape(digests: usize, fields: usize, limits: usize, pools: usize) -> InstanceShape {
    InstanceShape::new(shape_columns(digests, fields, limits, pools))
}

/// The bounds of each public value of [`shape`], by column.
pub(crate) fn shape_columns(
    digests: usize,
    fields: usize,
    limits: usize,
    pools: usize,
) -> Vec<Vec<InstanceValue>> {
    // The last limb of a digest holds the bytes that the others leave.
    let limbs = (0..digests * ROOT_LIMBS).map(|limb| {
        let bytes = (DIGEST_BYTES - limb % ROOT_LIMBS * ROOT_LIMB_BYTES).min(ROOT_LIMB_BYTES);
        InstanceValue::Unsigned((bytes * u8::BITS as usize) as u8)
    });
    let mut columns = vec![Vec::new(); INSTANCE_COLUMNS];
    columns[PRIMARY_COLUMN] = limbs
        .chain(core::iter::repeat_n(InstanceValue::Field, fields))
        .chain(core::iter::repeat_n(
            InstanceValue::Unsigned(LIMIT_BITS as u8),
            limits,
        ))
        .collect();
    columns[SIGHASH_COLUMN] =
        vec![
            InstanceValue::Unsigned((SIGHASH_WORD_BYTES * u8::BITS as usize) as u8);
            SIGHASH_WORDS
        ];
    columns[BALANCE_COLUMN] = vec![InstanceValue::Signed(BALANCE_BITS); pools];
    columns
}

#[cfg(test)]
mod tests {
    use super::super::testing::{
        FIXTURE_INPUTS, NOTES, fixture_with_output_rho, join_split_fixture,
    };
    use super::super::tests::recovery_key;
    use super::super::{keygen_test_guard, row_log};
    use super::*;
    use crate::backend::ff::{Field, PrimeField};
    use crate::backend::halo2_proofs::{
        plonk::{Circuit, Error, keygen_vk},
        poly::commitment::Params,
    };
    use crate::backend::pasta_curves::vesta;
    use crate::value::{NoteValue, ValueSum};
    use hinoki::{BinaryCircuit, CellAddress};

    /// A key is built where its parts build their own blocks, which is
    /// where a part that entered the pool could wait for itself
    /// ([`built_in_a_small_pool`]).
    #[cfg(feature = "multicore")]
    #[test]
    fn a_key_whose_parts_build_their_own_blocks_is_built() {
        use super::super::super::ahead::built_in_a_small_pool;

        let _guard = keygen_test_guard();
        let key = || {
            let circuit = IronwoodJoinSplit::<2, true>::unknown();
            RecoveryKey::<2>::compile_ahead(&PrebuiltBlocks::new(), &[], &circuit, PROFILE)
        };
        for digest in built_in_a_small_pool(8, move || key().unwrap().key_digest()) {
            assert_eq!(digest, pinned_digest(2));
        }
    }

    /// [`blocks`] gives the list of the blocks that the binary circuit of
    /// each Recovery key builds, in the order it comes to them. A list that
    /// is not costs time and changes no key. To write the lists anew, run
    /// this with `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` set.
    #[cfg(feature = "multicore")]
    #[test]
    fn the_blocks_built_ahead_are_the_blocks_of_the_circuit() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(name: &str) {
            let circuit = IronwoodJoinSplit::<N, true>::unknown();
            let compile = |blocks: &PrebuiltBlocks, list: &[u8]| {
                let key = RecoveryKey::<N>::compile_ahead(blocks, list, &circuit, PROFILE);
                assert_eq!(key.unwrap().key_digest(), pinned_digest(N));
            };
            let record = PrebuiltBlocks::recording();
            compile(&record, &[]);
            let list = binary::block_list([&record, &PrebuiltBlocks::new()]);
            if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
                let path = std::format!(
                    "{}/src/circuit_data/binary_blocks_ironwood_recovery{name}",
                    env!("CARGO_MANIFEST_DIR")
                );
                std::fs::write(path, &list).expect("write the list of blocks");
            } else {
                assert!(
                    list == blocks(N),
                    "the binary circuit builds other blocks than the list names, or in another \
                     order: write it anew"
                );
            }
            // Built ahead, each is copied, and none is left to build.
            let ahead = PrebuiltBlocks::recording();
            compile(&ahead, &list);
            assert_eq!(ahead.unused(), 0);
            assert!(ahead.built().is_empty());
        }
        check::<2>("");
        check::<5>("_5");
    }

    // `compile_layout` compiles the field circuit early for these bindings.
    // If the binary circuit bound others, that work would be done twice.
    #[test]
    fn the_binary_circuit_binds_the_cells_named_in_advance() {
        let _guard = keygen_test_guard();
        let circuit = IronwoodJoinSplit::<2, true>::unknown();
        let layout = layout::Layout::from_circuit(&circuit).unwrap();
        let mut expected = binary::bindings(&layout.leaves, &layout.roots, &layout.hashes, None);
        let (compiled, _) = binary::compile(
            BinaryCircuitBuilder::new().with_constant_folding(),
            layout.leaves,
            layout.roots,
            &layout.hashes,
            binary::Additions::Words(PRF_WORD_BUDGET),
            None,
        )
        .unwrap();
        let mut bound: Vec<_> = compiled.bindings().collect();
        expected.sort_unstable();
        bound.sort_unstable();
        assert!(!bound.is_empty());
        assert_eq!(bound, expected);
    }

    #[test]
    fn recovery_circuit_and_verifying_key_are_pinned() {
        // Pin the compiled relation separately from the domain and opening parameters.
        // This covers the shared BLAKE2s-256 parent rounds and the captured BLAKE2b-512 calls.
        const CIRCUIT_DIGEST: [u8; 32] = [
            0x4a, 0x68, 0xab, 0x73, 0x8b, 0x59, 0xf2, 0x8e, 0x4c, 0xff, 0xb5, 0x6b, 0x8d, 0x3e,
            0x69, 0x38, 0x33, 0x9c, 0xc1, 0x10, 0x3f, 0xcf, 0xd0, 0x6d, 0xe1, 0xa2, 0x3a, 0x81,
            0xd3, 0x62, 0xea, 0x8c,
        ];
        let (circuit, _) = join_split_fixture();
        let circuit = circuit.with_blake2b::<true>().without_witnesses();
        let _guard = keygen_test_guard();
        let key = RecoveryKey::compile_for_test(&circuit, PROFILE).unwrap();
        let verifier = key.key.into_verifier();
        assert_eq!(verifier.circuit_digest(), CIRCUIT_DIGEST);
        assert_eq!(verifier.key_digest().as_slice(), pinned_digest(NOTES));
    }

    #[test]
    fn rejects_a_valid_raw_proof_with_a_repeated_nullifier() {
        // Authenticate just one note. Spend it twice and derive both output
        // rhos from its nullifier so that the bare circuit balances.
        let amount = FIXTURE_INPUTS[0];
        let (mut circuit, mut instance) =
            fixture_with_output_rho([amount, 0], [amount; NOTES], ValueSum::zero(), [0; NOTES]);
        circuit.inputs[1] = InputNote {
            note: circuit.inputs[0].note,
            g_d: circuit.inputs[0].g_d,
            path: circuit.inputs[0].path.clone(),
            scope: circuit.inputs[0].scope,
        };
        instance.nullifiers[1] = instance.nullifiers[0];
        let circuit = circuit.with_blake2b::<true>();
        let key = recovery_key();
        let instances = instance.to_halo2_instance();
        let columns = instance_refs(&instances);
        let paths = paths(&circuit.inputs).unwrap();
        let inputs = witness_inputs(&key.recipe, &circuit, &paths).unwrap();
        let proof = key
            .key
            .prove_circuit_with_binary(&circuit, &columns, &inputs)
            .unwrap();
        assert!(key.key.verify(&columns, &proof));

        assert!(!key.accepts_instance(&instances));
        assert!(key.prove(&circuit, &instance).is_err());
        assert!(key.decode_proof(&instances, &proof.to_bytes()).is_none());
        assert!(!key.verify_instances(&instances, &proof));
        assert!(!key.verify(&instance, &proof));
    }

    #[test]
    fn rejects_repeated_membership_cells() {
        let circuit = join_split_fixture()
            .0
            .with_blake2b::<true>()
            .without_witnesses();
        let layout = layout::Layout::from_circuit(&circuit).unwrap();
        let rejects = |leaves, roots| {
            let result = binary::compile(
                BinaryCircuitBuilder::new().with_constant_folding(),
                leaves,
                roots,
                &layout.hashes,
                binary::Additions::Words(PRF_WORD_BUDGET),
                None,
            );
            assert_eq!(result.unwrap_err(), "repeated recovery leaf or root cell");
        };
        for (omitted, repeated) in [(0, 1), (1, 0)] {
            let mut leaves = layout.leaves;
            let mut roots = layout.roots;
            leaves[omitted] = leaves[repeated];
            roots[omitted] = roots[repeated];
            rejects(leaves, layout.roots);
            rejects(layout.leaves, roots);
            rejects(leaves, roots);
        }
        // A single repeated coordinate is enough to omit part of a leaf.
        let mut leaves = layout.leaves;
        leaves[0][0] = leaves[1][0];
        rejects(leaves, layout.roots);
    }

    #[test]
    fn rejects_crossed_membership_paths_even_with_distinct_cells() {
        let _guard = keygen_test_guard();
        let circuit = join_split_fixture()
            .0
            .with_blake2b::<true>()
            .without_witnesses();
        let mut layout = layout::Layout::from_circuit(&circuit).unwrap();
        layout.roots.swap(0, 1);
        assert_eq!(
            RecoveryKey::from_layout(layout).unwrap_err(),
            "compiled Recovery key differs from the pinned digest"
        );
    }

    #[test]
    fn rejects_a_key_that_omits_a_membership_binding() {
        let _guard = keygen_test_guard();
        let circuit = join_split_fixture()
            .0
            .with_blake2b::<true>()
            .without_witnesses();
        let layout = layout::Layout::from_circuit(&circuit).unwrap();
        let leaves = layout.leaves.iter().flatten();
        let roots = layout.roots.iter().flatten();
        let cells: Vec<_> = leaves
            .map(|&cell| (cell, Fp::NUM_BITS as usize))
            .chain(roots.map(|&cell| (cell, ROOT_LIMB_BYTES * u8::BITS as usize)))
            .collect();
        // Halo 2 checks that each cell is bound, and the pinned digest fixes the
        // wires. Free bits can therefore stand in for the two paths here.
        let compile = |cells: &[(CellAddress, usize)]| {
            let mut binary = BinaryCircuitBuilder::new()
                .with_constant_folding()
                .with_word_additions(0, PRF_WORD_BUDGET);
            for &(cell, bits) in cells {
                let wires: Vec<_> = (0..bits).map(|_| binary.input().unwrap()).collect();
                binary.bind(cell, &wires).unwrap();
            }
            for hash in &layout.hashes {
                hash.bind(&mut binary).unwrap();
            }
            HinokiKey::from_circuit_with_separated_binary(
                row_log(NOTES, NOTES),
                &circuit,
                TRANSCRIPT_DOMAIN,
                instance_shape(NOTES),
                binary.build().unwrap(),
                PROFILE,
            )
        };
        assert!(compile(&cells).is_ok());
        // Halo 2 requires a binding for every leaf and root cell, so that no key
        // leaves a leaf or a root for the prover to choose.
        for omitted in 0..cells.len() {
            let mut cells = cells.clone();
            cells.remove(omitted);
            assert!(compile(&cells).is_err(), "without cell {omitted}");
        }
        assert!(compile(&[]).is_err());
    }

    #[test]
    fn native_key_generation_rejects_the_circuit() {
        // The Pallas layout checks BLAKE2b in its gates, but membership remains
        // with the binary circuit, which the native backend does not have.
        let (circuit, _) = join_split_fixture();
        let _guard = keygen_test_guard();
        let params = Params::<vesta::Affine>::new(row_log(NOTES, NOTES));
        assert!(matches!(
            keygen_vk(&params, &circuit),
            Err(Error::BinaryBindingRequired)
        ));
    }

    #[test]
    fn rejects_a_key_that_omits_a_delegated_hash() {
        let _guard = keygen_test_guard();
        let (circuit, _) = join_split_fixture();
        let circuit = circuit.with_blake2b::<true>();
        let layout = layout::Layout::from_circuit(&circuit).unwrap();
        let compile = |hashes: &[_]| {
            let (binary, _) = binary::compile(
                BinaryCircuitBuilder::new().with_constant_folding(),
                layout.leaves,
                layout.roots,
                hashes,
                binary::Additions::Words(PRF_WORD_BUDGET),
                None,
            )
            .unwrap();
            HinokiKey::from_circuit_with_separated_binary(
                row_log(NOTES, NOTES),
                &circuit,
                TRANSCRIPT_DOMAIN,
                instance_shape(NOTES),
                binary,
                PROFILE,
            )
        };
        assert!(compile(&layout.hashes).is_ok());
        // Halo 2 requires a binding for every captured cell, so that no key leaves
        // a digest for the prover to choose.
        for omitted in [0, layout.hashes.len() - 1] {
            let mut hashes = layout.hashes.clone();
            hashes.remove(omitted);
            assert!(compile(&hashes).is_err(), "without hash {omitted}");
        }
        assert!(
            HinokiKey::from_circuit_with_separated_binary(
                row_log(NOTES, NOTES),
                &circuit,
                TRANSCRIPT_DOMAIN,
                instance_shape(NOTES),
                BinaryCircuit::default(),
                PROFILE,
            )
            .is_err()
        );
    }

    #[test]
    fn rejects_a_hash_input_that_differs_from_its_captured_preimage() {
        let (circuit, instance) = join_split_fixture();
        let circuit = circuit.with_blake2b::<true>();
        let key = recovery_key();
        let instances = instance.to_halo2_instance();
        let instances = instance_refs(&instances);
        let paths = paths(&circuit.inputs).unwrap();
        let preimages = preimages::capture(&circuit).unwrap();
        let accepts = |preimages: &[Vec<u8>]| {
            let inputs = key.recipe.witness_inputs(&paths, preimages, &[]).unwrap();
            key.key
                .prove_circuit_with_binary(&circuit, &instances, &inputs)
                .is_ok_and(|proof| key.key.verify(&instances, &proof))
        };
        assert!(accepts(&preimages));
        // Each delegated hash is of the bytes that the field circuit captured.
        for call in 0..preimages::calls(NOTES, NOTES) {
            let mut changed = preimages.clone();
            let middle = changed[call].len() / 2;
            changed[call][middle] ^= 1;
            assert!(!accepts(&changed), "call {call}");
        }
    }

    #[test]
    fn layout_discovers_every_hash_without_witness_values() {
        let (circuit, _) = join_split_fixture();
        let circuit = circuit.with_blake2b::<true>();
        let known = layout::Layout::from_circuit(&circuit).unwrap();
        let unknown = layout::Layout::from_circuit(&circuit.without_witnesses()).unwrap();
        assert_eq!(known.leaves, unknown.leaves);
        assert_eq!(known.roots, unknown.roots);
        assert_eq!(known.hashes, unknown.hashes);
        assert_eq!(known.hashes.len(), preimages::calls(NOTES, NOTES));
        for (hash, length) in known.hashes.iter().zip(preimages::lengths(NOTES, NOTES)) {
            assert_eq!(hash.message_bytes(), length);
            assert_eq!(
                hash.personalization(),
                crate::note::PRF_EXPAND_PERSONALIZATION
            );
        }
    }

    #[test]
    fn signed_statement_has_exact_lengths_and_bounds() {
        let (_, mut instance) = join_split_fixture();
        let canonical = instance.to_halo2_instance();
        let shape = instance_shape(NOTES);
        assert!(shape.accepts(&instance_refs(&canonical)));
        for balance in [
            Fp::ZERO,
            Fp::from(i64::MAX as u64),
            -Fp::from(i64::MIN.unsigned_abs()),
        ] {
            let mut changed = canonical.clone();
            changed[BALANCE_COLUMN][BALANCE_ROW] = balance;
            assert!(shape.accepts(&instance_refs(&changed)));
        }
        // A difference of note values can exceed the signed range on either side.
        let limit = i64::MIN.unsigned_abs();
        let positive = NoteValue::from_raw(limit) - NoteValue::ZERO;
        let negative = NoteValue::ZERO - NoteValue::from_raw(limit + 1);
        for (balance, expected) in [
            (positive, Fp::from(limit)),
            (negative, -Fp::from(limit + 1)),
        ] {
            instance.value_balance = balance;
            let changed = instance.to_halo2_instance();
            assert_eq!(changed[BALANCE_COLUMN][BALANCE_ROW], expected);
            assert!(!shape.accepts(&instance_refs(&changed)));
        }
        for column in 0..INSTANCE_COLUMNS {
            let mut missing = canonical.clone();
            missing[column].pop();
            assert!(!shape.accepts(&instance_refs(&missing)));
            let mut extra = canonical.clone();
            extra[column].push(Fp::ZERO);
            assert!(!shape.accepts(&instance_refs(&extra)));
        }
        // Only eight bytes of the 32-byte anchor remain after two 12-byte limbs.
        let mut changed = canonical.clone();
        let last = ROOT_ROW + ROOT_LIMBS - 1;
        changed[PRIMARY_COLUMN][last] = Fp::from(u64::MAX);
        assert!(shape.accepts(&instance_refs(&changed)));
        changed[PRIMARY_COLUMN][last] += Fp::ONE;
        assert!(!shape.accepts(&instance_refs(&changed)));

        for (column, row, bytes) in (ROOT_ROW..NULLIFIER_ROW)
            .map(|row| (PRIMARY_COLUMN, row, ROOT_LIMB_BYTES))
            .chain((0..SIGHASH_WORDS).map(|row| (SIGHASH_COLUMN, row, SIGHASH_WORD_BYTES)))
        {
            let mut changed = canonical.clone();
            changed[column][row] = Fp::from(2).pow_vartime([bytes as u64 * u64::from(u8::BITS)]);
            assert!(!shape.accepts(&instance_refs(&changed)));
        }
    }
}
