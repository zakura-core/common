//! Hinoki parameters and the interface between the circuit and its proof.

use alloc::{string::String, vec, vec::Vec};

use crate::backend::halo2_proofs::plonk::hinoki::{
    BinaryCircuitBuilder, CellAddress, HinokiKey, HinokiProof, InstanceShape, InstanceValue,
    OpeningProfile,
};

use super::{
    BALANCE_COLUMN, BALANCE_ROW, Fp, INSTANCE_COLUMNS, InputNote, Instance, IronwoodJoinSplit,
    NULLIFIER_ROW, PRIMARY_COLUMN, ROOT_LIMBS, ROOT_ROW, SIGHASH_BYTES, SIGHASH_COLUMN,
    SIGHASH_WORD_BYTES, SIGHASH_WORDS, authorization, commitment_row,
    key_switch_tree::KeySwitchRoot,
    primary_len, row_log,
    tree::{ROOT_LIMB_BYTES, RecoveryPath},
};

mod binary;
mod bonsai;
mod hardware;
mod layout;
mod preimages;
mod validity;

pub use validity::KeySwitchValidityKey;

/// Preserve the domain of the original signed recovery transcript.
const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/ironwood-bitz-signed-recovery/native-pallas/v1";
/// Pin everything that verification takes from the key of a JoinSplit of `notes`
/// inputs and outputs: the transcript domain, the compiled relation with the
/// addresses and order of all binary bindings, the witness grid, and the opening
/// parameters.
const fn pinned_digest(notes: usize) -> &'static [u8] {
    match notes {
        2 => include_bytes!("../../../circuit_data/circuit_description_ironwood_recovery"),
        5 => include_bytes!("../../../circuit_data/circuit_description_ironwood_recovery_5"),
        _ => panic!("a JoinSplit has 2 or 5 inputs and outputs"),
    }
}
/// Each limb of a public tree root has 128 bits.
const ROOT_LIMB: InstanceValue =
    InstanceValue::Unsigned((ROOT_LIMB_BYTES * u8::BITS as usize) as u8);
/// The net value leaving the pool uses the complete signed i64 range.
const BALANCE_BITS: u8 = i64::BITS as u8;

/// Budgets for three-operand word additions in BLAKE3 membership and
/// BLAKE2b PRFexpand. Reserve room for the compact Recovery proof masks
/// in the 2^22-bit commitment domain of the two-note JoinSplit. The five-note one
/// uses the same budgets in a 2^24-bit domain.
const RECOVERY_HASH_WORD_BUDGETS: [usize; 2] = [3_900, 1_400];

/// BEEP parameters for every Recovery proof: compact masking for zero knowledge,
/// with Johnson slacks that sample 37 and 28 codeword rows.
pub(super) const PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:6-8~14-10",
    recursive_k: 3,
    query_grinding: 18,
    row_log: Some(16),
    final_log: 0,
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
        Self::from_layout(circuit, layout::Layout::from_circuit(circuit)?)
    }

    fn from_layout(
        circuit: &IronwoodJoinSplit<N, true>,
        layout: layout::Layout<N>,
    ) -> Result<Self, String> {
        let key = Self::compile_layout(circuit, layout, PROFILE)?;
        if key.key_digest() != pinned_digest(N) {
            return Err("compiled Recovery key differs from the pinned digest".into());
        }
        Ok(key)
    }

    /// Only the fixture generator and the opening-profile test use an unpinned key.
    #[cfg(test)]
    pub(super) fn compile_for_test(
        circuit: &IronwoodJoinSplit<N, true>,
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        Self::compile_layout(circuit, layout::Layout::from_circuit(circuit)?, profile)
    }

    fn compile_layout(
        circuit: &IronwoodJoinSplit<N, true>,
        layout: layout::Layout<N>,
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        let (binary, recipe) = binary::compile(
            BinaryCircuitBuilder::new().with_constant_folding(),
            layout.leaves,
            layout.roots,
            &layout.hashes,
            RECOVERY_HASH_WORD_BUDGETS,
            Some(hardware_cells(&layout.hardware)?),
        )?;
        let key = HinokiKey::from_circuit_with_separated_binary(
            const { row_log(N) },
            circuit,
            TRANSCRIPT_DOMAIN,
            Some(instance_shape(N)),
            binary,
            profile,
        )?;
        Ok(Self { key, recipe })
    }

    /// Prove with the protocol-derived hash preimages and membership witnesses.
    pub(super) fn prove<const BINARY_BLAKE2B: bool>(
        &self,
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
        instance: &Instance<N>,
        key_switch_root: &KeySwitchRoot,
    ) -> Result<HinokiProof, String> {
        let instances = instance.payment_columns(key_switch_root);
        let paths = paths(&circuit.inputs)?;
        self.prove_with_paths(
            circuit,
            &instance.sighash,
            &instance_refs(&instances),
            &paths,
        )
    }

    /// Prove with prepared public columns and paths, expanding binary witnesses here.
    pub(super) fn prove_with_paths<const BINARY_BLAKE2B: bool>(
        &self,
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
        sighash: &[u8; SIGHASH_BYTES],
        instances: &[&[Fp]],
        paths: &[RecoveryPath; N],
    ) -> Result<HinokiProof, String> {
        if !self.check_instance(instances) {
            return Err("invalid Recovery public inputs".into());
        }
        let inputs = witness_inputs(&self.recipe, circuit, sighash, paths)?;
        self.key
            .prove_circuit_with_binary(circuit, instances, &inputs)
    }

    /// Verify all public inputs, including the anchor encoded in the primary column.
    pub(super) fn verify(
        &self,
        instance: &Instance<N>,
        key_switch_root: &KeySwitchRoot,
        proof: &HinokiProof,
    ) -> bool {
        self.verify_instances(&instance.payment_columns(key_switch_root), proof)
    }

    /// Check a wire statement as well, including malformed-column rejection tests.
    pub(super) fn verify_instances(&self, instances: &[Vec<Fp>], proof: &HinokiProof) -> bool {
        let instances = instance_refs(instances);
        self.check_instance(&instances) && self.key.verify(&instances, proof)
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
fn distinct_nullifiers<const N: usize>(instances: &[&[Fp]]) -> bool {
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

/// The cells of a hardware wallet's authorization, which the payment statement has.
fn hardware_cells(
    cells: &[CellAddress],
) -> Result<&[CellAddress; authorization::CELLS], &'static str> {
    cells
        .try_into()
        .map_err(|_| "expected every cell of a hardware wallet's authorization")
}

fn witness_inputs<const N: usize, const BINARY_BLAKE2B: bool>(
    recipe: &binary::Recipe,
    circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
    sighash: &[u8; SIGHASH_BYTES],
    paths: &[RecoveryPath; N],
) -> Result<Vec<bool>, String> {
    let preimages = if BINARY_BLAKE2B {
        preimages::capture(circuit)?
    } else {
        Vec::new()
    };
    let wallet = circuit.authorization.wallet.as_ref();
    let hardware = hardware::witness(
        &preimages::known(circuit.keys)?,
        sighash,
        wallet.ok_or("missing hardware wallet witness")?,
    );
    recipe
        .witness_inputs(paths, &preimages, &hardware)
        .map_err(String::from)
}

pub(super) fn paths<const N: usize>(inputs: &[InputNote; N]) -> Result<[RecoveryPath; N], String> {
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

fn instance_refs(instances: &[Vec<Fp>]) -> Vec<&[Fp]> {
    instances.iter().map(Vec::as_slice).collect()
}

/// Pin the signed statement shape of a JoinSplit of `notes` inputs and outputs,
/// independently of any particular witness.
fn instance_shape(notes: usize) -> InstanceShape {
    let mut columns = instance_columns(notes);
    columns.push(vec![ROOT_LIMB; ROOT_LIMBS]);
    InstanceShape::new(columns)
}

/// The bounds of each public value of that statement, by column.
fn instance_columns(notes: usize) -> Vec<Vec<InstanceValue>> {
    let mut columns = vec![Vec::new(); INSTANCE_COLUMNS];
    columns[PRIMARY_COLUMN] = vec![InstanceValue::Field; primary_len(notes)];
    columns[PRIMARY_COLUMN][ROOT_ROW..ROOT_ROW + ROOT_LIMBS].fill(ROOT_LIMB);
    debug_assert_eq!(NULLIFIER_ROW, ROOT_ROW + ROOT_LIMBS);
    columns[SIGHASH_COLUMN] =
        vec![
            InstanceValue::Unsigned((SIGHASH_WORD_BYTES * u8::BITS as usize) as u8);
            SIGHASH_WORDS
        ];
    columns[BALANCE_COLUMN] = vec![InstanceValue::Signed(BALANCE_BITS); BALANCE_ROW + 1];
    columns
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::ff::{Field, PrimeField};
    use crate::backend::halo2_proofs::{
        plonk::{
            Circuit, Error,
            hinoki::{BinaryCircuit, CellAddress},
            keygen_vk,
        },
        poly::commitment::Params,
    };
    use crate::backend::pasta_curves::vesta;
    use crate::{
        circuit::halo2::recovery::testing::{
            FIXTURE_INPUTS, NOTES, columns, fixture_with_output_rho, join_split_fixture,
            key_switch_root,
        },
        value::{NoteValue, ValueSum},
    };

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
        let key = RecoveryKey::from_circuit(&circuit.without_witnesses()).unwrap();
        let instances = columns(&instance);
        let columns = instance_refs(&instances);
        let paths = paths(&circuit.inputs).unwrap();
        let inputs = witness_inputs(&key.recipe, &circuit, &instance.sighash, &paths).unwrap();
        let proof = key
            .key
            .prove_circuit_with_binary(&circuit, &columns, &inputs)
            .unwrap();
        assert!(key.key.verify(&columns, &proof));

        assert!(!key.accepts_instance(&instances));
        assert!(key.prove(&circuit, &instance, &key_switch_root()).is_err());
        assert!(key.decode_proof(&instances, &proof.to_bytes()).is_none());
        assert!(!key.verify_instances(&instances, &proof));
        assert!(!key.verify(&instance, &key_switch_root(), &proof));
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
                RECOVERY_HASH_WORD_BUDGETS,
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
        let circuit = join_split_fixture()
            .0
            .with_blake2b::<true>()
            .without_witnesses();
        let mut layout = layout::Layout::from_circuit(&circuit).unwrap();
        layout.roots.swap(0, 1);
        assert_eq!(
            RecoveryKey::from_layout(&circuit, layout).unwrap_err(),
            "compiled Recovery key differs from the pinned digest"
        );
    }

    #[test]
    fn rejects_a_key_that_omits_a_membership_binding() {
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
            .chain(layout.hardware.iter().map(|&cell| (cell, 1)))
            .collect();
        // Halo 2 checks that each cell is bound, and the pinned digest fixes the
        // wires. Free bits can therefore stand in for the two paths here.
        let compile = |cells: &[(CellAddress, usize)]| {
            let mut binary = BinaryCircuitBuilder::new()
                .with_constant_folding()
                .with_word_additions(0, RECOVERY_HASH_WORD_BUDGETS[1]);
            for &(cell, bits) in cells {
                let wires: Vec<_> = (0..bits).map(|_| binary.input().unwrap()).collect();
                binary.bind(cell, &wires).unwrap();
            }
            for hash in &layout.hashes {
                hash.bind(&mut binary).unwrap();
            }
            HinokiKey::from_circuit_with_separated_binary(
                row_log(NOTES),
                &circuit,
                TRANSCRIPT_DOMAIN,
                Some(instance_shape(NOTES)),
                binary.build(),
                PROFILE,
            )
        };
        assert!(compile(&cells).is_ok());
        // Halo 2 requires a binding for every leaf and root cell, and for every cell of
        // a hardware wallet's authorization, so that no key leaves one for the prover to
        // choose.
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
        let params = Params::<vesta::Affine>::new(row_log(NOTES));
        assert!(matches!(
            keygen_vk(&params, &circuit),
            Err(Error::BinaryBindingRequired)
        ));
    }

    #[test]
    fn rejects_a_key_that_omits_a_delegated_hash() {
        let (circuit, _) = join_split_fixture();
        let circuit = circuit.with_blake2b::<true>();
        let layout = layout::Layout::from_circuit(&circuit).unwrap();
        let compile = |hashes: &[_]| {
            let (binary, _) = binary::compile(
                BinaryCircuitBuilder::new().with_constant_folding(),
                layout.leaves,
                layout.roots,
                hashes,
                RECOVERY_HASH_WORD_BUDGETS,
                Some(hardware_cells(&layout.hardware).unwrap()),
            )
            .unwrap();
            HinokiKey::from_circuit_with_separated_binary(
                row_log(NOTES),
                &circuit,
                TRANSCRIPT_DOMAIN,
                Some(instance_shape(NOTES)),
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
                row_log(NOTES),
                &circuit,
                TRANSCRIPT_DOMAIN,
                Some(instance_shape(NOTES)),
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
        let key = RecoveryKey::from_circuit(&circuit).unwrap();
        let instances = columns(&instance);
        let instances = instance_refs(&instances);
        let paths = paths(&circuit.inputs).unwrap();
        let preimages = preimages::capture(&circuit).unwrap();
        let wallet = circuit.authorization.wallet.as_ref().unwrap();
        let hardware = preimages::known(circuit.keys)
            .map(|keys| hardware::witness(&keys, &instance.sighash, wallet))
            .unwrap();
        let accepts = |preimages: &[Vec<u8>]| {
            let inputs = key.recipe.witness_inputs(&paths, preimages, &hardware);
            let inputs = inputs.unwrap();
            key.key
                .prove_circuit_with_binary(&circuit, &instances, &inputs)
                .is_ok_and(|proof| key.key.verify(&instances, &proof))
        };
        assert!(accepts(&preimages));
        // Each delegated hash is of the bytes that the field circuit captured.
        for call in 0..preimages::calls(NOTES) {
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
        assert_eq!(known.hashes.len(), preimages::calls(NOTES));
        for (hash, length) in known.hashes.iter().zip(preimages::lengths(NOTES)) {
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
        let canonical = columns(&instance);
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
            let changed = columns(&instance);
            assert_eq!(changed[BALANCE_COLUMN][BALANCE_ROW], expected);
            assert!(!shape.accepts(&instance_refs(&changed)));
        }
        for column in 0..canonical.len() {
            let mut missing = canonical.clone();
            missing[column].pop();
            assert!(!shape.accepts(&instance_refs(&missing)));
            let mut extra = canonical.clone();
            extra[column].push(Fp::ZERO);
            assert!(!shape.accepts(&instance_refs(&extra)));
        }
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
