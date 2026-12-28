//! The Hinoki key of the SaplingRecovery circuit.

use alloc::{format, string::String, vec::Vec};

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, CapturedHashes,
};
use crate::backend::halo2_proofs::{
    circuit::Value,
    plonk::{Circuit, ConstraintSystem},
};
use crate::backend::pasta_curves::pallas::Base as Fp;
#[cfg(feature = "multicore")]
use hinoki::PrebuiltBlocks;
use hinoki::{BinaryCircuitBuilder, CircuitLayout, HinokiKey, HinokiProof, KeygenOptions};

#[cfg(feature = "multicore")]
use super::super::ahead::Ahead;
#[cfg(feature = "multicore")]
use super::binary::announce;

use super::super::{
    gadget::NOTES,
    ironwood_joinsplit::{
        BALANCE_ROW, NULLIFIER_ROW, PRIMARY_COLUMN, ROOT_REGION,
        proof::{PROFILE, instance_refs, preimages, shape},
        row_log,
        tree::ROOT_LIMBS,
    },
};
use super::{
    CONDITIONS_REGION, COORDINATE_REGION, FIXED_DIGITS_REGION, Instance, LIMIT_REGION,
    NULLIFIER_REGION, SaplingRecovery, VARIABLE_DIGITS_REGION, WORDS_REGION,
    binary::{Cells, bindings, compile_in, witness_input, witness_keys, witness_limit},
};

const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/sapling-recovery/native-pallas/v1";

/// The digest of the compiled relation, which fixes its constraints, its transcript
/// domain and its opening profile.
pub(super) const KEY_DIGEST: &[u8] =
    include_bytes!("../../../../circuit_data/circuit_description_ironwood_sapling_recovery");

/// The blocks of the binary circuit that are built once and copied: the
/// list that [`announce`] takes. A test keeps it the list of the blocks
/// that the circuit builds, in the order it comes to them.
///
/// With the list the kinds of block are built beside the synthesis of the
/// field circuit, from the start, and the binary circuit copies them all.
#[cfg(feature = "multicore")]
pub(super) const BLOCKS: &[u8] =
    include_bytes!("../../../../circuit_data/binary_blocks_sapling_recovery");

/// The compiled SaplingRecovery relation.
///
/// Experimental: the specification still has placeholders in the domains of its hashes.
pub(super) struct SaplingRecoveryKey {
    pub(super) key: HinokiKey,
    input_bits: usize,
}

impl SaplingRecoveryKey {
    /// Compiles the relation without a witness and checks it against the pinned key
    /// digest, so a prover and a verifier agree on the relation and its opening profile.
    pub(super) fn new() -> Result<Self, String> {
        let blank = SaplingRecovery {
            authority: Value::unknown(),
            inputs: core::array::from_fn(|_| Value::unknown()),
        };
        let key = Self::from_circuit(&blank)?;
        if key.key.key_digest() != KEY_DIGEST {
            return Err("compiled Sapling recovery key differs from the pinned digest".into());
        }
        Ok(key)
    }

    /// Compiles the relation without checking the pinned digest. The circuit needs no
    /// witness.
    pub(super) fn from_circuit(circuit: &SaplingRecovery) -> Result<Self, String> {
        #[cfg(feature = "multicore")]
        {
            Self::compile_ahead(&PrebuiltBlocks::new(), BLOCKS, circuit)
        }
        #[cfg(not(feature = "multicore"))]
        Self::compile_with(circuit, BinaryCircuitBuilder::new)
    }

    /// [`Self::from_circuit`], with the blocks of `list` built ahead in
    /// `blocks` on threads of their own, from before the field circuit is
    /// synthesized. The binary circuit starts when the whole list is read:
    /// a block that it came to before would not be one that it waits for.
    /// The threads that it waits for need no worker of the pool.
    #[cfg(feature = "multicore")]
    pub(super) fn compile_ahead(
        blocks: &PrebuiltBlocks,
        list: &[u8],
        circuit: &SaplingRecovery,
    ) -> Result<Self, String> {
        let ahead = Ahead::default();
        std::thread::scope(|scope| {
            ahead.build_on(scope, |announced| announce(blocks, list, announced));
            Self::compile_with(circuit, || {
                ahead.wait();
                BinaryCircuitBuilder::new().with_prebuilt_blocks(blocks)
            })
        })
    }

    /// [`Self::from_circuit`], with the binary circuit built in what
    /// `builder` gives when the circuit is begun.
    fn compile_with(
        circuit: &SaplingRecovery,
        builder: impl FnOnce() -> BinaryCircuitBuilder + Send,
    ) -> Result<Self, String> {
        let (cells, hashes, synthesized) = Self::bound_cells(circuit)?;
        // Compile the field circuit for these bindings while the binary
        // circuit is built.
        let bindings = bindings(&cells, &hashes);
        let mut input_bits = None;
        let key = KeygenOptions::default().compile_synthesized(
            synthesized,
            TRANSCRIPT_DOMAIN,
            // The anchor and each nullifier are digests, and the limit follows them.
            shape(1 + NOTES, 0, 1, BALANCE_ROW + 1),
            &bindings,
            || {
                let binary = compile_in(builder(), &cells, &hashes)?;
                input_bits = Some(binary.input_count());
                Ok(binary)
            },
            PROFILE,
        )?;
        let input_bits = input_bits.expect("the key has this binary circuit");
        Ok(Self { key, input_bits })
    }

    /// The cells that the binary relation binds, and the hashes that the
    /// field circuit delegated.
    pub(super) fn bound_cells(
        circuit: &SaplingRecovery,
    ) -> Result<(Cells, Vec<CapturedHash>, CircuitLayout), String> {
        let config = SaplingRecovery::configure(&mut ConstraintSystem::default());
        let capture = config.shared.input_hashes[0]
            .binary_capture()
            .ok_or("missing BLAKE2b capture")?;
        let mut hashes = CapturedHashes::new(capture);
        // Synthesis visits the cells of each region in the order that the binary relation
        // binds them.
        let [mut coordinates, mut variable_digits, mut fixed_digits] = [(); 3].map(|()| Vec::new());
        let [mut words, mut nullifiers, mut roots] = [(); 3].map(|()| Vec::new());
        let [mut limit, mut conditions] = [None; 2];
        let synthesized =
            CircuitLayout::from_circuit(row_log(NOTES, NOTES), circuit, |region, name, cell| {
                match name {
                    COORDINATE_REGION => coordinates.push(cell),
                    VARIABLE_DIGITS_REGION => variable_digits.push(cell),
                    FIXED_DIGITS_REGION => fixed_digits.push(cell),
                    WORDS_REGION => words.push(cell),
                    NULLIFIER_REGION => nullifiers.push(cell),
                    ROOT_REGION => roots.push(cell),
                    LIMIT_REGION => limit = Some(cell),
                    CONDITIONS_REGION => conditions = Some(cell),
                    _ => {}
                }
                hashes.visit(region, cell);
            })
            .map_err(|error| format!("recovery layout synthesis: {error:?}"))?;
        let (coordinates, []) = coordinates.as_chunks() else {
            return Err("a coordinate has too few cells for the binary relation".into());
        };
        let cells = Cells {
            coordinates: coordinates.to_vec(),
            variable_digits,
            fixed_digits,
            words,
            nullifiers,
            roots,
            limit: limit.ok_or("missing the cell of the pre-quantum spend limit")?,
            conditions: conditions.ok_or("missing the cell of the conditions")?,
        };
        Ok((cells, hashes.finish()?, synthesized))
    }

    /// Prove the statement of `circuit` for the public inputs of `instance`, which have
    /// to be ones that a verifier accepts.
    pub(super) fn prove(
        &self,
        circuit: &SaplingRecovery,
        instance: &Instance,
    ) -> Result<HinokiProof, String> {
        self.prove_checked(circuit, instance).map_err(String::from)
    }

    /// Prove the statement of `circuit`, preserving retryable public aborts.
    pub(super) fn prove_checked(
        &self,
        circuit: &SaplingRecovery,
        instance: &Instance,
    ) -> Result<HinokiProof, hinoki::ProveError> {
        let instances = instance.to_halo2_instance();
        let instances = instance_refs(&instances);
        if !self.accepts_instance(&instances) {
            return Err(hinoki::ProveError::Failed(
                "invalid recovery public inputs".into(),
            ));
        }
        let bits = self
            .witness_bits(circuit, instance.pre_quantum_spend_limit)
            .map_err(hinoki::ProveError::Failed)?;
        self.key
            .prove_circuit_with_binary(circuit, &instances, &bits)
    }

    /// Encode the witness of the binary relation, under the public `limit`.
    pub(super) fn witness_bits(
        &self,
        circuit: &SaplingRecovery,
        limit: u64,
    ) -> Result<Vec<bool>, String> {
        let authority = preimages::known(circuit.authority.as_ref())?;
        let mut bits = Vec::with_capacity(self.input_bits);
        bits.extend(witness_keys(authority));
        for input in &circuit.inputs {
            let (input, opened) = preimages::known(input.as_ref())?;
            bits.extend(witness_input(input, opened));
        }
        bits.extend(witness_limit(limit));
        if bits.len() != self.input_bits {
            return Err("recovery binary input length mismatch".into());
        }
        Ok(bits)
    }

    /// Decode a proof and verify it.
    pub(super) fn decode_and_verify(&self, instances: &[Vec<Fp>], proof: &[u8]) -> bool {
        let instances = instance_refs(instances);
        self.accepts_instance(&instances)
            && HinokiProof::from_bytes(&self.key, proof)
                .is_some_and(|proof| self.key.verify(&instances, &proof))
    }

    /// Check the shape and the bounds of the public inputs, and that the nullifiers differ,
    /// since the circuit permits the same note in both slots.
    fn accepts_instance(&self, instances: &[&[Fp]]) -> bool {
        let nullifiers = instances
            .get(PRIMARY_COLUMN)
            .and_then(|column| column.get(NULLIFIER_ROW..NULLIFIER_ROW + NOTES * ROOT_LIMBS));
        nullifiers.is_some_and(|limbs| limbs[..ROOT_LIMBS] != limbs[ROOT_LIMBS..])
            && self.key.accepts_instance(instances)
    }
}
