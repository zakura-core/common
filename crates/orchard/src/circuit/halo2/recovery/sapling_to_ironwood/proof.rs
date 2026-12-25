//! The Hinoki key of the SaplingToIronwood circuit.

use alloc::{format, string::String, vec::Vec};

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHashes, message_bits,
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
use hinoki::{CircuitLayout, HinokiKey, HinokiProof};

use super::super::{
    gadget::NOTES,
    ironwood_join_split::{
        NULLIFIER_ROW, PRIMARY_COLUMN, ROOT_REGION,
        proof::{PROFILE, instance_refs, preimages, shape},
        row_log,
        tree::ROOT_LIMBS,
    },
};
use super::{
    BALANCES, CONDITIONS_REGION, COORDINATE_REGION, FIXED_DIGITS_REGION, Instance,
    NULLIFIER_REGION, PRE_QUANTUM_REGION, SaplingToIronwood, VARIABLE_DIGITS_REGION, WORDS_REGION,
    binary::{Cells, compile, witness_input, witness_keys},
};

const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/sapling-to-ironwood-recovery/native-pallas/v1";

/// The compiled SaplingToIronwood relation.
///
/// Nothing pins its digest, since the specification still has placeholders in the domains
/// of its hashes.
pub(super) struct SaplingRecoveryKey {
    pub(super) key: HinokiKey,
    input_bits: usize,
}

impl SaplingRecoveryKey {
    /// Compile the relation. The circuit needs no witness.
    pub(super) fn from_circuit(circuit: &SaplingToIronwood) -> Result<Self, String> {
        let config = SaplingToIronwood::configure(&mut ConstraintSystem::default());
        let capture = config.shared.input_hashes[0]
            .binary_capture()
            .ok_or("missing BLAKE2b capture")?;
        let mut hashes = CapturedHashes::new(capture);
        // Synthesis visits the cells of each region in the order that the binary relation
        // binds them.
        let [mut coordinates, mut variable_digits, mut fixed_digits] = [(); 3].map(|()| Vec::new());
        let [mut words, mut nullifiers, mut roots] = [(); 3].map(|()| Vec::new());
        let [mut pre_quantum, mut conditions] = [None; 2];
        CircuitLayout::from_circuit(row_log(NOTES), circuit, |region, name, cell| {
            match name {
                COORDINATE_REGION => coordinates.push(cell),
                VARIABLE_DIGITS_REGION => variable_digits.push(cell),
                FIXED_DIGITS_REGION => fixed_digits.push(cell),
                WORDS_REGION => words.push(cell),
                NULLIFIER_REGION => nullifiers.push(cell),
                ROOT_REGION => roots.push(cell),
                PRE_QUANTUM_REGION => pre_quantum = Some(cell),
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
            pre_quantum: pre_quantum.ok_or("missing the cell of the pre-quantum flag")?,
            conditions: conditions.ok_or("missing the cell of the conditions")?,
        };
        let binary = compile(&cells, &hashes.finish()?)?;
        let input_bits = binary.input_count();
        let key = HinokiKey::from_circuit_with_separated_binary(
            row_log(NOTES),
            circuit,
            TRANSCRIPT_DOMAIN,
            shape(1 + NOTES, NOTES, 1, BALANCES),
            binary,
            PROFILE,
        )?;
        Ok(Self { key, input_bits })
    }

    /// Prove the statement of `circuit` for the public inputs of `instance`, which have
    /// to be ones that a verifier accepts.
    pub(super) fn prove(
        &self,
        circuit: &SaplingToIronwood,
        instance: &Instance,
    ) -> Result<HinokiProof, String> {
        let instances = instance.to_halo2_instance();
        let instances = instance_refs(&instances);
        if !self.accepts_instance(&instances) {
            return Err("invalid recovery public inputs".into());
        }
        let bits = self.witness_bits(circuit)?;
        self.key
            .prove_circuit_with_binary(circuit, &instances, &bits)
    }

    /// Encode the witness of the binary relation.
    pub(super) fn witness_bits(&self, circuit: &SaplingToIronwood) -> Result<Vec<bool>, String> {
        let pre_quantum = preimages::known(circuit.pre_quantum)?;
        let authority = preimages::known(circuit.authority.as_ref())?;
        let mut bits = Vec::with_capacity(self.input_bits);
        bits.extend(witness_keys(pre_quantum, authority));
        for input in &circuit.inputs {
            let (input, opened) = preimages::known(input.as_ref())?;
            bits.extend(witness_input(input, opened));
        }
        for output in &circuit.outputs {
            for preimage in preimages::output_note(output)? {
                bits.extend(message_bits(&preimage));
            }
        }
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
