//! The Hinoki key of the OrchardToIronwood circuit.

use alloc::{collections::BTreeSet, format, string::String, vec::Vec};

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHashes, message_bits,
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::FullViewingKey;
use hinoki::{CellAddress, CircuitLayout, HinokiKey, HinokiProof};

use super::super::{
    gadget::NOTES,
    ironwood_join_split::{
        ROOT_REGION,
        proof::{PROFILE, distinct_nullifiers, instance_refs, preimages, recovery_shape},
        row_log,
        tree::ROOT_LIMBS,
    },
};
use super::{
    BALANCES, FIELDS, FIELDS_REGION, INPUT_WORDS, Instance, OrchardToIronwood, WORDS_REGION,
    binary::{Cells, compile, witness_input},
};

const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/orchard-to-ironwood-recovery/native-pallas/v1";

/// The compiled OrchardToIronwood relation.
///
/// Nothing pins its digest, since the specification still has placeholders in the domains
/// of its hashes.
pub(super) struct OrchardRecoveryKey {
    pub(super) key: HinokiKey,
    input_bits: usize,
}

impl OrchardRecoveryKey {
    /// Compile the relation. The circuit needs no witness.
    pub(super) fn from_circuit(circuit: &OrchardToIronwood) -> Result<Self, String> {
        let config = OrchardToIronwood::configure(&mut ConstraintSystem::default());
        let capture = config.shared.input_hashes[0]
            .binary_capture()
            .ok_or("missing BLAKE2b capture")?;
        let mut hashes = CapturedHashes::new(capture);
        // A region has one column of these cells, so they sort by region and then by row.
        let mut fields = BTreeSet::new();
        let mut words = BTreeSet::new();
        let mut roots = BTreeSet::new();
        CircuitLayout::from_circuit(row_log(NOTES, NOTES), circuit, |region, name, cell| {
            match name {
                FIELDS_REGION => _ = fields.insert((region, cell)),
                WORDS_REGION => _ = words.insert((region, cell)),
                ROOT_REGION => _ = roots.insert((region, cell)),
                _ => {}
            }
            hashes.visit(region, cell);
        })
        .map_err(|error| format!("recovery layout synthesis: {error:?}"))?;
        let fields = by_input::<FIELDS>(fields)?;
        let words = by_input::<INPUT_WORDS>(words)?;
        let roots = by_input::<ROOT_LIMBS>(roots)?;
        let cells = core::array::from_fn(|index| Cells {
            fields: fields[index],
            words: words[index],
            root: roots[index],
        });
        let binary = compile(&cells, &hashes.finish()?)?;
        let input_bits = binary.input_count();
        let key = HinokiKey::from_circuit_with_separated_binary(
            row_log(NOTES, NOTES),
            circuit,
            TRANSCRIPT_DOMAIN,
            recovery_shape(NOTES, BALANCES),
            binary,
            PROFILE,
        )?;
        Ok(Self { key, input_bits })
    }

    pub(super) fn prove(
        &self,
        circuit: &OrchardToIronwood,
        instance: &Instance,
    ) -> Result<HinokiProof, String> {
        self.prove_with_bits(circuit, instance, &self.witness_bits(circuit)?)
    }

    /// Prove with the given witness for the binary relation.
    pub(super) fn prove_with_bits(
        &self,
        circuit: &OrchardToIronwood,
        instance: &Instance,
        bits: &[bool],
    ) -> Result<HinokiProof, String> {
        let instances = instance.to_halo2_instance();
        let instances = instance_refs(&instances);
        if !self.accepts_instance(&instances) {
            return Err("invalid recovery public inputs".into());
        }
        self.key
            .prove_circuit_with_binary(circuit, &instances, bits)
    }

    /// Encode the witness of the binary relation.
    pub(super) fn witness_bits(&self, circuit: &OrchardToIronwood) -> Result<Vec<bool>, String> {
        let sk = preimages::known(circuit.sk.as_ref())?;
        let fvk = FullViewingKey::from(sk);
        let mut bits = Vec::with_capacity(self.input_bits);
        for input in &circuit.inputs {
            bits.extend(witness_input(&fvk, input)?);
        }
        for preimage in preimages::keys(sk) {
            bits.extend(message_bits(&preimage));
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
        distinct_nullifiers::<NOTES>(instances) && self.key.accepts_instance(instances)
    }
}

/// Split cells, in synthesis order, between the inputs.
fn by_input<const N: usize>(
    cells: BTreeSet<(usize, CellAddress)>,
) -> Result<[[CellAddress; N]; NOTES], String> {
    let cells: Vec<_> = cells.into_iter().map(|(_, cell)| cell).collect();
    let (cells, []) = cells.as_chunks::<N>() else {
        return Err("an input has too few cells for the binary relation".into());
    };
    cells
        .try_into()
        .map_err(|_| "expected binary cells for each input".into())
}
