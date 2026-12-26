//! The Hinoki key of the OrchardRecovery circuit.

use alloc::{collections::BTreeSet, format, string::String, vec, vec::Vec};
use core::fmt;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::{
    DIGEST_WORDS,
    binary::{CapturedHash, CapturedHashes, message_bits},
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::FullViewingKey;
use crate::{Proof, hardware_wallet::commitment_preimage};
use hinoki::{
    CellAddress, CircuitLayout, HinokiKey, HinokiProof, InstanceShape, InstanceValue, KeygenOptions,
};

use super::super::ironwood_join_split::{
    BALANCE_ROW, ROOT_REGION, SIGHASH_BYTES,
    proof::{PROFILE, distinct_nullifiers, instance_refs, preimages, shape_columns},
    tree::ROOT_LIMBS,
};
use super::{
    FIELDS, FIELDS_REGION, INPUT_WORDS, Instance, KeyCommitment, KeyCommitmentExtra,
    KeyCommitmentTrapdoor, NOTES, OrchardRecovery, OrchardRecoveryWitness, ROW_LOG, WORDS_REGION,
    binary::{Cells, bindings, compile, witness_input},
};

const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/orchard-recovery/native-pallas/v1";

/// The compiled OrchardRecovery statement, shared by provers and verifiers.
///
/// It proves that up to
/// [`KEY_SWITCH_ORCHARD_INPUTS`](crate::hardware_wallet::KEY_SWITCH_ORCHARD_INPUTS) notes of
/// the closed Orchard pool are under the keys that a [`KeyCommitment`] commits to, without
/// the spending key, and that the public balance is their value.
///
/// Experimental: nothing pins its digest, since the specification still has placeholders in
/// the domains of its hashes, and Hinoki's complete soundness and zero-knowledge analyses
/// are still open.
pub struct OrchardRecoveryKey {
    pub(super) key: HinokiKey,
    input_bits: usize,
}

impl fmt::Debug for OrchardRecoveryKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OrchardRecoveryKey").finish_non_exhaustive()
    }
}

impl OrchardRecoveryKey {
    /// Compiles the statement.
    pub fn new() -> Result<Self, String> {
        let circuit = &OrchardRecovery::unknown();
        let (cells, hashes) = Self::bound_cells(circuit)?;
        // The anchor is the only digest, and what each input reveals is a field element.
        let mut columns = shape_columns(1, NOTES, 0, BALANCE_ROW + 1);
        columns.push(vec![InstanceValue::Unsigned(u64::BITS as u8); DIGEST_WORDS]);
        // Compile the field circuit for these bindings while the binary
        // circuit is built.
        let bindings = bindings(&cells, &hashes);
        let mut input_bits = None;
        let key = KeygenOptions::default().compile_with(
            ROW_LOG,
            circuit,
            TRANSCRIPT_DOMAIN,
            InstanceShape::new(columns),
            &bindings,
            || {
                let binary = compile(&cells, &hashes)?;
                input_bits = Some(binary.input_count());
                Ok(binary)
            },
            PROFILE,
        )?;
        let input_bits = input_bits.expect("the key has this binary circuit");
        Ok(Self { key, input_bits })
    }

    /// The cells of each input that the binary relation binds, and the
    /// hashes that the field circuit delegated.
    pub(super) fn bound_cells(
        circuit: &OrchardRecovery,
    ) -> Result<([Cells; NOTES], Vec<CapturedHash>), String> {
        let config = OrchardRecovery::configure(&mut ConstraintSystem::default());
        let capture = config.shared.input_hashes[0]
            .binary_capture()
            .ok_or("missing BLAKE2b capture")?;
        let mut hashes = CapturedHashes::new(capture);
        // A region has one column of these cells, so they sort by region and then by row.
        let mut fields = BTreeSet::new();
        let mut words = BTreeSet::new();
        let mut roots = BTreeSet::new();
        CircuitLayout::from_circuit(ROW_LOG, circuit, |region, name, cell| {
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
        Ok((cells, hashes.finish()?))
    }

    /// Proves that `witness` spends its notes in a transaction with digest `sighash`, and
    /// that its viewing key and `extra` open `KeyCommitment::derive(fvk, extra, trapdoor)`.
    ///
    /// `extra` is that of the transaction's JoinSplits, which
    /// [`KeyCommitmentExtra::for_key_switch`] gives from the first one's first nullifier.
    pub fn prove(
        &self,
        witness: &OrchardRecoveryWitness,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        sighash: [u8; SIGHASH_BYTES],
    ) -> Result<Proof, String> {
        let fvk = witness.viewing_key();
        let circuit = OrchardRecovery::new(fvk, extra, trapdoor, witness.inputs());
        let commitment = KeyCommitment::derive(fvk, extra, trapdoor);
        self.prove_circuit(
            &circuit,
            &witness.instance(sighash).columns(&commitment),
            &self.witness_bits(&circuit)?,
        )
        .map(|proof| Proof::new(proof.to_bytes()))
    }

    /// Returns whether `proof` alone holds, which doesn't authorize the spend.
    /// [`KeySwitchValidityKey::verify`](super::super::KeySwitchValidityKey::verify) checks it
    /// with the proof that does.
    pub(in super::super) fn verify_spend(
        &self,
        instance: &Instance,
        commitment: &KeyCommitment,
        proof: &Proof,
    ) -> bool {
        self.decode_and_verify(&instance.columns(commitment), proof.as_ref())
    }

    /// Prove with the given public columns and witness for the binary relation.
    pub(super) fn prove_circuit(
        &self,
        circuit: &OrchardRecovery,
        columns: &[Vec<Fp>],
        bits: &[bool],
    ) -> Result<HinokiProof, String> {
        let instances = instance_refs(columns);
        if !self.accepts_instance(&instances) {
            return Err("invalid recovery public inputs".into());
        }
        self.key
            .prove_circuit_with_binary(circuit, &instances, bits)
    }

    /// Encode the witness of the binary relation.
    pub(super) fn witness_bits(&self, circuit: &OrchardRecovery) -> Result<Vec<bool>, String> {
        let keys = preimages::known(circuit.keys)?;
        let fvk = FullViewingKey::from_bytes(keys.as_flattened().try_into().expect("96 bytes"))
            .ok_or("the keys are not a viewing key")?;
        let extra = KeyCommitmentExtra::from_bytes(preimages::known(circuit.extra)?);
        let trapdoor = KeyCommitmentTrapdoor::from_bytes(preimages::known(circuit.trapdoor)?);
        let mut bits = Vec::with_capacity(self.input_bits);
        for input in &circuit.inputs {
            bits.extend(witness_input(&fvk, input)?);
        }
        for preimage in [
            preimages::internal_rivk(&fvk),
            commitment_preimage(&fvk, &extra, &trapdoor),
        ] {
            bits.extend(message_bits(&preimage));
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
    /// since the circuit permits the same note in two slots.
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
