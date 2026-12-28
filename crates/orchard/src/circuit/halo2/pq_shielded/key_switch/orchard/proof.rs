//! The Hinoki key of the circuit that spends Orchard notes in a key switch.

use alloc::{string::String, vec, vec::Vec};
use core::fmt;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::{
    DIGEST_WORDS,
    binary::{CapturedHash, message_bits},
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::FullViewingKey;
use crate::{Proof, hardware_wallet::commitment_preimage};
#[cfg(feature = "multicore")]
use hinoki::PrebuiltBlocks;
use hinoki::{
    BinaryCircuitBuilder, CircuitLayout, HinokiKey, HinokiProof, InstanceShape, InstanceValue,
    KeygenOptions,
};

#[cfg(feature = "multicore")]
use super::super::super::{ahead::Ahead, orchard_recovery::binary::announce};

use super::super::super::{
    ironwood_joinsplit::{
        BALANCE_ROW, SIGHASH_BYTES,
        proof::{PROFILE, distinct_nullifiers, instance_refs, preimages, shape_columns},
    },
    orchard_recovery::{
        binary::{Cells, bindings, compile_in, witness_input},
        proof::bound_cells,
    },
};
use super::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchOrchard,
    KeySwitchOrchardWitness, NOTES, ROW_LOG,
};

/// Separates this statement's transcripts from every other's. Not assigned yet.
const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/orchard-key-switch/native-pallas/v1";
/// Word additions cost more bits, and [`NOTES`] inputs would not fit the commitment with
/// them.
pub(super) const WORD_ADDITIONS: usize = 0;

/// The blocks of the binary circuit that are built once and copied: the
/// list that [`announce`] takes. A test keeps it the list of the blocks
/// that the circuit builds, in the order it comes to them.
///
/// The circuit is that of the Orchard recovery key with gates in place of
/// its word additions, so its blocks are others and it has a list of its own.
#[cfg(feature = "multicore")]
pub(super) const BLOCKS: &[u8] =
    include_bytes!("../../../../../circuit_data/binary_blocks_ironwood_key_switch_orchard");

/// Pins what [`super::super::statement::KEY_DIGEST`] pins, for the statement that spends
/// Orchard notes.
const KEY_DIGEST: &[u8] =
    include_bytes!("../../../../../circuit_data/circuit_description_ironwood_key_switch_orchard");

/// The compiled statement with which a key switch spends old Orchard notes, shared by
/// provers and verifiers.
///
/// It proves that up to
/// [`KEY_SWITCH_ORCHARD_INPUTS`](crate::hardware_wallet::KEY_SWITCH_ORCHARD_INPUTS) notes of
/// the closed Orchard pool are under the keys that a [`KeyCommitment`] commits to, without
/// the spending key, and that the public balance is their value.
///
/// Experimental: the specification still has placeholders in the domains of its hashes,
/// and Hinoki's complete soundness and zero-knowledge analyses are still open.
pub struct KeySwitchOrchardKey {
    pub(super) key: HinokiKey,
    input_bits: usize,
}

impl fmt::Debug for KeySwitchOrchardKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchOrchardKey")
            .finish_non_exhaustive()
    }
}

impl KeySwitchOrchardKey {
    /// Compiles the statement and checks it against the pinned key digest, so a prover
    /// and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        let key = Self::compile()?;
        if key.key.key_digest() != KEY_DIGEST {
            return Err("compiled Orchard key switch key differs from the pinned digest".into());
        }
        Ok(key)
    }

    /// Compiles the statement without checking the pinned digest.
    fn compile() -> Result<Self, String> {
        #[cfg(feature = "multicore")]
        {
            Self::compile_ahead(&PrebuiltBlocks::new(), BLOCKS)
        }
        #[cfg(not(feature = "multicore"))]
        Self::compile_with(BinaryCircuitBuilder::new)
    }

    /// [`Self::compile`], with the blocks of `list` built ahead in `blocks`
    /// on threads of their own, from before the field circuit is
    /// synthesized. The binary circuit starts when the whole list is read:
    /// a block that it came to before would not be one that it waits for.
    /// The threads that it waits for need no worker of the pool.
    #[cfg(feature = "multicore")]
    pub(super) fn compile_ahead(blocks: &PrebuiltBlocks, list: &[u8]) -> Result<Self, String> {
        let ahead = Ahead::default();
        std::thread::scope(|scope| {
            ahead.build_on(scope, |announced| announce(blocks, list, announced));
            Self::compile_with(|| {
                ahead.wait();
                BinaryCircuitBuilder::new().with_prebuilt_blocks(blocks)
            })
        })
    }

    /// [`Self::compile`], with the binary circuit built in what `builder`
    /// gives when the circuit is begun.
    fn compile_with(builder: impl FnOnce() -> BinaryCircuitBuilder + Send) -> Result<Self, String> {
        let (cells, hashes, synthesized) = Self::bound_cells()?;
        // The anchor is the only digest, and what each input reveals is a field element.
        let mut columns = shape_columns(1, NOTES, 0, BALANCE_ROW + 1);
        columns.push(vec![InstanceValue::Unsigned(u64::BITS as u8); DIGEST_WORDS]);
        // Compile the field circuit for these bindings while the binary
        // circuit is built.
        let bindings = bindings(&cells, &hashes);
        let mut input_bits = None;
        let key = KeygenOptions::default().compile_synthesized(
            synthesized,
            TRANSCRIPT_DOMAIN,
            InstanceShape::new(columns),
            &bindings,
            || {
                let binary = compile_in(builder(), &cells, &hashes, WORD_ADDITIONS)?;
                input_bits = Some(binary.input_count());
                Ok(binary)
            },
            PROFILE,
        )?;
        let input_bits = input_bits.expect("the key has this binary circuit");
        Ok(Self { key, input_bits })
    }

    /// The [`bound_cells`] of the circuit.
    pub(super) fn bound_cells() -> Result<([Cells; NOTES], Vec<CapturedHash>, CircuitLayout), String>
    {
        let config = KeySwitchOrchard::configure(&mut ConstraintSystem::default());
        bound_cells(&KeySwitchOrchard::unknown(), &config.notes, ROW_LOG)
    }

    /// Proves that `witness` spends its notes in a transaction with digest `sighash`, and
    /// that its viewing key and `extra` open `KeyCommitment::derive(fvk, extra, trapdoor)`.
    ///
    /// `extra` is that of the transaction's JoinSplits, which
    /// [`KeyCommitmentExtra::for_key_switch`] gives from the first one's first nullifier.
    pub fn prove(
        &self,
        witness: &KeySwitchOrchardWitness,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        sighash: [u8; SIGHASH_BYTES],
    ) -> Result<Proof, String> {
        let fvk = &witness.fvk;
        let circuit = KeySwitchOrchard::new(fvk, extra, trapdoor, witness.inputs());
        let commitment = KeyCommitment::derive(fvk, extra, trapdoor);
        self.prove_circuit(
            &circuit,
            &witness.instance(sighash).columns(&commitment),
            &self.witness_bits(&circuit)?,
        )
        .map(|proof| Proof::new(proof.to_bytes()))
    }

    /// Prove with the given public columns and witness for the binary relation.
    pub(super) fn prove_circuit(
        &self,
        circuit: &KeySwitchOrchard,
        columns: &[Vec<Fp>],
        bits: &[bool],
    ) -> Result<HinokiProof, String> {
        let instances = instance_refs(columns);
        if !self.accepts_instance(&instances) {
            return Err("invalid recovery public inputs".into());
        }
        self.key
            .prove_circuit_with_binary(circuit, &instances, bits)
            .map_err(String::from)
    }

    /// Encode the witness of the binary relation.
    pub(super) fn witness_bits(&self, circuit: &KeySwitchOrchard) -> Result<Vec<bool>, String> {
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

    /// Decode a proof and verify it alone, which doesn't authorize the spend. See
    /// [`KeySwitchValidityKey::verify`](super::super::validity::KeySwitchValidityKey::verify).
    pub(crate) fn decode_and_verify(&self, instances: &[Vec<Fp>], proof: &[u8]) -> bool {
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

#[cfg(test)]
mod tests {
    use std::fs;

    use super::{KEY_DIGEST, KeySwitchOrchardKey};

    /// Set `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` to write a new digest.
    #[test]
    fn key_matches_the_pinned_digest() {
        let digest = KeySwitchOrchardKey::compile().unwrap().key.key_digest();
        if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
            let path = "src/circuit_data/circuit_description_ironwood_key_switch_orchard";
            fs::write(path, digest).expect("write the key digest");
            return;
        }
        assert_eq!(digest, KEY_DIGEST);
    }
}
