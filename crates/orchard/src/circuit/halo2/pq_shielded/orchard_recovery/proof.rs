//! The Hinoki key of the OrchardRecovery circuit.

use alloc::{collections::BTreeSet, format, string::String, vec::Vec};

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, CapturedHashes, message_bits,
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::FullViewingKey;
#[cfg(feature = "multicore")]
use hinoki::PrebuiltBlocks;
use hinoki::{
    BinaryCircuitBuilder, CellAddress, CircuitLayout, HinokiKey, HinokiProof, KeygenOptions,
};

#[cfg(feature = "multicore")]
use super::super::ahead::Ahead;
#[cfg(feature = "multicore")]
use super::binary::announce;

use super::super::{
    gadget::NOTES,
    ironwood_joinsplit::{
        BALANCE_ROW, ROOT_REGION,
        proof::{PROFILE, distinct_nullifiers, instance_refs, preimages, shape},
        row_log,
        tree::ROOT_LIMBS,
    },
};
use super::{
    Config, FIELDS, FIELDS_REGION, INPUT_WORDS, Instance, OrchardRecovery, WORDS_REGION,
    binary::{Cells, bindings, compile_in, witness_input},
};

const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/orchard-recovery/native-pallas/v1";

/// The blocks of the binary circuit that are built once and copied: the
/// list that [`announce`] takes. A test keeps it the list of the blocks
/// that the circuit builds, in the order it comes to them.
///
/// The binary circuit is the longest chain of work in the key's build: one
/// thread that builds each kind of block and then copies it. With the list
/// the kinds are built beside it from the start, and it copies them all.
#[cfg(feature = "multicore")]
pub(super) const BLOCKS: &[u8] =
    include_bytes!("../../../../circuit_data/binary_blocks_orchard_recovery");

/// The compiled OrchardRecovery relation.
///
/// Nothing pins its digest, since the specification still has placeholders in the domains
/// of its hashes.
pub(super) struct OrchardRecoveryKey {
    pub(super) key: HinokiKey,
    input_bits: usize,
}

impl OrchardRecoveryKey {
    /// Compile the relation. The circuit needs no witness.
    pub(super) fn from_circuit(circuit: &OrchardRecovery) -> Result<Self, String> {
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
        circuit: &OrchardRecovery,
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
        circuit: &OrchardRecovery,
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
            // The anchor is the only digest, and what each input reveals is a field element.
            shape(1, NOTES, 0, BALANCE_ROW + 1),
            &bindings,
            || {
                let binary = compile_in(builder(), &cells, &hashes, usize::MAX)?;
                input_bits = Some(binary.input_count());
                Ok(binary)
            },
            PROFILE,
        )?;
        let input_bits = input_bits.expect("the key has this binary circuit");
        Ok(Self { key, input_bits })
    }

    /// The [`bound_cells`] of the circuit.
    pub(super) fn bound_cells(
        circuit: &OrchardRecovery,
    ) -> Result<([Cells; NOTES], Vec<CapturedHash>, CircuitLayout), String> {
        let config = OrchardRecovery::configure(&mut ConstraintSystem::default());
        bound_cells(circuit, &config, row_log(NOTES, NOTES))
    }

    pub(super) fn prove(
        &self,
        circuit: &OrchardRecovery,
        instance: &Instance,
    ) -> Result<HinokiProof, String> {
        self.prove_with_bits(circuit, instance, &self.witness_bits(circuit)?)
    }

    /// Prove with the derived binary witness, preserving retryable public aborts.
    pub(super) fn prove_checked(
        &self,
        circuit: &OrchardRecovery,
        instance: &Instance,
    ) -> Result<HinokiProof, hinoki::ProveError> {
        let bits = self
            .witness_bits(circuit)
            .map_err(hinoki::ProveError::Failed)?;
        self.prove_with_bits_checked(circuit, instance, &bits)
    }

    /// Prove with the given witness for the binary relation.
    pub(super) fn prove_with_bits(
        &self,
        circuit: &OrchardRecovery,
        instance: &Instance,
        bits: &[bool],
    ) -> Result<HinokiProof, String> {
        self.prove_with_bits_checked(circuit, instance, bits)
            .map_err(String::from)
    }

    /// Prove with the given witness for the binary relation, preserving retryable public aborts.
    pub(super) fn prove_with_bits_checked(
        &self,
        circuit: &OrchardRecovery,
        instance: &Instance,
        bits: &[bool],
    ) -> Result<HinokiProof, hinoki::ProveError> {
        let instances = instance.to_halo2_instance();
        let instances = instance_refs(&instances);
        if !self.accepts_instance(&instances) {
            return Err(hinoki::ProveError::Failed(
                "invalid recovery public inputs".into(),
            ));
        }
        self.key
            .prove_circuit_with_binary(circuit, &instances, bits)
    }

    /// Encode the witness of the binary relation.
    pub(super) fn witness_bits(&self, circuit: &OrchardRecovery) -> Result<Vec<bool>, String> {
        let sk = preimages::known(circuit.sk.as_ref())?;
        let fvk = FullViewingKey::from(sk);
        let mut bits = Vec::with_capacity(self.input_bits);
        for input in &circuit.inputs {
            bits.extend(witness_input(&fvk, input)?);
        }
        for preimage in preimages::keys(sk) {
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
    /// since the circuit permits the same note in both slots.
    fn accepts_instance(&self, instances: &[&[Fp]]) -> bool {
        distinct_nullifiers::<NOTES>(instances) && self.key.accepts_instance(instances)
    }
}

/// The cells of each of a circuit's `N` inputs that the binary relation binds, and the
/// hashes that the field circuit delegated.
pub(crate) fn bound_cells<C: Circuit<Fp>, const N: usize, const M: usize>(
    circuit: &C,
    config: &Config<M>,
    row_log: u32,
) -> Result<([Cells; N], Vec<CapturedHash>, CircuitLayout), String> {
    let capture = config.shared.input_hashes[0]
        .binary_capture()
        .ok_or("missing BLAKE2b capture")?;
    let mut hashes = CapturedHashes::new(capture);
    // A region has one column of these cells, so they sort by region and then by row.
    let mut fields = BTreeSet::new();
    let mut words = BTreeSet::new();
    let mut roots = BTreeSet::new();
    let synthesized = CircuitLayout::from_circuit(row_log, circuit, |region, name, cell| {
        match name {
            FIELDS_REGION => _ = fields.insert((region, cell)),
            WORDS_REGION => _ = words.insert((region, cell)),
            ROOT_REGION => _ = roots.insert((region, cell)),
            _ => {}
        }
        hashes.visit(region, cell);
    })
    .map_err(|error| format!("recovery layout synthesis: {error:?}"))?;
    let fields = by_input::<FIELDS, N>(fields)?;
    let words = by_input::<INPUT_WORDS, N>(words)?;
    let roots = by_input::<ROOT_LIMBS, N>(roots)?;
    let cells = core::array::from_fn(|index| Cells {
        fields: fields[index],
        words: words[index],
        root: roots[index],
    });
    Ok((cells, hashes.finish()?, synthesized))
}

/// Split cells, in synthesis order, between the inputs.
fn by_input<const CELLS: usize, const N: usize>(
    cells: BTreeSet<(usize, CellAddress)>,
) -> Result<[[CellAddress; CELLS]; N], String> {
    let cells: Vec<_> = cells.into_iter().map(|(_, cell)| cell).collect();
    let (cells, []) = cells.as_chunks::<CELLS>() else {
        return Err("an input has too few cells for the binary relation".into());
    };
    cells
        .try_into()
        .map_err(|_| "expected binary cells for each input".into())
}
