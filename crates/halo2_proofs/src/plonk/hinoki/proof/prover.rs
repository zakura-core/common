//! Synthesize the circuit witness and construct a Hinoki proof.

use alloc::{
    string::{String, ToString},
    vec,
    vec::Vec,
};
use pasta_curves::pallas::Base as Fp;

#[cfg(feature = "std")]
use crate::plonk::Circuit;
use crate::plonk::hinoki::{
    circuit::relation::Packed,
    pcs::{CommittedWitness, bitz::COLUMNS},
};
#[cfg(any(feature = "std", feature = "device-prover"))]
use crate::plonk::{
    ConstraintSystem,
    assigned::evaluate_columns,
    witness::{AdviceSelection, synthesize_selected_advice},
};

use super::{
    HinokiKey, HinokiProof, TRANSCRIPT_TAG, open_claim, opening_row_factors, opening_weights,
    reductions::{masked_pallas, sumcheck::grind},
};

impl HinokiKey {
    /// Synthesize and prove using the masked fp64 path.
    #[cfg(feature = "std")]
    pub fn prove_circuit_with_binary<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<HinokiProof, String> {
        // A stock proof can run while its thread is making a device proof, for
        // example from that proof's circuit.
        let stock = self.relation.binary.compact.is_none();
        let _mode = stock.then(crate::plonk::hinoki::lowmem::LowMemory::leave);
        stage("fp64 synthesis start");
        let advice = self.circuit_advice(circuit, instance, &self.advice_selection)?;
        stage("fp64 synthesis");
        let selection = &self.advice_selection;
        self.prove_with_advice(instance, inputs, move |cell| {
            advice[selection.rank(cell).expect("compiled advice read")]
        })
    }

    /// Prove from the circuit's synthesized advice: `advice` returns the
    /// value of an advice cell. It is dropped once the witness is built.
    pub(in crate::plonk::hinoki) fn prove_with_advice(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Fp,
    ) -> Result<HinokiProof, String> {
        let (mut witness, values, operands) = self
            .relation
            .witness_from_advice(instance, inputs, advice)?;
        stage("fp64 witness");
        witness.words.resize((1 << self.shape.log_bits()) / 64, 0);
        let padding = self
            .opening
            .pad(&witness)
            .ok_or("could not allocate fp64 bridge pads")?;
        let commitment = CommittedWitness::new(&self.beep, &padding.witness, self.binary_masks)
            .ok_or("could not commit to the masked fp64 witness")?;
        let root = commitment.root();
        let binding = commitment.binding(&self.beep);
        stage("fp64 commit");
        let mut transcript = self.transcript(instance, root, &binding);
        transcript.absorb_slice(TRANSCRIPT_TAG);
        let nonce = grind(&mut transcript);
        let mut batch = self.batch(instance, &mut transcript);
        let (pallas, bridge) = masked_pallas::prove(
            self.pallas,
            &self.relation,
            &values,
            &mut batch,
            &padding.arithmetic,
            &mut transcript,
        )
        .ok_or("masked Pallas gate and lookup checks failed")?;
        drop(values);
        stage("fp64 Pallas reductions");
        let column_start = self.opening.column_start() / 64;
        let arithmetic_witness =
            (self.opening.active_columns() < self.shape.columns()).then(|| {
                let mut words = witness.words.clone();
                words[self.opening.active_columns() * self.shape.rows() / 64..].fill(0);
                Packed { words }
            });
        let (bits, terminal) = self
            .bits
            .prove(
                &batch.words,
                arithmetic_witness.as_ref().unwrap_or(&witness),
                &padding.witness.words[column_start..column_start + COLUMNS],
                &padding.rounds,
                &mut transcript,
            )
            .ok_or("masked fp64 bit sumcheck failed")?;
        drop(batch);
        drop(arithmetic_witness);
        stage("fp64 bit sumcheck");
        let mut context = [0; 32];
        transcript.fill_sampling_bytes(&mut context);
        // The low-memory prover keeps the row weights as factors instead.
        let lowmem = crate::plonk::hinoki::lowmem::active();
        let (rows, columns) = opening_weights(self, &terminal, !lowmem);
        let row_factors = lowmem.then(|| opening_row_factors(self, &terminal));
        let mut claim = open_claim(&bits, &terminal, &bridge, &rows, &columns);
        claim.row_factors = row_factors
            .as_ref()
            .map(|(low, high)| (low.as_slice(), high.as_slice()));
        let opening = self
            .opening(root, &binding, context, Some(&operands))
            .prove(
                self.opening,
                &claim,
                &witness,
                &padding.witness,
                &commitment,
            )
            .ok_or("masked fp64 bridge or packed witness opening failed")?;
        stage("fp64 opening");
        Ok(HinokiProof {
            root,
            binding,
            nonce,
            pallas,
            bits,
            opening,
        })
    }

    /// The values of the advice cells in `selection`, synthesized from
    /// `circuit` for `instance`, in the order of their ranks.
    #[cfg(any(feature = "std", feature = "device-prover"))]
    pub(in crate::plonk::hinoki) fn circuit_advice<C: crate::plonk::Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        selection: &AdviceSelection,
    ) -> Result<Vec<Fp>, String> {
        if !self.accepts_instance(instance) {
            return Err("wrong instance or advice shape".into());
        }
        let mut cs = ConstraintSystem::default();
        let config = C::configure(&mut cs);
        let advice = synthesize_selected_advice(
            self.relation.rows.trailing_zeros(),
            circuit,
            instance,
            config,
            cs.constants,
            cs.num_advice_columns,
            self.relation.usable_rows_end,
            selection,
        )
        .map_err(|err| err.to_string())?;
        let [advice] = evaluate_columns(vec![advice])
            .try_into()
            .expect("one column of selected advice");
        Ok(advice)
    }
}

fn stage(name: &str) {
    #[cfg(feature = "std")]
    if std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some() {
        let ns = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("benchmark clock")
            .as_nanos();
        eprintln!("full_bitz completed {name} ns={ns}");
    }
}
