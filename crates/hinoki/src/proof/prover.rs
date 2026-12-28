//! Synthesize the circuit witness and construct a Hinoki proof.

use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use pasta_curves::pallas::Base as Fp;

use crate::{
    circuit::relation::{Packed, Witness},
    pcs::{CommittedWitness, bitz::COLUMNS},
};
#[cfg(any(feature = "std", feature = "device-prover"))]
use halo2_proofs::plonk::{
    Circuit,
    backend::{AdviceSelection, synthesize_selected_advice},
};

use super::{
    HinokiKey, HinokiProof, TRANSCRIPT_TAG, open_claim, opening_row_factors, opening_weights,
    reductions::{masked_pallas, sumcheck::grind},
};

impl HinokiKey {
    /// Synthesize and prove using the masked fp64 path.
    ///
    /// Key generation resolves each copy cycle to a representative: the fixed
    /// value or instance cell if the cycle has one, and otherwise one of its
    /// advice cells. Builds with debug assertions also check that every advice
    /// assignment in the cycle agrees with its representative.
    ///
    /// An unsatisfied Pallas equation is reported no later than the fp64
    /// bridge. A binary gate or cell binding that does not hold is reported
    /// after it, by the ring switch, which is the first check to read the
    /// binary claim.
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
        let _mode = stock.then(crate::lowmem::LowMemory::leave);
        let synthesize = || {
            stage("fp64 synthesis start");
            let selection = &self.advice_selection;
            let advice = self.circuit_advice(circuit, instance, selection)?;
            stage("fp64 synthesis");
            Ok::<_, String>(move |cell| advice[selection.rank(cell).expect("selected advice cell")])
        };
        #[cfg(feature = "multicore")]
        {
            // Leave small proofs on the calling thread.
            const MIN_BINARY_BITS: usize = 1 << 16;
            if stock
                && self.relation.binary.bit_count() >= MIN_BINARY_BITS
                && crate::multicore::current_num_threads() > 1
                && self.accepts_instance(instance)
            {
                let witness = self.witness_beside_synthesis(instance, inputs, synthesize)?;
                return self.prove_witness(instance, witness);
            }
        }
        self.prove_with_advice(instance, inputs, synthesize()?)
    }

    #[cfg(feature = "multicore")]
    #[inline(never)]
    fn witness_beside_synthesis<A: Fn(usize) -> Fp>(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        synthesize: impl FnOnce() -> Result<A, String>,
    ) -> Result<Witness, String> {
        let evaluate = || {
            let _mode = crate::lowmem::LowMemory::leave();
            self.relation.binary.evaluate_packed(inputs)
        };
        // A separate worker inherits the caller's CPU affinity. Keep work
        // inside an explicitly installed pool and leave room for the caller
        // and the evaluator before starting another thread.
        let spare_worker = cfg!(target_os = "linux")
            && maybe_rayon::current_thread_index().is_none()
            && std::thread::available_parallelism().is_ok_and(|cpus| {
                cpus.get().saturating_sub(1) > crate::multicore::current_num_threads()
            });
        let (advice, binary) = if spare_worker {
            std::thread::scope(|scope| {
                let worker = std::thread::Builder::new().spawn_scoped(scope, evaluate);
                let advice = synthesize();
                let binary = worker.ok().map(|worker| match worker.join() {
                    Ok(binary) => binary,
                    Err(panic) => std::panic::resume_unwind(panic),
                });
                (advice, binary)
            })
        } else {
            let mut binary = None;
            let advice = maybe_rayon::in_place_scope(|scope| {
                scope.spawn(|_| binary = Some(evaluate()));
                synthesize()
            });
            (advice, binary)
        };
        let advice = advice?;
        #[cfg(debug_assertions)]
        self.relation.check_copy_advice(instance, &advice)?;
        let witness = if let Some(binary) = binary {
            self.relation
                .witness_from_packed_binary(instance, binary?, advice)
        } else {
            self.relation.witness_from_advice(instance, inputs, advice)
        }?;
        Ok(witness)
    }

    /// Prove from the circuit's synthesized advice: `advice` returns the
    /// value of an advice cell. It is dropped once the witness is built.
    pub(crate) fn prove_with_advice(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Fp,
    ) -> Result<HinokiProof, String> {
        #[cfg(debug_assertions)]
        self.relation.check_copy_advice(instance, &advice)?;
        let witness = self
            .relation
            .witness_from_advice(instance, inputs, advice)?;
        self.prove_witness(instance, witness)
    }

    /// Check the witness that [`Self::prove_circuit_with_binary`] would commit to, without
    /// making a proof.
    ///
    /// A mock prover checks the field circuit alone. This checks the compiled relation, so
    /// it also refuses a witness whose cells differ from the binary wires they are bound to.
    /// It takes the prover's own path to the witness, and refuses what makes that path fail.
    /// What a proof adds is the soundness of the argument, which this says nothing about.
    #[cfg(feature = "test-check")]
    pub fn check_circuit_with_binary<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<(), String> {
        let selection = &self.advice_selection;
        let advice = self.circuit_advice(circuit, instance, selection)?;
        let advice = |cell: usize| advice[selection.rank(cell).expect("a selected advice cell")];
        let witness = self
            .relation
            .witness_from_advice(instance, inputs, advice)?;
        self.relation.check_witness(&witness, instance)
    }

    /// [`Self::check_circuit_with_binary`] for a prover who lies in a cell of the field
    /// circuit and then gives the binary circuit whatever inputs agree with it.
    ///
    /// Every input that is bound to a cell takes the bit of that cell, whatever `inputs`
    /// says. The others keep theirs. So a refusal means that a constraint refuses the lie,
    /// and not that two parts of the witness disagree by accident.
    #[cfg(feature = "test-check")]
    pub fn check_circuit_following_cells<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<(), String> {
        let selection = &self.advice_selection;
        let advice = self.circuit_advice(circuit, instance, selection)?;
        let advice = |cell: usize| advice[selection.rank(cell).expect("a selected advice cell")];
        let relation = &self.relation;
        let witness = relation.witness_from_advice(instance, inputs, advice)?;
        // The equations do not read the inputs, so most lies end here.
        relation.check_equations(&witness, instance)?;
        let inputs = relation.inputs_from_cells(&witness, inputs)?;
        let witness = relation.witness_from_advice(instance, &inputs, advice)?;
        relation.check_witness(&witness, instance)
    }

    fn prove_witness(&self, instance: &[&[Fp]], witness: Witness) -> Result<HinokiProof, String> {
        // Every proof that a test makes also tests the check that stands in for proofs.
        #[cfg(feature = "test-check")]
        {
            let checked = self.relation.check_witness(&witness, instance);
            // A device can also fail for want of memory or randomness.
            let device = crate::lowmem::active();
            let proved = self.prove_assembled(instance, witness);
            let agree = checked.is_ok() == proved.is_ok() || (device && proved.is_err());
            assert!(agree, "check: {checked:?}, proof: {:?}", proved.map(|_| ()));
            proved
        }
        #[cfg(not(feature = "test-check"))]
        self.prove_assembled(instance, witness)
    }

    fn prove_assembled(
        &self,
        instance: &[&[Fp]],
        (mut witness, values, operands): Witness,
    ) -> Result<HinokiProof, String> {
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
        let lowmem = crate::lowmem::active();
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
            )?;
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
    pub(crate) fn circuit_advice<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        selection: &AdviceSelection,
    ) -> Result<Vec<Fp>, String> {
        if !self.accepts_instance(instance) {
            return Err("wrong instance or advice shape".into());
        }
        synthesize_selected_advice(circuit, instance, self.relation.usable_rows_end, selection)
            .map_err(|err| err.to_string())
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
