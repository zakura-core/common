//! Synthesize the circuit witness and construct a Hinoki proof.

use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use pasta_curves::pallas::Base as Fp;

#[cfg(feature = "multicore")]
use crate::circuit::binary_circuit::DeferredOperands;
use crate::{
    circuit::{
        binary_circuit::Operands,
        relation::{Packed, Witness},
    },
    pcs::{Binding, CommittedWitness, Root, SumClaimGf, bitz::COLUMNS},
};
#[cfg(any(feature = "std", feature = "device-prover"))]
use halo2_proofs::plonk::{
    Circuit,
    backend::{AdviceSelection, synthesize_selected_advice},
};

use super::{
    HinokiKey, HinokiProof, Prover, TRANSCRIPT_TAG, open_claim, opening_row_factors,
    opening_weights,
    reductions::{fp64_bit_sumcheck, masked_pallas, sumcheck::grind},
};

/// Prover state produced before the binary-circuit claim is opened, allowing
/// deferred operand placement to finish in parallel with commitment, Pallas,
/// bit sumcheck, and BitZ reduction.
struct PreOpening {
    witness: Packed,
    commitment: CommittedWitness,
    root: Root,
    binding: Binding,
    nonce: u64,
    pallas: Vec<u8>,
    bits: fp64_bit_sumcheck::Proof,
    context: [u8; 32],
    reduced: (SumClaimGf<'static>, [u8; 32], Vec<u8>),
}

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
        #[cfg(feature = "hinoki-trace")]
        crate::trace::record(
            "run/inputs",
            &inputs.iter().map(|&b| u8::from(b)).collect::<Vec<_>>(),
        );
        let stock = self.relation.binary.compact.is_none();
        let _mode = stock.then(crate::lowmem::LowMemory::leave);
        let synthesize = || {
            stage("fp64 synthesis start");
            let selection = &self.advice_selection;
            let advice = self.circuit_advice(circuit, instance, selection)?;
            #[cfg(feature = "hinoki-trace")]
            if crate::trace::enabled() {
                use ff::PrimeField;
                // Lean reconstructs this order from the exported witness program.
                // Debug builds also synthesize cells used only by copy checks.
                let mut cells: Vec<_> = self.relation.witness_advice_cells().collect();
                cells.sort_unstable();
                cells.dedup();
                for cell in cells {
                    let rank = selection.rank(cell).ok_or("unselected witness advice")?;
                    crate::trace::record("run/advice", advice[rank].to_repr().as_ref());
                }
            }
            stage("fp64 synthesis");
            Ok::<_, String>(move |cell| selection.rank(cell).map(|rank| advice[rank]))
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
                return self.prove_beside_synthesis(instance, inputs, synthesize);
            }
        }
        self.prove_with_advice(instance, inputs, synthesize()?)
    }

    #[cfg(feature = "multicore")]
    #[inline(never)]
    fn prove_beside_synthesis<A: Fn(usize) -> Option<Fp>>(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        synthesize: impl FnOnce() -> Result<A, String>,
    ) -> Result<HinokiProof, String> {
        let witness_words = (1 << self.shape.log_bits()) / 64;
        let evaluate = || {
            let _mode = crate::lowmem::LowMemory::leave();
            self.relation.binary.evaluate_packed_deferred(inputs)
        };
        let prepare = || {
            let advice = synthesize()?;
            #[cfg(debug_assertions)]
            self.relation.check_copy_advice(instance, &advice)?;
            Ok::<_, String>(self.relation.prepare_arithmetic_witness_sized(
                instance,
                advice,
                witness_words,
            ))
        };
        // A separate worker inherits the caller's CPU affinity. Keep work
        // inside an explicitly installed pool and leave room for the caller
        // and the evaluator before starting another thread.
        let spare_worker = cfg!(target_os = "linux")
            && maybe_rayon::current_thread_index().is_none()
            && std::thread::available_parallelism().is_ok_and(|cpus| {
                cpus.get().saturating_sub(1) > crate::multicore::current_num_threads()
            });
        let (finish, binary) = if spare_worker {
            std::thread::scope(|scope| {
                let worker = std::thread::Builder::new().spawn_scoped(scope, evaluate);
                let finish = prepare();
                let binary = worker.ok().map(|worker| match worker.join() {
                    Ok(binary) => binary,
                    Err(panic) => std::panic::resume_unwind(panic),
                });
                (finish, binary)
            })
        } else {
            let mut binary = None;
            let finish = maybe_rayon::in_place_scope(|scope| {
                scope.spawn(|_| binary = Some(evaluate()));
                prepare()
            });
            (finish, binary)
        };
        let finish = finish?;
        let (bits, deferred) = binary.unwrap_or_else(evaluate)?;
        match deferred {
            #[cfg(not(feature = "test-check"))]
            DeferredOperands::Pending(pending) => {
                let mut placed = None;
                let pre = maybe_rayon::in_place_scope(|scope| {
                    scope.spawn(|_| placed = Some(pending.place()));
                    let (witness, values) = finish(bits.into_bits())?;
                    self.prove_through_reduction(instance, witness, values)
                })?;
                let operands = placed.expect("deferred operands placement completed");
                self.finish_proof(pre, operands)
            }
            #[cfg(feature = "test-check")]
            DeferredOperands::Pending(pending) => {
                let mut placed = None;
                let (packed, values) = maybe_rayon::in_place_scope(|scope| {
                    scope.spawn(|_| placed = Some(pending.place()));
                    finish(bits.into_bits())
                })?;
                let operands = placed.expect("deferred operands placement completed");
                Prover::prove_witness(self, instance, (packed, values, operands))
            }
            DeferredOperands::Ready(operands) => {
                let (packed, values) = finish(bits.into_bits())?;
                Prover::prove_witness(self, instance, (packed, values, operands))
            }
        }
    }

    /// Prove from the circuit's synthesized advice: `advice` returns the
    /// value of an advice cell. It is dropped once the witness is built.
    pub(crate) fn prove_with_advice(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Option<Fp>,
    ) -> Result<HinokiProof, String> {
        #[cfg(debug_assertions)]
        self.relation.check_copy_advice(instance, &advice)?;
        let witness_words = (1 << self.shape.log_bits()) / 64;
        let witness =
            self.relation
                .witness_from_advice_sized(instance, inputs, advice, witness_words)?;
        Prover::prove_witness(self, instance, witness)
    }

    pub(crate) fn prove_witness(
        &self,
        instance: &[&[Fp]],
        (witness, values, operands): Witness,
    ) -> Result<HinokiProof, String> {
        let pre = self.prove_through_reduction(instance, witness, values)?;
        self.finish_proof(pre, operands)
    }

    fn prove_through_reduction(
        &self,
        instance: &[&[Fp]],
        mut witness: Packed,
        values: Vec<Fp>,
    ) -> Result<PreOpening, String> {
        #[cfg(feature = "hinoki-trace")]
        {
            use ff::PrimeField;
            for c in instance {
                for a in *c {
                    crate::trace::record("run/instance", a.to_repr().as_ref());
                }
            }
            for a in &values {
                crate::trace::record("run/values", a.to_repr().as_ref());
            }
            // The trace records the logical grid before power-of-two padding.
            let logical_words = self.relation.bits.div_ceil(u64::BITS as usize);
            for a in witness.words.iter().take(logical_words) {
                crate::trace::record("run/grid", &a.to_le_bytes());
            }
        }
        stage("fp64 witness");
        witness.words.resize((1 << self.shape.log_bits()) / 64, 0);
        let active_words = self.opening.active_columns() * self.shape.rows() / 64;
        // When the arithmetic prefix ends at or before `first_bit`, bridge pads
        // live strictly past the arithmetic columns, so `witness` is padded in
        // place with no full-witness clone.
        let unpadded = (active_words * 64 > self.opening.first_bit()).then(|| Packed {
            words: witness.words[..active_words].to_vec(),
        });
        let padding = self
            .opening
            .pad_in_place(&mut witness)
            .ok_or("could not allocate fp64 bridge pads")?;
        let commitment = CommittedWitness::new(&self.beep, &witness, self.binary_masks)
            .ok_or("could not commit to the masked fp64 witness")?;
        let root = commitment.root();
        let binding = commitment.binding(&self.beep);
        stage("fp64 commit");
        let mut transcript = self.transcript(instance, root, &binding);
        #[cfg(feature = "std")]
        transcript.track_nonce_search(std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some());
        transcript.absorb_slice(TRANSCRIPT_TAG);
        let nonce = grind(&mut transcript);
        #[cfg(feature = "std")]
        transcript.report_nonce_search("initial");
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
        #[cfg(feature = "std")]
        transcript.report_nonce_search("pallas");
        stage("fp64 Pallas reductions");
        #[cfg(feature = "hinoki-trace")]
        {
            use ff::PrimeField;
            crate::trace::record("run/bridge", &bridge.announced.to_repr());
            for x in &bridge.weights {
                crate::trace::record("run/bridge", &x.to_repr());
            }
            for x in &batch.words {
                crate::trace::record("run/pallas-weights", &x.to_repr());
            }
        }
        let column_start = self.opening.column_start() / 64;
        let arithmetic_words = unpadded
            .as_ref()
            .map_or(&witness.words[..active_words], |w| &w.words);
        let (bits, terminal) = self
            .bits
            .prove(
                &batch.words,
                arithmetic_words,
                &witness.words[column_start..column_start + COLUMNS],
                &padding.rounds,
                &mut transcript,
            )
            .ok_or("masked fp64 bit sumcheck failed")?;
        drop(batch);
        #[cfg(feature = "std")]
        transcript.report_nonce_search("bit_sumcheck");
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
        let reduced = self
            .opening(root, &binding, context, None)
            .prove_reduction(
                self.opening,
                &claim,
                unpadded.as_ref().unwrap_or(&witness),
                &witness,
                commitment.binary_masks(),
            )?;
        Ok(PreOpening {
            witness,
            commitment,
            root,
            binding,
            nonce,
            pallas,
            bits,
            context,
            reduced,
        })
    }

    fn finish_proof(&self, pre: PreOpening, mut operands: Operands) -> Result<HinokiProof, String> {
        operands.insert(
            self.relation.binary.product_count(),
            self.relation
                .lookup_products()
                .iter()
                .map(|&[left, right, _]| [left, right].map(|bit| pre.witness.bit(bit as usize))),
        );
        let opening = self
            .opening(pre.root, &pre.binding, pre.context, Some(&operands))
            .prove_opening(pre.reduced, &pre.witness, pre.commitment)?;
        stage("fp64 opening");
        Ok(HinokiProof {
            root: pre.root,
            binding: pre.binding,
            nonce: pre.nonce,
            pallas: pre.pallas,
            bits: pre.bits,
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
