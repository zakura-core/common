//! The BitZ reduction authenticates the integer folds with GKR. The
//! arithmetic and binary circuit claims share one BEEP opening.

mod beep;
#[cfg(all(test, feature = "device-key"))]
pub(crate) use {beep::with_fixed_randomness, bitz::with_image_cache};
pub(super) mod bitz;
mod commitment;
mod gkr;
mod ring_switch;

pub(super) use self::beep::{Binding, Policy};
pub(super) use self::gkr::transcript_masks::{
    Affine as MaskedValue, Layout as CircuitMasks, State as MaskState,
};
use self::{
    beep::PackedClaim,
    commitment::{Hash, Oracle},
};
use alloc::{vec, vec::Vec};

#[cfg(feature = "verifier-fingerprint")]
use crate::fingerprint::{Stage, SumClaim, SumTerm, capture, fixture_point};

use super::{
    binary_field::{F128 as F, dot, equality_table},
    circuit::{binary_circuit::Operands, relation::Packed},
    proof::reductions::binary_sumcheck::{BinaryWeights, StreamedProjection},
    transcript::Blake2sTranscript,
};

/// Each witness column has one integer fold per fp64 extension coordinate.
const ARITHMETIC_FOLDS: usize = 2;
const FOLD_LOG: usize = 2;
const FOLD_LANES: usize = 1 << FOLD_LOG;
const PACKING_LOG: usize = 7;
pub(super) const MAX_WITNESS_LOG: usize = 25;
const FP64_REDUCTION_DOMAIN: &str = "Halo2 BitZ reduction v2";
const RING_SWITCH_DOMAIN: &str = "Halo2 BitZ ring switch v2";

#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct Shape {
    rows_log: usize,
    columns_log: usize,
}

impl Shape {
    pub(super) fn new(rows_log: usize, columns_log: usize) -> Option<Self> {
        // An integer fold sums at most 2^rows_log 64-bit row weights, so
        // this bound keeps it strictly inside the group order.
        (rows_log >= PACKING_LOG && rows_log.checked_add(columns_log)? <= MAX_WITNESS_LOG)
            .then_some(Self {
                rows_log,
                columns_log,
            })
    }

    pub(super) fn log_rows(self) -> usize {
        self.rows_log
    }

    pub(super) fn log_bits(self) -> usize {
        self.rows_log + self.columns_log
    }

    pub(super) fn log_packed_len(self) -> usize {
        self.log_bits() - PACKING_LOG
    }

    pub(super) fn rows(self) -> usize {
        1 << self.rows_log
    }

    pub(super) fn columns(self) -> usize {
        1 << self.columns_log
    }

    fn frame(self) -> [u8; 2] {
        [self.rows_log as u8, self.columns_log as u8]
    }
}

#[derive(Clone, Copy)]
pub(super) struct Root(pub(super) Hash);

type Weights = (Vec<F>, Vec<F>);
pub(super) struct SumClaimGf<'a> {
    terms: Vec<Weights>,
    binary: Option<BinaryWeights<'a>>,
    streamed: Option<StreamedProjection<'a>>,
    /// Weights of consecutive packed addresses from a first address, used
    /// by the low-memory prover.
    pub(super) sparse: (usize, Vec<F>),
    target: F,
    pub(super) mask_weights: Vec<F>,
}

impl<'a> SumClaimGf<'a> {
    pub(super) fn new(shape: Shape, terms: Vec<Weights>, target: F) -> Option<Self> {
        (!terms.is_empty()
            && terms
                .iter()
                .all(|(rows, cols)| rows.len() == shape.rows() && cols.len() == shape.columns()))
        .then_some(Self {
            terms,
            binary: None,
            streamed: None,
            sparse: (0, Vec::new()),
            target,
            mask_weights: Vec::new(),
        })
    }

    pub(super) fn streamed(projection: StreamedProjection<'a>, target: F) -> Self {
        Self {
            terms: Vec::new(),
            binary: None,
            streamed: Some(projection),
            sparse: (0, Vec::new()),
            target,
            mask_weights: Vec::new(),
        }
    }

    #[cfg(feature = "verifier-fingerprint")]
    fn capture(&self, shape: Shape) -> SumClaim {
        let bytes = |weights: &[F]| weights.iter().map(|w| w.to_bytes()).collect();
        let point = fixture_point(shape.log_bits());
        let (row_point, column_point) = point.split_at(shape.log_rows());
        let (rows, columns) = (equality_table(row_point), equality_table(column_point));
        let mut evaluation = self.terms.iter().fold(F::ZERO, |sum, (r, c)| {
            sum + dot(&rows, r) * dot(&columns, c)
        });
        if let Some(binary) = &self.binary {
            evaluation += binary.evaluate(&rows, &columns);
        }
        // The host verifier evaluates deferred binary weights; streamed and sparse terms
        // belong to the device prover.
        assert!(self.streamed.is_none() && self.sparse.1.is_empty());
        SumClaim {
            target: self.target.to_bytes(),
            terms: self
                .terms
                .iter()
                .map(|(rows, columns)| SumTerm {
                    rows: bytes(rows),
                    columns: bytes(columns),
                })
                .collect(),
            evaluation: evaluation.to_bytes(),
            mask_weights: bytes(&self.mask_weights),
        }
    }

    pub(super) fn deferred(binary: BinaryWeights<'a>, target: F) -> Self {
        Self {
            terms: Vec::new(),
            binary: Some(binary),
            streamed: None,
            sparse: (0, Vec::new()),
            target,
            mask_weights: Vec::new(),
        }
    }

    /// Whether these witness bits satisfy the claim. Mask terms are not included.
    #[cfg(test)]
    pub(super) fn holds(&self, witness: &Packed) -> bool {
        assert!(self.binary.is_none());
        let mut sum = F::ZERO;
        for (rows, columns) in &self.terms {
            for (column, &weight) in columns.iter().enumerate() {
                for (row, &coefficient) in rows.iter().enumerate() {
                    if witness.bit(column * rows.len() + row) {
                        sum += weight * coefficient;
                    }
                }
            }
        }
        sum == self.target
    }
}

pub(super) struct PairedProof {
    pub(super) reduction: Vec<u8>,
    pub(super) opening: Vec<u8>,
}

#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct BinaryMasks {
    witness_words: usize,
    rounds: usize,
    gkr: gkr::MaskLayout,
    circuit: Option<CircuitMasks>,
}

impl BinaryMasks {
    pub(super) fn extend_circuit(&mut self, arity: usize) {
        self.circuit.as_mut().unwrap().extend_circuit(arity);
    }

    /// Whether the binary circuit's largest challenge keeps its work nonce
    /// within a compact opening's sixteen bits. Only deeply nested temporary
    /// products grow that challenge (`max(layers + 3, 2 * layers)`).
    pub(super) fn fits_compact_work(self) -> bool {
        self.circuit
            .is_none_or(|circuit| work_bits(circuit.max_work_degree()) <= COMPACT_WORK_BITS)
    }

    pub(super) fn new(layout: bitz::Layout, binary_arity: Option<usize>) -> Self {
        Self {
            witness_words: layout.end_word(),
            rounds: layout.shape.log_bits(),
            gkr: layout.gkr_layout(),
            circuit: binary_arity.map(CircuitMasks::for_circuit),
        }
    }

    pub(super) fn committed_words(self) -> usize {
        self.witness_words + self.affine_words() + 2 * self.rounds + ring_switch::MASK_WORDS
    }

    /// Length of the BitZ reduction and of the opening prefix before BEEP.
    pub(super) fn proof_lengths(
        self,
        layout: bitz::Layout,
        binary_gates: usize,
        compact_work: bool,
    ) -> (usize, usize) {
        let work_bytes = if compact_work {
            size_of::<u16>()
        } else {
            size_of::<u64>()
        };
        // The root challenge always has coordinates. The binary gate
        // challenge has coordinates only when batching multiple gates.
        let reduction = layout.integer_bytes() + work_bytes + self.gkr.proof_len(work_bytes);
        let binary = self.circuit.map_or(0, |circuit| {
            usize::from(binary_gates > 1) * work_bytes + circuit.circuit_proof_len(work_bytes)
        });
        (
            reduction,
            binary + ring_switch::proof_len(self.rounds, work_bytes),
        )
    }

    fn gkr_words(self) -> usize {
        self.gkr.words()
    }

    fn affine_words(self) -> usize {
        self.gkr_words() + self.circuit.map_or(0, CircuitMasks::words)
    }

    fn sample(self) -> Option<Vec<F>> {
        let mut masks = beep::random_fields(self.committed_words() - self.witness_words - 1)?;
        self.gkr.prepare(&mut masks);
        if let Some(layout) = self.circuit {
            layout.prepare(&mut masks[self.gkr_words()..]);
        }
        let &blind = masks.last()?;
        masks.push(blind * blind);
        Some(masks)
    }
}

pub(super) struct CommittedWitness {
    message: Vec<F>,
    oracle: Oracle,
    binary_masks: Vec<F>,
}

impl CommittedWitness {
    pub(super) fn new(policy: &Policy, witness: &Packed, mask_layout: BinaryMasks) -> Option<Self> {
        let witness_u64s = 2 * mask_layout.witness_words;
        if witness
            .words
            .get(witness_u64s..)?
            .iter()
            .any(|&word| word != 0)
        {
            return None;
        }
        let binary_masks = mask_layout.sample()?;
        let message =
            policy.prepare_witness_message(&witness.words[..witness_u64s], &binary_masks)?;
        let oracle = policy.initial_params().commit(&message, None);
        Some(Self {
            message,
            oracle,
            binary_masks,
        })
    }

    pub(super) fn binary_masks(&self) -> &[F] {
        &self.binary_masks
    }

    pub(super) fn root(&self) -> Root {
        Root(self.oracle.root())
    }

    pub(super) fn binding(&self, policy: &Policy) -> Binding {
        policy.bind(self.root().0, &self.message)
    }
}

pub(super) struct Opening<'a> {
    pub(super) shape: Shape,
    pub(super) policy: &'a Policy,
    pub(super) root: Root,
    pub(super) binding: &'a Binding,
    pub(super) context: [u8; 32],
    pub(super) compact_work: bool,
    pub(super) binary_masks: BinaryMasks,
    pub(super) binary_circuit: Option<MaskedCircuit<'a>>,
}

pub(super) struct MaskedCircuit<'a> {
    pub(super) relation: &'a super::BinaryCircuit,
    pub(super) start: usize,
    pub(super) separated: Option<&'a super::circuit::relation::SeparatedBinary>,
    pub(super) operands: Option<&'a Operands>,
}

impl Opening<'_> {
    #[inline(never)]
    fn masked_binary_claim(
        &self,
        exchange: &mut Exchange<'_>,
        masks: Option<&[F]>,
    ) -> Option<Option<SumClaimGf<'_>>> {
        let Some(circuit) = &self.binary_circuit else {
            return Some(None);
        };
        let layout = self.binary_masks;
        let prover = circuit
            .operands
            .zip(masks.map(|masks| &masks[layout.gkr_words()..layout.affine_words()]));
        let mut claim = super::proof::reductions::binary_sumcheck::masked_circuit(
            exchange,
            circuit,
            &self.shape,
            layout.circuit?,
            prover,
        )?;
        let mut coefficients = vec![F::ZERO; layout.gkr_words()];
        coefficients.append(&mut claim.mask_weights);
        claim.mask_weights = coefficients;
        Some(Some(claim))
    }

    fn exchange<'a>(&self, domain: &str, wire: Wire<'a>) -> Exchange<'a> {
        let mut transcript = Blake2sTranscript::with_domain(domain);
        transcript.absorb_slice(&self.context);
        transcript.absorb_slice(&self.root.0);
        self.binding.absorb(&mut transcript);
        transcript.absorb_slice(&self.shape.frame());
        transcript.absorb_slice(&self.policy.frame());
        if self.compact_work {
            transcript.absorb_slice(b"compact opening work v1");
        }
        transcript.absorb_slice(b"masked binary reduction v1");
        transcript.absorb_slice(b"masked GKR products v2");
        Exchange {
            transcript,
            wire,
            compact_work: self.compact_work,
        }
    }

    pub(super) fn prove_reduction(
        &self,
        layout: bitz::Layout,
        claim: &bitz::Claim<'_>,
        witness: &Packed,
        padded: &Packed,
        masks: &[F],
    ) -> Result<(SumClaimGf<'static>, [u8; 32], Vec<u8>), &'static str> {
        #[cfg(feature = "std")]
        let trace = std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some();
        let mut reduction = self.exchange(FP64_REDUCTION_DOMAIN, Wire::new());
        #[cfg(feature = "std")]
        reduction.transcript.track_nonce_search(trace);
        let arithmetic = bitz::reduce(
            &mut reduction,
            layout,
            claim,
            Some(bitz::Prover {
                data: witness,
                padded,
                masks,
            }),
        )
        .ok_or("masked fp64 bridge failed")?;
        #[cfg(feature = "std")]
        reduction.transcript.report_nonce_search("bitz");
        let reduction_digest = reduction.transcript.digest();
        let reduction = reduction.into_bytes();
        Ok((arithmetic, reduction_digest, reduction))
    }

    pub(super) fn prove_opening(
        &self,
        (arithmetic, reduction_digest, reduction): (SumClaimGf<'static>, [u8; 32], Vec<u8>),
        padded: &Packed,
        committed: CommittedWitness,
    ) -> Result<PairedProof, &'static str> {
        #[cfg(feature = "std")]
        let trace = std::env::var_os("HALO2_FULL_BITZ_TRACE").is_some();
        let mut opening = self.exchange(RING_SWITCH_DOMAIN, Wire::new());
        #[cfg(feature = "std")]
        opening.transcript.track_nonce_search(trace);
        opening.transcript.absorb_slice(&reduction_digest);
        let binary = self
            .masked_binary_claim(&mut opening, Some(&committed.binary_masks))
            .ok_or("masked binary gate sumcheck failed")?;
        #[cfg(feature = "std")]
        opening.transcript.report_nonce_search("binary_claim");
        let claim = batch(&mut opening, arithmetic, binary);
        // The trace test is the first check that reads the binary claim. An
        // honest prover fails it when the claim is false, which a binary gate
        // or cell binding that does not hold causes.
        let (weights, target) = ring_switch::reduce_masked(
            &mut opening,
            self.shape,
            claim,
            self.binary_masks,
            Some((padded, &committed.binary_masks)),
        )
        .ok_or("ring switch failed, as when a binary gate or cell binding does not hold")?;
        #[cfg(feature = "std")]
        opening.transcript.report_nonce_search("ring_switch");
        let claim = PackedClaim {
            root: self.root.0,
            binding: self.binding,
            context: opening.context(),
            weights,
            target,
        };
        let proof = beep::prove(self.policy, claim, committed.message, &committed.oracle)
            .ok_or("BEEP opening failed")?;
        let mut opening = opening.into_bytes();
        opening.extend_from_slice(&proof);
        Ok(PairedProof { reduction, opening })
    }

    pub(super) fn replay_reduction(
        &self,
        layout: bitz::Layout,
        proof: &PairedProof,
    ) -> Option<(bitz::VerifierReduction, [u8; 32])> {
        let mut reduction = self.exchange(FP64_REDUCTION_DOMAIN, Wire::Verify(&proof.reduction));
        let state = bitz::replay_verifier(&mut reduction, layout)?;
        // Every reduction message and work nonce has been absorbed. A
        // verifier can hand off the digest only after consuming the wire.
        let digest = reduction.completed_verifier_digest()?;
        Some((state, digest))
    }

    pub(super) fn finish_reduction(
        &self,
        state: bitz::VerifierReduction,
        layout: bitz::Layout,
        claim: &bitz::Claim<'_>,
    ) -> Option<SumClaimGf<'static>> {
        bitz::finish_verifier(state, layout, claim)
    }

    pub(super) fn verify_reduction(
        &self,
        layout: bitz::Layout,
        claim: &bitz::Claim<'_>,
        proof: &PairedProof,
    ) -> Option<(SumClaimGf<'static>, [u8; 32])> {
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::Fp64Reduction);
        let (state, digest) = self.replay_reduction(layout, proof)?;
        let arithmetic = self.finish_reduction(state, layout, claim)?;
        #[cfg(feature = "verifier-fingerprint")]
        capture::claim(|claims| claims.arithmetic = Some(arithmetic.capture(self.shape)));
        Some((arithmetic, digest))
    }

    pub(super) fn verify_binary_prefix<'a>(
        &'a self,
        reduction_digest: [u8; 32],
        proof: &'a PairedProof,
    ) -> Option<(Option<SumClaimGf<'a>>, Exchange<'a>)> {
        let mut opening = self.exchange(RING_SWITCH_DOMAIN, Wire::Verify(&proof.opening));
        opening.transcript.absorb_slice(&reduction_digest);
        let binary = self.masked_binary_claim(&mut opening, None)?;
        Some((binary, opening))
    }

    #[cfg(all(feature = "multicore", not(feature = "verifier-fingerprint")))]
    pub(super) fn finish_opening(
        &self,
        mut opening: Exchange<'_>,
        arithmetic: SumClaimGf<'static>,
        binary: Option<SumClaimGf<'_>>,
    ) -> Option<()> {
        let claim = batch(&mut opening, arithmetic, binary);
        let (weights, target) =
            ring_switch::reduce_masked(&mut opening, self.shape, claim, self.binary_masks, None)?;
        let claim = PackedClaim {
            root: self.root.0,
            binding: self.binding,
            context: opening.context(),
            weights,
            target,
        };
        beep::verify(self.policy, claim, opening.remaining()).then_some(())
    }

    pub(super) fn verify_opening(
        &self,
        (arithmetic, reduction_digest): (SumClaimGf<'static>, [u8; 32]),
        proof: &PairedProof,
    ) -> Option<()> {
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::RingSwitch);
        let (binary, mut opening) = self.verify_binary_prefix(reduction_digest, proof)?;
        #[cfg(feature = "verifier-fingerprint")]
        capture::claim(|claims| {
            claims.binary = binary.as_ref().map(|binary| binary.capture(self.shape))
        });
        let claim = batch(&mut opening, arithmetic, binary);
        #[cfg(feature = "verifier-fingerprint")]
        capture::claim(|claims| claims.batched = Some(claim.capture(self.shape)));
        let (weights, target) =
            ring_switch::reduce_masked(&mut opening, self.shape, claim, self.binary_masks, None)?;
        let claim = PackedClaim {
            root: self.root.0,
            binding: self.binding,
            context: opening.context(),
            weights,
            target,
        };
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::Opening);
        beep::verify(self.policy, claim, opening.remaining()).then_some(())
    }
}

/// Each term is a factored row-by-column coefficient table. All weights are
/// derived from earlier challenges, public inputs and already bound messages.
#[inline(never)]
fn batch<'a>(
    exchange: &mut Exchange<'_>,
    mut arithmetic: SumClaimGf<'a>,
    binary: Option<SumClaimGf<'a>>,
) -> SumClaimGf<'a> {
    if let Some(mut binary) = binary {
        exchange
            .transcript
            .absorb_slice(&arithmetic.target.to_bytes());
        exchange.transcript.absorb_slice(&binary.target.to_bytes());
        let beta = exchange.transcript.field();
        arithmetic.target += beta * binary.target;
        arithmetic.mask_weights.resize(
            arithmetic.mask_weights.len().max(binary.mask_weights.len()),
            F::ZERO,
        );
        for (weight, coefficient) in arithmetic.mask_weights.iter_mut().zip(binary.mask_weights) {
            *weight += beta * coefficient;
        }
        for (_, columns) in &mut binary.terms {
            columns.iter_mut().for_each(|col| *col *= beta);
        }
        arithmetic.terms.extend(binary.terms);
        if let Some(mut weights) = binary.binary {
            weights.scale(beta);
            arithmetic.binary = Some(weights);
        }
        if let Some(mut projection) = binary.streamed {
            projection.scale(beta);
            arithmetic.streamed = Some(projection);
        }
    }
    arithmetic
}

/// The weights of a packed claim, from the descriptor of them that the opening transcript
/// absorbs: the number of occupied words, the point, the map and the weights of the masks.
/// `None` for a descriptor that no claim has.
#[cfg(feature = "verifier-fingerprint")]
pub(crate) fn packed_weights(
    occupied: usize,
    point: &[F],
    map: Vec<F>,
    masks: Vec<F>,
) -> Option<Vec<F>> {
    ring_switch::PackedWeights::from_descriptor(occupied, point, map, masks)
        .map(ring_switch::PackedWeights::into_dense)
}

// A compact nonce has sixteen bits. The first nonce with b bits of work
// exceeds them with probability about exp(-2^(16 - b)), or exp(-32) at
// eleven bits.
const COMPACT_WORK_BITS: u32 = 11;

/// Grind ceil(log2(3k)) bits for a block of k coordinates, where k is at
/// least one. The optimistic algebraic term is bounded by 3k / 2^128.
fn work_bits(coordinates: usize) -> u32 {
    (3 * coordinates - 1).ilog2() + 1
}

enum Wire<'a> {
    Prove(Vec<u8>),
    Verify(&'a [u8]),
}

impl Wire<'_> {
    fn new() -> Self {
        Self::Prove(Vec::new())
    }
}

pub(super) struct Exchange<'a> {
    pub(super) transcript: Blake2sTranscript,
    wire: Wire<'a>,
    compact_work: bool,
}

impl Exchange<'_> {
    /// Exchange consecutive values on the wire and absorb one length frame.
    fn fixed_width_group(
        &mut self,
        width: usize,
        count: usize,
        mut encode: impl FnMut(usize, &mut [u8]) -> Option<()>,
    ) -> Option<core::slice::ChunksExact<'_, u8>> {
        assert_ne!(width, 0);
        let len = width.checked_mul(count)?;
        let bytes = match &mut self.wire {
            Wire::Prove(proof) => {
                let start = proof.len();
                proof.resize(start.checked_add(len)?, 0);
                for (i, dst) in proof[start..].chunks_exact_mut(width).enumerate() {
                    if encode(i, dst).is_none() {
                        proof.truncate(start);
                        return None;
                    }
                }
                &proof[start..]
            }
            Wire::Verify(proof) => {
                let (bytes, rest) = proof.split_at_checked(len)?;
                *proof = rest;
                bytes
            }
        };
        self.transcript.absorb_slice(bytes);
        Some(bytes.chunks_exact(width))
    }

    fn message<const LEN: usize>(
        &mut self,
        produce: impl FnOnce() -> [u8; LEN],
    ) -> Option<[u8; LEN]> {
        let message = match &mut self.wire {
            Wire::Prove(bytes) => {
                let message = produce();
                bytes.extend_from_slice(&message);
                message
            }
            Wire::Verify(bytes) => {
                let (message, rest) = bytes.split_at_checked(LEN)?;
                *bytes = rest;
                message.try_into().ok()?
            }
        };
        self.transcript.absorb_slice(&message);
        Some(message)
    }

    fn field(&mut self, produce: impl FnOnce() -> F) -> Option<F> {
        self.message(|| produce().to_bytes()).map(F::from_bytes)
    }

    fn integer(&mut self, width: usize, produce: impl FnOnce() -> u128) -> Option<u128> {
        let mut bytes = [0; size_of::<u128>()];
        match &mut self.wire {
            Wire::Prove(proof) => {
                bytes = produce().to_le_bytes();
                if bytes[width..].iter().any(|&byte| byte != 0) {
                    return None;
                }
                proof.extend_from_slice(&bytes[..width]);
            }
            Wire::Verify(proof) => {
                let (message, rest) = proof.split_at_checked(width)?;
                bytes[..width].copy_from_slice(message);
                *proof = rest;
            }
        }
        self.transcript.absorb_slice(&bytes[..width]);
        Some(u128::from_le_bytes(bytes))
    }

    pub(super) fn challenge(&mut self, coordinates: usize) -> Option<Vec<F>> {
        self.challenge_with_work(coordinates, coordinates)
    }

    /// Sample `coordinates` field challenges after grinding `work_bits(degree)`
    /// bits of proof of work.
    pub(super) fn challenge_with_work(
        &mut self,
        coordinates: usize,
        degree: usize,
    ) -> Option<Vec<F>> {
        // An empty block samples nothing and needs no work.
        if coordinates == 0 {
            return Some(Vec::new());
        }
        debug_assert!(degree > 0);
        let bits = work_bits(degree);
        match &mut self.wire {
            Wire::Prove(bytes) => {
                let nonce = self.transcript.grind(bits);
                if self.compact_work {
                    // The local challenge work is small enough for a u16 nonce.
                    // The transcript still absorbs the nonce as a u64.
                    bytes.extend_from_slice(&u16::try_from(nonce).ok()?.to_le_bytes());
                } else {
                    bytes.extend_from_slice(&nonce.to_le_bytes());
                }
            }
            Wire::Verify(bytes) => {
                let nonce = if self.compact_work {
                    let (nonce, rest) = bytes.split_at_checked(2)?;
                    *bytes = rest;
                    u64::from(u16::from_le_bytes(nonce.try_into().ok()?))
                } else {
                    let (nonce, rest) = bytes.split_at_checked(8)?;
                    *bytes = rest;
                    u64::from_le_bytes(nonce.try_into().ok()?)
                };
                self.transcript.check_work(nonce, bits)?;
            }
        };
        Some(self.transcript.fields(coordinates))
    }

    pub(super) fn scalar(&mut self) -> Option<F> {
        Some(self.challenge(1)?[0])
    }

    pub(super) fn scalar_with_work(&mut self, degree: usize) -> Option<F> {
        Some(self.challenge_with_work(1, degree)?[0])
    }

    fn into_bytes(self) -> Vec<u8> {
        match self.wire {
            Wire::Prove(bytes) => bytes,
            Wire::Verify(_) => unreachable!(),
        }
    }

    fn remaining(&self) -> &[u8] {
        match self.wire {
            Wire::Prove(_) => unreachable!(),
            Wire::Verify(bytes) => bytes,
        }
    }

    fn completed_verifier_digest(&self) -> Option<[u8; 32]> {
        self.remaining()
            .is_empty()
            .then(|| self.transcript.digest())
    }

    fn context(&mut self) -> [u8; 32] {
        let mut context = [0; 32];
        self.transcript.fill_sampling_bytes(&mut context);
        context
    }
}

/// Precomputed 8x8 GF(2) bit-matrix representation of a [`BitLinearMap`] for
/// GFNI (`VGF2P8AFFINEQB`) evaluation.
///
/// `matrices[j][i]` encodes the 8x8 matrix mapping input byte `i` to output
/// byte `j` using Intel SDM `VGF2P8AFFINEQB` row ordering (`byte[7 - r]` holds
/// the mask for output bit `r`), stored row-major by output byte `j` so the
/// inner loop over input bytes `0..num_in_bytes` streams contiguously from L1.
struct GfniMatrices {
    num_in_bytes: usize,
    matrices: [[u64; 16]; 16],
}

impl GfniMatrices {
    fn from_tables(tables: &[[F; 256]]) -> Self {
        let num_in_bytes = tables.len().min(16);
        let mut matrices = [[0u64; 16]; 16];
        for (i, table) in tables[..num_in_bytes].iter().enumerate() {
            let basis: [[u8; 16]; 8] = core::array::from_fn(|c| table[1usize << c].to_bytes());
            for (j, out_row) in matrices.iter_mut().enumerate() {
                let mut rows = [0u8; 8];
                for r in 0..8 {
                    let mut row = 0u8;
                    for (c, col) in basis.iter().enumerate() {
                        row |= ((col[j] >> r) & 1) << c;
                    }
                    rows[7 - r] = row;
                }
                out_row[i] = u64::from_le_bytes(rows);
            }
        }
        Self {
            num_in_bytes,
            matrices,
        }
    }
}

struct HasGfni;

impl<S: zakura_simd::Simd> zakura_simd::Operation<S> for HasGfni {
    type Output = bool;

    #[inline(always)]
    fn portable(self, _s: S) -> bool {
        false
    }

    #[inline(always)]
    fn x86_v3c(self, _s: S) -> bool
    where
        S: zakura_simd::X86V3C,
    {
        true
    }
}

struct ApplyBitLinearMapTile<'a> {
    tables: &'a [[F; 256]],
    gfni: Option<&'a GfniMatrices>,
    src: &'a [F],
    dst: &'a mut [F],
}

#[inline(always)]
fn apply_lut_tile(tables: &[[F; 256]], src: &[F], dst: &mut [F]) {
    let lo_tables = &tables[..8.min(tables.len())];
    let hi_tables = if tables.len() > 8 {
        &tables[8..16.min(tables.len())]
    } else {
        &[]
    };
    for (&w, o) in src.iter().zip(dst.iter_mut()) {
        let lo = (w.bits() as u64).to_le_bytes();
        *o = lo
            .iter()
            .zip(lo_tables)
            .fold(F::ZERO, |s, (&b, t)| s + t[b as usize]);
    }
    if !hi_tables.is_empty() {
        for (&w, o) in src.iter().zip(dst.iter_mut()) {
            let hi = ((w.bits() >> 64) as u64).to_le_bytes();
            *o = hi
                .iter()
                .zip(hi_tables)
                .fold(*o, |s, (&b, t)| s + t[b as usize]);
        }
    }
}

/// Evaluates `BitLinearMap` in batches of `16 * S::U128_LANES` elements
/// (32 elements per batch on 256-bit `X86V3C`, 64 on 512-bit `X86V4C`) using
/// lane-local 16x16 byte transposes and `VGF2P8AFFINEQB`.
#[inline(always)]
fn apply_gfni_tile<S: zakura_simd::X86V3C>(
    s: S,
    gfni: &GfniMatrices,
    tables: &[[F; 256]],
    src: &[F],
    dst: &mut [F],
) {
    let n = gfni.num_in_bytes;
    let l = S::U128_LANES;
    let batch = 16 * l;
    let src_u128 = F::slice_as_u128(src);
    let dst_u128 = F::slice_as_u128_mut(dst);

    let mut base = 0;
    while base + batch <= src.len() {
        let rows: [S::U8; 16] =
            core::array::from_fn(|r| s.u128_to_u8(s.u128_load(&src_u128[base + r * l..])));
        let cols = zakura_simd::transpose::transpose_16x16_u8_in_lanes(s, rows);

        let mut out_cols = [s.u8_splat(0); 16];
        for (acc, mat_row) in out_cols.iter_mut().zip(&gfni.matrices) {
            let mut sum = s.u64_splat(0);
            let mut i = 0;
            while i + 2 <= n {
                let m0 = s.u64_to_u8(s.u64_splat(mat_row[i]));
                let m1 = s.u64_to_u8(s.u64_splat(mat_row[i + 1]));
                let t0 = s.u8_to_u64(s.u8_gf_affine::<0>(cols[i], m0));
                let t1 = s.u8_to_u64(s.u8_gf_affine::<0>(cols[i + 1], m1));
                sum = s.u64_eor3(sum, t0, t1);
                i += 2;
            }
            if i < n {
                let m = s.u64_to_u8(s.u64_splat(mat_row[i]));
                sum = s.u64_xor(sum, s.u8_to_u64(s.u8_gf_affine::<0>(cols[i], m)));
            }
            *acc = s.u64_to_u8(sum);
        }

        let out_rows = zakura_simd::transpose::transpose_16x16_u8_in_lanes(s, out_cols);
        for (r, row) in out_rows.into_iter().enumerate() {
            s.u128_store(s.u8_to_u128(row), &mut dst_u128[base + r * l..]);
        }
        base += batch;
    }
    if base < src.len() {
        apply_lut_tile(tables, &src[base..], &mut dst[base..]);
    }
}

impl<S: zakura_simd::Simd> zakura_simd::Operation<S> for ApplyBitLinearMapTile<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, _s: S) {
        apply_lut_tile(self.tables, self.src, self.dst);
    }

    #[inline(always)]
    fn x86_v3c(self, s: S)
    where
        S: zakura_simd::X86V3C,
    {
        let owned;
        let gfni = match self.gfni {
            Some(m) => m,
            None => {
                owned = GfniMatrices::from_tables(self.tables);
                &owned
            }
        };
        apply_gfni_tile(s, gfni, self.tables, self.src, self.dst);
    }
}

/// Lookup tables for a binary linear form in groups of eight coefficients.
pub(super) struct BitLinearMap {
    tables: Vec<[F; 256]>,
}

impl BitLinearMap {
    pub(super) fn new(coefficients: &[F]) -> Self {
        let tables = coefficients
            .chunks(8)
            .map(|bits| {
                let mut table = [F::ZERO; 256];
                for (i, &bit) in bits.iter().enumerate() {
                    let n = 1 << i;
                    for j in 0..n {
                        table[j + n] = table[j] + bit;
                    }
                }
                // The short final group has no coefficients for higher bits.
                for i in (1 << bits.len())..table.len() {
                    table[i] = table[i % (1 << bits.len())];
                }
                table
            })
            .collect();
        Self { tables }
    }

    pub(super) fn into_first_table(mut self) -> [F; 256] {
        self.tables.remove(0)
    }

    #[inline]
    pub(super) fn at(&self, offset: usize, mask: &[u8]) -> F {
        mask.iter()
            .zip(&self.tables[offset..])
            .fold(F::ZERO, |sum, (&byte, table)| sum + table[byte as usize])
    }

    pub(super) fn apply_slice(&self, input: &[F]) -> Vec<F> {
        use crate::multicore::prelude::*;
        let mut out = vec![F::ZERO; input.len()];
        if input.is_empty() || self.tables.is_empty() {
            return out;
        }
        if input.len() >= 32 && zakura_simd::dispatch(HasGfni) {
            let gfni = GfniMatrices::from_tables(&self.tables);
            const TILE: usize = 1024;
            #[cfg(feature = "multicore")]
            let iter = input.par_chunks(TILE).zip(out.par_chunks_mut(TILE));
            #[cfg(not(feature = "multicore"))]
            let iter = input.chunks(TILE).zip(out.chunks_mut(TILE));
            iter.for_each(|(src, dst)| {
                zakura_simd::dispatch(ApplyBitLinearMapTile {
                    tables: &self.tables,
                    gfni: Some(&gfni),
                    src,
                    dst,
                });
            });
            return out;
        }
        if crate::binary_field::opt_f_enabled() {
            const TILE: usize = 1024;
            #[cfg(feature = "multicore")]
            let iter = input.par_chunks(TILE).zip(out.par_chunks_mut(TILE));
            #[cfg(not(feature = "multicore"))]
            let iter = input.chunks(TILE).zip(out.chunks_mut(TILE));
            iter.for_each(|(src, dst)| apply_lut_tile(&self.tables, src, dst));
            return out;
        }
        input
            .into_par_iter()
            .map(|word| self.at(0, &word.to_bytes()))
            .collect()
    }
}

#[cfg(test)]
mod opening_tests {
    use super::*;

    #[test]
    fn reduction_digest_binds_one_ordered_frame_and_the_canonical_nonce() {
        let domain = FP64_REDUCTION_DOMAIN;
        let values = [[1, 2], [3, 4], [5, 6]];
        let flat = values.as_flattened();
        for compact_work in [false, true] {
            let mut prover = Exchange {
                transcript: Blake2sTranscript::with_domain(domain),
                wire: Wire::new(),
                compact_work,
            };
            let group = prover
                .fixed_width_group(2, values.len(), |i, dst| {
                    dst.copy_from_slice(&values[i]);
                    Some(())
                })
                .unwrap();
            assert!(group.eq(values.iter().map(|value| &value[..])));
            let mut reference = Blake2sTranscript::with_domain(domain);
            reference.absorb_slice(flat);
            assert_eq!(prover.transcript.digest(), reference.digest());
            let challenge = prover.challenge(1).unwrap();
            let digest = prover.transcript.digest();
            let mut wire = prover.into_bytes();
            assert_eq!(&wire[..flat.len()], flat);
            let nonce = &wire[flat.len()..];
            let mut canonical_nonce = [0; size_of::<u64>()];
            canonical_nonce[..nonce.len()].copy_from_slice(nonce);
            reference.absorb_slice(&canonical_nonce);
            assert_eq!(reference.fields(1), challenge);
            assert_eq!(reference.digest(), digest);

            wire.push(0);
            for trailing in [false, true] {
                let bytes = &wire[..wire.len() - usize::from(!trailing)];
                let mut verifier = Exchange {
                    transcript: Blake2sTranscript::with_domain(domain),
                    wire: Wire::Verify(bytes),
                    compact_work,
                };
                let group = verifier
                    .fixed_width_group(2, values.len(), |_, _| unreachable!())
                    .unwrap();
                assert!(group.eq(values.iter().map(|value| &value[..])));
                assert_eq!(verifier.challenge(1).unwrap(), challenge);
                assert_eq!(
                    verifier.completed_verifier_digest(),
                    (!trailing).then_some(digest)
                );
            }
        }
    }

    #[test]
    fn an_empty_challenge_block_needs_no_work() {
        let mut exchange = Exchange {
            transcript: Blake2sTranscript::with_domain("empty challenge test"),
            wire: Wire::new(),
            compact_work: false,
        };
        assert_eq!(exchange.challenge(0), Some(Vec::new()));
        assert!(exchange.into_bytes().is_empty());
    }

    #[test]
    fn bit_linear_map_gfni_matches_scalar_across_all_backends() {
        let mut state = 0x517c_c1b7_2722_0a95_9e37_79b9_7f4a_7c15_u128;
        let mut next = || {
            state = state
                .wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645)
                .wrapping_add(0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f);
            F::from_bits(state ^ (state >> 67))
        };

        for &ncoefs in &[0usize, 1, 5, 8, 13, 64, 71, 127, 128, 136] {
            let coefs: Vec<F> = (0..ncoefs).map(|_| next()).collect();
            let map = BitLinearMap::new(&coefs);
            let gfni = GfniMatrices::from_tables(&map.tables);

            for &len in &[0usize, 1, 7, 15, 31, 32, 33, 63, 64, 65, 97] {
                let input: Vec<F> = (0..len)
                    .map(|i| match i {
                        0 => F::ZERO,
                        1 => F::ONE,
                        2 => F::from_bits(u128::MAX),
                        _ => next(),
                    })
                    .collect();
                let expected: Vec<F> = input.iter().map(|w| map.at(0, &w.to_bytes())).collect();

                // Verify the public apply_slice API matches scalar BitLinearMap::at.
                assert_eq!(
                    map.apply_slice(&input),
                    expected,
                    "apply_slice ncoefs={ncoefs} len={len}"
                );

                // Verify every emulated backend (Scalar, Neon, ArmV9, X86V3,
                // X86V3C 32B GFNI, X86V4C 64B GFNI) produces identical outputs.
                struct CheckOp<'a> {
                    tables: &'a [[F; 256]],
                    gfni: &'a GfniMatrices,
                    input: &'a [F],
                }
                impl<S: zakura_simd::Simd> zakura_simd::Operation<S> for CheckOp<'_> {
                    type Output = Vec<F>;
                    fn portable(self, s: S) -> Vec<F> {
                        let mut dst = vec![F::ZERO; self.input.len()];
                        ApplyBitLinearMapTile {
                            tables: self.tables,
                            gfni: Some(self.gfni),
                            src: self.input,
                            dst: &mut dst,
                        }
                        .portable(s);
                        dst
                    }
                    fn x86_v3c(self, s: S) -> Vec<F>
                    where
                        S: zakura_simd::X86V3C,
                    {
                        let mut dst = vec![F::ZERO; self.input.len()];
                        ApplyBitLinearMapTile {
                            tables: self.tables,
                            gfni: Some(self.gfni),
                            src: self.input,
                            dst: &mut dst,
                        }
                        .x86_v3c(s);
                        dst
                    }
                }
                zakura_simd::check_consistent(|| CheckOp {
                    tables: &map.tables,
                    gfni: &gfni,
                    input: &input,
                });
                let got = zakura_simd::test_dispatch(CheckOp {
                    tables: &map.tables,
                    gfni: &gfni,
                    input: &input,
                });
                assert_eq!(got, expected, "check_consistent ncoefs={ncoefs} len={len}");
            }
        }
    }
}
