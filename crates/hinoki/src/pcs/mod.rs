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
    commitment::{Hash, Oracle, Seed},
};
use alloc::{vec, vec::Vec};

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
// This domain string is part of the transcript of existing fp64 proofs.
const FP64_REDUCTION_DOMAIN: &str = "Halo2 BitZ Akita reduction v1";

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
    /// within a compact opening's sixteen bits. Only nested temporary
    /// products grow that challenge, which batches four checks per layer.
    pub(super) fn fits_compact_work(self) -> bool {
        self.circuit
            .is_none_or(|circuit| work_bits(circuit.checks()) <= COMPACT_WORK_BITS)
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
    masking_seed: Seed,
    binary_masks: Vec<F>,
}

impl CommittedWitness {
    pub(super) fn new(policy: &Policy, witness: &Packed, mask_layout: BinaryMasks) -> Option<Self> {
        let (pairs, _) = witness.words.as_chunks::<2>();
        let mut message: Vec<_> = pairs
            .iter()
            .map(|&[lo, hi]| F::from_bits(u128::from(lo) | (u128::from(hi) << 64)))
            .collect();
        if message
            .get(mask_layout.witness_words..)?
            .iter()
            .any(|&w| w != F::ZERO)
        {
            return None;
        }
        let binary_masks = mask_layout.sample()?;
        message.truncate(mask_layout.witness_words);
        message.extend_from_slice(&binary_masks);
        let (message, masking_seed) = policy.prepare_message(&message)?;
        let oracle = policy.initial_params().commit(&message, None);
        Some(Self {
            message,
            oracle,
            masking_seed,
            binary_masks,
        })
    }

    pub(super) fn root(&self) -> Root {
        Root(self.oracle.root())
    }

    pub(super) fn binding(&self, policy: &Policy) -> Binding {
        policy.bind(self.root().0, &self.message, self.masking_seed)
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
        transcript.absorb_slice(b"masked GKR products v1");
        Exchange {
            transcript,
            wire,
            compact_work: self.compact_work,
        }
    }

    pub(super) fn prove(
        &self,
        layout: bitz::Layout,
        claim: &bitz::Claim<'_>,
        witness: &Packed,
        padded: &Packed,
        committed: &CommittedWitness,
    ) -> Result<PairedProof, &'static str> {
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
                masks: &committed.binary_masks,
            }),
        )
        .ok_or("masked fp64 bridge failed")?;
        #[cfg(feature = "std")]
        reduction.transcript.report_nonce_search("bitz");
        let reduction = reduction.into_bytes();
        let mut opening = self.exchange("Halo2 BitZ ring switch v1", Wire::new());
        #[cfg(feature = "std")]
        opening.transcript.track_nonce_search(trace);
        opening.transcript.absorb_slice(&reduction);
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
        let proof = beep::prove(self.policy, claim, &committed.message, &committed.oracle)
            .ok_or("BEEP opening failed")?;
        let mut opening = opening.into_bytes();
        opening.extend_from_slice(&proof);
        Ok(PairedProof { reduction, opening })
    }

    pub(super) fn verify_reduction(
        &self,
        layout: bitz::Layout,
        claim: &bitz::Claim<'_>,
        proof: &PairedProof,
    ) -> Option<SumClaimGf<'static>> {
        let mut reduction = self.exchange(FP64_REDUCTION_DOMAIN, Wire::Verify(&proof.reduction));
        let arithmetic = bitz::reduce(&mut reduction, layout, claim, None)?;
        reduction.remaining().is_empty().then_some(arithmetic)
    }

    pub(super) fn verify_opening(
        &self,
        arithmetic: SumClaimGf<'static>,
        proof: &PairedProof,
    ) -> Option<()> {
        let mut opening = self.exchange("Halo2 BitZ ring switch v1", Wire::Verify(&proof.opening));
        opening.transcript.absorb_slice(&proof.reduction);
        let binary = self.masked_binary_claim(&mut opening, None)?;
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
        // An empty block samples nothing and needs no work.
        if coordinates == 0 {
            return Some(Vec::new());
        }
        let bits = work_bits(coordinates);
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

    fn context(&mut self) -> [u8; 32] {
        let mut context = [0; 32];
        self.transcript.fill_sampling_bytes(&mut context);
        context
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

    pub(super) fn apply_slice(&self, input: &[F], parallel: bool) -> Vec<F> {
        #[cfg(feature = "multicore")]
        use crate::multicore::prelude::*;
        let mut out = vec![F::ZERO; input.len()];
        let apply_chunk = |src: &[F], dst: &mut [F]| {
            if crate::binary_field::opt_f_enabled() {
                let lo_tables = &self.tables[..8.min(self.tables.len())];
                let hi_tables = if self.tables.len() > 8 {
                    &self.tables[8..]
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
                return;
            }
            if let Ok(tables) = <&[[F; 256]; 16]>::try_from(self.tables.as_slice()) {
                for (&w, o) in src.iter().zip(dst.iter_mut()) {
                    let b = w.to_bytes();
                    let mut s0 = tables[0][b[0] as usize] + tables[1][b[1] as usize];
                    let mut s1 = tables[2][b[2] as usize] + tables[3][b[3] as usize];
                    let mut s2 = tables[4][b[4] as usize] + tables[5][b[5] as usize];
                    let mut s3 = tables[6][b[6] as usize] + tables[7][b[7] as usize];
                    s0 += tables[8][b[8] as usize] + tables[9][b[9] as usize];
                    s1 += tables[10][b[10] as usize] + tables[11][b[11] as usize];
                    s2 += tables[12][b[12] as usize] + tables[13][b[13] as usize];
                    s3 += tables[14][b[14] as usize] + tables[15][b[15] as usize];
                    *o = (s0 + s1) + (s2 + s3);
                }
            } else {
                for (&w, o) in src.iter().zip(dst.iter_mut()) {
                    *o = self.at(0, &w.to_bytes());
                }
            }
        };
        const TILE: usize = 2048;
        if parallel && input.len() >= 2 * TILE && crate::multicore::current_num_threads() > 1 {
            #[cfg(feature = "multicore")]
            input
                .par_chunks(TILE)
                .zip(out.par_chunks_mut(TILE))
                .for_each(|(src, dst)| apply_chunk(src, dst));
            #[cfg(not(feature = "multicore"))]
            apply_chunk(input, &mut out);
        } else {
            apply_chunk(input, &mut out);
        }
        out
    }
}

#[cfg(test)]
mod opening_tests {
    use super::*;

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
    fn bit_linear_map_apply_slice_matches_pointwise_in_serial_and_parallel() {
        let coeffs: Vec<_> = (0..128)
            .map(|i| F::from_bits((i as u128 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
            .collect();
        let map = BitLinearMap::new(&coeffs);
        let input: Vec<_> = (0..5000)
            .map(|i| F::from_bits((i as u128 + 7).wrapping_mul(0xbf58_476d_1ce4_e5b9)))
            .collect();
        let expected: Vec<_> = input.iter().map(|w| map.at(0, &w.to_bytes())).collect();
        assert_eq!(map.apply_slice(&input, false), expected);
        assert_eq!(map.apply_slice(&input, true), expected);
    }
}
