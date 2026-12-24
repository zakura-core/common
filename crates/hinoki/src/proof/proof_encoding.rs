//! Proof wire encoding, including the framing for the packed-witness opening.

use crate::pcs::{Binding, PairedProof, Root};
use alloc::vec::Vec;

use super::{
    HinokiKey, HinokiProof,
    reductions::{
        fp64_bit_sumcheck,
        sumcheck::{Round, SumcheckField},
    },
};

pub(super) struct BorrowedProof<'a> {
    pub(super) root: Root,
    pub(super) binding: Binding,
    pub(super) nonce: u64,
    pub(super) pallas: &'a [u8],
    pub(super) bits: fp64_bit_sumcheck::Proof,
    pub(super) reduction: &'a [u8],
    pub(super) opening: &'a [u8],
}

pub(super) fn parse_borrowed<'a>(
    key: &HinokiKey,
    mut bytes: &'a [u8],
) -> Option<BorrowedProof<'a>> {
    let root = Root(take(&mut bytes)?);
    let binding = Binding {
        mixer_seed: take(&mut bytes)?,
        values: take(&mut bytes)?,
    };
    let nonce = u64::from_le_bytes(take(&mut bytes)?);

    // Borrow the payloads until all sizes and framing have been checked.
    let pallas = read_stream(&mut bytes)?;
    if pallas.len() != key.pallas.proof_len() {
        return None;
    }
    let rounds = key.shape.log_bits();
    let (bits, mut bytes) =
        bytes.split_at_checked(fp64_bit_sumcheck::Proof::encoded_len(rounds))?;
    let reduction = read_stream(&mut bytes)?;
    let opening = read_stream(&mut bytes)?;
    let (reduction_len, prefix_len) = key.binary_masks.proof_lengths(
        key.opening,
        key.relation.binary.sumcheck_counts().0,
        key.relation.compact_opening_work(),
    );
    let beep_len = opening.len().checked_sub(prefix_len)?;
    if !bytes.is_empty()
        || reduction.len() != reduction_len
        || !key.beep.accepts_proof_len(beep_len)
    {
        return None;
    }
    let bits = fp64_bit_sumcheck::Proof::read(bits, rounds)?;
    Some(BorrowedProof {
        root,
        binding,
        nonce,
        pallas,
        bits,
        reduction,
        opening,
    })
}

impl HinokiProof {
    /// Serialize the masked proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = if cfg!(feature = "experimental-circuit") {
            let total = self.root.0.len()
                + self.binding.mixer_seed.len()
                + self.binding.values.len()
                + size_of::<u64>()
                + (size_of::<u32>() + self.pallas.len())
                + fp64_bit_sumcheck::Proof::encoded_len(self.bits.rounds_len())
                + (size_of::<u32>() + self.opening.reduction.len())
                + (size_of::<u32>() + self.opening.opening.len());
            let mut out = Vec::with_capacity(total);
            out.extend_from_slice(&self.root.0);
            out
        } else {
            self.root.0.to_vec()
        };
        bytes.extend_from_slice(&self.binding.mixer_seed);
        bytes.extend_from_slice(&self.binding.values);
        bytes.extend_from_slice(&self.nonce.to_le_bytes());
        write_stream(&mut bytes, &self.pallas);
        self.bits.write(&mut bytes);
        write_stream(&mut bytes, &self.opening.reduction);
        write_stream(&mut bytes, &self.opening.opening);
        bytes
    }

    /// Decode a proof with the stream lengths allowed by this key.
    /// Verification checks the exact Merkle paths derived from the transcript.
    pub fn from_bytes(key: &HinokiKey, bytes: &[u8]) -> Option<Self> {
        let parsed = parse_borrowed(key, bytes)?;
        Some(Self {
            root: parsed.root,
            binding: parsed.binding,
            nonce: parsed.nonce,
            pallas: parsed.pallas.to_vec(),
            bits: parsed.bits,
            opening: PairedProof {
                reduction: parsed.reduction.to_vec(),
                opening: parsed.opening.to_vec(),
            },
        })
    }
}

pub(super) fn take<const N: usize>(bytes: &mut &[u8]) -> Option<[u8; N]> {
    let (first, last) = bytes.split_at_checked(N)?;
    *bytes = last;
    first.try_into().ok()
}

pub(super) fn write_rounds<S: SumcheckField>(bytes: &mut Vec<u8>, rounds: &[Round<S>]) {
    for round in rounds {
        for coefficient in round.coefficients {
            bytes.extend_from_slice(coefficient.encode().as_ref());
        }
        bytes.extend_from_slice(&round.nonce.to_le_bytes());
    }
}

pub(super) fn read_rounds<S: SumcheckField>(
    bytes: &mut &[u8],
    count: usize,
) -> Option<Vec<Round<S>>> {
    (0..count)
        .map(|_| {
            let coefficients = [S::decode(bytes)?, S::decode(bytes)?];
            Some(Round {
                coefficients,
                nonce: u64::from_le_bytes(take(bytes)?),
            })
        })
        .collect()
}

pub(super) fn write_stream(bytes: &mut Vec<u8>, stream: &[u8]) {
    bytes.extend_from_slice(&u32::try_from(stream.len()).unwrap().to_le_bytes());
    bytes.extend_from_slice(stream);
}

fn read_stream<'a>(bytes: &mut &'a [u8]) -> Option<&'a [u8]> {
    let length = u32::from_le_bytes(take(bytes)?) as usize;
    let (first, last) = bytes.split_at_checked(length)?;
    *bytes = last;
    Some(first)
}
