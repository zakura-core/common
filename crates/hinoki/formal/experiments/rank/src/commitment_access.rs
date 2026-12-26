//! Child of the copied `pcs::commitment`: full encoding with the crate's
//! own additive FFT (the same calls as `Code::commit`).
use super::{Code, F, NovelBasis};
use crate::multicore::prelude::*;

/// All rows of the interleaved codeword, `positions * lanes` symbols.
pub(crate) fn encode(code: Code, message: &[F]) -> Vec<F> {
    assert_eq!(message.len(), 1 << code.message_log);
    let log = code.message_log - code.lanes_log;
    let basis = NovelBasis::new(log);
    let twiddles = basis.twiddles(log);
    let mut codeword = vec![F::ZERO; code.positions() * code.lanes()];
    codeword
        .par_chunks_mut(message.len())
        .enumerate()
        .for_each(|(coset, block)| {
            block.copy_from_slice(message);
            let offset = F::from_bits((coset * (message.len() / code.lanes())) as u128);
            basis.evaluate_coset(block, code.lanes(), offset, &twiddles);
        });
    codeword
}

/// The crate's direct row evaluation, to cross-check `encode`.
pub(crate) fn evaluate_rows(code: Code, message: &[F], positions: &[usize]) -> Vec<F> {
    code.evaluate_rows(message, positions)
}

/// The sibling nodes of the multiproof for sorted distinct `positions`, as
/// (height, index at that height), from the crate's own tree walk.
pub(crate) fn sibling_nodes(positions: &[usize], leaves: usize) -> Vec<(usize, usize)> {
    let mut nodes = Vec::new();
    super::walk(positions, leaves.ilog2() as usize, |height, position, paired| {
        if !paired {
            nodes.push((height, position ^ 1));
        }
    });
    assert_eq!(nodes.len(), super::sibling_count(positions, leaves));
    nodes
}
