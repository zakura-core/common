//! Group membership is authorization data. Validate it independently of the
//! signature, including for scripts that perform no signature checks.
use super::PqInputError::{self, InvalidGroup};
use crate::transaction::v7::PqTxOut;
use alloc::vec::Vec;

/// Return positions only at leaders, in increasing PQ input order. A missing
/// script is allowed during signing, before the finalizer writes it.
pub(crate) fn members(
    inputs: impl ExactSizeIterator<Item = (Option<u16>, u32, Option<bool>)>,
) -> Result<Vec<Vec<usize>>, PqInputError> {
    let mut positions = alloc::vec![Vec::new(); inputs.len()];
    let mut sequences = Vec::with_capacity(inputs.len());
    for (index, (first, sequence, empty)) in inputs.enumerate() {
        sequences.push(sequence);
        if let Some(first) = first {
            let first = usize::from(first);
            if first > index
                || index > usize::from(u16::MAX)
                || (first != index && positions[first].is_empty())
                || sequences[first] != sequence
                || empty.is_some_and(|empty| empty != (index != first))
            {
                return Err(InvalidGroup);
            }
            positions[first].push(index);
        }
    }
    if positions.iter().any(|group| group.len() == 1) {
        return Err(InvalidGroup);
    }
    Ok(positions)
}

/// Amounts may differ. Every member must require the same script and scheme.
pub(crate) fn check_coins(groups: &[Vec<usize>], coins: &[PqTxOut]) -> Result<(), PqInputError> {
    for group in groups {
        if let Some((&first, rest)) = group.split_first() {
            let lock = coins[first].pq_output();
            if rest.iter().any(|&i| coins[i].pq_output() != lock) {
                return Err(InvalidGroup);
            }
        }
    }
    Ok(())
}
