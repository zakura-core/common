//! Withdrawal limits and public input integrity for generated Sapling claims.
use alloc::string::String;
/// Whose keys a withdrawal is under.
#[derive(Clone, Copy, Debug)]
pub(in crate::pq_shielded) enum Holder {
    Child,
    SpendingKey,
    /// Only `ask` is known, so the limit applies.
    Exported,
}

pub(in crate::pq_shielded) fn sapling_withdrawal(
    holder: Holder,
    values: [u64; 2],
    limit: u64,
    public_input_changed: bool,
) -> Result<(), String> {
    if public_input_changed {
        return Err("a public input changed".into());
    }
    if matches!(holder, Holder::Exported) && values[0] + values[1] > limit {
        return Err("the withdrawal exceeds the limit".into());
    }
    Ok(())
}
