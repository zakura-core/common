//! Expected behavior for single edits to honest Orchard spends.
use alloc::{format, string::String};
/// Something to change in an honest spend, by the index of an input.
#[derive(Clone, Copy, Debug)]
pub(in crate::pq_shielded) enum Edit {
    Nothing,
    /// The input says that its address is under the other viewing key of the wallet.
    Scope(usize),
    /// The note was sent with another ephemeral key.
    EphemeralKey(usize),
    /// The input and the next one have each other's paths.
    Paths(usize),
    /// One sibling on the path differs.
    Sibling(usize, usize),
    /// A public input is one more than it should be: an anchor limb, what an input reveals,
    /// the balance or a word of the commitment.
    Public(usize, usize),
}

/// Dummy inputs need no membership proof. Scope and ephemeral key edits target real inputs.
pub(in crate::pq_shielded) fn orchard_spend(values: &[u64], edit: Edit) -> Result<(), String> {
    let valid = match edit {
        Edit::Nothing => true,
        Edit::Paths(i) => values[i] == 0 && values[(i + 1) % values.len()] == 0,
        Edit::Sibling(i, _) => values[i] == 0,
        Edit::Scope(_) | Edit::EphemeralKey(_) | Edit::Public(..) => false,
    };
    valid.then_some(()).ok_or_else(|| format!("{edit:?}"))
}
