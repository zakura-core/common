//! Child of the copied `pcs::beep::compact_mask`: the public mixer as a
//! list of (position, pad index, scale), from the crate's own `visit`.
use super::{F, Layout, Seed};

pub(crate) fn mixer(layout: &Layout, seed: &Seed) -> Option<Vec<(usize, usize, F)>> {
    let mut out = Vec::new();
    layout.visit(seed, |pos, pad, scale| out.push((pos, pad, scale)))?;
    Some(out)
}
