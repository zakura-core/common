//! Test access to the address base and the commitment it contributes to.
use super::{Value, binary::Cells, pallas};
use crate::backend::halo2_gadgets::utilities::hinoki::rigidity;
use hinoki::CellAddress;

/// Let the test change the base independently of the computed group hash.
pub(super) fn diversified_base(point: Value<pallas::Affine>) -> Value<pallas::Affine> {
    rigidity::point("diversified base", point)
}

impl Cells {
    /// The extracted commitment follows both coordinates of each of the two points.
    pub(in super::super) fn commitment_cell(&self) -> CellAddress {
        const COMMITMENT: usize = 4;
        self.fields[COMMITMENT]
    }
}
