//! Circuit data for a proof system in another crate.
//!
//! The `zakura-hinoki` crate proves Halo 2 circuits with its own key generation
//! and prover. This module gives it the synthesized circuit and the witness cells
//! that it selects. It is not meant for circuits, and it can change in any release.
//!
//! Table columns appear only as indices and in expressions. A circuit that could
//! recover the fixed column of a [`TableColumn`] could assign the table without
//! filling its unused rows.
//!
//! [`TableColumn`]: super::TableColumn

use alloc::vec::Vec;
use ff::Field;

use super::circuit::{
    Advice, AdviceQuery, Column, ConstraintSystem, Fixed, FixedQuery, InstanceQuery,
};
use crate::poly::Rotation;

#[cfg(feature = "std")]
pub use super::keygen::assembly::{Assembled, Assembly, FixedColumn, assemble};
#[cfg(feature = "std")]
pub use super::permutation::keygen::CopyCycles;
pub use super::{
    lookup::Argument as LookupArgument,
    witness::{AdviceSelection, synthesize_selected_advice},
};

/// Returns the index of an advice column.
pub fn advice_column_index(column: Column<Advice>) -> usize {
    column.index()
}

/// Returns the fixed columns for constants, which a floor planner needs.
pub fn constant_columns<F: Field>(cs: &ConstraintSystem<F>) -> Vec<Column<Fixed>> {
    cs.constants.clone()
}

macro_rules! query_accessors {
    ($($query:ident),*) => {$(
        impl $query {
            /// Returns the index of the queried column.
            #[cfg_attr(docsrs, doc(cfg(feature = "unstable-hinoki")))]
            pub fn column_index(&self) -> usize {
                self.column_index
            }

            /// Returns the rotation of the query.
            #[cfg_attr(docsrs, doc(cfg(feature = "unstable-hinoki")))]
            pub fn rotation(&self) -> Rotation {
                self.rotation
            }
        }
    )*};
}
query_accessors!(FixedQuery, AdviceQuery, InstanceQuery);
