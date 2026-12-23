//! 64-bit words that a binary circuit gives to the Pallas relation.

use halo2_proofs::{
    circuit::{Layouter, Value},
    plonk::{Advice, Column, ConstraintSystem, Error},
};
use pasta_curves::pallas;

use super::{reduction::CheckedWord, rigidity::Witness};

/// A column of words that only a binary circuit constrains.
///
/// Key generation fails unless the binary circuit binds exactly 64 bits to each assigned
/// cell. That binding is what makes the word a [`CheckedWord`].
#[derive(Clone, Copy, Debug)]
pub struct BoundWordsConfig {
    column: Column<Advice>,
}

impl BoundWordsConfig {
    /// Configures the column, and requires its bindings.
    pub fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self {
        let column = meta.advice_column();
        meta.enable_equality(column);
        meta.require_exact_binary_bindings(column, u64::BITS as usize, &[]);
        Self { column }
    }

    /// The column whose cells the binary circuit binds.
    pub fn column(&self) -> Column<Advice> {
        self.column
    }

    /// Witness words on the first rows of a region named `region`.
    pub fn witness<const N: usize>(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        words: Value<[u64; N]>,
    ) -> Result<[CheckedWord; N], Error> {
        layouter.assign_region(
            || region,
            |mut region| {
                let words = (0..N)
                    .map(|row| {
                        region
                            .witness(
                                || "bound word",
                                self.column,
                                row,
                                || words.map(|words| pallas::Base::from(words[row])),
                            )
                            .map(CheckedWord)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(words.try_into().unwrap())
            },
        )
    }
}
