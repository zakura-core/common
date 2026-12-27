use group::{
    Curve,
    ff::{Field, PrimeField},
};

use super::{
    ActivePermutationSet, Argument, IdentityCells, ProvingKey, VerifyingKey, permutation_chunk_len,
};
#[cfg(any(feature = "multicore", feature = "orbits"))]
use super::{
    MAX_PREPARED_DIFFERENCE_COMMITMENT_TERMS, MAX_PREPARED_DIFFERENCE_COMMITMENTS,
    PreparedDifferenceCommitment,
};
use crate::{
    arithmetic::CurveAffine,
    plonk::{Any, Column, Error},
    poly::{
        EvaluationDomain, ProvingKeyTwiddles,
        commitment::{Blind, Params},
    },
};
/// Copy cycles after synthesis, without the scratch space used to merge them.
#[cfg(feature = "unstable-hinoki")]
#[derive(Debug)]
pub(crate) struct Mapping(pub(crate) Vec<Vec<(usize, usize)>>);

#[derive(Debug)]
pub(crate) struct Assembly {
    // For each kind of column, where the column with each index is in
    // `columns`, plus one. Zero for a column that is not there.
    positions: [Vec<u32>; 3],
    pub(crate) mapping: Vec<Vec<(usize, usize)>>,
    aux: Vec<Vec<(usize, usize)>>,
    sizes: Vec<Vec<usize>>,
}

impl Assembly {
    pub(crate) fn new(n: usize, p: &Argument) -> Self {
        // Initialize the copy vector to keep track of copy constraints in all
        // the permutation arguments.
        let mut columns = vec![];
        for i in 0..p.columns.len() {
            // Computes [(i, 0), (i, 1), ..., (i, n - 1)]
            columns.push((0..n).map(|j| (i, j)).collect());
        }

        // Before any equality constraints are applied, every cell in the permutation is
        // in a 1-cycle; therefore mapping and aux are identical, because every cell is
        // its own distinguished element.
        let mut positions: [Vec<u32>; 3] = Default::default();
        // The first of equal columns, as a search from the front finds it.
        for (position, column) in p.columns.iter().enumerate().rev() {
            let positions = &mut positions[Self::kind(column)];
            if positions.len() <= column.index() {
                positions.resize(column.index() + 1, 0);
            }
            positions[column.index()] = position as u32 + 1;
        }
        Assembly {
            positions,
            mapping: columns.clone(),
            aux: columns,
            sizes: vec![vec![1usize; n]; p.columns.len()],
        }
    }

    fn kind(column: &Column<Any>) -> usize {
        match column.column_type() {
            Any::Advice => 0,
            Any::Fixed => 1,
            Any::Instance => 2,
        }
    }

    /// Where `column` is among the columns of the permutation.
    fn position(&self, column: &Column<Any>) -> Option<usize> {
        let position = *self.positions[Self::kind(column)].get(column.index())?;
        (position != 0).then(|| position as usize - 1)
    }

    pub(crate) fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        let left_column = self
            .position(&left_column)
            .ok_or(Error::ColumnNotInPermutation(left_column))?;
        let right_column = self
            .position(&right_column)
            .ok_or(Error::ColumnNotInPermutation(right_column))?;

        // Check bounds
        if left_row >= self.mapping[left_column].len()
            || right_row >= self.mapping[right_column].len()
        {
            return Err(Error::BoundsFailure);
        }

        // See book/src/design/permutation.md for a description of this algorithm.

        let mut left_cycle = self.aux[left_column][left_row];
        let mut right_cycle = self.aux[right_column][right_row];

        // If left and right are in the same cycle, do nothing.
        if left_cycle == right_cycle {
            return Ok(());
        }

        if self.sizes[left_cycle.0][left_cycle.1] < self.sizes[right_cycle.0][right_cycle.1] {
            std::mem::swap(&mut left_cycle, &mut right_cycle);
        }

        // Merge the right cycle into the left one.
        self.sizes[left_cycle.0][left_cycle.1] += self.sizes[right_cycle.0][right_cycle.1];
        let mut i = right_cycle;
        loop {
            self.aux[i.0][i.1] = left_cycle;
            i = self.mapping[i.0][i.1];
            if i == right_cycle {
                break;
            }
        }

        let tmp = self.mapping[left_column][left_row];
        self.mapping[left_column][left_row] = self.mapping[right_column][right_row];
        self.mapping[right_column][right_row] = tmp;

        Ok(())
    }

    #[cfg(feature = "unstable-hinoki")]
    pub(crate) fn into_mapping(self) -> Mapping {
        Mapping(self.mapping)
    }

    pub(crate) fn build_vk<C: CurveAffine>(
        self,
        params: &Params<C>,
        domain: &EvaluationDomain<C::Scalar>,
        p: &Argument,
    ) -> VerifyingKey<C> {
        #[cfg(feature = "multicore")]
        use maybe_rayon::prelude::*;

        // Compute [omega^0, omega^1, ..., omega^{params.n - 1}]
        let mut omega_powers = Vec::with_capacity(params.n as usize);
        {
            let mut cur = C::Scalar::ONE;
            for _ in 0..params.n {
                omega_powers.push(cur);
                cur *= &domain.get_omega();
            }
        }

        // Compute [omega_powers * \delta^0, omega_powers * \delta^1, ..., omega_powers * \delta^m]
        let mut deltaomega = Vec::with_capacity(p.columns.len());
        {
            let mut cur = C::Scalar::ONE;
            for _ in 0..p.columns.len() {
                let mut omega_powers = omega_powers.clone();
                for o in &mut omega_powers {
                    *o *= &cur;
                }

                deltaomega.push(omega_powers);

                cur *= &C::Scalar::DELTA;
            }
        }

        // Pre-compute commitments for the URS.
        let mut permutation_polys = Vec::with_capacity(p.columns.len());
        for i in 0..p.columns.len() {
            // Computes the permutation polynomial based on the permutation
            // description in the assembly.
            let mut permutation_poly = domain.empty_lagrange();
            for (j, p) in permutation_poly.iter_mut().enumerate() {
                let (permuted_i, permuted_j) = self.mapping[i][j];
                *p = deltaomega[permuted_i][permuted_j];
            }

            permutation_polys.push(permutation_poly);
        }

        #[cfg(feature = "multicore")]
        let commitments_projective = permutation_polys
            .par_iter()
            .map(|polynomial| params.commit_lagrange(polynomial, Blind::default()))
            .collect::<Vec<_>>();
        #[cfg(not(feature = "multicore"))]
        let commitments_projective = permutation_polys
            .iter()
            .map(|polynomial| params.commit_lagrange(polynomial, Blind::default()))
            .collect::<Vec<_>>();
        let mut commitments = vec![C::identity(); commitments_projective.len()];
        C::Curve::batch_normalize(&commitments_projective, &mut commitments);
        VerifyingKey { commitments }
    }

    pub(crate) fn build_pk<C: CurveAffine>(
        self,
        params: &Params<C>,
        domain: &EvaluationDomain<C::Scalar>,
        p: &Argument,
        cs_degree: usize,
        blinding_factors: usize,
        fft_twiddles: &ProvingKeyTwiddles<C::Scalar>,
    ) -> ProvingKey<C> {
        // Retain the cells that the permutation leaves fixed. The prover can
        // cancel these factors before constructing each grand-product ratio.
        let identity_cells = IdentityCells::from_mapping(&self.mapping);
        let identity_columns = identity_cells.identity_columns(params.n as usize);

        // Compute [omega^0, omega^1, ..., omega^{params.n - 1}]
        let mut omega_powers = Vec::with_capacity(params.n as usize);
        {
            let mut cur = C::Scalar::ONE;
            for _ in 0..params.n {
                omega_powers.push(cur);
                cur *= &domain.get_omega();
            }
        }

        // Compute [omega_powers * \delta^0, omega_powers * \delta^1, ..., omega_powers * \delta^m]
        let mut deltaomega = Vec::with_capacity(p.columns.len());
        {
            let mut cur = C::Scalar::ONE;
            for _ in 0..p.columns.len() {
                let mut omega_powers = omega_powers.clone();
                for o in &mut omega_powers {
                    *o *= &cur;
                }

                deltaomega.push(omega_powers);

                cur *= &C::Scalar::DELTA;
            }
        }

        // Compute permutation polynomials, convert to coset form.
        let mut permutations = vec![];
        for i in 0..p.columns.len() {
            // Computes the permutation polynomial based on the permutation
            // description in the assembly.
            let mut permutation_poly = domain.empty_lagrange();
            for (j, p) in permutation_poly.iter_mut().enumerate() {
                let (permuted_i, permuted_j) = self.mapping[i][j];
                *p = deltaomega[permuted_i][permuted_j];
            }

            permutations.push(permutation_poly);
        }
        let chunk_len = permutation_chunk_len(cs_degree);
        let fraction_rows = params.n as usize - (blinding_factors + 1);
        let active_sets: Vec<ActivePermutationSet<C::Scalar>> = p
            .columns
            .chunks(chunk_len)
            .zip(identity_cells.chunks(chunk_len))
            .zip(deltaomega.chunks(chunk_len))
            .zip(permutations.chunks(chunk_len))
            .map(|(((columns, identity_cells), identities), permutations)| {
                ActivePermutationSet::from_columns(
                    columns,
                    identity_cells,
                    identities,
                    permutations,
                    fraction_rows,
                )
            })
            .collect();
        #[cfg(any(feature = "multicore", feature = "orbits"))]
        let prepared_difference_commitments = prepare_difference_commitments(
            params,
            &identity_cells,
            &active_sets,
            chunk_len,
            blinding_factors,
        );
        let (polys, cosets) =
            domain.batch_lagrange_to_coeff_and_extended(&permutations, fft_twiddles);
        ProvingKey {
            permutations,
            identity_columns,
            identity_cells,
            active_sets,
            #[cfg(any(feature = "multicore", feature = "orbits"))]
            prepared_difference_commitments,
            polys,
            cosets,
        }
    }
}

#[cfg(any(feature = "multicore", feature = "orbits"))]
fn prepare_difference_commitments<C: CurveAffine>(
    params: &Params<C>,
    identity_cells: &IdentityCells,
    active_sets: &[ActivePermutationSet<C::Scalar>],
    chunk_len: usize,
    blinding_factors: usize,
) -> Vec<Option<PreparedDifferenceCommitment<C>>> {
    let domain_size = params.n as usize;
    let fraction_rows = domain_size - (blinding_factors + 1);
    let mut retained_commitments = 0_usize;
    let mut retained_terms = 0_usize;
    let eligible = identity_cells
        .chunks(chunk_len)
        .zip(active_sets)
        .map(|(identity_cells, active)| {
            let active_rows = active.rows.len();
            let terms = 1 + active_rows + blinding_factors + 1;
            let eligible = IdentityCells::should_use_sparse(identity_cells, fraction_rows)
                && !active.rows.is_empty()
                && retained_commitments < MAX_PREPARED_DIFFERENCE_COMMITMENTS
                && retained_terms
                    .checked_add(terms)
                    .is_some_and(|terms| terms <= MAX_PREPARED_DIFFERENCE_COMMITMENT_TERMS);
            if eligible {
                retained_commitments += 1;
                retained_terms += terms;
            }
            eligible
        })
        .collect::<Vec<_>>();
    assert_eq!(eligible.len(), active_sets.len());
    if !eligible.iter().any(|&eligible| eligible) {
        return (0..active_sets.len()).map(|_| None).collect();
    }

    // For H_i = sum_{j=i}^{n-1} L_j, linearity gives
    //
    //   commit(z) = z_0 H_0 + sum_{i=1}^{n-1} (z_i - z_{i-1}) H_i.
    //
    // Sparse permutation products change only after an active row and in the
    // random tail. Build those fixed H_i values once during key generation.
    let mut suffix_sums = vec![C::Curve::default(); domain_size];
    let mut suffix_sum = C::Curve::default();
    for row in (0..domain_size).rev() {
        suffix_sum += params.g_lagrange[row];
        suffix_sums[row] = suffix_sum;
    }

    active_sets
        .iter()
        .zip(eligible)
        .map(|(active, eligible)| {
            if !eligible {
                return None;
            }

            let suffix_rows = std::iter::once(0)
                .chain(active.rows.iter().map(|active| active.row + 1))
                .chain(fraction_rows + 1..domain_size)
                .collect::<Vec<_>>();
            debug_assert!(suffix_rows.windows(2).all(|rows| rows[0] < rows[1]));

            let projective = suffix_rows
                .iter()
                .map(|&row| suffix_sums[row])
                .collect::<Vec<_>>();
            let mut bases = vec![C::identity(); projective.len()];
            C::Curve::batch_normalize(&projective, &mut bases);
            bases.push(params.w);
            Some(PreparedDifferenceCommitment { suffix_rows, bases })
        })
        .collect()
}
