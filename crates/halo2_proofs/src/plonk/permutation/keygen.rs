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
/// For each kind of column, where the column with each index is among the
/// columns of the permutation, plus one. Zero for a column that is not there.
type Positions = [Vec<u32>; 3];

fn positions(p: &Argument) -> Positions {
    let mut positions: Positions = Default::default();
    // The first of equal columns, as a search from the front finds it.
    for (position, column) in p.columns.iter().enumerate().rev() {
        let positions = &mut positions[kind(column)];
        if positions.len() <= column.index() {
            positions.resize(column.index() + 1, 0);
        }
        positions[column.index()] = position as u32 + 1;
    }
    positions
}

fn kind(column: &Column<Any>) -> usize {
    match column.column_type() {
        Any::Advice => 0,
        Any::Fixed => 1,
        Any::Instance => 2,
    }
}

/// Where `column` is among the columns of the permutation.
fn position(positions: &Positions, column: &Column<Any>) -> Option<usize> {
    let position = *positions[kind(column)].get(column.index())?;
    (position != 0).then(|| position as usize - 1)
}

/// Where the cells of a permutation are among all of its cells, by column
/// and then row. A copy is checked here when it is made, and its cycles can
/// be joined later and elsewhere.
#[cfg(feature = "unstable-hinoki")]
#[derive(Clone, Debug)]
pub(crate) struct Places {
    positions: Positions,
    rows: usize,
}

#[cfg(feature = "unstable-hinoki")]
impl Places {
    /// The places of the two cells of a copy.
    pub(crate) fn of(
        &self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(u32, u32), Error> {
        let left_column = position(&self.positions, &left_column)
            .ok_or(Error::ColumnNotInPermutation(left_column))?;
        let right_column = position(&self.positions, &right_column)
            .ok_or(Error::ColumnNotInPermutation(right_column))?;
        if left_row >= self.rows || right_row >= self.rows {
            return Err(Error::BoundsFailure);
        }
        // The cycles saw that every place fits when they were made.
        let place = |column: usize, row: usize| (column * self.rows + row) as u32;
        Ok((place(left_column, left_row), place(right_column, right_row)))
    }
}

/// The copy cycles of a circuit, kept for the cells that a copy names.
///
/// A circuit copies few of its cells, and [`Assembly`] writes three tables
/// of every cell before the first copy. This keeps a number for each cell,
/// zero until a copy names the cell, and what [`Assembly`] keeps for a cell
/// only for the cells that have a number. The cycles are the ones that
/// [`Assembly`] makes of the same copies, each in the same order.
///
/// A cell is a position among the columns of the permutation and a row.
#[cfg(feature = "unstable-hinoki")]
#[derive(Debug)]
pub struct CopyCycles {
    positions: Positions,
    columns: usize,
    rows: usize,
    // For each cell, by column and then row, its number plus one, or zero
    // for a cell that no copy has named.
    numbers: Vec<u32>,
    // A bit for each cell that has a number, to list them in order.
    named: Vec<u64>,
    // For each number, the cell.
    cells: Vec<usize>,
    // The next cell of the cycle, the one that stands for the cycle, and
    // the size of the cycle that the cell stands for, each as a number.
    next: Vec<u32>,
    head: Vec<u32>,
    size: Vec<u32>,
}

#[cfg(feature = "unstable-hinoki")]
impl CopyCycles {
    pub(crate) fn new(rows: usize, p: &Argument) -> Result<Self, Error> {
        let columns = p.columns.len();
        let cells = columns.checked_mul(rows).ok_or(Error::BoundsFailure)?;
        // A cell has a number of 32 bits, and so does its place.
        if u32::try_from(cells).is_err() {
            return Err(Error::BoundsFailure);
        }
        Ok(Self {
            positions: positions(p),
            columns,
            rows,
            // All zero, so the allocator hands the rows out untouched.
            numbers: vec![0; cells],
            named: vec![0; cells.div_ceil(u64::BITS as usize)],
            cells: Vec::new(),
            next: Vec::new(),
            head: Vec::new(),
            size: Vec::new(),
        })
    }

    /// The number of `cell`, which gets the next one if it has none.
    fn number(&mut self, cell: u32) -> u32 {
        if let Some(number) = self.numbers[cell as usize].checked_sub(1) {
            return number;
        }
        // Before any copy, a cell is alone in its cycle and stands for it.
        // There are fewer cells than numbers of 32 bits, so this fits.
        let number = self.cells.len() as u32;
        self.numbers[cell as usize] = number + 1;
        self.named[cell as usize / u64::BITS as usize] |= 1 << (cell % u64::BITS);
        self.cells.push(cell as usize);
        self.next.push(number);
        self.head.push(number);
        self.size.push(1);
        number
    }

    /// What finds the places of cells, for [`Self::join`].
    pub(crate) fn places(&self) -> Places {
        Places {
            positions: self.positions.clone(),
            rows: self.rows,
        }
    }

    /// Copy one cell to another, checked and joined at once.
    #[cfg(test)]
    pub(crate) fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        let places = Places {
            positions: core::mem::take(&mut self.positions),
            rows: self.rows,
        };
        let found = places.of(left_column, left_row, right_column, right_row);
        self.positions = places.positions;
        let (left, right) = found?;
        self.join(left, right);
        Ok(())
    }

    /// Copy the cell at one place to the cell at another. The places are
    /// those that [`Places::of`] gives.
    pub(crate) fn join(&mut self, left: u32, right: u32) {
        let left = self.number(left);
        let right = self.number(right);

        // The same steps as `Assembly::copy`, on numbers in place of cells.
        let mut left_cycle = self.head[left as usize];
        let mut right_cycle = self.head[right as usize];
        if left_cycle == right_cycle {
            return;
        }
        if self.size[left_cycle as usize] < self.size[right_cycle as usize] {
            core::mem::swap(&mut left_cycle, &mut right_cycle);
        }
        self.size[left_cycle as usize] += self.size[right_cycle as usize];
        let mut i = right_cycle;
        loop {
            self.head[i as usize] = left_cycle;
            i = self.next[i as usize];
            if i == right_cycle {
                break;
            }
        }
        self.next.swap(left as usize, right as usize);
    }

    /// Drop what only merging cycles needed.
    pub(crate) fn finish(mut self) -> Self {
        self.head = Vec::new();
        self.size = Vec::new();
        self
    }

    /// The number of columns of the permutation.
    pub fn columns(&self) -> usize {
        self.columns
    }

    /// The number of rows of each column.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The cell after the one at `row` of `column` in its copy cycle. A
    /// cell that no copy names is alone in its cycle.
    ///
    /// # Panics
    ///
    /// Panics if the cell is not one of the permutation.
    pub fn next(&self, column: usize, row: usize) -> (usize, usize) {
        assert!(column < self.columns && row < self.rows);
        match self.numbers[column * self.rows + row].checked_sub(1) {
            None => (column, row),
            Some(number) => {
                let cell = self.cells[self.next[number as usize] as usize];
                (cell / self.rows, cell % self.rows)
            }
        }
    }

    /// The cells of the copy cycle of the cell at `row` of `column`, from
    /// that cell on, in the order that [`Self::next`] gives them, or `None`
    /// if the cell is alone in its cycle.
    ///
    /// Following a cycle with [`Self::next`] looks each cell up among all
    /// the cells of the circuit. This looks the first one up, and follows
    /// the cycle among the cells that a copy names.
    ///
    /// # Panics
    ///
    /// Panics if the cell is not one of the permutation.
    pub fn cycle(
        &self,
        column: usize,
        row: usize,
    ) -> Option<impl Iterator<Item = (usize, usize)> + '_> {
        assert!(column < self.columns && row < self.rows);
        let first = self.numbers[column * self.rows + row].checked_sub(1)?;
        if self.next[first as usize] == first {
            return None;
        }
        let rows = self.rows;
        let mut at = Some(first);
        Some(core::iter::from_fn(move || {
            let number = at?;
            let next = self.next[number as usize];
            at = (next != first).then_some(next);
            let cell = self.cells[number as usize];
            Some((cell / rows, cell % rows))
        }))
    }

    /// The cells that a copy names, by column and then row. Every cell
    /// whose cycle has another cell is one of them.
    pub fn named(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let rows = self.rows;
        (self.named.iter().enumerate()).flat_map(move |(word, &bits)| {
            let mut bits = bits;
            core::iter::from_fn(move || {
                (bits != 0).then(|| {
                    let cell = word * u64::BITS as usize + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    (cell / rows, cell % rows)
                })
            })
        })
    }
}

#[derive(Debug)]
pub(crate) struct Assembly {
    positions: Positions,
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
        Assembly {
            positions: positions(p),
            mapping: columns.clone(),
            aux: columns,
            sizes: vec![vec![1usize; n]; p.columns.len()],
        }
    }

    /// Where `column` is among the columns of the permutation.
    fn position(&self, column: &Column<Any>) -> Option<usize> {
        position(&self.positions, column)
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

#[cfg(all(test, feature = "unstable-hinoki"))]
mod tests {
    use super::*;
    use crate::plonk::ConstraintSystem;
    use pasta_curves::Fp;

    /// The cycles that are kept for the copied cells are the ones that the
    /// tables of every cell hold, cell for cell, whether a cycle is followed
    /// a cell at a time or whole, and the cells that they list are every
    /// cell that a copy named, in order.
    #[test]
    fn the_cycles_of_the_copied_cells_are_those_of_the_tables() {
        const ROWS: usize = 64;
        let mut cs = ConstraintSystem::<Fp>::default();
        let advice = [(); 3].map(|()| cs.advice_column());
        let columns: Vec<Column<Any>> = (advice.into_iter().map(Column::<Any>::from))
            .chain([cs.fixed_column().into(), cs.instance_column().into()])
            .collect();
        for &column in &columns {
            cs.enable_equality(column);
        }
        let argument = &cs.permutation;
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = |below: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % below as u64) as usize
        };
        for copies in [0, 1, 40, 400, 4000] {
            let mut tables = Assembly::new(ROWS, argument);
            let mut cycles = CopyCycles::new(ROWS, argument).unwrap();
            let mut named = vec![false; columns.len() * ROWS];
            for _ in 0..copies {
                // Few rows, so that cycles grow long and merge often.
                let [left, right] = [(); 2].map(|()| (next(columns.len()), next(ROWS / 4)));
                // Now and then a cell is copied to itself.
                let right = if next(16) == 0 { left } else { right };
                (tables.copy(columns[left.0], left.1, columns[right.0], right.1)).unwrap();
                (cycles.copy(columns[left.0], left.1, columns[right.0], right.1)).unwrap();
                for (column, row) in [left, right] {
                    named[column * ROWS + row] = true;
                }
            }
            let cycles = cycles.finish();
            assert_eq!((cycles.columns(), cycles.rows()), (columns.len(), ROWS));
            for (column, mapping) in tables.mapping.iter().enumerate() {
                for (row, &target) in mapping.iter().enumerate() {
                    assert_eq!(cycles.next(column, row), target);
                    // The cycle of a cell is the cells that following it
                    // from the cell gives, and no cycle for a cell alone.
                    let mut followed = vec![(column, row)];
                    let mut at = target;
                    while at != (column, row) {
                        followed.push(at);
                        at = cycles.next(at.0, at.1);
                    }
                    let cycle = cycles.cycle(column, row).map(Iterator::collect::<Vec<_>>);
                    assert_eq!(cycle, (followed.len() > 1).then_some(followed));
                }
            }
            let expected: Vec<_> = (0..named.len())
                .filter(|&cell| named[cell])
                .map(|cell| (cell / ROWS, cell % ROWS))
                .collect();
            assert_eq!(cycles.named().collect::<Vec<_>>(), expected);
        }
    }

    #[test]
    fn a_copy_outside_the_permutation_is_refused() {
        let mut cs = ConstraintSystem::<Fp>::default();
        let inside: Column<Any> = cs.advice_column().into();
        let outside: Column<Any> = cs.advice_column().into();
        cs.enable_equality(inside);
        let mut cycles = CopyCycles::new(8, &cs.permutation).unwrap();
        assert!(cycles.copy(inside, 0, inside, 7).is_ok());
        assert!(matches!(
            cycles.copy(inside, 0, inside, 8),
            Err(Error::BoundsFailure)
        ));
        assert!(matches!(
            cycles.copy(inside, 0, outside, 0),
            Err(Error::ColumnNotInPermutation(_))
        ));
    }
}
