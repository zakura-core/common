use super::Expression;
use alloc::{vec, vec::Vec};
use ff::Field;

/// This describes a selector and where it is activated.
#[derive(Debug, Clone)]
pub struct SelectorDescription {
    /// The selector that this description references, by index.
    pub selector: usize,

    /// The vector of booleans defining which rows are active for this selector.
    pub activations: Vec<bool>,

    /// The maximum degree of a gate involving this selector, including the
    /// virtual selector itself. This means this will be at least 1 for any
    /// expression containing a simple selector, even if that selector is not
    /// multiplied by anything.
    pub max_degree: usize,
}

/// This describes the assigned combination of a particular selector as well as
/// the expression it should be substituted with.
#[derive(Debug, Clone)]
pub struct SelectorAssignment<F> {
    /// The selector that this structure references, by index.
    pub selector: usize,

    /// The combination this selector was assigned to
    pub combination_index: usize,

    /// The expression we wish to substitute with
    pub expression: Expression<F>,

    /// The number of selectors represented by the combination column.
    pub(super) combination_len: usize,

    /// The root assigned to this selector within its combination.
    pub(super) assigned_root: usize,
}

/// The rows from the first that a selector is enabled on to the last, and no
/// rows for a selector that is enabled on none.
fn enabled_span(activations: &[bool]) -> core::ops::Range<usize> {
    let Some(first) = activations.iter().position(|&enabled| enabled) else {
        return 0..0;
    };
    let last = activations.iter().rposition(|&enabled| enabled);
    first..last.map_or(first, |last| last + 1)
}

/// This function takes a vector that defines each selector as well as a closure
/// used to allocate new fixed columns, and returns the assignment of each
/// combination as well as details about each selector assignment.
///
/// This function takes
/// * `selectors`, a vector of `SelectorDescription`s that describe each
///   selector
/// * `max_degree`, the maximum allowed degree of any gate
/// * `allocate_fixed_columns`, a closure that constructs a new fixed column and
///   queries it at Rotation::cur(), returning the expression
///
/// and returns `Vec<Vec<F>>` containing the assignment of each new fixed column
/// (which each correspond to a combination) as well as a vector of
/// `SelectorAssignment` that the caller can use to perform the necessary
/// substitutions to the constraint system.
///
/// With `whole_columns` a column has a row for each row of the selectors.
/// Without, it ends with the last row that one of its selectors is enabled
/// on, and the rows after that are zero: a selector is enabled on few of the
/// rows of a circuit, and a caller that can do without the zeros is spared
/// writing them.
///
/// This function is completely deterministic.
pub fn process<F: Field, E>(
    mut selectors: Vec<SelectorDescription>,
    max_degree: usize,
    whole_columns: bool,
    mut allocate_fixed_column: E,
) -> (Vec<Vec<F>>, Vec<SelectorAssignment<F>>)
where
    E: FnMut() -> Expression<F>,
{
    if selectors.is_empty() {
        // There is nothing to optimize.
        return (vec![], vec![]);
    }

    // The length of all provided selectors must be the same.
    let n = selectors[0].activations.len();
    assert!(selectors.iter().all(|a| a.activations.len() == n));

    // What each new column is made of. The column of a selector by itself
    // has a row for each of these rows of the selector. The column of a
    // combination has this many rows, and for each of its selectors the
    // value that the column has where the selector is enabled. The columns
    // are written last, beside each other: they are most of what this
    // function writes, and none depends on another.
    let mut combinations: Vec<Vec<bool>> = vec![];
    let mut combined: Vec<(usize, Vec<(usize, F)>)> = vec![];
    let mut selector_assignments = vec![];

    // All provided selectors of degree 0 are assumed to be either concrete
    // selectors or do not appear in a gate. Let's address these first.
    selectors.retain_mut(|selector| {
        if selector.max_degree == 0 {
            // This is a complex selector, or a selector that does not appear in any
            // gate constraint.
            let expression = allocate_fixed_column();

            let end = if whole_columns {
                n
            } else {
                enabled_span(&selector.activations).end
            };
            let combination_index = combinations.len();
            let mut activations = core::mem::take(&mut selector.activations);
            activations.truncate(end);
            combinations.push(activations);
            selector_assignments.push(SelectorAssignment {
                selector: selector.selector,
                combination_index,
                expression,
                combination_len: 1,
                assigned_root: 1,
            });

            false
        } else {
            true
        }
    });

    // All of the remaining `selectors` are simple. Let's try to combine them.
    // First, we compute the exclusion matrix that has (j, k) = true if selector
    // j and selector k conflict -- that is, they are both enabled on the same
    // row. This matrix is symmetric and the diagonal entries are false, so we
    // only need to store the lower triangular entries.
    //
    // Every pair of selectors is compared, but only over the rows between
    // the first and the last that both are enabled on: a selector is
    // enabled on the rows of its gates, which are few of the rows of a
    // circuit. Those rows are read eight at a time, and each selector is
    // compared with the ones before it on its own worker.
    fn conflict(left: &[bool], right: &[bool]) -> bool {
        let word = |bits: &[bool; 8]| u64::from_ne_bytes(bits.map(u8::from));
        let (left, left_rest) = left.as_chunks::<8>();
        let (right, right_rest) = right.as_chunks::<8>();
        (left.iter().zip(right)).any(|(l, r)| word(l) & word(r) != 0)
            || (left_rest.iter().zip(right_rest)).any(|(l, r)| l & r)
    }
    let spans: Vec<_> = (selectors.iter())
        .map(|selector| enabled_span(&selector.activations))
        .collect();
    // Row `i` says which of the selectors before selector `i` it conflicts with.
    let exclusions = |i: usize| -> Vec<bool> {
        let rows = &selectors[i].activations;
        (selectors[..i].iter().zip(&spans))
            .map(|(other, span)| {
                let both = span.start.max(spans[i].start)..span.end.min(spans[i].end);
                both.start < both.end && conflict(&rows[both.clone()], &other.activations[both])
            })
            .collect()
    };
    #[cfg(feature = "std")]
    let exclusion_matrix: Vec<Vec<bool>> = {
        use crate::multicore::{IntoParallelIterator, ParallelIterator};
        (0..selectors.len())
            .into_par_iter()
            .map(exclusions)
            .collect()
    };
    #[cfg(not(feature = "std"))]
    let exclusion_matrix: Vec<Vec<bool>> = (0..selectors.len()).map(exclusions).collect();

    // Simple selectors that we've added to combinations already.
    let mut added = vec![false; selectors.len()];

    for (i, selector) in selectors.iter().enumerate() {
        if added[i] {
            continue;
        }
        added[i] = true;
        assert!(selector.max_degree <= max_degree);
        // This is used to keep track of the largest degree gate involved in the
        // combination so far. We subtract by one to omit the virtual selector
        // which will be substituted by the caller with the expression we give
        // them.
        let mut d = selector.max_degree - 1;
        let mut combination = vec![selector];
        let mut combination_added = vec![i];

        // Try to find other selectors that can join this one.
        'try_selectors: for (j, selector) in selectors.iter().enumerate().skip(i + 1) {
            if d + combination.len() == max_degree {
                // Short circuit; nothing can be added to this
                // combination.
                break 'try_selectors;
            }

            // Skip selectors that have been added to previous combinations
            if added[j] {
                continue 'try_selectors;
            }

            // Is this selector excluded from co-existing in the same
            // combination with any of the other selectors so far?
            for &i in combination_added.iter() {
                if exclusion_matrix[j][i] {
                    continue 'try_selectors;
                }
            }

            // Can the new selector join the combination? Reminder: we use
            // selector.max_degree - 1 to omit the influence of the virtual
            // selector on the degree, as it will be substituted.
            let new_d = core::cmp::max(d, selector.max_degree - 1);
            if new_d + combination.len() + 1 > max_degree {
                // Guess not.
                continue 'try_selectors;
            }

            d = new_d;
            combination.push(selector);
            combination_added.push(j);
            added[j] = true;
        }

        // Now, compute the selector and combination assignments.
        let end = if whole_columns {
            n
        } else {
            let ends = combination_added.iter().map(|&index| spans[index].end);
            ends.max().unwrap_or(0)
        };
        let mut of = Vec::with_capacity(combination.len());
        let combination_len = combination.len();
        let combination_index = combinations.len() + combined.len();
        let query = allocate_fixed_column();

        let mut assigned_root = F::ONE;
        let mut assigned_root_index = 1;
        let members = combination.into_iter().zip(&combination_added);
        selector_assignments.extend(members.map(|(selector, &index)| {
            // Compute the expression for substitution. This produces an expression of the
            // form
            //     q * Prod[i = 1..=combination_len, i != assigned_root](i - q)
            //
            // which is non-zero only on rows where `combination_assignment` is set to
            // `assigned_root`. In particular, rows set to 0 correspond to all selectors
            // being disabled.
            let mut expression = query.clone();
            let mut root = F::ONE;
            for _ in 0..combination_len {
                if root != assigned_root {
                    expression = expression * (Expression::Constant(root) - query.clone());
                }
                root += F::ONE;
            }

            // The column has this root where the selector is enabled.
            of.push((index, assigned_root));

            assigned_root += F::ONE;

            let assignment = SelectorAssignment {
                selector: selector.selector,
                combination_index,
                expression,
                combination_len,
                assigned_root: assigned_root_index,
            };
            assigned_root_index += 1;
            assignment
        }));
        combined.push((end, of));
    }

    // The column of a selector by itself, then the column of each combination.
    let alone = |activations: &Vec<bool>| -> Vec<F> {
        (activations.iter())
            .map(|b| if *b { F::ONE } else { F::ZERO })
            .collect()
    };
    let together = |(end, of): &(usize, Vec<(usize, F)>)| -> Vec<F> {
        let mut column = vec![F::ZERO; *end];
        for &(index, root) in of {
            let span = spans[index].clone();
            let activations = &selectors[index].activations[span.clone()];
            for (cell, enabled) in column[span].iter_mut().zip(activations) {
                // This will not overwrite another selector's activations because
                // we have ensured that selectors are disjoint.
                if *enabled {
                    *cell = root;
                }
            }
        }
        column
    };
    #[cfg(feature = "multicore")]
    let combination_assignments: Vec<Vec<F>> = {
        use crate::multicore::{IntoParallelIterator, ParallelIterator};
        let (alone, together): (Vec<_>, Vec<_>) = crate::multicore::join(
            || {
                (0..combinations.len())
                    .into_par_iter()
                    .map(|i| alone(&combinations[i]))
                    .collect()
            },
            || {
                (0..combined.len())
                    .into_par_iter()
                    .map(|i| together(&combined[i]))
                    .collect()
            },
        );
        alone.into_iter().chain(together).collect()
    };
    #[cfg(not(feature = "multicore"))]
    let combination_assignments: Vec<Vec<F>> = (combinations.iter().map(alone))
        .chain(combined.iter().map(together))
        .collect();

    (combination_assignments, selector_assignments)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{plonk::FixedQuery, poly::Rotation};
    use pasta_curves::Fp;
    use proptest::collection::{SizeRange, vec};
    use proptest::prelude::*;

    prop_compose! {
        fn arb_selector(assignment_size: usize, max_degree: usize)
                       (degree in 0..max_degree,
                        assignment in vec(any::<bool>(), assignment_size))
                       -> (usize, Vec<bool>) {
            (degree, assignment)
        }
    }

    prop_compose! {
        fn arb_selector_list(assignment_size: usize, max_degree: usize, num_selectors: impl Into<SizeRange>)
                            (list in vec(arb_selector(assignment_size, max_degree), num_selectors))
                            -> Vec<SelectorDescription>
        {
            list.into_iter().enumerate().map(|(i, (max_degree, activations))| {
                SelectorDescription {
                    selector: i,
                    activations,
                    max_degree,
                }
            }).collect()
        }
    }

    prop_compose! {
        fn arb_instance(max_assignment_size: usize,
                        max_degree: usize,
                        max_selectors: usize)
                       (assignment_size in 1..max_assignment_size,
                        degree in 1..max_degree,
                        num_selectors in 1..max_selectors)
                       (list in arb_selector_list(assignment_size, degree, num_selectors),
                        degree in Just(degree))
                       -> (Vec<SelectorDescription>, usize)
        {
            (list, degree)
        }
    }

    #[test]
    fn a_span_runs_from_the_first_enabled_row_to_the_last() {
        let rows = |enabled: &[usize]| {
            (0..20)
                .map(|row| enabled.contains(&row))
                .collect::<Vec<_>>()
        };
        assert_eq!(enabled_span(&rows(&[])), 0..0);
        assert_eq!(enabled_span(&rows(&[7])), 7..8);
        assert_eq!(enabled_span(&rows(&[0, 19])), 0..20);
        assert_eq!(enabled_span(&rows(&[3, 5, 11])), 3..12);
    }

    /// Selectors conflict by the rows they share, wherever those are in
    /// the rows that each is enabled between.
    #[test]
    fn selectors_are_combined_unless_they_share_a_row() {
        // More rows than the eight that are read at a time, and not a
        // multiple of eight.
        let rows = 45;
        let selector = |selector: usize, enabled: &[usize]| SelectorDescription {
            selector,
            activations: (0..rows).map(|row| enabled.contains(&row)).collect(),
            max_degree: 1,
        };
        let combinations = |selectors: Vec<SelectorDescription>| {
            let mut columns = 0;
            let (_, assignments) = process::<Fp, _>(selectors, 8, true, || {
                columns += 1;
                Expression::Fixed(FixedQuery {
                    index: columns - 1,
                    column_index: columns - 1,
                    rotation: Rotation::cur(),
                })
            });
            let mut combinations = vec![0; assignments.len()];
            for assignment in assignments {
                combinations[assignment.selector] = assignment.combination_index;
            }
            combinations
        };
        // One enabled between the rows of the other, with no row of both.
        assert_eq!(
            combinations(vec![selector(0, &[2, 40]), selector(1, &[9, 17])]),
            [0, 0]
        );
        // After the other, and enabled on no row at all.
        assert_eq!(
            combinations(vec![selector(0, &[2, 3]), selector(1, &[30, 44])]),
            [0, 0]
        );
        assert_eq!(
            combinations(vec![selector(0, &[2, 3]), selector(1, &[])]),
            [0, 0]
        );
        // A shared row: the last of one and the first of the other, the
        // last row of all, and one in the middle of both.
        let sharing: [[&[usize]; 2]; 3] = [
            [&[5, 20], &[20, 31]],
            [&[3, 44], &[44]],
            [&[1, 20, 44], &[9, 20, 30]],
        ];
        for [first, second] in sharing {
            let pair = vec![selector(0, first), selector(1, second)];
            assert_eq!(combinations(pair), [0, 1], "{first:?} and {second:?}");
        }
        // The third joins the first: it shares a row with the second only.
        let three = vec![
            selector(0, &[4, 12]),
            selector(1, &[12, 13]),
            selector(2, &[13, 41]),
        ];
        assert_eq!(combinations(three), [0, 1, 0]);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(10000))]
        #[test]
        fn test_selector_combination((selectors, max_degree) in arb_instance(10, 10, 15)) {
            let mut query = 0;
            let (combination_assignments, selector_assignments) =
                process::<Fp, _>(selectors.clone(), max_degree, true, || {
                    let tmp = Expression::Fixed(FixedQuery {
                        index: query,
                        column_index: query,
                        rotation: Rotation::cur(),
                    });
                    query += 1;
                    tmp
                });

            {
                let mut selectors_seen = vec![];
                assert_eq!(selectors.len(), selector_assignments.len());
                for selector in &selector_assignments {
                    // Every selector should be assigned to a combination
                    assert!(selector.combination_index < combination_assignments.len());
                    assert!(!selectors_seen.contains(&selector.selector));
                    selectors_seen.push(selector.selector);
                }
            }

            // Test that, for each selector, the provided expression
            //  1. evaluates to zero on rows where the selector's activation is off
            //  2. evaluates to nonzero on rows where the selector's activation is on
            //  3. is of degree d such that d + (selector.max_degree - 1) <= max_degree
            //     OR selector.max_degree is zero
            for selector in selector_assignments {
                assert_eq!(
                    selectors[selector.selector].activations.len(),
                    combination_assignments[selector.combination_index].len()
                );
                for (&activation, &assignment) in selectors[selector.selector]
                    .activations
                    .iter()
                    .zip(combination_assignments[selector.combination_index].iter())
                {
                    let eval = selector.expression.evaluate(
                        &|c| c,
                        &|_| panic!("should not occur in returned expressions"),
                        &|query| {
                            // Should be the correct combination in the expression
                            assert_eq!(selector.combination_index, query.index);
                            assignment
                        },
                        &|_| panic!("should not occur in returned expressions"),
                        &|_| panic!("should not occur in returned expressions"),
                        &|a| -a,
                        &|a, b| a + b,
                        &|a, b| a * b,
                        &|a, f| a * f,
                    );

                    if activation {
                        assert!(!eval.is_zero_vartime());
                    } else {
                        assert!(eval.is_zero_vartime());
                    }
                }

                let expr_degree = selector.expression.degree();
                assert!(expr_degree <= max_degree);
                if selectors[selector.selector].max_degree > 0 {
                    assert!(
                        (selectors[selector.selector].max_degree - 1) + expr_degree <= max_degree
                    );
                }
            }
        }
    }
}
