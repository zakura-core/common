// Loaded only by the disposable fixed-mask BEEP test checkout.
use fixed_mask::PAD_WORDS;

const PREFIX_BLOCKS: usize = 88;
const SHIFT_BLOCKS: usize = PREFIX_BLOCKS - 1;
const RESERVED_GROUPS: usize = 80;
const PAD_GROUPS: usize = PAD_WORDS / 16;
const FREE_RESERVED: usize = RESERVED_GROUPS * 15;

#[derive(Default)]
struct RankTape {
    rows: Vec<Vec<F>>,
    challenges: Vec<F>,
    second_positions: Vec<usize>,
    terminal_samples: usize,
}

impl RankTape {
    // Pull a field reading back through the preceding folds and the pad homes.
    // Whole-block pads past the prefix are zero on all directions used below.
    fn record(&mut self, weights: &[F], depth: usize) {
        let fold = equality_table(&self.challenges[..depth]);
        let mut row = vec![F::ZERO; PAD_WORDS];
        for (word, &weight) in weights.iter().enumerate() {
            if weight == F::ZERO {
                continue;
            }
            for (lane, &factor) in fold.iter().enumerate() {
                let address = word * fold.len() + lane;
                let coefficient = weight * factor;
                if address < PAD_WORDS {
                    row[address] += coefficient;
                } else if address < PREFIX_BLOCKS * 256 {
                    let copy = address / 16 - PAD_GROUPS;
                    let home = 16 * (RESERVED_GROUPS + copy / 15) + copy % 15;
                    row[home] += coefficient;
                }
            }
        }
        self.rows.push(row);
    }

    fn challenge(&mut self, x: F, samples: usize) {
        self.challenges.push(x);
        if self.challenges.len() == 8 {
            self.terminal_samples = samples;
        }
    }

    fn queries(&mut self, basis: &NovelBasis, log: usize, level: usize, points: &[usize]) {
        if level == 0 {
            for &position in points {
                let weights = basis.at(log, F::from_bits(position as u128));
                for lane in 0..16 {
                    let mut row = vec![F::ZERO; 16 * weights.len()];
                    for (word, &weight) in weights.iter().enumerate() {
                        row[16 * word + lane] = weight;
                    }
                    self.record(&row, 0);
                }
            }
        } else {
            self.second_positions = points.to_vec();
        }
    }

    // Work in the final-fold kernel. Re-index each reserved group by its
    // fifteen free words and solve for its last word. After the first fold
    // use e_i + final_weight[i] * (1, ..., 1) for the fifteen row directions.
    fn final_kernel_rows(&self) -> impl Iterator<Item = (Vec<F>, Vec<F>)> + '_ {
        assert_eq!(self.challenges.len(), 8);
        let first = equality_table(&self.challenges[..4]);
        let final_fold = equality_table(&self.challenges[4..]);
        assert_ne!(first[15], F::ZERO);
        let pivot_inverse = first[15].inverse();
        self.rows.iter().map(move |row| {
            let mut reserved = Vec::with_capacity(FREE_RESERVED);
            let mut folded = vec![F::ZERO; 16 * PREFIX_BLOCKS];
            for group in 0..PAD_GROUPS {
                let pivot = row[16 * group + 15] * pivot_inverse;
                folded[group] = pivot;
                for lane in 0..15 {
                    let weight = row[16 * group + lane] + pivot * first[lane];
                    if group < RESERVED_GROUPS {
                        reserved.push(weight);
                    } else {
                        let copy = 15 * (group - RESERVED_GROUPS) + lane;
                        if let Some(entry) = folded.get_mut(PAD_GROUPS + copy) {
                            *entry = weight;
                        }
                    }
                }
            }
            let sums: Vec<_> = folded
                .chunks_exact(16)
                .map(|block| block.iter().copied().fold(F::ZERO, |a, b| a + b))
                .collect();
            let polynomials = (0..15)
                .flat_map(|lane| {
                    folded
                        .chunks_exact(16)
                        .zip(&sums)
                        .map(move |(block, &sum)| (block[lane], sum, lane))
                })
                .map(|(value, sum, lane)| value + final_fold[lane] * sum)
                .collect();
            (reserved, polynomials)
        })
    }

    fn check(&self) {
        let basis = NovelBasis::new(7);
        let query_count = self.second_positions.len();
        assert!((1..=28).contains(&query_count));
        let mut opened: Vec<_> = self
            .second_positions
            .iter()
            .map(|&position| {
                let mut row = basis.at(7, F::from_bits(position as u128));
                row.truncate(PREFIX_BLOCKS);
                row
            })
            .collect();
        assert_eq!(
            reduce(&mut opened, SHIFT_BLOCKS, true),
            (0..query_count).collect::<Vec<_>>(),
        );

        let carry = x_carry();
        // The shifted basis entries have degree at most 87, so test the
        // change of basis at 88 distinct points.
        for point in (0..PREFIX_BLOCKS).map(|p| F::from_bits(p as u128)) {
            let row = basis.at(7, point);
            for (actual, &value) in shift_transpose(&row, &carry).iter().zip(&row) {
                assert_eq!(*actual, point * value);
            }
        }

        let mut lo = Vec::new();
        let mut hi = Vec::new();
        // Use 59 columns per direction, as in the Lean certificate.
        let width = 59;
        let columns = 15 * width;
        for (reserved, polynomials) in self.final_kernel_rows() {
            let mut low = Vec::with_capacity(columns + FREE_RESERVED);
            let mut high = Vec::with_capacity(columns + FREE_RESERVED);
            for prefix in polynomials.chunks_exact(PREFIX_BLOCKS) {
                let mut shifted = shift_transpose(prefix, &carry);
                let mut unshifted = prefix[..SHIFT_BLOCKS].to_vec();
                for (pivot, observation) in opened.iter().enumerate() {
                    let factor = unshifted[pivot];
                    add_scaled(&mut unshifted, &observation[..SHIFT_BLOCKS], factor);
                    let factor = shifted[pivot];
                    add_scaled(&mut shifted, &observation[..SHIFT_BLOCKS], factor);
                }
                low.extend_from_slice(&unshifted[query_count..query_count + width]);
                high.extend_from_slice(&shifted[query_count..query_count + width]);
            }
            low.resize(columns + FREE_RESERVED, F::ZERO);
            high.extend(reserved);
            lo.push(low);
            hi.push(high);
        }

        let low_rank = reduce(&mut lo.clone(), columns, false).len();
        lo.extend(hi);
        let stack_rank = reduce(&mut lo, columns + FREE_RESERVED, false).len();
        let gain = stack_rank - low_rank;
        // rank(U | ker R) cannot exceed the number of fields in U.
        let loss_bound = self.rows.len() - gain;
        assert!(loss_bound <= 13, "paired rank inequality failed");
        // Each terminal DEEP pair has one fixed interpolant. Apply that
        // ceiling to the lower matrix, and use the field count for the
        // restricted view. Lean also proves the tighter two-ceiling bound.
        let stack_loss = 2 * self.rows.len() - self.terminal_samples - stack_rank;
        assert!(stack_loss <= 13, "stacked rank inequality failed");
        eprintln!(
            "rank check: q2={query_count} fields={} terminal={} \
             lo={low_rank} stack={stack_rank} gain={gain} \
             loss_bound={loss_bound} residual_at_least={} stack_only_loss={stack_loss}",
            self.rows.len(),
            self.terminal_samples,
            15 - loss_bound,
        );
    }
}

fn add_scaled(left: &mut [F], right: &[F], scale: F) {
    debug_assert_eq!(left.len(), right.len());
    if scale != F::ZERO {
        for (x, y) in left.iter_mut().zip(right) {
            *x += scale * *y;
        }
    }
}

fn reduce(matrix: &mut [Vec<F>], columns: usize, all_rows: bool) -> Vec<usize> {
    let mut pivots = Vec::new();
    for column in 0..columns {
        let target = pivots.len();
        let Some(pivot) = (target..matrix.len()).find(|&r| matrix[r][column] != F::ZERO) else {
            continue;
        };
        matrix.swap(target, pivot);
        let inverse = matrix[target][column].inverse();
        for entry in &mut matrix[target][column..] {
            *entry *= inverse;
        }
        let (above, tail) = matrix.split_at_mut(target);
        let (row, below) = tail.split_first_mut().unwrap();
        for other in below {
            let scale = other[column];
            add_scaled(&mut other[column..], &row[column..], scale);
        }
        if all_rows {
            for other in above {
                let scale = other[column];
                add_scaled(&mut other[column..], &row[column..], scale);
            }
        }
        pivots.push(column);
    }
    pivots
}

// If S_i is the normalized stage factor, S_i^2 = S_i + carry_i * S_(i+1).
fn x_carry() -> Vec<F> {
    let mut norm = Vec::new();
    for i in 0..7 {
        let mut at = F::from_bits(1 << i);
        for &lower in &norm {
            at *= at + lower;
        }
        norm.push(at);
    }
    assert_eq!(norm[0], F::ONE);
    norm.windows(2)
        .map(|pair| pair[1] * (pair[0] * pair[0]).inverse())
        .collect()
}

fn shift_transpose(row: &[F], carry: &[F]) -> Vec<F> {
    (0..SHIFT_BLOCKS)
        .map(|index| {
            let mut bit = 0;
            let mut rest = index;
            let mut scale = F::ONE;
            let mut out = F::ZERO;
            while rest & (1 << bit) != 0 {
                out += scale * row[rest];
                rest ^= 1 << bit;
                scale *= carry[bit];
                bit += 1;
            }
            out + scale * row[rest + (1 << bit)]
        })
        .collect()
}
