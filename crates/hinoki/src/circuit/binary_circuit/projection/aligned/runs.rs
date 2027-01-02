//! Decode consecutive forms once per shared program. Only the schedule is
//! retained in the key. Registers and all weights belong to one projection.

use super::super::{Block, PRODUCT};
use super::{F, Position, take_form};
use std::{collections::HashMap, sync::Arc};

// Each form starts with its input count. A carry encodes its linear
// term [x] followed by the two factors [x, y] and [x, z].
const SUM_WORDS: usize = 1 + 3;
const CARRY_WORDS: usize = (1 + 1) + 2 * (1 + 2);
const PAIR_WORDS: usize = SUM_WORDS + CARRY_WORDS;

#[inline]
fn carry_inputs([_, x, _, _, y, _, _, z]: &[u32; CARRY_WORDS]) -> [u32; 3] {
    [*x, *y, *z]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    SumCarry,
    // A preceding three-input form still executes before the fused pair.
    LinearSumCarry,
    Carry,
    Linear2,
    Linear1,
    Linear3,
    Linear4,
    Other,
}

/// Each count is a number of operations, not words. Consume the same
/// block program in walk_layer order. Fused operations span multiple
/// derived registers but consume exactly one temporary product.
#[derive(Debug)]
pub(super) struct Runs(Vec<(Form, u16)>);
impl Runs {
    // A program is shared only while its blocks are alive. The register
    // range matters because a sum can write to the next carry's source.
    pub(super) fn prepare(blocks: &[Block], positions: &[Position]) -> Vec<Option<Arc<Self>>> {
        let mut pool = HashMap::new();
        blocks
            .iter()
            .zip(positions)
            .map(|(b, p)| {
                if p.width != 1 || b.hidden_len == 0 {
                    return None;
                }
                let key = (
                    b.layered.as_ptr(),
                    b.layered.len(),
                    b.hidden_len,
                    b.derived.len(),
                    b.imports_start(),
                );
                Some(Arc::clone(
                    pool.entry(key).or_insert_with(|| Arc::new(Runs::new(b))),
                ))
            })
            .collect()
    }

    fn new(b: &Block) -> Self {
        let mut runs: Vec<(Form, u16)> = Vec::new();
        let mut previous: Option<[u32; 3]> = None;
        b.walk_layer(|j, linear, product| {
            let mut kind = match (linear, product) {
                ([x], Some((_, [[a, _], [c, _]]))) if x == a && x == c => Form::Carry,
                ([_], None) => Form::Linear1,
                ([_, _], None) => Form::Linear2,
                ([_, _, _], None) => Form::Linear3,
                ([_, _, _, _], None) => Form::Linear4,
                _ => Form::Other,
            };
            // The sum and carry use the same three inputs. A matched sum
            // cannot change the carry's source register.
            if let (Form::Carry, Some(prev), [x], Some((_, [[_, y], [_, z]]))) =
                (kind, previous, linear, product)
                && prev == [*x, *y, *z]
                && !prev.iter().any(|&i| i as usize == j)
                && let Some((Form::Linear3, n)) = runs.last_mut()
            {
                let take = if *n >= 2 { 2 } else { 1 };
                *n -= take;
                if *n == 0 {
                    runs.pop();
                }
                kind = if take == 2 {
                    Form::LinearSumCarry
                } else {
                    Form::SumCarry
                };
            }
            previous = match (linear, product) {
                ([x, y, z], None) => Some([*x, *y, *z]),
                _ => None,
            };
            if let Some((last, count)) = runs.last_mut()
                && *last == kind
                && *count < u16::MAX
            {
                *count += 1;
            } else {
                runs.push((kind, 1));
            }
        });
        runs.shrink_to_fit();
        Self(runs)
    }

    // In reverse order a sum [x,y,z] sends its weight to all three
    // registers. The carry x + (x+y)(x+z) sends its linear weight to x,
    // its left weight to x and y, and its right weight to x and z.
    // Add these contributions together before writing each register.
    pub(super) fn apply(&self, b: &Block, work: &mut [F], weights: impl Fn(usize, F) -> [F; 2]) {
        let mut code = &*b.layered;
        let mut at = b.imports_start();
        let mut k = b.hidden_len;
        for &(kind, count) in &self.0 {
            let count = usize::from(count);
            macro_rules! linear {
                ($n:literal) => {{
                    let (head, tail) = code.split_at(count * ($n + 1));
                    code = tail;
                    for step in head.chunks_exact($n + 1) {
                        at -= 1;
                        let w = work[at];
                        for &i in &step[1..] {
                            work[i as usize] += w;
                        }
                    }
                }};
            }
            match kind {
                Form::SumCarry | Form::LinearSumCarry => {
                    // A three-input sum occupies four words, a carry eight.
                    // The optional four-word prefix can update either source.
                    macro_rules! fused {
                        ($prefix:expr) => {{
                            let (head, tail) = code.split_at(count * (PAIR_WORDS + $prefix));
                            code = tail;
                            for step in head.chunks_exact(PAIR_WORDS + $prefix) {
                                if $prefix == SUM_WORDS {
                                    at -= 1;
                                    let w = work[at];
                                    for &idx in &step[1..SUM_WORDS] {
                                        work[idx as usize] += w;
                                    }
                                }
                                let [_, x, y, z] = step[$prefix..$prefix + SUM_WORDS] else {
                                    unreachable!()
                                };
                                at -= 2;
                                k -= 1;
                                let sum = work[at + 1];
                                let w = work[at];
                                let [l, r] = weights(k, w);
                                work[x as usize] += sum + w + l + r;
                                work[y as usize] += sum + l;
                                work[z as usize] += sum + r;
                            }
                        }};
                    }
                    if kind == Form::LinearSumCarry {
                        fused!(SUM_WORDS);
                    } else {
                        fused!(0);
                    }
                }
                Form::Linear1 => linear!(1),
                Form::Linear2 => linear!(2),
                Form::Linear3 => linear!(3),
                Form::Linear4 => linear!(4),
                Form::Carry => {
                    let (head, tail) = code.split_at(count * CARRY_WORDS);
                    code = tail;
                    for carry in head.as_chunks::<CARRY_WORDS>().0 {
                        let [x, y, z] = carry_inputs(carry);
                        at -= 1;
                        k -= 1;
                        let w = work[at];
                        let [l, r] = weights(k, w);
                        work[x as usize] += w + l + r;
                        work[y as usize] += l;
                        work[z as usize] += r;
                    }
                }
                Form::Other => {
                    for _ in 0..count {
                        at -= 1;
                        let w = work[at];
                        let nonlinear = code[0] & PRODUCT != 0;
                        let mut send = |v: F| {
                            for &i in take_form(&mut code) {
                                work[i as usize] += v;
                            }
                        };
                        send(w);
                        if nonlinear {
                            k -= 1;
                            for v in weights(k, w) {
                                send(v);
                            }
                        }
                    }
                }
            }
        }
        assert!(code.is_empty() && k == 0 && at == 1 + b.slots.len());
    }
}
#[cfg(test)]
mod tests {
    use super::super::tests::mixing_blocks;
    use super::*;
    use crate::{BinaryCircuitBuilder, BinaryWire};
    use proptest::{
        prelude::Rng,
        test_runner::{RngAlgorithm, TestRng},
    };

    const SUM: &[u32] = &[3, 1, 2, 3];
    const CARRY: &[u32] = &[PRODUCT | 1, 1, 2, 1, 2, 2, 1, 3];

    fn program(code: Vec<u32>, count: usize, hidden: usize) -> Block {
        let circuit = mixing_blocks(1);
        let mut b = circuit.projection.as_ref().unwrap().blocks[0].clone();
        b.slots = 0..4;
        b.imports.clear();
        b.derived = 0..count;
        b.hidden_len = hidden;
        b.layered = code.into();
        b
    }

    fn compare(b: &Block, runs: &Runs, rng: &mut TestRng) {
        let mut field = || F::from_bits(rng.r#gen());
        let mut actual: Vec<_> = (0..b.work_len()).map(|_| field()).collect();
        let mut expected = actual.clone();
        let table: Vec<_> = (0..b.hidden_len).map(|_| [field(), field()]).collect();
        let weights = |k: usize, w: F| [table[k][0], table[k][1] * w];
        b.layer_propagate(&mut expected, weights);
        runs.apply(b, &mut actual, weights);
        assert_eq!(actual, expected);
    }

    #[test]
    fn ungrouped_runs_preserve_every_register() {
        use Form::*;
        let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[42; 32]);
        // The middle form updates both sources of the second pair.
        let pairs = program([SUM, CARRY, &[3, 1, 5, 6], SUM, CARRY].concat(), 5, 2);
        let runs = Runs::new(&pairs);
        assert_eq!(runs.0, [(SumCarry, 1), (LinearSumCarry, 1)]);
        compare(&pairs, &runs, &mut rng);

        // A different third input prevents fusion. Finish with a product
        // without a linear part to exercise the general decoder.
        let plain = program(
            [
                &[3, 1, 2, 4][..],
                CARRY,
                &[1, 2, 2, 1, 3, 4, 1, 2, 3, 4, PRODUCT, 1, 1, 1, 2],
            ]
            .concat(),
            6,
            2,
        );
        let runs = Runs::new(&plain);
        assert_eq!(
            runs.0,
            [
                (Linear3, 1),
                (Carry, 1),
                (Linear1, 1),
                (Linear2, 1),
                (Linear4, 1),
                (Other, 1)
            ]
        );
        compare(&plain, &runs, &mut rng);
    }

    #[test]
    fn mixed_programs_reuse_only_the_schedule() {
        for seed in 0..16 {
            let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[seed; 32]);
            let mut code = Vec::new();
            let mut count = 0;
            let mut hidden = 0;
            for _ in 0..64 {
                let repeats = rng.gen_range(1..=4);
                let kind = rng.gen_range(0..=6);
                for _ in 0..repeats {
                    if kind < 3 {
                        for _ in 0..kind {
                            code.extend_from_slice(SUM);
                            count += 1;
                        }
                        code.extend_from_slice(CARRY);
                        hidden += 1;
                    } else {
                        let n = kind - 2;
                        code.push(n);
                        code.extend(1..=n);
                    }
                    count += 1;
                }
            }
            let b = program(code, count, hidden);
            let positions = [Position {
                width: 1,
                ..Default::default()
            }; 2];
            let plans = Runs::prepare(&[b.clone(), b.clone()], &positions);
            let runs = plans[0].as_ref().unwrap();
            assert!(Arc::ptr_eq(runs, plans[1].as_ref().unwrap()));
            for _ in 0..3 {
                compare(&b, runs, &mut rng);
            }
        }
    }

    // A sum of x, y and z followed by the carry over the same inputs.
    fn pair(x: u32, y: u32, z: u32) -> Vec<u32> {
        vec![3, x, y, z, PRODUCT | 1, x, 2, x, y, 2, x, z]
    }

    #[test]
    fn repeated_pairs_pass_weights_down_a_carry_chain() {
        // The forms define registers 16 down to 5. As in a ripple-carry
        // addition, the third input of each pair is the carry of the next
        // one, so every pair adds to the weight that the next one reads.
        let code = [
            // Adds to the carry below it and to the sum of the next pair.
            &[3, 1, 12, 14][..],
            &pair(2, 3, 11),
            // Adds to the carries of the next two pairs.
            &[3, 4, 11, 9],
            &pair(1, 4, 9),
            &pair(1, 2, 7),
            &pair(3, 4, 5),
            &pair(2, 3, 4),
        ]
        .concat();
        let b = program(code, 12, 5);
        let runs = Runs::new(&b);
        assert_eq!(runs.0, [(Form::LinearSumCarry, 2), (Form::SumCarry, 3)]);
        compare(
            &b,
            &runs,
            &mut TestRng::from_seed(RngAlgorithm::ChaCha, &[23; 32]),
        );
    }

    #[test]
    fn a_sum_that_adds_to_its_carry_stays_separate() {
        // No compiled block has a carry that reads its own register. If
        // one did, the sum before it would add to the weight that the
        // carry sends on, so the two must run one after the other.
        let b = program(pair(1, 2, 5), 2, 1);
        let runs = Runs::new(&b);
        assert_eq!(runs.0, [(Form::Linear3, 1), (Form::Carry, 1)]);
        compare(
            &b,
            &runs,
            &mut TestRng::from_seed(RngAlgorithm::ChaCha, &[29; 32]),
        );
    }

    #[test]
    fn long_runs_split_without_losing_a_register() {
        let limit = usize::from(u16::MAX);
        let mut code = [1, 2].repeat(limit + 1);
        code.extend_from_slice(CARRY);
        let b = program(code, limit + 2, 1);
        let runs = Runs::new(&b);
        assert_eq!(
            runs.0,
            [
                (Form::Linear1, u16::MAX),
                (Form::Linear1, 1),
                (Form::Carry, 1)
            ]
        );
        compare(
            &b,
            &runs,
            &mut TestRng::from_seed(RngAlgorithm::ChaCha, &[17; 32]),
        );
    }

    #[test]
    fn a_word_addition_projects_fused_carries_across_rows() {
        let mut builder = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut word = || {
            (0..64)
                .map(|_| builder.input().unwrap())
                .collect::<Vec<_>>()
        };
        let (x, y) = (word(), word());
        // Eight repeated blocks enable aligned projection. Keep the
        // addition in its own ungrouped block after them.
        for _ in 0..8 {
            builder.projection_boundary();
            for (a, b) in x.iter().zip(&y) {
                builder
                    .assign(a.clone(), Some([a.clone(), b.clone()]))
                    .unwrap();
            }
        }
        builder.projection_boundary();
        let mut sum = vec![BinaryWire::constant(false); 64];
        builder
            .add_with_temporary_carries(&x, &y, &mut sum)
            .unwrap();
        for bit in sum {
            builder.assign(bit, None).unwrap();
        }
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let layout = plan.alignment.as_ref().unwrap();
        assert!(layout.runs.iter().flatten().any(|runs| {
            runs.0
                .iter()
                .any(|(form, _)| matches!(form, Form::SumCarry | Form::LinearSumCarry))
        }));
        // layer_project compares the complete working registers against
        // the original evaluator, including the unscaled row lookups.
        let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &[9; 32]);
        for _ in 0..3 {
            let mut table = |n: usize| {
                (0..n)
                    .map(|_| F::from_bits(rng.r#gen()))
                    .collect::<Vec<_>>()
            };
            let lo = table(8);
            let gates = table(plan.gates.div_ceil(lo.len()));
            let products = table(plan.products.div_ceil(lo.len()));
            let hi = table(plan.temporaries.div_ceil(lo.len()));
            let scales = table(2);
            let layer = Some((&lo[..], &hi[..], scales[0], scales[1]));
            let (slots, _) = plan
                .layer_project((&lo, &gates), (&lo, &products), None, layer, None)
                .unwrap();
            assert_eq!(slots.ordered().flatten().count(), circuit.bits);
        }
    }
}
