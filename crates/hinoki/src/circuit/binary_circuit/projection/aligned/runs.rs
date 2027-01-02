//! Decode consecutive forms once per shared program. Only the schedule is
//! retained in the key. Registers and all weights belong to one projection.

use super::super::{Block, PRODUCT};
use super::{F, Position, take_form};
use std::{collections::HashMap, sync::Arc};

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
                        ($prefix:literal) => {{
                            let (head, tail) = code.split_at(count * (12 + $prefix));
                            code = tail;
                            for step in head.chunks_exact(12 + $prefix) {
                                if $prefix == 4 {
                                    at -= 1;
                                    let w = work[at];
                                    for &idx in &step[1..4] {
                                        work[idx as usize] += w;
                                    }
                                }
                                let [_, x, y, z] = step[$prefix..$prefix + 4] else {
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
                        fused!(4);
                    } else {
                        fused!(0);
                    }
                }
                Form::Linear1 => linear!(1),
                Form::Linear2 => linear!(2),
                Form::Linear3 => linear!(3),
                Form::Linear4 => linear!(4),
                Form::Carry => {
                    let (head, tail) = code.split_at(count * 8);
                    code = tail;
                    for &[_, x, _, _, y, _, _, z] in head.as_chunks::<8>().0 {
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
