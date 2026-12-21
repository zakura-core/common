//! Evaluate gate weights independently, then substitute derived forms in reverse order.

use super::{Block, PRODUCT, Plan};
use crate::plonk::hinoki::binary_field::{F128 as F, independent_products};

/// Completed blocks are stored in reverse order, with one leading scratch
/// register. Only expose slices in circuit order to the terminal evaluator.
pub(in crate::plonk::hinoki) struct ProjectedSlots<'a> {
    plan: &'a Plan,
    buffer: Vec<F>,
}

impl ProjectedSlots<'_> {
    pub(in crate::plonk::hinoki) fn len(&self) -> usize {
        self.buffer.len() - 1
    }

    pub(in crate::plonk::hinoki) fn ordered(&self) -> impl Iterator<Item = &[F]> {
        self.plan
            .0
            .iter()
            .filter(|block| !block.slots.is_empty())
            .map(|block| &self.buffer[block.output_range(self.buffer.len())])
    }
}

impl Plan {
    pub(in crate::plonk::hinoki) fn project(
        &self,
        gate: impl Fn(usize) -> F,
        product: impl Fn(usize) -> F,
    ) -> (ProjectedSlots<'_>, F) {
        let bits = self.0.last().map_or(0, |b| b.slots.end);
        // Keep finished slots in the prefix and reuse the tail for temporary
        // registers. The local constant overlaps the last completed slot.
        let capacity = self
            .0
            .iter()
            .map(|block| bits - block.slots.end + block.work_len())
            .max()
            .unwrap_or(1);
        let mut buffer = Vec::with_capacity(capacity);
        buffer.push(F::ZERO);
        let mut pending = vec![Vec::new(); self.0.len()];
        let mut constant = F::ZERO;
        for (i, block) in self.0.iter().enumerate().rev() {
            let start = bits - block.slots.end;
            buffer.truncate(start + 1);
            buffer.resize(start + block.work_len(), F::ZERO);
            let work = &mut buffer[start..];
            let previous = std::mem::replace(&mut work[0], F::ZERO);
            block.evaluate(work, &gate, &product);
            constant += block.finish(i, work, &mut pending);
            work[0] = previous;
        }
        buffer.truncate(bits + 1);
        (ProjectedSlots { plan: self, buffer }, constant)
    }
}

// A form is its length followed by that many destinations. Only a gate's
// linear form can have the product flag and two additional forms.
#[inline]
fn scatter(code: &mut &[u32], work: &mut [F], weight: F) -> bool {
    let header = code[0];
    let (indices, rest) = code[1..].split_at((header & !PRODUCT) as usize);
    *code = rest;
    for &i in indices {
        work[i as usize] += weight;
    }
    header & PRODUCT != 0
}

// Keep the updates in gate order. The two products are independent even
// when their inputs or outputs contribute to the same register.
#[inline(always)]
fn add_compact(work: &mut [F], short: &[u32], g: F, l: F, r: F) {
    work[(short[0] & !PRODUCT) as usize] += g;
    work[short[1] as usize] += g + l + r;
    work[short[2] as usize] += l;
    work[short[3] as usize] += r;
}

// Read the current weight only after later definitions have contributed
// to it, including when the dependency is inside a group of four.
#[inline(always)]
fn propagate_fixed<const N: usize>(code: &mut &[u32], j: &mut usize, work: &mut [F]) {
    let stride = N + 1;
    let grouped = code.len() >= 4 * stride && (1..4).all(|k| code[k * stride] == N as u32);
    let count = if grouped { 4 } else { 1 };
    let (run, rest) = code.split_at(count * stride);
    for k in 0..count {
        *j -= 1;
        let weight = work[*j];
        for s in 0..N {
            work[run[k * stride + 1 + s] as usize] += weight;
        }
    }
    *code = rest;
}

impl Block {
    fn output_range(&self, buffer_len: usize) -> std::ops::Range<usize> {
        buffer_len - self.slots.end..buffer_len - self.slots.start
    }

    fn imports_start(&self) -> usize {
        1 + self.slots.len() + self.derived.len()
    }

    fn work_len(&self) -> usize {
        self.imports_start() + self.imports.len()
    }

    // Gate evaluation only adds public weights, so it can run before the
    // later blocks finish. Substitution must see all their contributions.
    fn finish(&self, index: usize, work: &mut [F], pending: &mut [Vec<(usize, F)>]) -> F {
        for (register, weight) in std::mem::take(&mut pending[index]) {
            work[register] += weight;
        }
        self.propagate(work);
        let imports = &work[self.imports_start()..];
        for (&(owner, register), &weight) in self.imports.iter().zip(imports) {
            pending[owner].push((register, weight));
        }
        work[0]
    }

    fn evaluate(&self, work: &mut [F], gate: &impl Fn(usize) -> F, product: &impl Fn(usize) -> F) {
        let mut p = self.product;
        let mut i = self.gate;
        for page in &self.gates {
            let mut code = &page[..];
            while !code.is_empty() {
                // Each marked instruction is exactly four words. Never
                // read through a generic instruction or a page boundary.
                if code.len() >= 8 && code[0] & PRODUCT != 0 && code[4] & PRODUCT != 0 {
                    let g = [gate(i), gate(i + 1)];
                    let l = [product(p), product(p + 1)];
                    let r = independent_products(g, l);
                    add_compact(work, &code[..4], g[0], l[0], r[0]);
                    add_compact(work, &code[4..8], g[1], l[1], r[1]);
                    i += 2;
                    p += 2;
                    code = &code[8..];
                    continue;
                }
                let g = gate(i);
                i += 1;
                if code[0] & PRODUCT != 0 {
                    let l = product(p);
                    p += 1;
                    let (short, rest) = code.split_at(4);
                    add_compact(work, short, g, l, l * g);
                    code = rest;
                    continue;
                }
                work[code[0] as usize] += g;
                code = &code[1..];
                if scatter(&mut code, work, g) {
                    let l = product(p);
                    p += 1;
                    scatter(&mut code, work, l);
                    scatter(&mut code, work, l * g);
                }
            }
        }
    }

    fn propagate(&self, work: &mut [F]) {
        let mut j = self.imports_start();
        for page in &self.definitions {
            let mut code = &page[..];
            while !code.is_empty() {
                match code[0] {
                    2 => propagate_fixed::<2>(&mut code, &mut j, work),
                    3 => propagate_fixed::<3>(&mut code, &mut j, work),
                    4 => propagate_fixed::<4>(&mut code, &mut j, work),
                    _ => {
                        j -= 1;
                        scatter(&mut code, work, work[j]);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::plonk::hinoki::BinaryCircuit;
    #[test]
    fn grouped_xors_read_updated_weights_across_runs_and_tails() {
        for arity in 2..=4 {
            for count in 1..=9 {
                let mut forms = Vec::new();
                // Each definition contributes to the very next weight read.
                for k in (0..count).rev() {
                    forms.push(arity);
                    forms.push(8 + k);
                    forms.extend(0..arity - 1);
                }
                let block = Block {
                    slots: 0..5,
                    gate: 0,
                    product: 0,
                    derived: 0..count as usize + 3,
                    imports: vec![],
                    gates: vec![],
                    definitions: vec![forms.into(), vec![5, 0, 1, 2, 3, 4, 1, 2, 0].into()],
                };
                let mut reference: Vec<_> =
                    (0..9 + count).map(|i| F::from_bits(1_u128 << i)).collect();
                let mut grouped = reference.clone();
                let mut j = reference.len();
                for page in &block.definitions {
                    let mut code = &page[..];
                    while !code.is_empty() {
                        j -= 1;
                        let w = reference[j];
                        scatter(&mut code, &mut reference, w);
                    }
                }
                block.propagate(&mut grouped);
                assert_eq!(grouped, reference);
            }
        }
    }

    #[test]
    fn paired_gates_match_scalar_updates_across_pages_and_tails() {
        use crate::plonk::hinoki::BinaryWire;

        let gate = |i: usize| F::from_bits((1 << (i % 128)) ^ (17 * i as u128 + 3));
        let product = |i: usize| F::from_bits(u128::MAX - 37 * i as u128);
        for count in [1, 2, 3, 63, 64, 65, 127, 128, 129] {
            for mixed in [false, true] {
                let mut builder = BinaryCircuit::builder();
                let a = builder.input().unwrap();
                let mut tail = builder.input().unwrap();
                let c = builder.input().unwrap();
                // Register zero is the constant, then a, tail, c and the outputs.
                let mut expected = vec![F::ZERO; count + 4];
                let mut previous = 2;
                let mut p = 0;
                for i in 0..count {
                    let g = gate(i);
                    expected[i + 4] += g;
                    if mixed && i % 11 == 3 {
                        // A linear gate advances only the gate index.
                        expected[0] += g;
                        tail = builder.assign(BinaryWire::constant(true), None).unwrap();
                    } else {
                        let l = product(p);
                        let r = l * g;
                        p += 1;
                        expected[previous] += l;
                        expected[3] += r;
                        if mixed && i % 11 == 5 {
                            tail = builder.and(&tail, &c).unwrap();
                        } else {
                            // a + (a + tail)(a + c), sharing a and c across pairs.
                            expected[1] += g + l + r;
                            let left = a.clone().xor(&tail).unwrap();
                            let right = a.clone().xor(&c).unwrap();
                            tail = builder.assign(a.clone(), Some([left, right])).unwrap();
                        }
                    }
                    previous = i + 4;
                }
                builder.projection_boundary();
                let circuit = builder.build();
                let block = &circuit.projection.as_ref().unwrap().0[0];
                assert_ne!(block.gates[0][0] & PRODUCT, 0);
                let mut actual = vec![F::ZERO; block.work_len()];
                block.evaluate(&mut actual, &gate, &product);
                assert_eq!(actual, expected, "gates {count}, mixed {mixed}");
            }
        }
    }

    #[test]
    fn in_place_projection_matches_separate_scratch_and_output() {
        use crate::plonk::hinoki::BinaryWire;

        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        let mut tail = builder.input().unwrap();
        builder.projection_boundary();
        // Alternate long and short blocks. Each derived-only block sends
        // weights across the boundary without consuming any output slots.
        for width in [1, 65, 2, 127, 3, 64, 1] {
            let mixed = builder.derive(x.clone().xor(&tail).unwrap()).unwrap();
            builder.projection_boundary();
            builder.projection_boundary();
            for _ in 0..width {
                let linear = mixed.clone().xor(&BinaryWire::constant(true)).unwrap();
                tail = builder.assign(linear, Some([tail, x.clone()])).unwrap();
            }
            builder.projection_boundary();
        }
        let circuit = builder.build();
        let plan = circuit.projection.as_ref().unwrap();
        let gate = |i: usize| F::from_bits(19 * i as u128 + 1);
        let product = |i: usize| F::from_bits(u128::MAX - i as u128);

        // Use the old layout. Every block gets fresh scratch registers and
        // copies just its committed slots to their natural circuit positions.
        let mut expected = vec![F::ZERO; circuit.bits];
        let mut pending = vec![Vec::new(); plan.0.len()];
        let mut constant = F::ZERO;
        for (i, block) in plan.0.iter().enumerate().rev() {
            let mut work = vec![F::ZERO; block.work_len()];
            block.evaluate(&mut work, &gate, &product);
            constant += block.finish(i, &mut work, &mut pending);
            expected[block.slots.clone()].copy_from_slice(&work[1..1 + block.slots.len()]);
        }

        let check = || {
            assert_eq!(crate::multicore::current_num_threads(), 1);
            let (slots, actual) = plan.project(gate, product);
            assert_eq!(actual, constant);
            assert_eq!(slots.len(), expected.len());
            assert_eq!(
                slots.ordered().flatten().copied().collect::<Vec<_>>(),
                expected
            );
        };
        #[cfg(feature = "multicore")]
        maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap()
            .install(check);
        #[cfg(not(feature = "multicore"))]
        check();
    }
}
