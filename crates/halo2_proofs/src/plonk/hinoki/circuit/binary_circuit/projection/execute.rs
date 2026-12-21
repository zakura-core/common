//! Evaluate gate weights independently, then substitute derived forms in reverse order.

use super::{Block, PRODUCT, Plan};
use crate::plonk::hinoki::binary_field::F128 as F;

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
                let g = gate(i);
                i += 1;
                if code[0] & PRODUCT != 0 {
                    let l = product(p);
                    p += 1;
                    let r = l * g;
                    let (short, rest) = code.split_at(4);
                    work[(short[0] & !PRODUCT) as usize] += g;
                    work[short[1] as usize] += g + l + r;
                    work[short[2] as usize] += l;
                    work[short[3] as usize] += r;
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
                j -= 1;
                scatter(&mut code, work, work[j]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::plonk::hinoki::BinaryCircuit;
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
