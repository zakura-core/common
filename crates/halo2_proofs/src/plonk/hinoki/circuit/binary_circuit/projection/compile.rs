//! Translate the checked circuit into shared pages of block-local instructions.

use super::super::{Affine, BinaryCircuit, Wire};
use super::{Block, Boundary, PRODUCT, Plan};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

impl Boundary {
    pub(in crate::plonk::hinoki::circuit::binary_circuit) fn at(c: &BinaryCircuit) -> Self {
        Self {
            bits: c.bits,
            gates: c.gates.len(),
            derived: c.derived.len(),
            products: c.products.len(),
        }
    }
}

// A change to one gate need not duplicate the whole program.
const PAGE: usize = 64;

fn intern(pool: &mut HashSet<Arc<[u32]>>, code: &mut Vec<u32>) -> Arc<[u32]> {
    let page = pool.get(code.as_slice()).cloned().unwrap_or_else(|| {
        let page: Arc<[u32]> = code.as_slice().into();
        pool.insert(page.clone());
        page
    });
    code.clear();
    page
}

// For y = a + (a+b)(a+c), the five input references reduce to three.
// Mark the output instead of the length so the evaluator can distinguish
// this four-word encoding from a general affine or product gate.
fn compact(gate: &[u32]) -> Option<[u32; 4]> {
    let &[out, header, a, 2, x, y, 2, u, v] = gate else {
        return None;
    };
    if header != PRODUCT | 1 {
        return None;
    }
    let other = |x, y| {
        if x == a {
            Some(y)
        } else if y == a {
            Some(x)
        } else {
            None
        }
    };
    Some([out | PRODUCT, a, other(x, y)?, other(u, v)?])
}

impl Plan {
    // Leave exceptionally wide circuits on the original evaluator if a local
    // register or form length cannot be represented in the compact format.
    pub(in crate::plonk::hinoki::circuit::binary_circuit) fn compile(
        c: &BinaryCircuit,
        cuts: Vec<Boundary>,
    ) -> Option<Self> {
        let mut pool = HashSet::new();
        let mut blocks: Vec<Block> = Vec::new();
        let mut from = Boundary::default();
        for to in cuts.into_iter().chain([Boundary::at(c)]) {
            if to == from {
                continue;
            }
            let slots = from.bits..to.bits;
            let derived = from.derived..to.derived;
            let base = 1 + slots.len();
            if slots.len() >= PRODUCT as usize {
                return None;
            }
            let mut imports = Vec::new();
            let mut indices = HashMap::new();
            let mut form = |code: &mut Vec<u32>, f: &Affine, flag| {
                let wires = c.wires(f);
                let len = u32::try_from(wires.len() + usize::from(f.constant())).ok()?;
                if len >= PRODUCT {
                    return None;
                }
                code.push(len | flag);
                if f.constant() {
                    code.push(0);
                }
                for wire in wires {
                    let register = match wire {
                        Wire::Witness(i) if slots.contains(&(i as usize)) => {
                            1 + (i as usize - slots.start)
                        }
                        Wire::Derived(i) if derived.contains(&(i as usize)) => {
                            base + (i as usize - derived.start)
                        }
                        _ => *indices.entry(wire).or_insert_with(|| {
                            let index = base + derived.len() + imports.len();
                            imports.push(match wire {
                                Wire::Witness(i) => {
                                    let i = i as usize;
                                    let b = blocks.partition_point(|block| block.slots.end <= i);
                                    (b, 1 + (i - blocks[b].slots.start))
                                }
                                Wire::Derived(i) => {
                                    let i = i as usize;
                                    let b = blocks.partition_point(|block| block.derived.end <= i);
                                    (b, 1 + blocks[b].slots.len() + (i - blocks[b].derived.start))
                                }
                            });
                            index
                        }),
                    };
                    code.push(u32::try_from(register).ok()?);
                }
                Some(())
            };

            let mut code = Vec::new();
            let mut gates = Vec::new();
            let range = from.gates..to.gates;
            for (i, (g, factors)) in c.gates_in(range.clone()).1.enumerate() {
                let start = code.len();
                code.push((1 + (g.output as usize - slots.start)) as u32);
                form(
                    &mut code,
                    &g.linear,
                    if factors.is_some() { PRODUCT } else { 0 },
                )?;
                if let Some([a, b]) = factors {
                    form(&mut code, a, 0)?;
                    form(&mut code, b, 0)?;
                    if let Some(short) = compact(&code[start..]) {
                        code.truncate(start);
                        code.extend(short);
                    }
                }
                if (i + 1) % PAGE == 0 || i + 1 == range.len() {
                    gates.push(intern(&mut pool, &mut code));
                }
            }
            let mut definitions = Vec::new();
            for (i, f) in c.derived[derived.clone()].iter().rev().enumerate() {
                form(&mut code, f, 0)?;
                if (i + 1) % PAGE == 0 || i + 1 == derived.len() {
                    definitions.push(intern(&mut pool, &mut code));
                }
            }
            blocks.push(Block {
                slots,
                derived,
                gate: from.gates,
                product: from.products,
                imports,
                gates,
                definitions,
            });
            from = to;
        }
        Some(Self {
            blocks,
            schedules: Default::default(),
            incoming: Default::default(),
        })
    }
}
