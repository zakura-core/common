//! Translate the checked circuit into shared pages of block-local instructions.

use super::super::{Affine, BinaryCircuit, FormBuild, Wire};
use super::{
    Block, Boundary, COMPACT_FEEDBACK, LEFT_FEEDBACK, LEFT_SUM, PRODUCT, Plan, RIGHT_FEEDBACK, RUN,
    blocks::{Shape, push_step},
};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

// A change to one gate need not duplicate the whole program.
const PAGE: usize = 64;

// All pages are already interned by value. The pool owns every page until
// compilation ends, so a sequence of page addresses identifies one program.
#[derive(Debug, Default)]
struct Programs(HashMap<Vec<usize>, super::Program, FormBuild>);

impl Programs {
    fn intern(&mut self, pages: Vec<Arc<[u32]>>) -> super::Program {
        let key = pages.iter().map(|page| page.as_ptr() as usize).collect();
        self.0.entry(key).or_insert_with(|| pages.into()).clone()
    }
}

/// Move `code` into the pool's one copy of its value, leaving it empty.
fn intern(pool: &mut HashSet<Arc<[u32]>, FormBuild>, code: &mut Vec<u32>) -> Arc<[u32]> {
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
    if header != PRODUCT | 1 || a & PRODUCT != 0 {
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

// A carry gate often shares a long XOR with a sum in the same block.
// For y = a + left * (a+c) and s = left+c, use left = s+c.
// The sum may instead be on the right. Keep the order of the factors
// because their weights differ. Always match the entire XOR, constants
// included. The two high bits mark a shared sum and its side.
fn shared_sum(
    gate: &[u32],
    sums: &HashMap<&[u32], u32, FormBuild>,
    lookup: &mut Vec<u32>,
) -> Option<[u32; 4]> {
    let &[out, header, a, len, ref rest @ ..] = gate else {
        return None;
    };
    if header != PRODUCT | 1 || a & PRODUCT != 0 {
        return None;
    }
    let (left, right) = rest.split_at(len as usize);
    lookup.clear();
    let (terms, side, carry) = match (left, right) {
        (_, &[2, first, c]) if first == a && c != u32::MAX => {
            lookup.extend_from_slice(left);
            lookup.push(c);
            // A sum built as rest + c + a also represents (a + rest) + c.
            // Try the original order first and keep a leading constant fixed.
            if let Some(&sum) = sums.get(lookup.as_slice()) {
                return (sum & PRODUCT == 0).then_some([out | PRODUCT, a | PRODUCT, sum, c]);
            }
            let start = usize::from(left.first() == Some(&0));
            if left.get(start) != Some(&a) {
                return None;
            }
            lookup[start..].rotate_left(1);
            (lookup.as_slice(), 0, c)
        }
        // The first bit has no incoming carry.
        (_, &[1, first]) if first == a => (left, 0, u32::MAX),
        (&[first, c], &[_, ref rhs @ ..]) if first == a && c != u32::MAX => {
            // The right factor is a + rest. Its sum was defined as
            // c + rest + a, with the optional constant stored first.
            let start = usize::from(rhs.first() == Some(&0));
            if rhs.get(start) != Some(&a) {
                return None;
            }
            lookup.extend_from_slice(&rhs[..start]);
            lookup.push(c);
            lookup.extend_from_slice(&rhs[start + 1..]);
            lookup.push(a);
            (lookup.as_slice(), PRODUCT, c)
        }
        _ => return None,
    };
    let sum = *sums.get(terms)?;
    (sum & PRODUCT == 0).then_some([out | PRODUCT, a | PRODUCT, sum | side, carry])
}

// Reuse a previous definition whose interior matches the current XOR.
// If old = a + shared + b, the same shared terms can be read as old+a+b.
// Retain both endpoints. Equal constant bits cancel each other.
fn shorten(
    code: &mut Vec<u32>,
    form: &[u32],
    register: u32,
    shared: &HashMap<&[u32], (u32, &[u32]), FormBuild>,
) {
    if form.len() >= 7 {
        let start = 1 + usize::from(form[0] == 0);
        for tail in [2, 1, 3, 4] {
            let end = form.len() - tail;
            let Some(&(old, previous)) = shared.get(&form[start..end]) else {
                continue;
            };
            let head = 1 + usize::from(previous[0] == 0);
            let constant = start != head;
            let len = 4 + tail + usize::from(constant);
            if old >= register || len >= form.len() {
                continue;
            }
            code.push(len as u32);
            if constant {
                code.push(0);
            }
            code.push(form[start - 1]);
            code.push(old);
            code.push(previous[head - 1]);
            code.push(previous[previous.len() - 1]);
            code.extend_from_slice(&form[end..]);
            return;
        }
    }
    code.push(form.len() as u32);
    code.extend_from_slice(form);
}

// Consecutive definitions often target the same columns, each shifted
// down by one register. Transpose the run only if none of those writes
// can change another source in the run. Destinations can overlap.
pub(super) fn encode_runs(mut page: &[u32], mut end: usize, code: &mut Vec<u32>) {
    while !page.is_empty() {
        let width = page[0] as usize;
        let stride = 1 + width;
        let first = &page[1..stride];
        let mut count = 1;
        for row in page[stride..].chunks_exact(stride) {
            if row[0] != page[0]
                || !first.iter().zip(&row[1..]).all(|(&high, &low)| {
                    high.checked_sub(count as u32) == Some(low)
                        && ((high as usize) < end - count - 1 || low as usize >= end)
                })
            {
                break;
            }
            count += 1;
        }
        let (run, rest) = page.split_at(count * stride);
        if count >= 4 && width != 0 {
            code.extend([RUN | width as u32, count as u32]);
            code.extend_from_slice(first);
        } else {
            code.extend_from_slice(run);
        }
        end -= count;
        page = rest;
    }
}

// Preserve all four words of each compact gate implicitly. The output
// advances by one, and the feedback register is always output minus one.
fn run_step([out, a, sum, c]: [u32; 4]) -> Option<[u32; 4]> {
    let out = out & !PRODUCT;
    let prev = out - 1;
    if a & PRODUCT == 0 {
        return (c == prev).then_some([COMPACT_FEEDBACK, out, a, sum]);
    }
    let a = a & !PRODUCT;
    if c == prev && sum & PRODUCT == 0 {
        return Some([LEFT_SUM, out, a, sum]);
    }
    if a != prev || c == u32::MAX {
        return None;
    }
    let kind = if sum & PRODUCT == 0 {
        LEFT_FEEDBACK
    } else {
        RIGHT_FEEDBACK
    };
    Some([kind, out, c, sum & !PRODUCT])
}

fn append_short(code: &mut Vec<u32>, previous: Option<usize>, short: [u32; 4]) -> Option<usize> {
    let Some([kind, out, x, s]) = run_step(short) else {
        code.extend(short);
        return None;
    };
    if let Some(start) = previous {
        let (count, [k, first, a, b]) = match code[start..] {
            [PRODUCT, n, k, y, a, b] => (n, [k, y, a, b]),
            [y, a, b, c] => (1, run_step([y, a, b, c]).unwrap()),
            _ => unreachable!("previous carry ends at the next instruction"),
        };
        if k == kind
            && first + count == out
            && a.checked_add(count) == Some(x)
            && b.checked_add(count) == Some(s)
        {
            code.truncate(start);
            code.extend([PRODUCT, count + 1, kind, first, a, b]);
            return Some(start);
        }
    }
    let start = code.len();
    code.extend(short);
    Some(start)
}

/// The verifier's instructions for a shape.
#[derive(Clone, Debug)]
struct Compiled {
    gates: super::Program,
    definitions: super::Program,
    layered: Arc<[u32]>,
    hidden_len: usize,
}

/// The block that holds a wire, and the wire's local register in it.
pub(in crate::circuit::binary_circuit) fn locate(blocks: &[Block], wire: Wire) -> (usize, usize) {
    match wire {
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
    }
}

/// Turns each finished block of a circuit into a [`Block`], keeping one copy
/// of the blocks that repeat.
#[derive(Debug, Default)]
pub(in crate::circuit::binary_circuit) struct Compiler {
    shapes: HashMap<Arc<Shape>, Compiled, FormBuild>,
    layered_pool: HashSet<Arc<[u32]>, FormBuild>,
    pool: HashSet<Arc<[u32]>, FormBuild>,
    programs: Programs,
    blocks: Vec<Block>,
    pub(in crate::circuit::binary_circuit) end: Boundary,
    // The outline of an earlier block and that block's index.
    repeats: HashMap<Box<[u32]>, usize, FormBuild>,
    // The number of words that `repeats` holds.
    retained: usize,
    // The number of blocks recognized as an earlier block moved.
    #[cfg(test)]
    recognized: usize,
}

// The outlines kept to recognize repeated blocks may hold this many words.
// A block is still compared with them after they fill this space, unless
// its own outline is longer than all of it.
const OUTLINES: usize = 1 << 22;

/// The tables of the block between `from` and `to`, with each index taken
/// from the start of the block. Two blocks have the same outline only if one
/// is the other moved: each wire of each form lies at the same distance from
/// the start of its block. Such blocks compile to the same instructions and
/// differ in where they are and in which blocks hold their imports.
///
/// `None` for a block with a temporary product, for one whose outline is
/// longer than `OUTLINES`, and for a circuit too large to tell a wire's
/// index from the mark of a form that has no wire of that kind.
fn outline(c: &BinaryCircuit, from: Boundary, to: Boundary) -> Option<Vec<u32>> {
    const HEADER: usize = 5;
    let len = HEADER
        + 4 * c.gates.len()
        + c.products.len()
        + 6 * c.product_factors.len()
        + 3 * c.derived.len()
        + 2 * c.derivation_steps.len();
    if !c.hidden.is_empty() || len > OUTLINES {
        return None;
    }
    // Every wire's index is below `u32::MAX`, which then only marks a form
    // without a wire of one kind.
    u32::try_from(to.bits).ok()?;
    u32::try_from(to.derived).ok()?;
    let starts = [from.bits as u32, from.derived as u32];
    let mut words = Vec::with_capacity(len);
    for count in [
        to.bits - from.bits,
        c.derived.len(),
        c.gates.len(),
        c.products.len(),
        c.derivation_steps.len(),
    ] {
        words.push(u32::try_from(count).ok()?);
    }
    let form = |words: &mut Vec<u32>, f: &Affine| {
        words.push(f.span.word());
        // A span fixes which kinds of wire a form has, and a base matters
        // only for a kind that it has.
        if f.span.range(&c.wide_spans).is_empty() {
            words.extend([0; 2]);
        } else {
            for (base, start) in f.bases.into_iter().zip(starts) {
                words.push(if base == u32::MAX {
                    base
                } else {
                    base.wrapping_sub(start)
                });
            }
        }
    };
    for gate in &c.gates {
        words.push(gate.output.wrapping_sub(starts[0]));
        form(&mut words, &gate.linear);
    }
    words.extend_from_slice(&c.products);
    for f in c.product_factors.iter().flatten() {
        form(&mut words, f);
    }
    for f in &c.derived {
        form(&mut words, f);
    }
    for &(gate, last) in &c.derivation_steps {
        words.extend([gate, last]);
    }
    debug_assert_eq!(words.len(), len);
    Some(words)
}

impl Compiler {
    /// The plan of all blocks pushed.
    pub(in crate::circuit::binary_circuit) fn finish(self) -> Plan {
        Plan::new(self.blocks, self.end)
    }

    /// The blocks pushed so far.
    pub(in crate::circuit::binary_circuit) fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    /// Append a copy of a block that ends at `end` and reads `imports`.
    pub(in crate::circuit::binary_circuit) fn copy(
        &mut self,
        block: usize,
        end: Boundary,
        imports: Vec<(usize, usize)>,
    ) {
        let from = self.end;
        self.blocks.push(Block {
            slots: from.bits..end.bits,
            derived: from.derived..end.derived,
            gate: from.gates,
            product: from.products,
            hidden_start: self.hidden_end(),
            imports,
            ..self.blocks[block].clone()
        });
        self.end = end;
    }

    /// The number of temporary products in the blocks pushed so far.
    fn hidden_end(&self) -> usize {
        let last = self.blocks.last();
        last.map_or(0, |block| block.hidden_start + block.hidden_len)
    }

    /// Take the block whose tables `c` holds, which starts where the previous
    /// one ended. Returns `None` if a local register or a form's length does
    /// not fit the instructions.
    pub(in crate::circuit::binary_circuit) fn push(&mut self, c: &BinaryCircuit) -> Option<()> {
        let from = self.end;
        let hidden_start = self.hidden_end();
        let to = Boundary {
            bits: c.bits,
            gates: from.gates + c.gates.len(),
            derived: from.derived + c.derived.len(),
            products: from.products + c.products.len(),
        };
        if to == from {
            return Some(());
        }
        let Self {
            shapes,
            layered_pool,
            pool,
            programs,
            blocks,
            end,
            repeats,
            retained,
            #[cfg(test)]
            recognized,
        } = self;
        let slots = from.bits..to.bits;
        let derived = from.derived..to.derived;
        let base = 1 + slots.len();
        if slots.len() >= PRODUCT as usize {
            return None;
        }
        // Most blocks of a circuit with repeated parts are an earlier block
        // moved. Recognize one from its tables, before translating them.
        let outline = outline(c, from, to);
        if let Some(&earlier) = outline.as_deref().and_then(|words| repeats.get(words)) {
            let source = &blocks[earlier];
            // A wire that the earlier block imports lies as far before this
            // block as it lay before that one.
            let imports = source
                .imports
                .iter()
                .map(|&(owner, register)| {
                    let owner = &blocks[owner];
                    let wire = match register.checked_sub(1 + owner.slots.len()) {
                        None => {
                            let slot = owner.slots.start + register - 1;
                            Wire::Witness((slot + slots.start - source.slots.start) as u32)
                        }
                        Some(index) => {
                            let index = owner.derived.start + index;
                            Wire::Derived((index + derived.start - source.derived.start) as u32)
                        }
                    };
                    locate(blocks, wire)
                })
                .collect();
            let block = Block {
                hidden_start,
                hidden_len: 0,
                layered: source.layered.clone(),
                slots,
                derived,
                gate: from.gates,
                product: from.products,
                imports,
                shape: source.shape.clone(),
                gates: source.gates.clone(),
                definitions: source.definitions.clone(),
            };
            blocks.push(block);
            *end = to;
            #[cfg(test)]
            {
                *recognized += 1;
            }
            return Some(());
        }
        let mut imports = Vec::new();
        let mut indices = HashMap::<_, _, FormBuild>::default();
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
                        imports.push(locate(blocks, wire));
                        index
                    }),
                };
                code.push(u32::try_from(register).ok()?);
            }
            Some(())
        };

        // Assign local register numbers once, in an order that depends only
        // on the tables, so that equal blocks number their imports alike.
        let mut raw = Vec::new();
        let mut ranges = Vec::with_capacity(derived.len());
        for f in &c.derived {
            let start = raw.len();
            form(&mut raw, f, 0)?;
            ranges.push(start + 1..raw.len());
        }
        let mut extra = Vec::new();
        let mut factors = vec![0..0; c.derived.len()];
        if !c.hidden.is_empty() {
            let mut hidden = c.hidden.iter().rev().peekable();
            for (i, f) in c.derived.iter().enumerate().rev() {
                let product = hidden.next_if(|product| product.derived_index as usize == i);
                form(&mut extra, f, if product.is_some() { PRODUCT } else { 0 })?;
                if let Some(product) = product {
                    let start = extra.len();
                    for f in &product.factors {
                        form(&mut extra, f, 0)?;
                    }
                    factors[i] = start..extra.len();
                }
            }
            assert!(hidden.next().is_none());
        }
        // The output, then the forms as `form` writes them.
        let mut gates = Vec::new();
        let mut schedule = Vec::new();
        let mut next = 0;
        for (g, product, through) in c.scheduled_gates() {
            for i in next..through {
                push_step(
                    &mut schedule,
                    None,
                    &raw[ranges[i].clone()],
                    &extra[factors[i].clone()],
                )?;
            }
            next = next.max(through);
            let start = gates.len();
            let output = 1 + (g.output - slots.start as u32);
            debug_assert!((1..PRODUCT).contains(&output));
            gates.push(output);
            let flag = if product.is_some() { PRODUCT } else { 0 };
            form(&mut gates, &g.linear, flag)?;
            let linear = start + 2..gates.len();
            for f in product.into_iter().flatten() {
                form(&mut gates, f, 0)?;
            }
            let rest = linear.end..gates.len();
            push_step(&mut schedule, Some(output), &gates[linear], &gates[rest])?;
        }
        for i in next..c.derived.len() {
            push_step(
                &mut schedule,
                None,
                &raw[ranges[i].clone()],
                &extra[factors[i].clone()],
            )?;
        }

        let shape = Shape::new([slots.len(), derived.len(), imports.len()], &schedule);
        drop(schedule);
        let (shape, compiled) = if let Some((shape, compiled)) = shapes.get_key_value(&shape) {
            (shape.clone(), compiled.clone())
        } else {
            let hidden_len = c.hidden.len();
            let layered = intern(layered_pool, &mut extra);
            let mut sums = HashMap::<_, _, FormBuild>::default();
            let mut shared = HashMap::<_, _, FormBuild>::default();
            // The layered instructions hold the definitions of a block with
            // temporary products.
            if hidden_len != 0 {
                ranges.clear();
            }
            for (i, range) in ranges.iter().enumerate() {
                let terms = &raw[range.clone()];
                let register = u32::try_from(base + i).ok()?;
                sums.insert(terms, register);
                if terms.len() >= 5 {
                    let start = 1 + usize::from(terms[0] == 0);
                    shared
                        .entry(&terms[start..terms.len() - 1])
                        .or_insert((register, terms));
                }
            }
            let mut lookup = Vec::new();
            let mut code = Vec::new();
            let mut pages = Vec::new();
            let mut previous = None;
            let mut rest = &gates[..];
            for i in 0..c.gates.len() {
                // An output and one form, or three for a product.
                let mut len = 1;
                for _ in 0..if rest[1] & PRODUCT == 0 { 1 } else { 3 } {
                    len += 1 + (rest[len] & !PRODUCT) as usize;
                }
                let (gate, after) = rest.split_at(len);
                rest = after;
                let last = previous.take();
                if let Some(short) = compact(gate).or_else(|| shared_sum(gate, &sums, &mut lookup))
                {
                    previous = append_short(&mut code, last, short);
                } else {
                    code.extend_from_slice(gate);
                }
                if (i + 1) % PAGE == 0 || i + 1 == c.gates.len() {
                    pages.push(intern(pool, &mut code));
                    previous = None;
                }
            }
            let mut definitions = Vec::new();
            let mut page = Vec::new();
            let count = ranges.len();
            let mut end = base + count;
            for (i, range) in ranges.into_iter().rev().enumerate() {
                let register = (base + count - 1 - i) as u32;
                shorten(&mut page, &raw[range], register, &shared);
                if (i + 1) % PAGE == 0 || i + 1 == count {
                    encode_runs(&page, end, &mut code);
                    page.clear();
                    end = register as usize;
                    definitions.push(intern(pool, &mut code));
                }
            }
            let compiled = Compiled {
                gates: programs.intern(pages),
                definitions: programs.intern(definitions),
                layered,
                hidden_len,
            };
            let shape = Arc::new(shape);
            shapes.insert(shape.clone(), compiled.clone());
            (shape, compiled)
        };
        if let Some(words) = outline.filter(|words| words.len() <= OUTLINES - *retained) {
            *retained += words.len();
            repeats.insert(words.into(), blocks.len());
        }
        blocks.push(Block {
            hidden_start,
            hidden_len: compiled.hidden_len,
            layered: compiled.layered,
            slots,
            derived,
            gate: from.gates,
            product: from.products,
            imports,
            shape,
            gates: compiled.gates,
            definitions: compiled.definitions,
        });
        *end = to;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::F128 as F;
    use crate::{BinaryCircuitBuilder, BinaryWire};

    /// Rounds of blocks that read the round before them. A round's blocks
    /// repeat those of the round `period` before it. `room` is the space for
    /// outlines, and without any no block is recognized. Returns the compiled blocks
    /// and how many of them were recognized as an earlier block moved.
    fn chained_rounds(period: usize, room: usize) -> (String, usize) {
        let mut b = BinaryCircuitBuilder::new();
        b.blocks.retained = OUTLINES - room;
        let mut state: Vec<_> = (0..5).map(|_| b.input().unwrap()).collect();
        for round in 0..9 {
            // Six gates precede each round, in two blocks that are split at
            // a different gate each time. A round reads the third gate, so a
            // repeated block finds the same wire in a different block.
            b.projection_boundary();
            let mut shared = None;
            for gate in 0..6 {
                let wire = b.assign(BinaryWire::constant(gate == 2), None).unwrap();
                if gate == 2 {
                    shared = Some(wire);
                }
                if gate == round % 5 {
                    b.projection_boundary();
                }
            }
            b.projection_boundary();
            let key = b.input().unwrap().xor(&shared.unwrap()).unwrap();
            for step in 0..40 {
                let [x, y, z] = [0, 1, 2].map(|i| state[(step + i) % 5].clone());
                let mixed = x.clone().xor(&y).unwrap().xor(&key).unwrap();
                let named = b.derive(mixed).unwrap();
                let flip = BinaryWire::constant((step + round % period).is_multiple_of(3));
                let linear = z.xor(&flip).unwrap();
                state[step % 5] = if step % 4 == 0 {
                    b.assign(linear.xor(&named).unwrap(), None).unwrap()
                } else {
                    b.assign(linear, Some([named, y])).unwrap()
                };
                if step == 19 {
                    b.projection_boundary();
                }
            }
        }
        let recognized = b.blocks.recognized;
        let circuit = b.build().unwrap();
        (
            format!("{:?}", circuit.projection.unwrap().blocks),
            recognized,
        )
    }

    #[test]
    fn a_moved_block_compiles_as_the_block_it_repeats() {
        for period in [1, 2, 3] {
            let (expected, none) = chained_rounds(period, 0);
            assert_eq!(none, 0);
            let (blocks, recognized) = chained_rounds(period, OUTLINES);
            assert_eq!(blocks, expected, "period {period}");
            // A round has two blocks. The second repeats that of the round
            // `period` before. The first reads the round before it, and the
            // first round reads the inputs instead, at other distances. The
            // two blocks of six gates repeat after five rounds, and two
            // short ones without the third gate repeat sooner.
            let expected = (8 - period) + (9 - period) + 8 + 2;
            assert_eq!(recognized, expected, "period {period}");
        }
        // With room for part of the outlines, the rest compile as before.
        let (expected, _) = chained_rounds(1, 0);
        let (blocks, recognized) = chained_rounds(1, 400);
        assert_eq!(blocks, expected);
        assert!((1..25).contains(&recognized));
    }

    #[test]
    fn feedback_runs_match_individual_gates_on_both_sides() {
        for n in 2..=PAGE as u32 {
            for (kind, first) in [
                (LEFT_SUM, [PRODUCT | 65, PRODUCT | 1, 130, 64]),
                (LEFT_FEEDBACK, [PRODUCT | 65, PRODUCT | 64, 130, 1]),
                (
                    RIGHT_FEEDBACK,
                    [PRODUCT | 65, PRODUCT | 64, PRODUCT | 130, 1],
                ),
                (COMPACT_FEEDBACK, [PRODUCT | 65, 1, 130, 64]),
            ] {
                let mut packed = Vec::new();
                let mut plain = Vec::new();
                let mut previous = None;
                for i in 0..n {
                    let gate = first.map(|r| r + i);
                    plain.extend(gate);
                    previous = append_short(&mut packed, previous, gate);
                }
                assert_eq!(packed.len(), 6);
                assert_eq!(&packed[..3], &[PRODUCT, n, kind]);
                let eval = |page: Vec<u32>| {
                    let block = Block {
                        hidden_start: 0,
                        hidden_len: 0,
                        layered: Vec::new().into(),
                        slots: 0..193,
                        derived: 0..0,
                        gate: 3,
                        product: 7,
                        imports: vec![],
                        gates: Arc::from([Arc::from(page)]),
                        definitions: Arc::from([]),
                        shape: Default::default(),
                    };
                    let mut work = vec![F::ONE; block.work_len()];
                    block.evaluate(&mut work, &|i| F::from_bits(i as u128 + 5), &|i| {
                        F::from_bits(i as u128 * 17)
                    });
                    work
                };
                assert_eq!(eval(packed), eval(plain));
            }
        }
    }

    // ---- Compiled shortcuts against a direct walk of the circuit ----

    use proptest::{
        prelude::Rng,
        test_runner::{RngAlgorithm, TestRng},
    };

    // Weight every gate, left factor and right factor (product weight times
    // gate weight) straight from the circuit's own forms, then substitute
    // the derived forms in reverse. No compiled instruction is read.
    fn direct_walk(c: &BinaryCircuit, g: &[F], l: &[F]) -> (Vec<F>, F) {
        fn spread(
            c: &BinaryCircuit,
            f: &Affine,
            w: F,
            slots: &mut [F],
            derived: &mut [F],
            constant: &mut F,
        ) {
            if f.constant() {
                *constant += w;
            }
            for wire in c.wires(f) {
                match wire {
                    Wire::Witness(i) => slots[i as usize] += w,
                    Wire::Derived(i) => derived[i as usize] += w,
                }
            }
        }
        let mut slots = vec![F::ZERO; c.bits];
        let mut derived = vec![F::ZERO; c.derived.len()];
        let mut constant = F::ZERO;
        let mut p = 0;
        for (i, (gate, factors)) in c.gates_with_products().enumerate() {
            slots[gate.output as usize] += g[i];
            spread(
                c,
                &gate.linear,
                g[i],
                &mut slots,
                &mut derived,
                &mut constant,
            );
            if let Some([left, right]) = factors {
                spread(c, left, l[p], &mut slots, &mut derived, &mut constant);
                spread(
                    c,
                    right,
                    l[p] * g[i],
                    &mut slots,
                    &mut derived,
                    &mut constant,
                );
                p += 1;
            }
        }
        for (i, f) in c.derived.iter().enumerate().rev() {
            let w = derived[i];
            spread(c, f, w, &mut slots, &mut derived, &mut constant);
        }
        (slots, constant)
    }

    // How often each compiled shortcut occurs, read back from the
    // instruction pages so that a generator change that stops reaching a
    // shortcut fails the test instead of silently weakening it.
    #[derive(Default, Debug)]
    struct Shortcuts {
        compact: usize,
        left_sum: usize,
        left_sum_reordered: usize,
        first_bit: usize,
        right_sum: usize,
        merged: [usize; 4],
        shortened: usize,
        shortened_with_constant: usize,
        definition_runs: usize,
        run_writes_above: usize,
        run_writes_below: usize,
    }

    impl Shortcuts {
        fn add(&mut self, c: &BinaryCircuit, plan: &Plan) {
            let gates: Vec<_> = c.gates_with_products().collect();
            for (index, block) in plan.blocks.iter().enumerate() {
                let base = 1 + block.slots.len();
                let end = plan
                    .blocks
                    .get(index + 1)
                    .map_or(c.gates.len(), |next| next.gate);
                // A sum matched in the gate's own order begins with the
                // left factor's terms. The reordered match starts at its
                // second term, so the prefixes differ.
                let in_order = |gate: usize, sum: u32| {
                    let left = &gates[gate].1.expect("a shared sum is a product")[0];
                    let def = &c.derived[block.derived.start + sum as usize - base];
                    let n = c.wires(left).len();
                    c.wires(def).take(n).eq(c.wires(left))
                };
                let (mut direct, mut reordered) = (0, 0);
                let mut left_sum = |in_order: bool| {
                    if in_order {
                        direct += 1;
                    } else {
                        reordered += 1;
                    }
                };
                let mut merged = [0; 4];
                let mut singles = [0; 3];
                let mut i = block.gate;
                for page in block.gates.iter() {
                    let mut code = &page[..];
                    while !code.is_empty() {
                        if code[0] == PRODUCT {
                            let (count, kind, sum) = (code[1], code[2], code[5]);
                            if kind == LEFT_SUM || kind == LEFT_FEEDBACK {
                                for k in 0..count {
                                    left_sum(in_order(i + k as usize, sum + k));
                                }
                            }
                            merged[kind as usize] += 1;
                            i += count as usize;
                            code = &code[6..];
                        } else if code[0] & PRODUCT != 0 {
                            let [_, a, sum, carry] = code[..4] else {
                                unreachable!()
                            };
                            if a & PRODUCT == 0 {
                                singles[0] += 1;
                            } else if sum & PRODUCT != 0 {
                                singles[1] += 1;
                            } else if carry == u32::MAX {
                                singles[2] += 1;
                            } else {
                                left_sum(in_order(i, sum));
                            }
                            i += 1;
                            code = &code[4..];
                        } else {
                            code = &code[1..];
                            let mut forms = 1;
                            while forms > 0 {
                                let header = code[0];
                                forms += if header & PRODUCT != 0 { 1 } else { -1 };
                                code = &code[1 + (header & !PRODUCT) as usize..];
                            }
                            i += 1;
                        }
                    }
                }
                assert_eq!(i, end, "every gate decoded");
                for (total, n) in self.merged.iter_mut().zip(merged) {
                    *total += n;
                }
                self.compact += singles[0];
                self.right_sum += singles[1];
                self.first_bit += singles[2];
                self.left_sum += direct;
                self.left_sum_reordered += reordered;
                let mut j = base + block.derived.len();
                for page in block.definitions.iter() {
                    let mut code = &page[..];
                    while !code.is_empty() {
                        let header = code[0];
                        if header & RUN != 0 {
                            let count = code[1] as usize;
                            let ends = &code[2..2 + (header & !RUN) as usize];
                            self.definition_runs += 1;
                            for &last in ends {
                                if (last as usize) < j {
                                    self.run_writes_below += 1;
                                } else {
                                    self.run_writes_above += 1;
                                }
                            }
                            j -= count;
                            code = &code[2 + ends.len()..];
                        } else {
                            j -= 1;
                            let def = &c.derived[block.derived.start + j - base];
                            let len = header as usize;
                            if len < c.wires(def).len() + usize::from(def.constant()) {
                                self.shortened += 1;
                                if code[1] == 0 {
                                    self.shortened_with_constant += 1;
                                }
                            }
                            code = &code[1 + len..];
                        }
                    }
                }
                assert_eq!(j, base, "every definition decoded");
            }
        }
    }

    // Seeded circuits made of the shapes the compiler shortens: adders whose
    // carry enters the sum on either side, wide XORs sharing an interior,
    // definition columns shifted by a fixed distance, carry chains whose
    // outputs are not adjacent, and first bits whose right factor is a
    // different wire. A fraction of each shape is perturbed into a near miss.
    fn shortcut_circuit(seed: u32) -> (BinaryCircuit, TestRng) {
        let mut bytes = [0x5a; 32];
        bytes[..4].copy_from_slice(&seed.to_le_bytes());
        let mut rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
        let mut b = BinaryCircuitBuilder::new();
        let mut pool: Vec<BinaryWire> = (0..rng.gen_range(6..=20))
            .map(|_| b.input().unwrap())
            .collect();
        let mut derived: Vec<BinaryWire> = Vec::new();
        let near = [0.0, 0.05, 0.2, 0.5][(seed % 4) as usize];
        let xor_all = |ws: &[BinaryWire], k: bool| {
            ws.iter()
                .fold(BinaryWire::constant(k), |acc, w| acc.xor(w).unwrap())
        };
        let perturb =
            |rng: &mut TestRng, ts: &mut Vec<BinaryWire>, k: &mut bool, pool: &[BinaryWire]| {
                if !rng.gen_bool(near) {
                    return;
                }
                match rng.gen_range(0..5) {
                    0 => *k = !*k,
                    1 if ts.len() > 1 => {
                        let i = rng.gen_range(0..ts.len());
                        ts.remove(i);
                    }
                    2 => ts.push(pool[rng.gen_range(0..pool.len())].clone()),
                    3 if ts.len() > 1 => {
                        let i = rng.gen_range(0..ts.len());
                        let j = rng.gen_range(0..ts.len());
                        ts.swap(i, j);
                    }
                    _ => {
                        let n = ts.len();
                        ts.rotate_left(rng.gen_range(0..n.max(1)));
                    }
                }
            };
        let cut = |rng: &mut TestRng, b: &mut BinaryCircuitBuilder| {
            if rng.gen_bool(0.02) {
                b.projection_boundary();
            }
        };
        if rng.gen_bool(0.7) {
            b.projection_boundary();
        }
        for _ in 0..rng.gen_range(1..=6) {
            match rng.gen_range(0..9) {
                // Adders with the sum x + y + k + c defined in gate order
                // or rotated. Omitting the extra terms gives a majority gate.
                t @ (0 | 3) => {
                    let w = rng.gen_range(1..=90);
                    let xs: Vec<_> = (0..w).map(|_| b.input().unwrap()).collect();
                    let ys: Vec<_> = (0..w).map(|_| b.input().unwrap()).collect();
                    let ks: Vec<_> = if t == 3 {
                        vec![]
                    } else {
                        (0..rng.gen_range(0..3))
                            .map(|_| pool[rng.gen_range(0..pool.len())].clone())
                            .collect()
                    };
                    let kconst = t == 0 && rng.gen_bool(0.5);
                    let mut carry = rng
                        .gen_bool(0.5)
                        .then(|| pool[rng.gen_range(0..pool.len())].clone());
                    let rotated = rng.gen_bool(0.5);
                    for i in 0..w {
                        let mut lt = vec![xs[i].clone(), ys[i].clone()];
                        lt.extend(ks.iter().cloned());
                        let left = xor_all(&lt, kconst);
                        let right = match &carry {
                            Some(c) => xs[i].clone().xor(c).unwrap(),
                            None => xs[i].clone(),
                        };
                        let mut st: Vec<_> = if rotated {
                            lt[1..].to_vec()
                        } else {
                            lt.clone()
                        };
                        st.extend(carry.iter().cloned());
                        if rotated {
                            st.push(xs[i].clone());
                        }
                        let mut sk = kconst;
                        perturb(&mut rng, &mut st, &mut sk, &pool);
                        let before = rng.gen_bool(0.5);
                        if before {
                            derived.push(b.derive(xor_all(&st, sk)).unwrap());
                        }
                        let out = b.assign(xs[i].clone(), Some([left, right])).unwrap();
                        if !before {
                            derived.push(b.derive(xor_all(&st, sk)).unwrap());
                        }
                        carry = Some(out.clone());
                        pool.push(out);
                        cut(&mut rng, &mut b);
                    }
                }
                // Carry chains whose linear term is the previous output, with
                // the shared sum in either factor.
                t @ (1 | 2) => {
                    let w = rng.gen_range(1..=90);
                    let cs: Vec<_> = (0..w).map(|_| b.input().unwrap()).collect();
                    let ys: Vec<_> = (0..w).map(|_| b.input().unwrap()).collect();
                    let ks: Vec<_> = (0..rng.gen_range(0..3))
                        .map(|_| pool[rng.gen_range(0..pool.len())].clone())
                        .collect();
                    let kconst = rng.gen_bool(0.5);
                    let mut a = pool[rng.gen_range(0..pool.len())].clone();
                    for i in 0..w {
                        let mut rest = vec![ys[i].clone()];
                        rest.extend(ks.iter().cloned());
                        let (left, right, mut st) = if t == 1 {
                            let mut rt = vec![a.clone()];
                            rt.extend(rest.iter().cloned());
                            let mut st = vec![cs[i].clone()];
                            st.extend(rest.iter().cloned());
                            st.push(a.clone());
                            (a.clone().xor(&cs[i]).unwrap(), xor_all(&rt, kconst), st)
                        } else {
                            let mut lt = vec![a.clone()];
                            lt.extend(rest.iter().cloned());
                            let mut st = lt.clone();
                            st.push(cs[i].clone());
                            (xor_all(&lt, kconst), a.clone().xor(&cs[i]).unwrap(), st)
                        };
                        let mut sk = kconst;
                        perturb(&mut rng, &mut st, &mut sk, &pool);
                        let before = rng.gen_bool(0.5);
                        if before {
                            derived.push(b.derive(xor_all(&st, sk)).unwrap());
                        }
                        let out = b.assign(a.clone(), Some([left, right])).unwrap();
                        if !before {
                            derived.push(b.derive(xor_all(&st, sk)).unwrap());
                        }
                        a = out.clone();
                        pool.push(out);
                        cut(&mut rng, &mut b);
                    }
                }
                // Wide XORs sharing an interior with an earlier definition.
                4 => {
                    for _ in 0..rng.gen_range(1..=40) {
                        let src: Vec<BinaryWire> = pool.iter().chain(&derived).cloned().collect();
                        let pick = |rng: &mut TestRng| src[rng.gen_range(0..src.len())].clone();
                        let m: Vec<_> = (0..rng.gen_range(2..=8)).map(|_| pick(&mut rng)).collect();
                        let mut ot = vec![pick(&mut rng)];
                        ot.extend(m.iter().cloned());
                        ot.push(pick(&mut rng));
                        let ok = rng.gen_bool(0.5);
                        derived.push(b.derive(xor_all(&ot, ok)).unwrap());
                        for _ in 0..rng.gen_range(1..=3) {
                            let f1 = match rng.gen_range(0..3) {
                                0 => ot[0].clone(),
                                1 => ot[ot.len() - 1].clone(),
                                _ => pick(&mut rng),
                            };
                            let mut nt = vec![f1];
                            nt.extend(m.iter().cloned());
                            for _ in 0..rng.gen_range(1..=4) {
                                nt.push(if rng.gen_bool(0.2) {
                                    ot[ot.len() - 1].clone()
                                } else {
                                    pick(&mut rng)
                                });
                            }
                            let mut nk = rng.gen_bool(0.5);
                            perturb(&mut rng, &mut nt, &mut nk, &src);
                            derived.push(b.derive(xor_all(&nt, nk)).unwrap());
                        }
                        cut(&mut rng, &mut b);
                    }
                }
                // Shifted definition columns: fresh inputs, imports from the
                // previous block, a fixed wire, or this run's own earlier
                // definitions a fixed distance back.
                5 => {
                    let k = rng.gen_range(1..=80);
                    let mut cols: Vec<Option<Vec<BinaryWire>>> = Vec::new();
                    let mut imported = false;
                    for _ in 0..rng.gen_range(1..=6) {
                        cols.push(match rng.gen_range(0..4) {
                            0 => Some((0..k).map(|_| b.input().unwrap()).collect()),
                            1 => {
                                imported = true;
                                Some((0..k).map(|_| b.input().unwrap()).collect())
                            }
                            2 => Some(vec![pool[rng.gen_range(0..pool.len())].clone(); k]),
                            _ => None,
                        });
                    }
                    if imported || rng.gen_bool(0.3) {
                        b.projection_boundary();
                    }
                    let shift = rng.gen_range(1..=6);
                    let mut run: Vec<BinaryWire> = Vec::new();
                    for i in 0..k {
                        let mut ts: Vec<_> = cols
                            .iter()
                            .map(|col| match col {
                                Some(col) => col[i].clone(),
                                None if i >= shift => run[i - shift].clone(),
                                None => pool[i % pool.len()].clone(),
                            })
                            .collect();
                        let mut kk = false;
                        perturb(&mut rng, &mut ts, &mut kk, &pool);
                        let d = b.derive(xor_all(&ts, kk)).unwrap();
                        run.push(d.clone());
                        derived.push(d);
                    }
                }
                // An adder whose carry input is a fresh bit allocated before
                // each gate, so consecutive outputs are two slots apart and
                // must not merge into one run.
                7 => {
                    let w = rng.gen_range(2..=40);
                    let xs: Vec<_> = (0..w).map(|_| b.input().unwrap()).collect();
                    let ys: Vec<_> = (0..w).map(|_| b.input().unwrap()).collect();
                    let k0 = pool[rng.gen_range(0..pool.len())].clone();
                    for i in 0..w {
                        let c = b.input().unwrap();
                        let terms = [xs[i].clone(), ys[i].clone(), k0.clone()];
                        let mut sum = terms.to_vec();
                        sum.push(c.clone());
                        derived.push(b.derive(xor_all(&sum, true)).unwrap());
                        let right = xs[i].clone().xor(&c).unwrap();
                        let out = b
                            .assign(xs[i].clone(), Some([xor_all(&terms, true), right]))
                            .unwrap();
                        pool.push(out);
                    }
                }
                // First bits: a sum in the left factor and a single right
                // factor that is the linear term or a different wire.
                8 => {
                    for _ in 0..rng.gen_range(1..=20) {
                        let src: Vec<BinaryWire> = pool.iter().chain(&derived).cloned().collect();
                        let pick = |rng: &mut TestRng| src[rng.gen_range(0..src.len())].clone();
                        let a = pick(&mut rng);
                        let lt: Vec<_> =
                            (0..rng.gen_range(2..=5)).map(|_| pick(&mut rng)).collect();
                        let kk = rng.gen_bool(0.5);
                        derived.push(b.derive(xor_all(&lt, kk)).unwrap());
                        let x = if rng.gen_bool(0.5) {
                            a.clone()
                        } else {
                            pick(&mut rng)
                        };
                        pool.push(b.assign(a, Some([xor_all(&lt, kk), x])).unwrap());
                    }
                }
                // Unstructured gates.
                _ => {
                    for _ in 0..rng.gen_range(1..=60) {
                        let src: Vec<BinaryWire> = pool.iter().chain(&derived).cloned().collect();
                        let pick = |rng: &mut TestRng| src[rng.gen_range(0..src.len())].clone();
                        let a = pick(&mut rng);
                        let form = |rng: &mut TestRng| {
                            let ws: Vec<_> = (0..rng.gen_range(1..=4)).map(|_| pick(rng)).collect();
                            xor_all(&ws, rng.gen_bool(0.3))
                        };
                        let (l, r) = (form(&mut rng), form(&mut rng));
                        let factors = rng.gen_bool(0.8).then_some([l, r]);
                        pool.push(b.assign(a, factors).unwrap());
                        cut(&mut rng, &mut b);
                    }
                }
            }
            if rng.gen_bool(0.3) {
                b.projection_boundary();
            }
        }
        // Give every derived wire weight, so a wrong encoding is visible.
        if rng.gen_bool(0.5) {
            b.projection_boundary();
        }
        for d in &derived {
            b.assign(d.clone(), None).unwrap();
        }
        b.projection_boundary();
        (b.build().unwrap(), rng)
    }

    #[test]
    fn compiled_shortcuts_match_a_direct_walk_on_seeded_circuits() {
        let mut seen = Shortcuts::default();
        for seed in 0..256 {
            let (c, mut rng) = shortcut_circuit(seed);
            let plan = c.projection.as_ref().expect("seeded circuits compile");
            let tables = c.expand();
            seen.add(&tables, plan);
            let mut table = |n| {
                (0..n)
                    .map(|_| F::from_bits(rng.r#gen()))
                    .collect::<Vec<_>>()
            };
            let g = table(c.gate_count());
            let l = table(c.product_count());
            let (expected, constant) = direct_walk(&tables, &g, &l);
            let (slots, projected) = plan.project(|i| g[i], |i| l[i]);
            assert_eq!(projected, constant, "constant, seed {seed}");
            let actual: Vec<F> = slots.ordered().flatten().copied().collect();
            assert_eq!(actual.len(), expected.len(), "seed {seed}");
            if let Some(i) = (0..actual.len()).find(|&i| actual[i] != expected[i]) {
                panic!("slot {i} differs, seed {seed}");
            }
        }
        let Shortcuts {
            compact,
            left_sum,
            left_sum_reordered,
            first_bit,
            right_sum,
            merged,
            shortened,
            shortened_with_constant,
            definition_runs,
            run_writes_above,
            run_writes_below,
        } = &seen;
        for (name, count) in [
            ("compact gate", compact),
            ("sum on the left", left_sum),
            ("reordered sum on the left", left_sum_reordered),
            ("first bit", first_bit),
            ("sum on the right", right_sum),
            ("merged left-sum carries", &merged[LEFT_SUM as usize]),
            (
                "merged left-feedback carries",
                &merged[LEFT_FEEDBACK as usize],
            ),
            (
                "merged right-feedback carries",
                &merged[RIGHT_FEEDBACK as usize],
            ),
            ("merged compact carries", &merged[COMPACT_FEEDBACK as usize]),
            ("shortened definition", shortened),
            (
                "shortened definition with a constant",
                shortened_with_constant,
            ),
            ("definition run", definition_runs),
            ("run writing above itself", run_writes_above),
            ("run writing below itself", run_writes_below),
        ] {
            assert!(*count > 0, "no {name} compiled: {seen:?}");
        }
    }
}
