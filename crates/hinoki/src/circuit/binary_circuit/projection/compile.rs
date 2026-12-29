//! Translate the checked circuit into shared pages of block-local instructions.

use super::super::{
    Affine, BinaryCircuit, FormBuild, Wire,
    repeated_parts::{Instance, Parts, Replays, Template},
};
use super::{
    Block, Boundary, COMPACT_FEEDBACK, Import, LEFT_FEEDBACK, LEFT_SUM, PRODUCT, Plan,
    RIGHT_FEEDBACK, RUN,
    blocks::{SHORT_LENGTHS, Shape, StepWord, gate_header_parts, hash_page, step_header},
    import,
};
use core::hash::BuildHasher;
use std::{collections::HashMap, sync::Arc};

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

// The pages compiled before any of them is interned.
const BATCH: usize = 1024;

std::thread_local! {
    /// How many [`off_the_pool`] calls this thread is inside.
    static OFF_THE_POOL: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// Run `work` with every binary circuit builder on this thread kept off the
/// thread pool, whatever was asked of the builder itself. The circuits are
/// the same.
///
/// Wrap in this whatever makes a value that another thread waits for with
/// a lock or a condition variable. A pool worker that waits for the pool
/// takes up other work of the pool until its own is done. If that is the
/// work which waits for the value, it waits on the very worker that is
/// making the value, and neither ends. Work that keeps off the pool never
/// takes up other work.
///
/// This covers what a builder does. It cannot stop `work` from using the
/// pool in a way of its own.
pub fn off_the_pool<R>(work: impl FnOnce() -> R) -> R {
    struct Inside;
    impl Drop for Inside {
        fn drop(&mut self) {
            OFF_THE_POOL.with(|depth| depth.set(depth.get() - 1));
        }
    }
    OFF_THE_POOL.with(|depth| depth.set(depth.get() + 1));
    let _inside = Inside;
    work()
}

/// Whether this thread is inside [`off_the_pool`].
pub fn is_off_the_pool() -> bool {
    OFF_THE_POOL.with(|depth| depth.get() != 0)
}

/// The pages of `batch` in order, compiled on the pool by one of its
/// workers if the batch is worth sharing out, `shared` allows it and the
/// thread is not inside [`off_the_pool`].
fn compile_pages(
    batch: core::ops::Range<usize>,
    page: &(impl Fn(usize) -> Vec<u32> + Sync),
    shared: bool,
) -> Vec<Vec<u32>> {
    // A thread outside the pool does not use it. It would wait for a
    // worker, and a caller that builds a part of a circuit on a thread of
    // its own may have the workers waiting for that part. Such a thread
    // builds one block of several that are built at once, and its pages
    // take less time than threads of their own would take to start.
    //
    // Neither does a worker that builds a part which is waited for. A
    // worker that waits for the pool takes up other work of the pool
    // meanwhile, and that may be the work that waits for this part: it
    // would then wait on the worker that it runs on, for ever.
    #[cfg(feature = "multicore")]
    if shares_out(batch.len(), shared) {
        use crate::multicore::prelude::*;
        return batch.into_par_iter().map(page).collect();
    }
    #[cfg(not(feature = "multicore"))]
    let _ = shared;
    batch.map(page).collect()
}

/// Whether [`compile_pages`] shares out a batch of `pages` pages, given
/// whether it may.
fn shares_out(pages: usize, shared: bool) -> bool {
    #[cfg(feature = "multicore")]
    return shared
        && pages >= 16
        && !is_off_the_pool()
        && maybe_rayon::current_thread_index().is_some();
    #[cfg(not(feature = "multicore"))]
    {
        let _ = (pages, shared);
        false
    }
}

/// One copy of each page, under a hash of its words. A pool that grows
/// moves the pages by that hash and does not read them again. Two pages
/// with one hash take the keys that follow it.
type Pool = HashMap<u64, Arc<[u32]>, FormBuild>;

/// The hash of each page that a compiler holds, by where the page is. A
/// page that goes to another compiler is not read again for its hash.
type Hashes = HashMap<usize, u64, FormBuild>;

fn place(page: &Arc<[u32]>) -> usize {
    page.as_ptr() as usize
}

/// Move `code` into the pool's one copy of its value, leaving it empty.
fn intern(pool: &mut Pool, hashes: &mut Hashes, code: &mut Vec<u32>) -> Arc<[u32]> {
    let hash = hash_page(code);
    let mut key = hash;
    let page = loop {
        match pool.get(&key) {
            Some(page) if **page == **code => break page.clone(),
            Some(_) => key = key.wrapping_add(1),
            None => {
                let page: Arc<[u32]> = code.as_slice().into();
                pool.insert(key, page.clone());
                hashes.insert(place(&page), hash);
                break page;
            }
        }
    };
    code.clear();
    page
}

/// The pool's one copy of the value of `page`, which is `page` itself if
/// the pool had none. So a page that comes from another compiler is kept
/// once, not copied. `hash` is the hash of the page, if the compiler it
/// comes from had it.
fn share(pool: &mut Pool, hashes: &mut Hashes, page: &Arc<[u32]>, hash: Option<u64>) -> Arc<[u32]> {
    debug_assert!(hash.is_none_or(|hash| hash == hash_page(page)));
    let hash = hash.unwrap_or_else(|| hash_page(page));
    let mut key = hash;
    loop {
        match pool.get(&key) {
            Some(known) if **known == **page => return known.clone(),
            Some(_) => key = key.wrapping_add(1),
            None => {
                pool.insert(key, page.clone());
                hashes.insert(place(page), hash);
                return page.clone();
            }
        }
    }
}

// For y = a + (a+b)(a+c), the five input references reduce to three.
// Mark the output instead of the length so the evaluator can distinguish
// this four-word encoding from a general affine or product gate.
//
// The gate has the output `out`, a product and a form of one register, and
// its step has `rest` after its first two words. The step is read where it
// is: most such gates are of this kind.
fn compact_step<W: StepWord>(out: u32, rest: &[W]) -> Option<[u32; 4]> {
    let &[a, x_len, x, y, u_len, u, v] = rest else {
        return None;
    };
    let [a, x_len, x, y, u_len, u, v] = [a, x_len, x, y, u_len, u, v].map(Into::into);
    if x_len != 2 || u_len != 2 || a & PRODUCT != 0 {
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
//
// `find` gives the register of the sum that has the terms it is given. The
// terms it is asked for depend on the gate alone, and on whether the first
// of them was found.
fn shared_sum(
    gate: &[u32],
    mut find: impl FnMut(&[u32]) -> Option<u32>,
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
            if let Some(sum) = find(lookup.as_slice()) {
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
    let sum = find(terms)?;
    (sum & PRODUCT == 0).then_some([out | PRODUCT, a | PRODUCT, sum | side, carry])
}

/// The sums that some gate asks for, as a bit for each of their hashes. A
/// sum that no gate asks for has such a bit now and then, and is kept for
/// nothing.
struct Wanted(Box<[u64; Self::WORDS]>);

impl Wanted {
    /// Enough bits to tell most sums apart in a block of a hundred thousand
    /// gates, and few enough to stay near at hand.
    const WORDS: usize = 1 << 11;

    fn place(hash: u64) -> (usize, u64) {
        // The high bits of a product are its best.
        let bit = (hash >> (u64::BITS - 17)) as usize;
        (bit / 64, 1 << (bit % 64))
    }

    fn insert(&mut self, hash: u64) {
        let (word, bit) = Self::place(hash);
        self.0[word] |= bit;
    }

    fn contains(&self, hash: u64) -> bool {
        let (word, bit) = Self::place(hash);
        self.0[word] & bit != 0
    }
}

impl Default for Wanted {
    fn default() -> Self {
        Self(Box::new([0; Self::WORDS]))
    }
}

/// A bit for the length of a sum's terms, to tell most of the sums that no
/// gate asks for without reading them. The long ones share a bit.
fn length_bit(len: usize) -> u64 {
    1 << len.min(63)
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

/// What [`encode_runs`] writes for a page that holds the forms of the derived
/// wires `wires` from the last to the first, each under its length: `raw`
/// holds the step of wire `i` from `starts[i]` on, a header and the form.
/// The forms are read where they are.
fn encode_form_runs(
    raw: &[u32],
    starts: &[u32],
    wires: core::ops::Range<usize>,
    mut end: usize,
    code: &mut Vec<u32>,
) {
    let form = |wire: usize| &raw[starts[wire] as usize + 1..starts[wire + 1] as usize];
    let mut next = wires.end;
    while next > wires.start {
        let first = form(next - 1);
        let mut count = 1;
        while next - count > wires.start {
            let row = form(next - 1 - count);
            if row.len() != first.len()
                || !first.iter().zip(row).all(|(&high, &low)| {
                    high.checked_sub(count as u32) == Some(low)
                        && ((high as usize) < end - count - 1 || low as usize >= end)
                })
            {
                break;
            }
            count += 1;
        }
        if count >= 4 && !first.is_empty() {
            code.extend([RUN | first.len() as u32, count as u32]);
            code.extend_from_slice(first);
        } else {
            for wire in (next - count..next).rev() {
                let row = form(wire);
                code.push(row.len() as u32);
                code.extend_from_slice(row);
            }
        }
        end -= count;
        next -= count;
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

/// [`locate`], trying block `near` first.
pub(in crate::circuit::binary_circuit) fn locate_near(
    blocks: &[Block],
    wire: Wire,
    near: usize,
) -> (usize, usize) {
    if let Some(block) = blocks.get(near) {
        match wire {
            Wire::Witness(i) if block.slots.contains(&(i as usize)) => {
                return (near, 1 + (i as usize - block.slots.start));
            }
            Wire::Derived(i) if block.derived.contains(&(i as usize)) => {
                let local = i as usize - block.derived.start;
                return (near, 1 + block.slots.len() + local);
            }
            _ => {}
        }
    }
    locate(blocks, wire)
}

/// What [`Compiler::append`] reads of the compiler it is given.
struct Other {
    hashes: Hashes,
    blocks: Vec<Block>,
    end: Boundary,
}

/// Turns each finished block of a circuit into a [`Block`], keeping one copy
/// of the blocks that repeat.
#[derive(Debug, Default)]
pub(in crate::circuit::binary_circuit) struct Compiler {
    shapes: HashMap<Arc<Shape>, Compiled, FormBuild>,
    layered_pool: Pool,
    pool: Pool,
    /// The hashes of the pages of both pools.
    hashes: Hashes,
    programs: Programs,
    blocks: Vec<Block>,
    pub(in crate::circuit::binary_circuit) end: Boundary,
    /// Whether this compiler keeps to the thread that calls it. See
    /// [`BinaryCircuitBuilder::off_the_pool`](super::super::BinaryCircuitBuilder::off_the_pool).
    pub(in crate::circuit::binary_circuit) off_the_pool: bool,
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
        imports: Vec<Import>,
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

    /// Append a copy of each of `blocks`, a run of this compiler's blocks,
    /// which ends at `end`.
    ///
    /// `imports` holds what each block of the run imports, one block after
    /// another, and `import_ends` where the imports of each block end. An
    /// import of a block of the run names that block by its index in the
    /// run. Any other has `u32::MAX` for its block, and its place is the
    /// entry of `outside` that its register names.
    pub(in crate::circuit::binary_circuit) fn copy_run(
        &mut self,
        blocks: core::ops::Range<usize>,
        end: Boundary,
        imports: &[(u32, u32)],
        import_ends: &[u32],
        outside: &[Import],
    ) {
        let Some(from) = self.blocks.get(blocks.start) else {
            return;
        };
        let base = self.blocks.len();
        let to = self.end;
        let was = Boundary {
            bits: from.slots.start,
            gates: from.gate,
            derived: from.derived.start,
            products: from.product,
        };
        let (hidden_was, hidden) = (from.hidden_start, self.hidden_end());
        self.blocks.reserve(blocks.len());
        let mut first = 0;
        for (block, &last) in blocks.zip(import_ends) {
            let imports = imports[first..last as usize]
                .iter()
                .map(|&(source, register)| {
                    if source == u32::MAX {
                        outside[register as usize]
                    } else {
                        ((base + source as usize) as u32, register)
                    }
                })
                .collect();
            first = last as usize;
            let block = &self.blocks[block];
            let copy = Block {
                slots: block.slots.start - was.bits + to.bits..block.slots.end - was.bits + to.bits,
                derived: block.derived.start - was.derived + to.derived
                    ..block.derived.end - was.derived + to.derived,
                gate: block.gate - was.gates + to.gates,
                product: block.product - was.products + to.products,
                imports,
                shape: block.shape.clone(),
                gates: block.gates.clone(),
                definitions: block.definitions.clone(),
                hidden_start: block.hidden_start - hidden_was + hidden,
                hidden_len: block.hidden_len,
                layered: block.layered.clone(),
            };
            self.blocks.push(copy);
        }
        self.end = end;
    }

    /// Append a copy of `block`, a block of another compiler, that ends at
    /// `end` and reads `imports`, and return its index.
    ///
    /// The result is what pushing the block's tables here would have made:
    /// if this compiler has the shape, the copy takes that shape and its
    /// programs, and the pages of a new shape go through this compiler's
    /// pools.
    ///
    /// `hashes` is [`Self::page_hashes`] of the block, from the compiler
    /// that made it, or nothing.
    pub(in crate::circuit::binary_circuit) fn adopt(
        &mut self,
        block: &Block,
        hashes: &[u64],
        end: Boundary,
        imports: Vec<Import>,
    ) -> usize {
        let found = self.shapes.get_key_value(&block.shape);
        let (shape, compiled) = if let Some((shape, compiled)) = found {
            (shape.clone(), compiled.clone())
        } else {
            let pages = 1 + block.gates.len() + block.definitions.len();
            let mut hashes = (hashes.len() == pages).then(|| hashes.iter().copied());
            let mut hash = || hashes.as_mut().and_then(Iterator::next);
            let layered = share(
                &mut self.layered_pool,
                &mut self.hashes,
                &block.layered,
                hash(),
            );
            let mut pages = |program: &super::Program| -> Vec<Arc<[u32]>> {
                (program.iter())
                    .map(|page| share(&mut self.pool, &mut self.hashes, page, hash()))
                    .collect()
            };
            let gates = pages(&block.gates);
            let definitions = pages(&block.definitions);
            let compiled = Compiled {
                gates: self.programs.intern(gates),
                definitions: self.programs.intern(definitions),
                layered,
                hidden_len: block.hidden_len,
            };
            self.shapes.insert(block.shape.clone(), compiled.clone());
            (block.shape.clone(), compiled)
        };
        let from = self.end;
        self.blocks.push(Block {
            slots: from.bits..end.bits,
            derived: from.derived..end.derived,
            gate: from.gates,
            product: from.products,
            hidden_start: self.hidden_end(),
            imports,
            shape,
            gates: compiled.gates,
            definitions: compiled.definitions,
            hidden_len: compiled.hidden_len,
            layered: compiled.layered,
        });
        self.end = end;
        self.blocks.len() - 1
    }

    /// Append the blocks of `other`, a compiler of blocks that read nothing
    /// before their own first, as the blocks that follow this one's.
    ///
    /// The result is what pushing the same blocks here would have made: a
    /// block whose shape this compiler has takes that shape and its
    /// programs, and the pages of a new shape go through this compiler's
    /// pools.
    pub(in crate::circuit::binary_circuit) fn append(&mut self, other: Self) {
        let other = Other {
            hashes: other.hashes,
            blocks: other.blocks,
            end: other.end,
        };
        let from = self.end;
        let first = self.blocks.len();
        let hidden = self.hidden_end();
        for mut block in other.blocks {
            let found = self.shapes.get_key_value(&block.shape);
            let (shape, compiled) = if let Some((shape, compiled)) = found {
                (shape.clone(), compiled.clone())
            } else {
                let hash = |page: &Arc<[u32]>| other.hashes.get(&place(page)).copied();
                let layered = share(
                    &mut self.layered_pool,
                    &mut self.hashes,
                    &block.layered,
                    hash(&block.layered),
                );
                let mut pages = |program: &super::Program| -> Vec<Arc<[u32]>> {
                    (program.iter())
                        .map(|page| share(&mut self.pool, &mut self.hashes, page, hash(page)))
                        .collect()
                };
                let gates = pages(&block.gates);
                let definitions = pages(&block.definitions);
                let compiled = Compiled {
                    gates: self.programs.intern(gates),
                    definitions: self.programs.intern(definitions),
                    layered,
                    hidden_len: block.hidden_len,
                };
                self.shapes.insert(block.shape.clone(), compiled.clone());
                (block.shape, compiled)
            };
            self.blocks.push(Block {
                slots: from.bits + block.slots.start..from.bits + block.slots.end,
                derived: from.derived + block.derived.start..from.derived + block.derived.end,
                gate: from.gates + block.gate,
                product: from.products + block.product,
                imports: {
                    for (owner, _) in &mut block.imports {
                        *owner += first as u32;
                    }
                    block.imports
                },
                shape,
                gates: compiled.gates,
                definitions: compiled.definitions,
                hidden_start: hidden + block.hidden_start,
                hidden_len: compiled.hidden_len,
                layered: compiled.layered,
            });
        }
        self.end = Boundary {
            bits: from.bits + other.end.bits,
            gates: from.gates + other.end.gates,
            derived: from.derived + other.end.derived,
            products: from.products + other.end.products,
        };
    }

    /// The hash of each page of `block`, a block of this compiler, in the
    /// order that [`Self::adopt`] reads them. Empty if one is not known.
    pub(in crate::circuit::binary_circuit) fn page_hashes(&self, block: &Block) -> Vec<u64> {
        let pages = core::iter::once(&block.layered)
            .chain(block.gates.iter())
            .chain(block.definitions.iter());
        let hashes: Option<Vec<u64>> = pages
            .map(|page| self.hashes.get(&place(page)).copied())
            .collect();
        hashes.unwrap_or_default()
    }

    /// The number of temporary products in the blocks pushed so far.
    fn hidden_end(&self) -> usize {
        let last = self.blocks.last();
        last.map_or(0, |block| block.hidden_start + block.hidden_len)
    }

    /// Take the block whose tables `c` holds, which starts where the previous
    /// one ended. Returns `None` if a local register or a form's length does
    /// not fit the instructions.
    ///
    /// `replays` holds the parts of `parts` that were repeated in the block.
    /// Their steps are written from the parts, and are the steps that the
    /// tables give once they are written: the tables may hold nothing for
    /// what such a part added.
    pub(in crate::circuit::binary_circuit) fn push(
        &mut self,
        c: &BinaryCircuit,
        replays: &Replays,
        parts: &Parts,
    ) -> Option<()> {
        let from = self.end;
        let hidden_start = self.hidden_end();
        // How many gates, derived wires, products and temporary products the
        // block has. The tables hold none for a part that left its steps
        // unwritten, and hold the rest in their order.
        let lens = [
            c.gates.len() + replays.holes[0],
            c.derived.len() + replays.holes[1],
            c.products.len() + replays.holes[2],
            c.hidden.len() + replays.holes[3],
        ];
        let to = Boundary {
            bits: c.bits,
            gates: from.gates + lens[0],
            derived: from.derived + lens[1],
            products: from.products + lens[2],
        };
        if to == from {
            return Some(());
        }
        let slots = from.bits..to.bits;
        let derived = from.derived..to.derived;
        let base = 1 + slots.len();
        if slots.len() >= PRODUCT as usize {
            return None;
        }
        let mut registers = Registers {
            c,
            blocks: &self.blocks,
            slots: slots.clone(),
            derived: derived.clone(),
            imports: Vec::new(),
            indices: HashMap::default(),
            last: 0,
            lengths: 0,
        };

        // Assign local register numbers once, in an order that depends only
        // on the tables, so that equal blocks number their imports alike.
        //
        // `raw` holds the step of each derived wire as it is without
        // factors, a header and the form, and step `i` starts at
        // `starts[i]`.
        let form_words = |f: &Affine| c.wires(f).len() + usize::from(f.constant());
        let mut raw = Vec::new();
        let mut starts = Vec::with_capacity(lens[1] + 1);
        // The parts that were repeated in the block, unless a register of
        // the block may not fit a word.
        let fits = u32::try_from(1 + to.bits + to.derived).is_ok();
        let instances = if fits && !without_parts() {
            replays.instances.as_slice()
        } else {
            // The builder has written the tables for these.
            assert!(replays.instances.iter().all(|instance| !instance.unwritten));
            &[]
        };
        let mut repeated = Repeated {
            parts,
            wires: &replays.wires,
            registers: vec![
                0;
                if instances.is_empty() {
                    0
                } else {
                    replays.wires.len()
                }
            ],
            instances,
            lens,
        };
        let mut instances = instances.iter().peekable();
        let mut next = 0;
        // How many of the wires before `next` the table does not hold.
        let mut absent = 0;
        'derived: while next < lens[1] {
            // The parts come in their order. One that made no derived wire
            // has no steps here.
            while let Some(instance) = instances.next_if(|at| at.derived as usize <= next) {
                let template = parts.template(instance);
                if instance.derived as usize != next || template.derived.is_empty() {
                    continue;
                }
                registers.resolve(&mut repeated, instance, &template.derived_inputs)?;
                let bases = registers.bases(instance);
                let inputs = repeated.registers_of(instance);
                // The part keeps these steps one after another, and the
                // step of a temporary product says there that it has no
                // factors, as the step of every derived wire does here.
                let first = u32::try_from(raw.len()).ok()?;
                u32::try_from(raw.len() + template.derived_words.len()).ok()?;
                starts.extend(template.derived_starts.iter().map(|&start| first + start));
                write_part(&mut raw, &template.derived_words, bases, inputs);
                registers.lengths |= template.lengths[0];
                next += template.derived.len();
                if instance.unwritten {
                    absent += template.derived.len();
                }
                continue 'derived;
            }
            let start = raw.len();
            starts.push(u32::try_from(start).ok()?);
            let len = registers.form(&mut raw, &c.derived[next - absent], 0)?;
            raw[start] = step_header(len, true, false)?;
            next += 1;
        }
        starts.push(u32::try_from(raw.len()).ok()?);
        // The words of form `i` without its header.
        let words = |i: usize| starts[i] as usize + 1..starts[i + 1] as usize;
        let mut extra = Vec::new();
        // Where the factors of each derived wire lie in `extra`, if any
        // wire has factors.
        let mut factors = Vec::new();
        let mut temporary_factor_words = 0;
        if lens[3] != 0 {
            factors = vec![0..0; lens[1]];
            let mut hidden = c.hidden.iter().rev().peekable();
            // The parts from the last to the first, and how many temporary
            // products of the part at hand are still to come.
            let instances = repeated.instances;
            let mut instances = instances.iter().rev().peekable();
            let mut left = None;
            for i in (0..lens[1]).rev() {
                let product = hidden.next_if(|product| product.derived_index as usize == i);
                // The part that made the wire, if one did, wrote its factors
                // as its steps have them.
                while instances.next_if(|at| at.derived as usize > i).is_some() {
                    left = None;
                }
                let part = instances.peek().copied().and_then(|instance| {
                    let template = parts.template(instance);
                    let made = i - instance.derived as usize;
                    (made < template.derived.len()).then_some((instance, template))
                });
                if let (Some((instance, template)), None) = (part, left) {
                    registers.resolve(&mut repeated, instance, &template.factor_inputs)?;
                    left = Some(template.temporaries.len());
                }
                // The form as `raw` has it, where every wire that it
                // imports got its register, under its length with the flag.
                let words = words(i);
                // A part that left its steps unwritten has its temporary
                // products in its steps alone.
                let unwritten = matches!(
                    (part, left),
                    (Some((instance, template)), Some(left))
                        if instance.unwritten
                            && left != 0
                            && instance.derived + template.temporaries[left - 1][0] == i as u32
                );
                let flag = if product.is_some() || unwritten {
                    PRODUCT
                } else {
                    0
                };
                extra.push(words.len() as u32 | flag);
                extra.extend_from_slice(&raw[words]);
                if product.is_some() || unwritten {
                    let start = extra.len();
                    if let (Some((instance, template)), Some(left)) = (part, &mut left) {
                        *left -= 1;
                        let [wire, from, to] = template.temporaries[*left];
                        debug_assert_eq!(instance.derived + wire, i as u32);
                        write_part(
                            &mut extra,
                            &template.words[from as usize..to as usize],
                            registers.bases(instance),
                            repeated.registers_of(instance),
                        );
                    } else if let Some(product) = product {
                        for f in &product.factors {
                            registers.form(&mut extra, f, 0)?;
                        }
                    }
                    temporary_factor_words += extra.len() - start;
                    factors[i] = start..extra.len();
                }
            }
            assert!(hidden.next().is_none());
        }
        // `raw` already includes the header for each derived wire. A gate
        // adds a header and output, and a factor adds its own length word.
        let derived_words = raw.len().checked_add(temporary_factor_words)?;
        // A part keeps how many words the steps of its gates have, and the
        // tables say it for the gates between the parts. Where a part left
        // its steps unwritten, the tables hold nothing for them.
        let gates_between = |words: usize, gates: core::ops::Range<usize>| {
            (c.gates[gates].iter()).try_fold(words, |words, gate| {
                words.checked_add(2 + form_words(&gate.linear))
            })
        };
        let factors_between = |words: usize, products: core::ops::Range<usize>| {
            (c.product_factors[products].iter().flatten())
                .try_fold(words, |words, f| words.checked_add(1 + form_words(f)))
        };
        let mut schedule_words = derived_words;
        let (mut gate, mut product) = (0, 0);
        // How many of the gates before `gate` and of the products before
        // `product` the tables do not hold.
        let mut absent = [0; 2];
        for instance in repeated.instances {
            let template = parts.template(instance);
            let products = instance.products();
            let before = gate - absent[0]..instance.gate as usize - absent[0];
            schedule_words = gates_between(schedule_words, before)?;
            let before = product - absent[1]..products - absent[1];
            schedule_words = factors_between(schedule_words, before)?;
            schedule_words = schedule_words.checked_add(template.gate_words)?;
            gate = instance.gate as usize + template.gates.len();
            product = products + template.products.len();
            if instance.unwritten {
                absent[0] += template.gates.len();
                absent[1] += template.products.len();
            }
        }
        schedule_words = gates_between(schedule_words, gate - absent[0]..c.gates.len())?;
        let after = product - absent[1]..c.product_factors.len();
        schedule_words = factors_between(schedule_words, after)?;
        // A step is found again by a word of its place.
        u32::try_from(schedule_words).ok()?;
        let derived_steps = DerivedSteps {
            raw: &raw,
            starts: &starts,
            extra: &extra,
            factors: &factors,
        };
        // Write the steps in the words that the shape stores them in, which
        // are the short ones for nearly every block. Most blocks repeat a
        // shape, and for those the steps are all that is needed.
        let mut steps = Vec::with_capacity(lens[0]);
        let short = if registers.short() && !long_first() {
            let schedule = registers.schedule::<u16>(
                &derived_steps,
                schedule_words,
                &mut steps,
                &mut repeated,
            )?;
            // The gates may have imported a wire too many.
            registers.short().then_some(schedule)
        } else {
            None
        };
        let long = if short.is_none() {
            let schedule = registers.schedule::<u32>(
                &derived_steps,
                schedule_words,
                &mut steps,
                &mut repeated,
            )?;
            Some(schedule)
        } else {
            None
        };
        let imports = registers.imports;
        let mut new = NewShape {
            compiler: self,
            steps: &steps,
            raw: &raw,
            starts: &starts,
            extra: &mut extra,
            base,
            hidden_len: lens[3],
            defined: if lens[3] == 0 { derived.len() } else { 0 },
        };
        let counts = [slots.len(), derived.len(), imports.len()];
        // Whether a word of the steps is long is known only when the block
        // has too many registers for the short words, or too long a form,
        // to be sure that none is.
        let (shape, short) = match (short, long) {
            (Some(schedule), _) => (Shape::of(counts, schedule), true),
            (None, Some(schedule))
                if schedule.iter().fold(0, |all, &word| all | word) > u32::from(u16::MAX) =>
            {
                (Shape::of(counts, schedule), false)
            }
            (None, Some(schedule)) => {
                let schedule: Vec<u16> = schedule.iter().map(|&word| word as u16).collect();
                (Shape::of(counts, schedule), true)
            }
            (None, None) => unreachable!("the steps were written"),
        };
        let (shape, compiled) = if short {
            new.find_or_compile::<u16>(shape)?
        } else {
            new.find_or_compile::<u32>(shape)?
        };
        self.blocks.push(Block {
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
        self.end = to;
        Some(())
    }
}

#[cfg(test)]
std::thread_local! {
    /// Whether [`Compiler::push`] on this thread writes the steps of every
    /// block in the long words first, as it does for a block that may have
    /// a long word.
    static LONG_FIRST: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

#[cfg(test)]
std::thread_local! {
    /// Whether [`Compiler::push`] on this thread writes every step from
    /// the tables, and none from the parts that were repeated.
    pub(in crate::circuit::binary_circuit) static WITHOUT_PARTS: core::cell::Cell<bool> =
        const { core::cell::Cell::new(false) };
}

/// Whether the steps of repeated parts are to be written from the tables.
/// Only a test asks for that.
pub(in crate::circuit::binary_circuit) fn without_parts() -> bool {
    #[cfg(test)]
    return WITHOUT_PARTS.get();
    #[cfg(not(test))]
    false
}

/// Whether the steps are to be written in the long words also where the
/// short ones are sure to hold them. Only a test asks for that.
fn long_first() -> bool {
    #[cfg(test)]
    return LONG_FIRST.get();
    #[cfg(not(test))]
    false
}

/// Gives each wire that the forms of a block read its register: a slot of
/// the block, a derived wire of the block, or a wire of an earlier block,
/// which the block imports. The imports are numbered in the order that the
/// forms are written.
struct Registers<'a> {
    c: &'a BinaryCircuit,
    blocks: &'a [Block],
    slots: core::ops::Range<usize>,
    derived: core::ops::Range<usize>,
    imports: Vec<Import>,
    indices: HashMap<Wire, usize, FormBuild>,
    // The wires a block imports mostly come a word at a time from one
    // earlier block. Try the block of the last import before searching.
    last: usize,
    /// A word with the bits of the length of every form written.
    lengths: u32,
}

impl Registers<'_> {
    /// Append `f` as its length, marked with `flag`, and its registers,
    /// with register zero first if the form has the constant. Returns the
    /// length, or `None` if it or a register does not fit a long word.
    #[inline(always)]
    fn form<W: StepWord>(&mut self, code: &mut Vec<W>, f: &Affine, flag: u32) -> Option<u32> {
        let (slots, derived) = (self.slots.clone(), self.derived.clone());
        let base = 1 + slots.len();
        let wires = self.c.wires(f);
        let len = u32::try_from(wires.len() + usize::from(f.constant())).ok()?;
        if len >= PRODUCT {
            return None;
        }
        self.lengths |= len;
        code.push(W::low(len | flag));
        if f.constant() {
            code.push(W::low(0));
        }
        for wire in wires {
            let register = match wire {
                Wire::Witness(i) if slots.contains(&(i as usize)) => 1 + (i as usize - slots.start),
                Wire::Derived(i) if derived.contains(&(i as usize)) => {
                    base + (i as usize - derived.start)
                }
                _ => self.import(wire),
            };
            code.push(W::low(u32::try_from(register).ok()?));
        }
        Some(len)
    }

    /// Give the inputs `inputs` of the part of `instance` their registers,
    /// in their order.
    fn resolve(
        &mut self,
        repeated: &mut Repeated<'_>,
        instance: &Instance,
        inputs: &[u32],
    ) -> Option<()> {
        let (slots, derived) = (self.slots.clone(), self.derived.clone());
        let base = 1 + slots.len();
        let first = instance.wires.0 as usize;
        for &input in inputs {
            let at = first + input as usize;
            let register = match repeated.wires[at] {
                Wire::Witness(i) if slots.contains(&(i as usize)) => 1 + (i as usize - slots.start),
                Wire::Derived(i) if derived.contains(&(i as usize)) => {
                    base + (i as usize - derived.start)
                }
                wire => self.import(wire),
            };
            repeated.registers[at] = u32::try_from(register).ok()?;
        }
        Some(())
    }

    /// The registers of the first slot and the first derived wire that the
    /// part of `instance` made.
    fn bases(&self, instance: &Instance) -> [u32; 2] {
        let [slot, derived] = instance.bases.map(|base| base as usize);
        let base = 1 + self.slots.len();
        // The block has fewer registers than a word counts.
        [
            (1 + (slot - self.slots.start)) as u32,
            (base + (derived - self.derived.start)) as u32,
        ]
    }

    /// The register of `wire`, a wire of an earlier block.
    #[cold]
    #[inline(never)]
    fn import(&mut self, wire: Wire) -> usize {
        *self.indices.entry(wire).or_insert_with(|| {
            let index = 1 + self.slots.len() + self.derived.len() + self.imports.len();
            let place = locate_near(self.blocks, wire, self.last);
            self.last = place.0;
            self.imports.push(import(place));
            index
        })
    }

    /// Whether every word of the steps of the forms written so far is sure
    /// to fit a short word: there are few enough registers, and no form is
    /// too long for the first word of a step.
    fn short(&self) -> bool {
        let registers = 1 + self.slots.len() + self.derived.len() + self.imports.len();
        registers <= 1 << u16::BITS && self.lengths < SHORT_LENGTHS
    }

    /// The steps of the block in the order that evaluates them, `words`
    /// words in all, and in `steps` where the step of each gate starts and
    /// ends. A word that does not fit `W` loses its high bits.
    fn schedule<W: StepWord>(
        &mut self,
        derived: &DerivedSteps<'_>,
        words: usize,
        steps: &mut Vec<[u32; 2]>,
        repeated: &mut Repeated<'_>,
    ) -> Option<Vec<W>> {
        let c = self.c;
        let first = self.slots.start as u32;
        let mut schedule = Vec::with_capacity(words);
        steps.clear();
        let mut next = 0;
        let parts = repeated.parts;
        // The parts that made a gate, which are the ones whose steps are
        // not all steps of derived wires.
        let instances = repeated.instances;
        let mut instances = (instances.iter())
            .filter(|instance| !parts.template(instance).gates.is_empty())
            .peekable();
        // The table of the gates holds none for a part that left its steps
        // unwritten, so a gate is at `at` there and has the index `index`.
        // The products and the steps of the derived wires name a gate by
        // its index.
        let mut products = (c.products.iter().copied())
            .zip(&c.product_factors)
            .peekable();
        let mut noted = c.derivation_steps.iter().copied().peekable();
        let (mut index, mut at, mut through) = (0, 0, 0);
        while index < repeated.lens[0] {
            if let Some(instance) = instances.next_if(|instance| instance.gate as usize == index) {
                // The steps of the part follow those of the derived wires
                // before it, and hold those of its own.
                let template = parts.template(instance);
                let made = instance.derived as usize;
                if next < made {
                    derived.write(&mut schedule, next..made)?;
                }
                self.resolve(repeated, instance, &template.gate_inputs)?;
                let start = u32::try_from(schedule.len()).ok()?;
                write_part(
                    &mut schedule,
                    &template.words,
                    self.bases(instance),
                    repeated.registers_of(instance),
                );
                steps.extend((template.gates.iter()).map(|&[from, to]| [start + from, start + to]));
                self.lengths |= template.lengths[1];
                next = made + template.derived.len();
                let end = index + template.gates.len();
                while let Some((_, last)) = noted.next_if(|&(gate, _)| (gate as usize) < end) {
                    through = last as usize + 1;
                }
                while products
                    .next_if(|&(gate, _)| (gate as usize) < end)
                    .is_some()
                {}
                if !instance.unwritten {
                    at += template.gates.len();
                }
                index = end;
                continue;
            }
            if let Some((_, last)) = noted.next_if(|&(gate, _)| gate as usize == index) {
                through = last as usize + 1;
            }
            let product =
                (products.next_if(|&(gate, _)| gate as usize == index)).map(|(_, factors)| factors);
            let g = &c.gates[at];
            at += 1;
            index += 1;
            if next < through {
                derived.write(&mut schedule, next..through)?;
                next = through;
            }
            let output = 1 + (g.output - first);
            debug_assert!((1..PRODUCT).contains(&output));
            // A header, the output, the form without its length, then the
            // factors as `form` writes them. `form` puts the length where
            // the output goes.
            let start = schedule.len();
            schedule.push(W::low(0));
            let len = self.form(&mut schedule, &g.linear, 0)?;
            schedule[start] = W::low(step_header(len, false, product.is_some())?);
            schedule[start + 1] = W::low(output);
            for f in product.into_iter().flatten() {
                self.form(&mut schedule, f, 0)?;
            }
            steps.push([start, schedule.len()].map(|at| at as u32));
        }
        derived.write(&mut schedule, next..repeated.lens[1])?;
        debug_assert_eq!(schedule.len(), words);
        Some(schedule)
    }
}

/// The parts that were repeated in a block, and the registers of their
/// inputs.
struct Repeated<'a> {
    parts: &'a Parts,
    instances: &'a [Instance],
    /// The inputs of every instance, see [`Instance::wires`].
    wires: &'a [Wire],
    /// The register of each wire of `wires` that a step has read.
    registers: Vec<u32>,
    /// How many gates, derived wires, products and temporary products the
    /// block has.
    lens: [usize; 4],
}

impl Repeated<'_> {
    fn registers_of(&self, instance: &Instance) -> &[u32] {
        let (first, count) = instance.wires;
        &self.registers[first as usize..][..count as usize]
    }
}

/// Append the steps `words` of a part whose own slots and derived wires have
/// the registers from `bases` on, and whose inputs have `inputs`.
#[inline(always)]
fn write_part<W: StepWord>(code: &mut Vec<W>, words: &[u64], bases: [u32; 2], inputs: &[u32]) {
    let add = [0, bases[0], bases[1], 0];
    code.extend(words.iter().map(|&word| {
        let (kind, low) = ((word >> 32) as usize, word as u32);
        W::low(if kind == Template::INPUT as usize {
            inputs[low as usize]
        } else {
            low.wrapping_add(add[kind & 3])
        })
    }));
}

/// The steps of the derived wires of a block.
struct DerivedSteps<'a> {
    /// The step of each wire as it is without factors.
    raw: &'a [u32],
    /// Where each step starts in `raw`, and where the last ends.
    starts: &'a [u32],
    /// The factors of the wires that have them.
    extra: &'a [u32],
    /// Where the factors of each wire lie in `extra`, or nothing if no
    /// wire has factors.
    factors: &'a [core::ops::Range<usize>],
}

impl DerivedSteps<'_> {
    /// Append the steps of `wires`. `None` if a form is too long for the
    /// first word of its step.
    fn write<W: StepWord>(&self, code: &mut Vec<W>, wires: core::ops::Range<usize>) -> Option<()> {
        let Self {
            raw,
            starts,
            extra,
            factors,
        } = *self;
        if factors.is_empty() {
            // The steps are as `raw` has them, one after another.
            W::extend(
                code,
                &raw[starts[wires.start] as usize..starts[wires.end] as usize],
            );
            return Some(());
        }
        for i in wires {
            let form = &raw[starts[i] as usize + 1..starts[i + 1] as usize];
            let factors = &extra[factors[i].clone()];
            let len = u32::try_from(form.len()).ok()?;
            code.push(W::low(step_header(len, true, !factors.is_empty())?));
            W::extend(code, form);
            W::extend(code, factors);
        }
        Some(())
    }
}

/// What the pages of a new shape are compiled from, and the compiler that
/// keeps them.
struct NewShape<'a> {
    compiler: &'a mut Compiler,
    /// Where the step of each gate starts and ends in the shape's steps.
    steps: &'a [[u32; 2]],
    /// See [`DerivedSteps`].
    raw: &'a [u32],
    starts: &'a [u32],
    /// The layered instructions, which are taken.
    extra: &'a mut Vec<u32>,
    /// The register of the first derived wire.
    base: usize,
    hidden_len: usize,
    /// How many derived wires the definitions define. The layered
    /// instructions hold the definitions of a block with temporary
    /// products.
    defined: usize,
}

impl NewShape<'_> {
    /// The compiler's own copy of `shape`, whose steps are stored in `W`,
    /// with its instructions, which are compiled if the shape is new.
    fn find_or_compile<W: StepWord>(&mut self, shape: Shape) -> Option<(Arc<Shape>, Compiled)> {
        let Self {
            ref mut compiler,
            steps,
            raw,
            starts,
            ref mut extra,
            base,
            hidden_len,
            defined,
        } = *self;
        let Compiler {
            shapes,
            layered_pool,
            pool,
            hashes,
            programs,
            off_the_pool,
            ..
        } = &mut **compiler;
        if let Some((shape, compiled)) = shapes.get_key_value(&shape) {
            return Some((shape.clone(), compiled.clone()));
        }
        let on_pool = !*off_the_pool;
        let stored = W::steps(&shape);
        // A page reads each gate as an output, the length of its form,
        // marked if the gate has a product, and the forms as
        // `Registers::form` writes them. The first two are the words that
        // `gate` returns, with the rest of the step.
        let gate = |[start, end]: [u32; 2]| {
            let step = &stored[start as usize..end as usize];
            let (len, product) = gate_header_parts(step[0].into());
            let length = len | if product { PRODUCT } else { 0 };
            ([step[1].into(), length], &step[2..])
        };
        // Only a gate with this length can be written in fewer words.
        const SHORTENS: u32 = PRODUCT | 1;
        let whole = |gate: &mut Vec<u32>, head: [u32; 2], rest: &[W]| {
            gate.clear();
            gate.extend(head);
            gate.extend(rest.iter().map(|&word| word.into()));
        };
        // The sums that a gate may share, by a hash of their terms and
        // by their length. Few gates ask for one, and a block defines
        // many sums, so only the sums that may be asked for are kept
        // below. A block with temporary products keeps none.
        let hasher = FormBuild::default();
        let mut wanted = Wanted::default();
        let mut lengths = 0u64;
        let mut asked = 0;
        let mut lookup = Vec::new();
        let mut scratch = Vec::new();
        if hidden_len == 0 {
            for &step in steps {
                let (head, rest) = gate(step);
                if head[1] != SHORTENS || compact_step(head[0], rest).is_some() {
                    continue;
                }
                whole(&mut scratch, head, rest);
                {
                    let ask = |terms: &[u32]| {
                        wanted.insert(hasher.hash_one(terms));
                        asked += 1;
                        lengths |= length_bit(terms.len());
                        None
                    };
                    shared_sum(&scratch, ask, &mut lookup);
                }
            }
        }
        let layered = intern(layered_pool, hashes, extra);
        let words = |i: usize| starts[i] as usize + 1..starts[i + 1] as usize;
        let mut sums = HashMap::<_, _, FormBuild>::default();
        sums.reserve(defined.min(asked));
        let mut shared = HashMap::<_, _, FormBuild>::default();
        // `shorten` reads the shared terms only for a form this long.
        let shortens = (0..defined).any(|i| words(i).len() >= 7);
        for i in 0..defined {
            let terms = &raw[words(i)];
            let register = u32::try_from(base + i).ok()?;
            // A later sum with the same terms takes the place of an
            // earlier one, as it would if every sum were kept.
            if lengths & length_bit(terms.len()) != 0 && wanted.contains(hasher.hash_one(terms)) {
                sums.insert(terms, register);
            }
            if shortens && terms.len() >= 5 {
                let start = 1 + usize::from(terms[0] == 0);
                shared
                    .entry(&terms[start..terms.len() - 1])
                    .or_insert((register, terms));
            }
        }
        // A page reads the sums and its own gates, so the pages of a
        // large block can be compiled at once. It leaves its words in
        // `code`, which it is given empty.
        let page = |i: usize, scratch: &mut [Vec<u32>; 2], code: &mut Vec<u32>| {
            let [scratch, lookup] = scratch;
            let mut previous = None;
            for &step in &steps[i * PAGE..steps.len().min((i + 1) * PAGE)] {
                let (head, rest) = gate(step);
                let last = previous.take();
                if head[1] == SHORTENS {
                    let short = compact_step(head[0], rest).or_else(|| {
                        whole(scratch, head, rest);
                        shared_sum(scratch, |terms| sums.get(terms).copied(), lookup)
                    });
                    if let Some(short) = short {
                        previous = append_short(code, last, short);
                        continue;
                    }
                }
                code.extend(head);
                code.extend(rest.iter().map(|&word| word.into()));
            }
        };
        let count = steps.len().div_ceil(PAGE);
        let mut pages = Vec::with_capacity(count);
        let mut scratch = [scratch, lookup];
        let mut code = Vec::new();
        // Keep one copy of each page before compiling the next batch,
        // so that the copies of a repeated page do not pile up.
        for first in (0..count).step_by(BATCH) {
            let batch = first..count.min(first + BATCH);
            if shares_out(batch.len(), on_pool) {
                let alone = |i: usize| {
                    let mut code = Vec::new();
                    page(i, &mut Default::default(), &mut code);
                    code
                };
                for mut code in compile_pages(batch, &alone, on_pool) {
                    pages.push(intern(pool, hashes, &mut code));
                }
            } else {
                // One page at a time, each in the room of the last.
                for i in batch {
                    page(i, &mut scratch, &mut code);
                    pages.push(intern(pool, hashes, &mut code));
                }
            }
        }
        // A page defines its wires from the last to the first, and the
        // pages go the same way.
        let mut definitions = Vec::with_capacity(defined.div_ceil(PAGE));
        let mut page = Vec::new();
        let mut last = defined;
        while last != 0 {
            let first = last.saturating_sub(PAGE);
            if shared.is_empty() {
                // No form is shortened, so the page is the forms as `raw`
                // has them.
                encode_form_runs(raw, starts, first..last, base + last, &mut code);
            } else {
                for wire in (first..last).rev() {
                    let register = (base + wire) as u32;
                    shorten(&mut page, &raw[words(wire)], register, &shared);
                }
                encode_runs(&page, base + last, &mut code);
                page.clear();
            }
            definitions.push(intern(pool, hashes, &mut code));
            last = first;
        }
        let compiled = Compiled {
            gates: programs.intern(pages),
            definitions: programs.intern(definitions),
            layered,
            hidden_len,
        };
        let shape = Arc::new(shape);
        shapes.insert(shape.clone(), compiled.clone());
        Some((shape, compiled))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::F128 as F;

    /// A page of definitions is the same whether its forms are read from
    /// the steps where they lie or copied out first.
    #[test]
    fn form_runs_are_the_runs_of_the_forms_copied_out() {
        let mut state = 7u64;
        let mut next = |below: usize| {
            state = (state.wrapping_mul(6_364_136_223_846_793_005)).wrapping_add(1);
            (state >> 33) as usize % below
        };
        for _ in 0..300 {
            let (wires, base) = (1 + next(150), 1 + next(40));
            let registers = base + wires + 5;
            // Groups of forms of one width. In some, each form is the one
            // before it moved up by a register, as the forms of a run are.
            let mut raw = Vec::new();
            let mut starts = Vec::new();
            while starts.len() < wires {
                let (width, group, moved) = (next(4), 1 + next(9), next(3) != 0);
                let first: Vec<usize> = (0..width).map(|_| next(registers)).collect();
                for row in 0..group.min(wires - starts.len()) {
                    starts.push(raw.len() as u32);
                    raw.push(step_header(width as u32, true, false).unwrap());
                    for &register in &first {
                        let register = if moved {
                            register + row
                        } else {
                            next(registers)
                        };
                        raw.push(register as u32);
                    }
                }
            }
            starts.push(raw.len() as u32);
            let mut last = wires;
            while last != 0 {
                let first = last.saturating_sub(PAGE);
                let mut page = Vec::new();
                for wire in (first..last).rev() {
                    let form = &raw[starts[wire] as usize + 1..starts[wire + 1] as usize];
                    page.push(form.len() as u32);
                    page.extend_from_slice(form);
                }
                let (mut copied, mut read) = (Vec::new(), Vec::new());
                encode_runs(&page, base + last, &mut copied);
                encode_form_runs(&raw, &starts, first..last, base + last, &mut read);
                assert_eq!(copied, read);
                last = first;
            }
        }
    }

    /// Pages that are not to be shared out are compiled by the thread that
    /// asks for them, also where that is a worker of the pool. A worker
    /// that shared them out would take up other work of the pool as it
    /// waited for them, which a part that is waited for must not.
    #[cfg(feature = "multicore")]
    #[test]
    fn pages_kept_off_the_pool_are_compiled_by_the_thread_that_asks() {
        use std::{
            collections::HashSet,
            sync::Mutex,
            thread::{ThreadId, current, sleep},
            time::Duration,
        };

        const PAGES: usize = 64;
        let pool = maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .expect("a pool of four workers");
        // The threads that compile the pages of one batch, with the thread
        // that asked for them.
        let threads = |shared: bool| {
            pool.install(|| {
                let seen = Mutex::new(HashSet::<ThreadId>::new());
                let page = |i: usize| {
                    seen.lock().unwrap().insert(current().id());
                    // Long enough for a worker without work to take a page.
                    sleep(Duration::from_millis(1));
                    alloc::vec![i as u32]
                };
                let pages = compile_pages(0..PAGES, &page, shared);
                let in_order: Vec<_> = (0..PAGES).map(|i| alloc::vec![i as u32]).collect();
                assert_eq!(pages, in_order);
                (seen.into_inner().unwrap(), current().id())
            })
        };
        let (seen, asked) = threads(false);
        assert_eq!(seen, HashSet::from([asked]));
        // The pool does take pages that are shared out.
        let (seen, _) = threads(true);
        assert!(seen.len() > 1);
    }

    /// Inside [`off_the_pool`] the pages are compiled by the thread that
    /// asks, also where the builder would share them out, and the pool
    /// takes them again afterwards, also after a panic inside.
    #[cfg(feature = "multicore")]
    #[test]
    fn pages_are_not_shared_out_inside_off_the_pool() {
        use std::{
            collections::HashSet,
            panic::{AssertUnwindSafe, catch_unwind},
            sync::Mutex,
            thread::{ThreadId, current, sleep},
            time::Duration,
        };

        const PAGES: usize = 64;
        let pool = maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .expect("a pool of four workers");
        // The threads that compile the shared pages of one batch, with the
        // thread that asked for them.
        let threads = || {
            let seen = Mutex::new(HashSet::<ThreadId>::new());
            let page = |i: usize| {
                seen.lock().unwrap().insert(current().id());
                // Long enough for a worker without work to take a page.
                sleep(Duration::from_millis(1));
                alloc::vec![i as u32]
            };
            compile_pages(0..PAGES, &page, true);
            (seen.into_inner().unwrap(), current().id())
        };
        pool.install(|| {
            assert!(!is_off_the_pool());
            let (seen, asked) = off_the_pool(|| off_the_pool(threads));
            assert_eq!(seen, HashSet::from([asked]));
            assert!(!is_off_the_pool());
            let panicked = catch_unwind(AssertUnwindSafe(|| {
                off_the_pool(|| {
                    assert!(is_off_the_pool());
                    panic!("inside");
                })
            }));
            assert!(panicked.is_err() && !is_off_the_pool());
            let (seen, _) = threads();
            assert!(seen.len() > 1);
        });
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

    use crate::{BinaryCircuitBuilder, BinaryWire};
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

    /// The projection of `c` by its compiled blocks is the one that a walk
    /// of its tables gives, for weights drawn from `rng`.
    fn assert_matches_a_direct_walk(c: &BinaryCircuit, rng: &mut TestRng) {
        let plan = c.projection.as_ref().expect("the circuit has blocks");
        let tables = c.expand();
        let mut table = |n| {
            (0..n)
                .map(|_| F::from_bits(rng.r#gen()))
                .collect::<Vec<_>>()
        };
        let g = table(c.gate_count());
        let l = table(c.product_count());
        let (expected, constant) = direct_walk(&tables, &g, &l);
        let (slots, projected) = plan.project(|i| g[i], |i| l[i]);
        assert_eq!(projected, constant);
        let actual: Vec<F> = slots.ordered().flatten().copied().collect();
        assert!(actual == expected);
    }

    /// The steps of a block are the same words whether they are written
    /// in the short words at once or in the long ones first, and so are
    /// the instructions compiled from them.
    #[test]
    fn steps_written_short_are_the_long_ones_made_short() {
        for seed in 0..96 {
            let (short, _) = shortcut_circuit(seed);
            LONG_FIRST.set(true);
            let (long, _) = shortcut_circuit(seed);
            LONG_FIRST.set(false);
            let plans = [&short, &long].map(|c| c.projection.as_ref().expect("blocks"));
            assert_eq!(plans[0].blocks.len(), plans[1].blocks.len());
            for (a, b) in plans[0].blocks.iter().zip(&plans[1].blocks) {
                assert!(a.shape.is_short() && a.shape == b.shape, "seed {seed}");
                assert_eq!(a.imports, b.imports, "seed {seed}");
                assert_eq!(a.gates, b.gates, "seed {seed}");
                assert_eq!(a.definitions, b.definitions, "seed {seed}");
                assert_eq!(a.layered, b.layered, "seed {seed}");
            }
        }
    }

    /// A block with more registers than a short word counts is stored in
    /// the long words only if a step reads or writes one of the high
    /// registers.
    #[test]
    fn a_block_is_stored_long_only_for_a_long_word() {
        const MANY: usize = (1 << 16) + 1000;
        let mut rng = TestRng::deterministic_rng(RngAlgorithm::ChaCha);
        // `first` says whether the gates come before the many inputs. Then
        // they read and write low slots alone. Otherwise every output is a
        // high slot, and the gates read derived wires, which are numbered
        // after the slots.
        for first in [true, false] {
            let mut b = BinaryCircuitBuilder::new();
            let low: Vec<BinaryWire> = (0..8).map(|_| b.input().unwrap()).collect();
            let gates = |b: &mut BinaryCircuitBuilder, read: &[BinaryWire]| {
                for i in 0..40 {
                    let [x, y, z] = [0, 3, 5].map(|k| read[(i + k) % read.len()].clone());
                    let mut right = z.xor(&x).unwrap();
                    if !first {
                        right = b.derive(right).unwrap().xor(&y).unwrap();
                    }
                    b.assign(x, Some([y, right])).unwrap();
                }
            };
            if first {
                gates(&mut b, &low);
            }
            let many: Vec<BinaryWire> = (0..MANY).map(|_| b.input().unwrap()).collect();
            if !first {
                gates(&mut b, &many[MANY - 8..]);
            }
            b.projection_boundary();
            let c = b.build().unwrap();
            let plan = c.projection.as_ref().expect("the circuit has blocks");
            let [block] = &plan.blocks[..] else {
                panic!("one block")
            };
            assert!(block.slots.len() > 1 << 16);
            assert_eq!(block.shape.is_short(), first);
            assert_matches_a_direct_walk(&c, &mut rng);
        }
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
