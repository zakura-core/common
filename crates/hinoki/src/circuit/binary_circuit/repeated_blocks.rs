//! Blocks that are built once and then copied.
//!
//! The gates of a hash compression depend on its inputs only through their
//! forms: which bits are constant, and which wires occur in more than one
//! place. A circuit of many hashes therefore builds few distinct blocks.

use super::{
    AffineBuilder, BinaryCircuitBuilder, BinaryWire, FormBuild, Wire, Wires,
    projection::{Block, Boundary, import, locate_near},
    word_additions::{Addition, Bit},
};
use std::{
    collections::HashMap,
    sync::{
        Arc, Condvar, Mutex, OnceLock,
        atomic::{AtomicBool, Ordering},
    },
};

/// The gates of a block, given its parameters and inputs. A function pointer
/// cannot capture anything else that the gates would depend on.
pub type BlockBody = fn(
    &mut BinaryCircuitBuilder,
    &[usize],
    &[&[BinaryWire]],
    &mut [BinaryWire],
) -> Result<(), &'static str>;

/// The blocks built so far, by everything that their gates depend on.
pub(super) type Templates = HashMap<BlockKey, Arc<Template>, FormBuild>;

/// The key of a block in a builder: everything that its gates depend on.
///
/// A key is as long as the inputs of its block, and a builder looks one up
/// for every block that it comes to. So its words go to four sums that do
/// not wait for one another, each mixed as [`FormHasher`](super::FormHasher)
/// mixes a word. The hash is no part of a key or a digest.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct BlockKey(Vec<usize>);

impl core::hash::Hash for BlockKey {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        const LANES: usize = 4;
        let mix = |sum: u64, word: u64| {
            let mixed = u128::from(sum.wrapping_add(0x9e37_79b9_7f4a_7c15) ^ word)
                * u128::from(0x2545_f491_4f6c_dd1du64);
            (mixed as u64) ^ ((mixed >> 64) as u64)
        };
        let mut sums = [0u64, 1, 2, 3];
        let (rows, rest) = self.0.as_chunks::<LANES>();
        for row in rows {
            for (sum, &word) in sums.iter_mut().zip(row) {
                *sum = mix(*sum, word as u64);
            }
        }
        let mut hash = self.0.len() as u64;
        for (sum, &word) in sums.iter_mut().zip(rest) {
            *sum = mix(*sum, word as u64);
        }
        for sum in sums {
            hash = mix(hash, sum);
        }
        state.write_u64(hash);
    }
}

/// Finds the index of a wire among the distinct wires of a block's inputs.
///
/// A builder keeps one between its blocks, so that a block clears nothing
/// and allocates nothing: an entry holds the round it was written in, and
/// one of an earlier round is empty.
#[derive(Debug, Default)]
pub(super) struct WireIndices {
    /// A wire, the round that wrote it, and its index. Two for each wire
    /// that a round may hold, or more, and a power of two of them.
    entries: Vec<(u64, u32, u32)>,
    round: u32,
}

impl WireIndices {
    /// Forget every wire, and make room for `wires` of them.
    fn start(&mut self, wires: usize) {
        let room = (2 * wires).next_power_of_two().max(64);
        self.round = self.round.wrapping_add(1);
        if self.entries.len() < room || self.round == 0 {
            self.entries.clear();
            self.entries.resize(room, (0, 0, 0));
            self.round = 1;
        }
    }

    /// The index of `wire`, which is `next` if this is the first time the
    /// wire is asked for since [`Self::start`].
    #[inline]
    fn index(&mut self, wire: Wire, next: usize) -> usize {
        let word = match wire {
            Wire::Witness(slot) => u64::from(slot),
            Wire::Derived(index) => 1 << 32 | u64::from(index),
        };
        let mask = self.entries.len() - 1;
        let mut at = (word.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & mask;
        loop {
            let entry = &mut self.entries[at];
            if entry.1 != self.round {
                *entry = (word, self.round, next as u32);
                return next;
            }
            if entry.0 == word {
                return entry.2 as usize;
            }
            at = (at + 1) & mask;
        }
    }
}

/// Blocks that are built ahead of the builders that copy them.
///
/// A circuit builds its blocks in order, on one thread, and most of that
/// time goes to the first block of each kind: every later one is a copy.
/// What a block's gates depend on is its key, so a block can be built from
/// its key alone, in a builder of its own, before the circuit comes to it.
/// [`Self::announce`] takes the key of a block and returns the work of
/// building it, for a thread of the caller's. A builder that was given the
/// blocks with [`BinaryCircuitBuilder::with_prebuilt_blocks`] copies an
/// announced block where it would have built it, and waits for one that is
/// still being built.
///
/// A copy is made under the conditions of any copy, and is the block that
/// building it there would give. So the circuit is the same with these
/// blocks, without them, and with blocks that it never comes to: those cost
/// their work and nothing else.
#[derive(Clone, Debug, Default)]
pub struct PrebuiltBlocks(Arc<Ahead>);

#[derive(Debug, Default)]
struct Ahead {
    /// The announced blocks, by the key of a builder and its options.
    blocks: Mutex<HashMap<Vec<usize>, Prebuilt, FormBuild>>,
    /// Told when a block is built or given up.
    changed: Condvar,
    /// The blocks that builders built themselves, if they are recorded.
    built: Option<Mutex<Built>>,
}

/// The function and the form of each block that was built.
type Built = Vec<(BlockBody, Vec<u8>)>;

#[derive(Debug)]
enum Prebuilt {
    Pending,
    Ready(Arc<Template>),
    /// The block was not built, or cannot be copied.
    Absent,
}

/// An announced block that is not built yet. Dropping it gives the block
/// up, and a builder that waits for it builds its own.
#[derive(Debug)]
pub struct PrebuiltBlock {
    blocks: PrebuiltBlocks,
    builder: BinaryCircuitBuilder,
    body: BlockBody,
    /// The key of the block in a builder, without the function.
    form: Vec<usize>,
    /// The key in `blocks`, until the block is built.
    announced: Option<Vec<usize>>,
}

fn locked<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    // A panic with the lock held leaves the table as it was: it is changed
    // by single insertions.
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Append `number`, seven bits to a byte from the lowest.
fn write_number(bytes: &mut Vec<u8>, mut number: usize) {
    while number >= 0x80 {
        bytes.push(number as u8 | 0x80);
        number >>= 7;
    }
    bytes.push(number as u8);
}

/// The numbers that [`write_number`] wrote, or `None` if these are not.
fn read_numbers(bytes: &[u8]) -> Option<Vec<usize>> {
    let mut numbers = Vec::new();
    let (mut number, mut shift) = (0usize, 0u32);
    for &byte in bytes {
        number |= usize::from(byte & 0x7f).checked_shl(shift)?;
        if byte & 0x80 == 0 {
            numbers.push(number);
            (number, shift) = (0, 0);
        } else {
            shift += 7;
        }
    }
    (shift == 0).then_some(numbers)
}

impl PrebuiltBlocks {
    /// No blocks. A builder that is given these copies none.
    pub fn new() -> Self {
        Self::default()
    }

    /// No blocks, and a record of each block that a builder given these
    /// builds and can copy: what [`Self::built`] returns.
    pub fn recording() -> Self {
        Self(Arc::new(Ahead {
            built: Some(Mutex::default()),
            ..Ahead::default()
        }))
    }

    /// The function and the form of each block that a builder given these
    /// built and can copy, in the order they were built. A form
    /// is what [`Self::announce`] takes. It is the same on every platform.
    pub fn built(&self) -> Built {
        (self.0.built.as_ref()).map_or_else(Vec::new, |built| locked(built).clone())
    }

    /// How many announced blocks no builder has copied.
    pub fn unused(&self) -> usize {
        (locked(&self.0.blocks).values())
            .filter(|block| {
                !matches!(block, Prebuilt::Ready(template) if template.copied.load(Ordering::Relaxed))
            })
            .count()
    }

    /// Announce the block that `body` builds for `form`, one of
    /// [`Self::built`], in a builder with the options of `builder`, which
    /// has to be new. From now on a builder with those options that comes
    /// to the block waits for it. Returns `None` if `form` is not a form or
    /// the block was announced before.
    pub fn announce(
        &self,
        builder: BinaryCircuitBuilder,
        body: BlockBody,
        form: &[u8],
    ) -> Option<PrebuiltBlock> {
        let form = read_numbers(form)?;
        let mut key = Vec::with_capacity(form.len() + 2);
        key.push(body as usize);
        key.extend_from_slice(&form);
        key.push(builder.options());
        let mut blocks = locked(&self.0.blocks);
        if blocks.contains_key(&key) {
            return None;
        }
        blocks.insert(key.clone(), Prebuilt::Pending);
        Some(PrebuiltBlock {
            blocks: self.clone(),
            builder,
            body,
            form,
            announced: Some(key),
        })
    }

    /// The announced block of `key`, once it is built. `None` if there is
    /// none or it was given up.
    fn wait(&self, key: &[usize]) -> Option<Arc<Template>> {
        let mut blocks = locked(&self.0.blocks);
        loop {
            match blocks.get(key)? {
                Prebuilt::Pending => {}
                Prebuilt::Ready(template) => return Some(template.clone()),
                Prebuilt::Absent => return None,
            }
            blocks = (self.0.changed.wait(blocks)).unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }
}

impl PrebuiltBlock {
    /// Build the block, for the builders that wait for it and those that
    /// come to it later. If it cannot be built or copied they build their
    /// own.
    ///
    /// Builders wait for the block with a condition variable, so it is
    /// built [off the pool](crate::off_the_pool), on whatever thread this
    /// is called.
    pub fn build(mut self) {
        let template = super::projection::off_the_pool(|| self.template());
        self.settle(template);
    }

    fn settle(&mut self, template: Option<Arc<Template>>) {
        if let Some(key) = self.announced.take() {
            let block = template.map_or(Prebuilt::Absent, Prebuilt::Ready);
            locked(&self.blocks.0.blocks).insert(key, block);
            self.blocks.0.changed.notify_all();
        }
    }

    /// Build the block in a builder of its own, on inputs that have the
    /// forms of the key: other wires, each a slot or a derived wire as the
    /// key says, in the same places.
    fn template(&mut self) -> Option<Arc<Template>> {
        let g = &mut self.builder;
        // Build the announced template directly so this job can settle its pending entry.
        g.prebuilt = None;
        let (&budgets, form) = self.form.split_last()?;
        let &[outputs, fold, leading, parameters, ref rest @ ..] = form else {
            return None;
        };
        let new = g.circuit.bits == 0 && !g.bounded && g.word_addition_budgets == [0; 2];
        if budgets > 3 || !new || fold != usize::from(g.fold_constants) {
            return None;
        }
        // The key says of each kind of word addition whether the block
        // could take any. Here it can take as many as it asks for. A copy
        // is made only where the circuit has as many left as this spends,
        // and there the block that is built is given them all too.
        g.word_addition_budgets = [budgets & 1, budgets >> 1].map(|some| some * (usize::MAX / 2));
        let (parameters, mut rest) = rest.split_at_checked(parameters)?;
        // The distinct wires, in the order of their first use, and each
        // input bit as its constant and the indices of its wires.
        // An input that the block begins with has the kind `LEADING` and
        // its place among those inputs in place of a kind.
        let mut kinds: Vec<usize> = Vec::new();
        let mut inputs: Vec<Vec<(bool, Vec<usize>)>> = Vec::new();
        while let Some((&bits, mut after)) = rest.split_first() {
            let mut input = Vec::with_capacity(bits.min(after.len()));
            for _ in 0..bits {
                let (&head, mut next) = after.split_first()?;
                let mut indices = Vec::with_capacity((head >> 1).min(next.len()));
                for _ in 0..head >> 1 {
                    let (&wire, rest) = next.split_first()?;
                    next = rest;
                    let mut kind = wire & 3;
                    if kind == LEADING {
                        let (&place, rest) = next.split_first()?;
                        next = rest;
                        if place >= leading {
                            return None;
                        }
                        kind = 4 + place;
                    }
                    match (wire >> 2).cmp(&kinds.len()) {
                        core::cmp::Ordering::Less if kinds[wire >> 2] != kind => return None,
                        core::cmp::Ordering::Less => {}
                        core::cmp::Ordering::Equal => kinds.push(kind),
                        core::cmp::Ordering::Greater => return None,
                    }
                    indices.push(wire >> 2);
                }
                input.push((head & 1 != 0, indices));
                after = next;
            }
            inputs.push(input);
            rest = after;
        }
        let mut other = None;
        let mut wires = Vec::with_capacity(kinds.len());
        for &kind in &kinds {
            if kind >= 4 {
                // Named below, once the block before this one has ended.
                wires.push(Wire::Witness(u32::MAX));
                continue;
            }
            let fresh = g.input().ok()?;
            let wire = if kind & 2 == 0 {
                fresh
            } else {
                // A derived wire is a form of two wires or more.
                let other = match &other {
                    Some(other) => other,
                    None => other.insert(g.input().ok()?),
                };
                let derived = g.derive(g.xor(&fresh, other).ok()?).ok()?;
                if kind & 1 != 0
                    && let Some(&Wire::Derived(index)) = derived.value.wires.first()
                {
                    g.mark_nonlinear(index);
                }
                derived
            };
            wires.push(*wire.value.wires.first()?);
        }
        if let Some(other) = other {
            // A block has a gate.
            g.assign(other, None).ok()?;
        }
        if g.circuit.bits != 0 {
            g.end_block().ok()?;
        }
        let first = u32::try_from(g.circuit.bits).ok()?;
        for _ in 0..leading {
            g.input().ok()?;
        }
        for (wire, &kind) in wires.iter_mut().zip(&kinds) {
            if kind >= 4 {
                *wire = Wire::Witness(first + u32::try_from(kind - 4).ok()?);
            }
        }
        let owner = g.owner;
        let inputs: Vec<Vec<BinaryWire>> = (inputs.iter())
            .map(|input| {
                (input.iter())
                    .map(|(constant, indices)| BinaryWire {
                        value: AffineBuilder {
                            constant: *constant,
                            wires: indices.iter().map(|&wire| wires[wire]).collect(),
                        },
                        owner: (!indices.is_empty()).then_some(owner),
                    })
                    .collect()
            })
            .collect();
        let inputs: Vec<&[BinaryWire]> = inputs.iter().map(Vec::as_slice).collect();
        let mut results = vec![BinaryWire::default(); outputs];
        g.repeated_block(parameters, &inputs, &mut results, self.body)
            .ok()?;
        // The builder made the block's key from these inputs. It is the
        // announced one if they have the forms that were asked for.
        let mut key = Vec::with_capacity(self.form.len() + 1);
        key.push(self.body as usize);
        key.extend_from_slice(&self.form);
        g.templates.get(&BlockKey(key)).cloned()
    }
}

impl Drop for PrebuiltBlock {
    fn drop(&mut self) {
        self.settle(None);
    }
}

/// In a block's key, the kind of a wire that is an input of the circuit
/// which the block begins with. A slot from before the block is 0, a derived
/// wire 2, and one that depends on a temporary product 3.
const LEADING: usize = 1;

/// A wire of a block, relative to where the block starts.
#[derive(Clone, Copy, Debug)]
enum Local {
    Slot(u32),
    Derived(u32),
    /// The index of a wire among the distinct wires of the inputs.
    Input(usize),
}

/// The word operands that a block commits while it is built.
///
/// An operand that is not a constant or a slot is committed once, to a slot
/// that every later operand of the same form shares. So what a block
/// commits depends on what the circuit committed before it. A block can be
/// copied only if it found no operand from before it, and only where the
/// operands it commits are new again.
#[derive(Debug)]
pub(super) struct OperandLog {
    /// The first slot of the block.
    start: u32,
    /// The forms that the block committed, each with its slot.
    committed: Vec<(AffineBuilder, u32)>,
    /// Whether the block found an operand that was committed before it.
    earlier: bool,
}

impl OperandLog {
    pub(super) fn committed(&mut self, form: AffineBuilder, slot: u32) {
        self.committed.push((form, slot));
    }

    pub(super) fn found(&mut self, slot: u32) {
        self.earlier |= slot < self.start;
    }
}

/// A block that was built, and how to copy it.
#[derive(Debug)]
pub(super) struct Template {
    /// The block as its builder's compiler made it. Only its shape and
    /// programs are read: where it is and what it reads are the copy's own.
    prototype: Block,
    /// The hash of each page of that block, for a compiler that takes it.
    prototype_hashes: Vec<u64>,
    /// Where the block starts and ends.
    range: [Boundary; 2],
    /// The input wire that each import of the block reads.
    imports: Vec<usize>,
    /// The constant of each output, and where `output_wires` ends its wires:
    /// they start where those of the output before it end.
    outputs: Vec<(bool, u32)>,
    /// The wires of the outputs, one output after another.
    output_wires: Vec<Local>,
    /// The derived wires that depend on a temporary product: a bit for
    /// each derived wire of the block, from its first.
    nonlinear: Vec<u64>,
    nested: bool,
    open_temporary: bool,
    /// The index of each wire of the inputs among the distinct ones.
    inputs: HashMap<Wire, usize, FormBuild>,
    /// The word operands that the block committed, as it was built.
    operands: Vec<(AffineBuilder, u32)>,
    /// Which of them have no wire of the block. Only these can be committed
    /// already where the block is copied: any other names a wire that the
    /// copy is the first to have.
    outside: Vec<u32>,
    /// Whether another of them has a wire of the block.
    has_inside: bool,
    /// The slot of each of those others, by its form. Few blocks are asked
    /// for one, so the table is made when the first is.
    inside: OnceLock<HashMap<AffineBuilder, u32, FormBuild>>,
    /// The distinct wires of the inputs, as the block was built.
    input_wires: Vec<Wire>,
    /// The word additions of the block, as it was built.
    additions: Vec<Addition>,
    /// The two-operand and three-operand additions that the block spent.
    spent: [usize; 2],
    /// The slots of the block that are inputs of the circuit which its body
    /// made, from the block's first slot, in the order they were made.
    made_inputs: Vec<u32>,
    /// Whether a builder has successfully copied this template.
    copied: AtomicBool,
}

/// A copy of a block that committed word operands with wires of its own.
/// The table of operands does not hold those. Each is the operand of the
/// block as it was built, moved to where the copy is.
#[derive(Debug)]
pub(super) struct CopiedBlock {
    slots: core::ops::Range<u32>,
    derived: core::ops::Range<u32>,
    template: Arc<Template>,
    /// The distinct wires of the copy's inputs.
    inputs: Vec<Wire>,
}

impl Template {
    /// Whether `wire` is a wire of the block as it was built.
    fn holds(&self, wire: &Wire) -> bool {
        let start = self.range[0];
        match *wire {
            Wire::Witness(slot) => slot as usize >= start.bits,
            Wire::Derived(index) => index as usize >= start.derived,
        }
    }

    /// The slot of each committed operand that has a wire of the block, by
    /// its form.
    fn inside(&self) -> &HashMap<AffineBuilder, u32, FormBuild> {
        self.inside.get_or_init(|| {
            (self.operands.iter())
                .filter(|(form, _)| form.wires.iter().any(|wire| self.holds(wire)))
                .cloned()
                .collect()
        })
    }
}

impl CopiedBlock {
    /// The slot of the operand `form`, if the copy committed it.
    fn operand(&self, form: &AffineBuilder) -> Option<u32> {
        let from = self.template.range[0];
        let mut wires = Vec::with_capacity(form.wires.len());
        for &wire in form.wires.iter() {
            wires.push(match wire {
                Wire::Witness(slot) if self.slots.contains(&slot) => {
                    Wire::Witness(slot - self.slots.start + from.bits as u32)
                }
                Wire::Derived(index) if self.derived.contains(&index) => {
                    Wire::Derived(index - self.derived.start + from.derived as u32)
                }
                // Any other wire of an operand of the block is an input.
                wire => {
                    let index = self.inputs.iter().position(|&input| input == wire)?;
                    self.template.input_wires[index]
                }
            });
        }
        let built = AffineBuilder {
            constant: form.constant,
            wires: wires.into_iter().collect(),
        };
        let slot = self.template.inside().get(&built)?;
        Some(slot - from.bits as u32 + self.slots.start)
    }
}

impl BinaryCircuitBuilder {
    /// The slot that the operand `form` is committed to, if it is.
    pub(super) fn committed_operand(&self, form: &AffineBuilder) -> Option<u32> {
        if let Some(&slot) = self.word_operands.get(form) {
            return Some(slot);
        }
        if self.copies.is_empty() {
            return None;
        }
        // An operand that a copy committed has a wire of the copy, and the
        // inputs of a block come before it. So the copy holds the last slot
        // of the form or its last derived wire.
        let last = |kind: fn(&Wire) -> Option<u32>| form.wires.iter().filter_map(kind).max();
        let slot = last(|wire| match *wire {
            Wire::Witness(slot) => Some(slot),
            Wire::Derived(_) => None,
        });
        let derived = last(|wire| match *wire {
            Wire::Derived(index) => Some(index),
            Wire::Witness(_) => None,
        });
        let by_slot = slot.and_then(|slot| {
            let at = self.copies.partition_point(|copy| copy.slots.end <= slot);
            self.copies
                .get(at)
                .filter(|copy| copy.slots.contains(&slot))
        });
        let by_derived = derived.and_then(|index| {
            let at = self
                .copies
                .partition_point(|copy| copy.derived.end <= index);
            self.copies
                .get(at)
                .filter(|copy| copy.derived.contains(&index))
        });
        by_slot
            .and_then(|copy| copy.operand(form))
            .or_else(|| by_derived.and_then(|copy| copy.operand(form)))
    }
}

/// The distinct wires of a block's inputs, in the order of their first use.
#[derive(Default)]
struct Inputs {
    wires: Vec<Wire>,
}

impl Inputs {
    /// The index of each wire.
    fn indices(&self) -> HashMap<Wire, usize, FormBuild> {
        self.wires.iter().copied().zip(0..).collect()
    }
}

impl BinaryCircuitBuilder {
    /// Run the body of a block, which ends when the body returns.
    fn block_body(
        &mut self,
        body: BlockBody,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let ends = core::mem::replace(&mut self.block_ends, true);
        let result = body(self, parameters, inputs, outputs);
        self.block_ends = ends;
        result
    }

    /// Add the block that `body` builds, followed by a
    /// [`Self::projection_boundary`].
    ///
    /// `body` gets `parameters` and `inputs`, and writes the wires that the
    /// block returns to `outputs`. It has to depend on nothing else, and on
    /// the inputs only as expressions, not on the slots that they occupy.
    /// The first call for a block runs it. A later call with the same
    /// parameters, whose inputs differ only in which wires they name, copies
    /// that block instead. The circuit is the same as if `body` ran every
    /// time, and so are its digest and proofs.
    ///
    /// The block may begin with inputs of the circuit: those made since
    /// the last boundary, if nothing else was. They are part of the block,
    /// and a copy is made where as many inputs are in the same places.
    ///
    /// `body` runs every time if there were gates since the last boundary.
    /// It also does if it adds inputs or bindings, adds no gate, ends a
    /// block itself, or uses the last word addition of a budget.
    ///
    /// A block can spend word additions and commit word operands. An operand
    /// shares its slot with every earlier operand of the same form, so such
    /// a block is copied only where the circuit has committed none of its
    /// operands yet, and only if it found none from before it when it was
    /// built. Anywhere else `body` runs.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign wires, a full builder or an error of
    /// `body`.
    pub fn repeated_block(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
    ) -> Result<(), &'static str> {
        self.repeat(parameters, inputs, outputs, body, false)
    }

    /// [`Self::repeated_block`] for a block whose `body` makes inputs of
    /// the circuit, wherever in the block it makes them. A copy has the
    /// same inputs in the same places, so the circuit takes its inputs in
    /// the order that it would if `body` ran every time.
    ///
    /// Such a block is this builder's own: it is not built ahead, and
    /// [`PrebuiltBlocks::built`] does not list it. `body` still runs every
    /// time if it adds bindings.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Self::repeated_block`].
    pub fn repeated_block_with_inputs(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
    ) -> Result<(), &'static str> {
        self.repeat(parameters, inputs, outputs, body, true)
    }

    /// [`Self::repeated_block`], or [`Self::repeated_block_with_inputs`] if
    /// the block `makes_inputs`.
    fn repeat(
        &mut self,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
        body: BlockBody,
        makes_inputs: bool,
    ) -> Result<(), &'static str> {
        let start = self.blocks.end;
        // The block may begin with inputs of the circuit, and with nothing
        // else: every slot since the boundary is then one of the last inputs.
        let leading = self.circuit.bits - start.bits;
        let all_inputs = leading == 0
            || (self.circuit.inputs.len().checked_sub(leading))
                .is_some_and(|first| self.circuit.inputs[first] as usize == start.bits);
        let open = !all_inputs
            || !self.circuit.gates.is_empty()
            || !self.circuit.derived.is_empty()
            || !self.circuit.hidden.is_empty();
        if open {
            for wire in inputs.iter().copied().flatten() {
                self.validate(wire)?;
            }
            self.block_body(body, parameters, inputs, outputs)?;
            self.projection_boundary();
            return Ok(());
        }
        let budgets = self.word_addition_budgets;
        // The key reads every wire of the inputs, and checks each as
        // `validate` does.
        let mut indices = core::mem::take(&mut self.wire_indices);
        let keyed = self.block_key(
            &mut indices,
            parameters,
            inputs,
            outputs.len(),
            body,
            leading,
        );
        self.wire_indices = indices;
        let (mut key, used) = keyed?;
        // A block asks for word additions, and gets one where a budget has
        // some left. With none left it builds gates in their place.
        // A block that makes inputs is another block than one of the same
        // function that may not, and no block built ahead has its key.
        key.push(
            usize::from(budgets[0] != 0)
                | usize::from(budgets[1] != 0) << 1
                | usize::from(makes_inputs) << 2,
        );
        let mut key = BlockKey(key);
        let mut template = self.templates.get(&key).cloned();
        // A block that was announced is copied as one of this builder's own
        // is, once it is built.
        if template.is_none()
            && !makes_inputs
            && let Some(prebuilt) = &self.prebuilt
        {
            key.0.push(self.options());
            let found = prebuilt.wait(&key.0);
            key.0.pop();
            if let Some(found) = found {
                self.templates
                    .insert(BlockKey(key.0.clone()), found.clone());
                template = Some(found);
            }
        }
        if let Some(template) = template {
            if self.copy_block(&template, &used.wires, outputs)? {
                // The block around a copy is not copied either: its log
                // does not have the operands that the copy committed.
                if let Some(enclosing) = &mut self.operand_log {
                    enclosing.earlier = true;
                }
                return Ok(());
            }
            // This copy would not be the block built again. Build it.
            self.block_body(body, parameters, inputs, outputs)?;
            self.projection_boundary();
            return Ok(());
        }

        let outside = |builder: &Self| {
            let circuit = &builder.circuit;
            [circuit.inputs.len(), circuit.bindings.len()]
        };
        let before = outside(self);
        let additions = self.circuit.additions.len();
        let block = self.blocks.blocks().len();
        let nested = core::mem::take(&mut self.nested);
        let log = OperandLog {
            start: start.bits as u32,
            committed: Vec::new(),
            earlier: false,
        };
        let enclosing = self.operand_log.replace(log);
        let result = self.block_body(body, parameters, inputs, outputs);
        let log = core::mem::replace(&mut self.operand_log, enclosing);
        // A block that builds another inside it is not copied, and neither
        // is the one around it.
        if let Some(enclosing) = &mut self.operand_log {
            enclosing.earlier = true;
        }
        let block_nested = self.nested;
        self.nested |= nested;
        result?;
        self.projection_boundary();
        // If a budget ran out in the block, a later request in it may have
        // been refused, and a copy made with more left would differ.
        let left = self.word_addition_budgets;
        let spent = [0, 1].map(|kind| budgets[kind].saturating_sub(left[kind]));
        let ran_out =
            (0..2).any(|kind| budgets[kind] != 0 && left[kind] == 0 || left[kind] > budgets[kind]);
        let after = outside(self);
        if after[1] == before[1]
            && (after[0] == before[0] || makes_inputs)
            && !ran_out
            && let Some(log) = log.filter(|log| !log.earlier)
            && let Some(template) = self.template(
                block,
                start,
                used,
                outputs,
                block_nested,
                log,
                additions,
                spent,
                before[0],
            )
        {
            let template = Arc::new(template);
            self.local_blocks
                .insert(Arc::as_ptr(&template) as usize, block);
            if !makes_inputs
                && let Some(built) =
                    (self.prebuilt.as_ref()).and_then(|blocks| blocks.0.built.as_ref())
            {
                let mut form = Vec::with_capacity(key.0.len());
                for &number in &key.0[1..] {
                    write_number(&mut form, number);
                }
                locked(built).push((body, form));
            }
            self.templates.insert(key, template);
        }
        Ok(())
    }

    /// The options that say which gates a function builds or how the
    /// builder treats a block, apart from those in the block's key.
    fn options(&self) -> usize {
        self.alignment as usize
            | usize::from(self.block_digest) << 2
            | usize::from(self.compression_blocks) << 3
    }

    /// Copy the blocks of `blocks` that this builder comes to, in place of
    /// building them, waiting for one that is still being built.
    pub fn with_prebuilt_blocks(mut self, blocks: &PrebuiltBlocks) -> Self {
        self.prebuilt = Some(blocks.clone());
        self
    }

    /// Build on the calling thread alone, and never on the workers of the
    /// thread pool. The circuit is the same.
    ///
    /// Ask this of a builder whose result another thread waits for with a
    /// lock or a condition variable. A pool worker that waits for the pool
    /// takes up other work of the pool until its own is done. If that is
    /// the work which waits for this builder's result, it waits on the
    /// very worker that it runs on, and neither ends. A builder that keeps
    /// off the pool never takes up other work, so what it builds is done
    /// whatever the pool does.
    pub fn off_the_pool(mut self) -> Self {
        self.blocks.off_the_pool = true;
        self
    }

    /// Everything that the gates of a block depend on, and the wires that
    /// the key refers to by their index.
    ///
    /// # Errors
    ///
    /// Returns the error of [`Self::validate`] for the first wire of
    /// `inputs` that has one.
    fn block_key(
        &self,
        indices: &mut WireIndices,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: usize,
        body: BlockBody,
        leading: usize,
    ) -> Result<(Vec<usize>, Inputs), &'static str> {
        let mut key = vec![
            body as usize,
            outputs,
            usize::from(self.fold_constants),
            leading,
            parameters.len(),
        ];
        key.extend(parameters);
        let first = self.blocks.end.bits;
        let mut used = Inputs::default();
        // Most inputs are single wires, each seen once.
        let bits: usize = inputs.iter().map(|input| input.len()).sum();
        let wires: usize = (inputs.iter().copied().flatten())
            .map(|wire| wire.value.wires.len())
            .sum();
        indices.start(wires);
        used.wires.reserve(bits);
        key.reserve(inputs.len() + 2 * bits);
        let (slots, derived) = (self.circuit.bits, self.derived_count());
        for &input in inputs {
            key.push(input.len());
            for BinaryWire { value, owner } in input {
                if owner.is_some_and(|owner| owner != self.owner) {
                    return Err("binary wire belongs to another builder");
                }
                key.push(value.wires.len() << 1 | usize::from(value.constant));
                for &wire in value.wires.iter() {
                    let index = indices.index(wire, used.wires.len());
                    if index == used.wires.len() {
                        used.wires.push(wire);
                    }
                    let kind = match wire {
                        Wire::Witness(slot) if slot as usize >= slots => {
                            return Err("binary wire index out of range");
                        }
                        // An input that the block begins with is told by
                        // its place among them, which follows.
                        Wire::Witness(slot) if slot as usize >= first => {
                            key.push(index << 2 | LEADING);
                            key.push(slot as usize - first);
                            continue;
                        }
                        Wire::Witness(_) => 0,
                        Wire::Derived(index) if index as usize >= derived => {
                            return Err("binary wire index out of range");
                        }
                        Wire::Derived(index) => 2 | usize::from(self.is_marked(index)),
                    };
                    key.push(index << 2 | kind);
                }
            }
        }
        Ok((key, used))
    }

    /// Describe the `block` that was just built from `start`. `None` if it is
    /// not a single block with a gate, or if it reads a wire that is not one
    /// of its inputs.
    #[allow(clippy::too_many_arguments)]
    fn template(
        &self,
        block: usize,
        start: Boundary,
        inputs: Inputs,
        outputs: &[BinaryWire],
        nested: bool,
        log: OperandLog,
        additions: usize,
        spent: [usize; 2],
        made_inputs: usize,
    ) -> Option<Template> {
        let end = self.blocks.end;
        let blocks = self.blocks.blocks();
        if blocks.len() != block + 1 || blocks[block].slots.is_empty() {
            return None;
        }
        let indices = inputs.indices();
        // A wire is mostly of the block that the one before it is of.
        let mut near = usize::MAX;
        let places: HashMap<_, _, FormBuild> = inputs
            .wires
            .iter()
            .map(|&wire| {
                let place = locate_near(blocks, wire, near);
                near = place.0;
                place
            })
            .zip(0..)
            .collect();
        let local = |wire: &Wire| match *wire {
            Wire::Witness(slot) if slot as usize >= start.bits => {
                Some(Local::Slot(slot - start.bits as u32))
            }
            Wire::Derived(index) if index as usize >= start.derived => {
                Some(Local::Derived(index - start.derived as u32))
            }
            wire => indices.get(&wire).copied().map(Local::Input),
        };
        // Every wire of a committed operand, and every slot that an addition
        // reads or writes, has to be one that a copy can name: a wire of the
        // block, or a wire of the inputs.
        let named = |wire: &Wire| local(wire).is_some();
        let additions = &self.circuit.additions[additions..];
        let known = (log.committed.iter())
            .all(|(form, slot)| *slot as usize >= start.bits && form.wires.iter().all(named))
            && additions.iter().all(|addition| {
                addition.output as usize >= start.bits
                    && addition.inputs().flatten().all(|bit| match *bit {
                        Bit::Constant(_) => true,
                        Bit::Witness { slot, .. } => named(&Wire::Witness(slot)),
                    })
            });
        if !known {
            return None;
        }
        let additions = additions.to_vec();
        let mut output_wires = Vec::new();
        let mut output_ends = Vec::with_capacity(outputs.len());
        for BinaryWire { value, .. } in outputs {
            for wire in value.wires.iter() {
                output_wires.push(local(wire)?);
            }
            output_ends.push((value.constant, u32::try_from(output_wires.len()).ok()?));
        }
        let inside = |wire: &Wire| match *wire {
            Wire::Witness(slot) => slot as usize >= start.bits,
            Wire::Derived(index) => index as usize >= start.derived,
        };
        let outside: Vec<u32> = (log.committed.iter().zip(0..))
            .filter(|((form, _), _)| !form.wires.iter().any(inside))
            .map(|(_, index)| index)
            .collect();
        let has_inside = outside.len() != log.committed.len();
        // The body made these after the block began, so each is a slot of it.
        let made_inputs = (self.circuit.inputs[made_inputs..].iter())
            .map(|&slot| (slot as usize).checked_sub(start.bits).map(|at| at as u32))
            .collect::<Option<_>>()?;
        Some(Template {
            made_inputs,
            additions,
            outside,
            has_inside,
            inside: OnceLock::new(),
            input_wires: inputs.wires,
            operands: log.committed,
            spent,
            copied: AtomicBool::new(false),
            prototype: blocks[block].clone(),
            prototype_hashes: self.blocks.page_hashes(&blocks[block]),
            range: [start, end],
            imports: blocks[block]
                .imports
                .iter()
                .map(|&(owner, register)| places.get(&(owner as usize, register as usize)).copied())
                .collect::<Option<_>>()?,
            outputs: output_ends,
            output_wires,
            // The builder checked that each derived index fits.
            nonlinear: {
                let mut marks = vec![0u64; (end.derived - start.derived).div_ceil(64)];
                for index in start.derived..end.derived {
                    if self.is_marked(index as u32) {
                        let local = index - start.derived;
                        marks[local / 64] |= 1 << (local % 64);
                    }
                }
                marks
            },
            nested,
            open_temporary: self.open_temporary,
            inputs: indices,
        })
    }

    /// Add a copy of `template` whose distinct input wires are `inputs`.
    /// Returns `false`, having added nothing, if the copy would not be the
    /// block built again here: a budget has less left than the block spends,
    /// or the circuit has already committed one of its word operands.
    fn copy_block(
        &mut self,
        template: &Arc<Template>,
        inputs: &[Wire],
        outputs: &mut [BinaryWire],
    ) -> Result<bool, &'static str> {
        let start = self.blocks.end;
        let end = start.after(template.range);
        // The indices of the last slot and derived wire have to fit u32.
        if [end.bits, end.derived]
            .iter()
            .any(|&count| u32::try_from(count.saturating_sub(1)).is_err())
        {
            return Err("too many binary slots or derivations");
        }
        if (0..2).any(|kind| self.word_addition_budgets[kind] < template.spent[kind]) {
            return Ok(false);
        }
        // Where a wire of the block as it was built is in the copy.
        let from = template.range[0];
        let moved = |wire: Wire| match wire {
            Wire::Witness(slot) if slot as usize >= from.bits => {
                Wire::Witness(slot - from.bits as u32 + start.bits as u32)
            }
            Wire::Derived(index) if index as usize >= from.derived => {
                Wire::Derived(index - from.derived as u32 + start.derived as u32)
            }
            wire => inputs[template.inputs[&wire]],
        };
        // The block built here would commit the same operands at the same
        // places, as long as none of them is committed already. Only those
        // with no wire of the block can be, and only those go into the
        // table. The others are found through `copies`.
        let operands: Vec<_> = (template.outside.iter())
            .map(|&index| {
                let (form, slot) = &template.operands[index as usize];
                let form = AffineBuilder {
                    constant: form.constant,
                    wires: form.wires.iter().map(|&wire| moved(wire)).collect(),
                };
                (form, slot - from.bits as u32 + start.bits as u32)
            })
            .collect();
        if (operands.iter()).any(|(form, _)| self.committed_operand(form).is_some()) {
            return Ok(false);
        }
        let blocks = self.blocks.blocks();
        // An import is mostly of the block that the one before it is of.
        let mut near = usize::MAX;
        let imports = template
            .imports
            .iter()
            .map(|&input| {
                let place = locate_near(blocks, inputs[input], near);
                near = place.0;
                import(place)
            })
            .collect();
        // The block is in this builder's compiler if this builder built it
        // or has copied it before. The first copy of another builder's
        // takes the shape and programs that the template carries.
        let known = Arc::as_ptr(template) as usize;
        if let Some(&block) = self.local_blocks.get(&known) {
            self.blocks.copy(block, end, imports);
        } else {
            let block = self.blocks.adopt(
                &template.prototype,
                &template.prototype_hashes,
                end,
                imports,
            );
            self.local_blocks.insert(known, block);
        }
        self.circuit.bits = end.bits;
        (self.circuit.inputs).extend(template.made_inputs.iter().map(|at| start.bits as u32 + at));
        self.bounded = true;
        self.nested |= template.nested;
        self.open_temporary = template.open_temporary;
        let [slot, derived] = [start.bits as u32, start.derived as u32];
        let here = |wire: &Local| match *wire {
            Local::Slot(index) => Wire::Witness(slot + index),
            Local::Derived(index) => Wire::Derived(derived + index),
            Local::Input(index) => inputs[index],
        };
        let mut first = 0;
        for (output, &(constant, end)) in outputs.iter_mut().zip(&template.outputs) {
            let wires = &template.output_wires[first..end as usize];
            first = end as usize;
            // Most outputs are one wire.
            let (wires, owner) = match wires {
                [] => (Wires::default(), None),
                [wire] => (Wires::one(here(wire)), Some(self.owner)),
                wires => (wires.iter().map(here).collect(), Some(self.owner)),
            };
            *output = BinaryWire {
                value: AffineBuilder { constant, wires },
                owner,
            };
        }
        self.mark_nonlinear_from(derived, &template.nonlinear);
        self.word_operand_uses += template.operands.len();
        self.word_operands.extend(operands);
        if template.has_inside {
            self.copies.push(CopiedBlock {
                slots: start.bits as u32..end.bits as u32,
                derived: start.derived as u32..end.derived as u32,
                template: template.clone(),
                inputs: inputs.to_vec(),
            });
        }
        for addition in &template.additions {
            let before_gate = addition.before_gate - from.gates + start.gates;
            let addition = addition.moved(before_gate, |slot| match moved(Wire::Witness(slot)) {
                Wire::Witness(slot) => slot,
                Wire::Derived(_) => unreachable!("the key tells a slot from a derived wire"),
            });
            self.circuit.additions.push(addition);
        }
        for kind in 0..2 {
            self.word_addition_budgets[kind] -= template.spent[kind];
        }
        if !template.copied.load(Ordering::Relaxed) {
            template.copied.store(true, Ordering::Relaxed);
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BinaryCircuit;

    const WIDTH: usize = 8;

    /// Add two words, with every other carry temporary if the parameter is
    /// set. The outputs mix derived wires, slots and longer forms.
    fn add(
        circuit: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let mut carry = BinaryWire::default();
        for (i, output) in outputs.iter_mut().enumerate() {
            let [a, b] = [&inputs[0][i], &inputs[1][i]];
            let sum = circuit.xor(&circuit.xor(a, b)?, &carry)?;
            let factors = [circuit.xor(a, b)?, circuit.xor(a, &carry)?];
            carry = if parameters[0] == 1 && i % 2 == 0 {
                circuit.transient(a.clone(), factors)?
            } else {
                circuit.assign(a.clone(), Some(factors))?
            };
            *output = match i % 3 {
                0 => circuit.derive(sum)?,
                1 => circuit.assign(sum, None)?,
                _ => sum,
            };
        }
        Ok(())
    }

    /// Chain blocks that repeat and blocks that only look alike. Return the
    /// circuit, with the number of templates after each block.
    fn chain(copy: bool) -> (BinaryCircuit, Vec<usize>) {
        let mut g = BinaryCircuitBuilder::new();
        let [x, y, z]: [Vec<_>; 3] =
            core::array::from_fn(|_| (0..WIDTH).map(|_| g.input().unwrap()).collect());
        let five: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant(5 >> i & 1 != 0))
            .collect();
        let six: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant(6 >> i & 1 != 0))
            .collect();
        g.projection_boundary();
        let mut templates = Vec::new();
        let mut all = Vec::new();
        let mut block = |g: &mut BinaryCircuitBuilder, temporary: usize, a: &[_], b: &[_]| {
            let mut outputs = vec![BinaryWire::default(); WIDTH];
            if copy {
                g.repeated_block(&[temporary], &[a, b], &mut outputs, add)
                    .unwrap();
            } else {
                add(g, &[temporary], &[a, b], &mut outputs).unwrap();
                g.projection_boundary();
            }
            templates.push(g.templates.len());
            all.extend(outputs.clone());
            outputs
        };
        for temporary in [0, 1] {
            let s = block(&mut g, temporary, &x, &y);
            let t = block(&mut g, temporary, &y, &z);
            // The same wires on both sides cancel.
            block(&mut g, temporary, &x, &x);
            block(&mut g, temporary, &x, &five);
            block(&mut g, temporary, &z, &five);
            block(&mut g, temporary, &z, &six);
            // Forms over derived wires, some of them nonlinear.
            let u = block(&mut g, temporary, &s, &z);
            block(&mut g, temporary, &t, &x);
            block(&mut g, temporary, &u, &y);
            // Not at the start of a block.
            g.and(&x[0], &y[0]).unwrap();
            block(&mut g, temporary, &x, &y);
        }
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        (g.build().unwrap(), templates)
    }

    fn digest(circuit: &BinaryCircuit) -> blake2s_simd::Hash {
        let mut hash = blake2s_simd::State::new();
        circuit.absorb(&mut hash);
        hash.finalize()
    }

    /// A block refuses a wire of another builder, and one that this builder
    /// has not made, whether it is at a boundary or not: the key of a block
    /// checks the wires that `validate` checks for one that is not.
    #[test]
    fn a_block_refuses_the_wires_that_validate_refuses() {
        let mut other = BinaryCircuitBuilder::new();
        let foreign: Vec<_> = (0..WIDTH).map(|_| other.input().unwrap()).collect();
        // A builder with more slots and derived wires than `g` has.
        let later: Vec<_> = (0..WIDTH)
            .map(|i| {
                let sum = other.xor(&foreign[i], &foreign[(i + 1) % WIDTH]).unwrap();
                other.derive(sum).unwrap()
            })
            .collect();
        for open in [false, true] {
            let mut g = BinaryCircuitBuilder::new();
            let x: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
            g.projection_boundary();
            if open {
                g.and(&x[0], &x[1]).unwrap();
            }
            let mut outputs = vec![BinaryWire::default(); WIDTH];
            let before = (g.bit_count(), g.templates.len());
            assert_eq!(
                g.repeated_block(&[0], &[&x, &foreign], &mut outputs, add),
                Err("binary wire belongs to another builder")
            );
            // The same wires as this builder's own are slots and derived
            // wires that it does not have.
            let owned = |wires: &[BinaryWire]| -> Vec<BinaryWire> {
                (wires.iter())
                    .map(|wire| BinaryWire {
                        value: wire.value.clone(),
                        owner: x[0].owner,
                    })
                    .collect()
            };
            let slots: Vec<_> = (0..WIDTH).map(|_| other.input().unwrap()).collect();
            for wires in [owned(&slots), owned(&later)] {
                assert_eq!(
                    g.repeated_block(&[0], &[&x, &wires], &mut outputs, add),
                    Err("binary wire index out of range")
                );
            }
            assert_eq!((g.bit_count(), g.templates.len()), before);
        }
    }

    /// The table of a block's wires gives each wire the index of its first
    /// use, in a round after another and when it has to grow.
    #[test]
    fn wire_indices_number_the_distinct_wires_of_each_round() {
        let mut indices = WireIndices::default();
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for wires in [0usize, 1, 3, 40, 500, 7, 3000, 64] {
            indices.start(wires);
            let mut first: HashMap<Wire, usize> = HashMap::new();
            for _ in 0..wires {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                // Few enough values that some repeat.
                let value = (seed >> 8) as u32 % (wires as u32).max(1);
                let wire = if seed & 1 == 0 {
                    Wire::Witness(value)
                } else {
                    Wire::Derived(value)
                };
                let next = first.len();
                let expected = *first.entry(wire).or_insert(next);
                assert_eq!(indices.index(wire, next), expected);
            }
        }
    }

    #[test]
    fn copied_blocks_give_the_circuit_that_building_them_gives() {
        let (built, _) = chain(false);
        let (copied, templates) = chain(true);
        assert_eq!(
            templates,
            [
                1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12
            ]
        );
        assert_eq!(digest(&copied), digest(&built));
        for seed in [0u32, 0x00ff_ffff, 0x005a_c3e1, 0x0093_7b2d] {
            let inputs: Vec<_> = (0..3 * WIDTH).map(|i| seed >> i & 1 != 0).collect();
            assert_eq!(
                copied.evaluate_with_operands(&inputs).unwrap(),
                built.evaluate_with_operands(&inputs).unwrap()
            );
        }
    }

    /// A block whose outputs are a constant, an input as it came, a slot,
    /// a derived wire, and sums of more and more wires: three more for each
    /// bit of the inputs, a slot of the block, a derived wire and an input.
    fn lengths(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let [a, b] = [inputs[0], inputs[1]];
        let mut sum = BinaryWire::constant(true);
        let mut sums = Vec::new();
        for (a, b) in a.iter().zip(b) {
            let gate = circuit.and(a, b)?;
            let derived = circuit.derive(circuit.xor(a, b)?)?;
            sum = circuit.xor(&circuit.xor(&sum, &gate)?, &derived)?;
            sum = circuit.xor(&sum, a)?;
            sums.push(sum.clone());
        }
        let first = [
            BinaryWire::constant(true),
            a[0].clone(),
            circuit.and(&a[0], &b[1])?,
            circuit.derive(circuit.xor(&a[1], &b[0])?)?,
        ];
        for (output, wire) in outputs.iter_mut().zip(first.into_iter().chain(sums)) {
            *output = wire;
        }
        Ok(())
    }

    /// The outputs of a copy are the wires that the block built again
    /// would return, whatever their number: none, one that the list keeps
    /// in place, or many.
    #[test]
    fn outputs_of_every_length_are_copied_as_they_were_built() {
        let build = |copy: bool| {
            let mut g = BinaryCircuitBuilder::new();
            let [x, y, z]: [Vec<_>; 3] =
                core::array::from_fn(|_| (0..WIDTH).map(|_| g.input().unwrap()).collect());
            g.projection_boundary();
            let mut all = Vec::new();
            let mut forms = Vec::new();
            for (a, b) in [(&x, &y), (&y, &z), (&z, &x), (&x, &y)] {
                let mut outputs = vec![BinaryWire::default(); 4 + WIDTH];
                if copy {
                    g.repeated_block(&[], &[a, b], &mut outputs, lengths)
                        .unwrap();
                } else {
                    lengths(&mut g, &[], &[a, b], &mut outputs).unwrap();
                    g.projection_boundary();
                }
                for output in &outputs {
                    g.validate(output).unwrap();
                    forms.push((output.value.clone(), output.owner.is_some()));
                }
                all.extend(outputs);
            }
            assert_eq!(g.templates.len(), usize::from(copy));
            // The longest output has three wires for each bit of an input.
            let longest = forms.iter().map(|(form, _)| form.wires.len()).max();
            assert_eq!(longest, Some(3 * WIDTH));
            for wire in all {
                g.assign(wire, None).unwrap();
            }
            (g.build().unwrap(), forms)
        };
        let (built, built_forms) = build(false);
        let (copied, copied_forms) = build(true);
        assert_eq!(copied_forms, built_forms);
        assert_eq!(digest(&copied), digest(&built));
        for seed in [0u32, 0x00ff_ffff, 0x005a_c3e1, 0x0093_7b2d] {
            let inputs: Vec<_> = (0..3 * WIDTH).map(|i| seed >> i & 1 != 0).collect();
            assert_eq!(
                copied.evaluate_with_operands(&inputs).unwrap(),
                built.evaluate_with_operands(&inputs).unwrap()
            );
        }
    }

    /// A part of a circuit that reads nothing before it: inputs, blocks
    /// that repeat with and without temporary products, a gate outside any
    /// block, and at the end an open block if `open`.
    fn part(g: &mut BinaryCircuitBuilder, salt: usize, open: bool) {
        let [x, y]: [Vec<_>; 2] =
            core::array::from_fn(|_| (0..WIDTH).map(|_| g.input().unwrap()).collect());
        let odd: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant((salt | 1) >> i & 1 != 0))
            .collect();
        g.bind((7, salt), &x).unwrap();
        g.projection_boundary();
        let mut all = Vec::new();
        for temporary in [0, 1] {
            let mut block = |g: &mut BinaryCircuitBuilder, a: &[_], b: &[_]| {
                let mut outputs = vec![BinaryWire::default(); WIDTH];
                g.repeated_block(&[temporary], &[a, b], &mut outputs, add)
                    .unwrap();
                all.extend(outputs.clone());
                outputs
            };
            let s = block(g, &x, &y);
            let t = block(g, &s, &odd);
            block(g, &t, &x);
            block(g, &y, &x);
        }
        g.and(&x[0], &y[0]).unwrap();
        g.projection_boundary();
        if open {
            for wire in all {
                g.assign(wire, None).unwrap();
            }
        }
    }

    /// Keeping off the pool changes where a circuit is built and nothing
    /// of the circuit, alone or as a part that is appended.
    #[test]
    fn a_builder_off_the_pool_gives_the_same_circuit() {
        let mut whole = BinaryCircuitBuilder::new();
        part(&mut whole, 4, false);
        part(&mut whole, 8, false);
        let whole = whole.build().unwrap();

        let mut first = BinaryCircuitBuilder::new().off_the_pool();
        part(&mut first, 4, false);
        let mut second = BinaryCircuitBuilder::new().off_the_pool();
        part(&mut second, 8, false);
        first.append(second).unwrap();
        assert_eq!(digest(&first.build().unwrap()), digest(&whole));
    }

    #[test]
    fn an_appended_part_gives_the_circuit_that_building_it_in_place_gives() {
        for open in [false, true] {
            let mut whole = BinaryCircuitBuilder::new();
            part(&mut whole, 4, false);
            part(&mut whole, 8, open);
            let whole = whole.build().unwrap();

            let mut first = BinaryCircuitBuilder::new();
            part(&mut first, 4, false);
            let mut second = BinaryCircuitBuilder::new();
            part(&mut second, 8, open);
            first.append(second).unwrap();
            let appended = first.build().unwrap();

            assert_eq!(digest(&appended), digest(&whole), "open: {open}");
            let bound = |c: &BinaryCircuit| c.bindings().collect::<Vec<_>>();
            assert_eq!(bound(&appended).len(), 2);
            for seed in [0u32, 0xffff_ffff, 0x5ac3_e1d7, 0x937b_2d48] {
                let inputs: Vec<_> = (0..4 * WIDTH).map(|i| seed >> i & 1 != 0).collect();
                assert_eq!(
                    appended.evaluate_with_operands(&inputs).unwrap(),
                    whole.evaluate_with_operands(&inputs).unwrap(),
                    "open: {open}"
                );
            }
        }
    }

    /// The marks of a part are moved by words. Marking each wire gives
    /// the same marks, and the same room for them.
    #[test]
    fn marks_moved_by_words_are_the_marks_of_each_wire() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for case in 0..400 {
            let words = (next() % 5) as usize;
            // Sparse, dense and empty words, with or without a zero tail.
            let marks: Vec<u64> = (0..words)
                .map(|_| match next() % 4 {
                    0 => 0,
                    1 => next() & next() & next(),
                    2 => u64::MAX,
                    _ => next(),
                })
                .collect();
            let first = (next() % 300) as u32;
            let before: Vec<u64> = (0..next() % 4).map(|_| next()).collect();
            let mut by_wire = BinaryCircuitBuilder::new();
            by_wire.nonlinear = before.clone();
            for (word, bits) in marks.iter().enumerate() {
                for bit in (0..64).filter(|bit| bits >> bit & 1 != 0) {
                    by_wire.mark_nonlinear(first + word as u32 * 64 + bit);
                }
            }
            let mut by_word = BinaryCircuitBuilder::new();
            by_word.nonlinear = before;
            by_word.mark_nonlinear_from(first, &marks);
            assert_eq!(by_word.nonlinear, by_wire.nonlinear, "case {case}");
        }
    }

    #[test]
    fn a_part_is_appended_only_at_a_boundary_and_without_word_additions() {
        let mut first = BinaryCircuitBuilder::new();
        part(&mut first, 4, true);
        let mut second = BinaryCircuitBuilder::new();
        part(&mut second, 8, false);
        assert!(first.append(second).is_err());

        let mut first = BinaryCircuitBuilder::new();
        part(&mut first, 4, false);
        let mut second = BinaryCircuitBuilder::new().with_constant_folding();
        part(&mut second, 8, false);
        assert!(first.append(second).is_err());
    }

    /// How often [`counted`] has run.
    static BUILT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

    /// [`add`], counting its runs. No other test uses it.
    fn counted(
        circuit: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        BUILT.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        add(circuit, parameters, inputs, outputs)
    }

    /// Blocks that repeat, with and without temporary products, over
    /// inputs, constants and each other's outputs, which are slots, derived
    /// wires with and without a temporary product, and longer forms.
    /// Returns the circuit and how many of its blocks the function built.
    fn counted_chain(mut g: BinaryCircuitBuilder) -> (BinaryCircuit, usize) {
        let before = BUILT.load(core::sync::atomic::Ordering::Relaxed);
        let [x, y, z]: [Vec<_>; 3] =
            core::array::from_fn(|_| (0..WIDTH).map(|_| g.input().unwrap()).collect());
        let five: Vec<_> = (0..WIDTH)
            .map(|i| BinaryWire::constant(5 >> i & 1 != 0))
            .collect();
        g.projection_boundary();
        let mut all = Vec::new();
        for temporary in [0, 1] {
            let mut block = |g: &mut BinaryCircuitBuilder, a: &[_], b: &[_]| {
                let mut outputs = vec![BinaryWire::default(); WIDTH];
                g.repeated_block(&[temporary], &[a, b], &mut outputs, counted)
                    .unwrap();
                all.extend(outputs.clone());
                outputs
            };
            let s = block(&mut g, &x, &y);
            let t = block(&mut g, &y, &z);
            block(&mut g, &x, &five);
            let u = block(&mut g, &s, &z);
            block(&mut g, &t, &x);
            block(&mut g, &u, &y);
            block(&mut g, &z, &five);
        }
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        let built = BUILT.load(core::sync::atomic::Ordering::Relaxed) - before;
        (g.build().unwrap(), built)
    }

    #[test]
    fn blocks_built_ahead_give_the_circuit_that_building_them_in_place_gives() {
        let (alone, built_alone) = counted_chain(BinaryCircuitBuilder::new());
        let record = PrebuiltBlocks::recording();
        let (recorded, built_recorded) =
            counted_chain(BinaryCircuitBuilder::new().with_prebuilt_blocks(&record));
        assert_eq!(built_recorded, built_alone);
        assert_eq!(digest(&recorded), digest(&alone));
        let forms = record.built();
        assert!(forms.len() > 2, "{} blocks to copy", forms.len());

        // Each block is built once, by the thread that was given it, while
        // the circuit's builder waits for the ones it comes to.
        let new = BinaryCircuitBuilder::new;
        let ahead = PrebuiltBlocks::new();
        let jobs: Vec<_> = (forms.iter())
            .map(|(body, form)| ahead.announce(new(), *body, form).unwrap())
            .collect();
        assert!(ahead.announce(new(), forms[0].0, &forms[0].1).is_none());
        let before = BUILT.load(core::sync::atomic::Ordering::Relaxed);
        let (copied, built_copied) = std::thread::scope(|scope| {
            let circuit = scope.spawn(|| counted_chain(new().with_prebuilt_blocks(&ahead)));
            std::thread::sleep(core::time::Duration::from_millis(20));
            for job in jobs {
                job.build();
            }
            circuit.join().unwrap()
        });
        let built = BUILT.load(core::sync::atomic::Ordering::Relaxed) - before;
        // The circuit's own builder built only what cannot be copied.
        assert_eq!(built, built_alone);
        let _ = built_copied;
        assert_eq!(ahead.unused(), 0);
        assert_eq!(digest(&copied), digest(&alone));
        for seed in [0u32, 0x00ff_ffff, 0x005a_c3e1, 0x0093_7b2d] {
            let inputs: Vec<_> = (0..3 * WIDTH).map(|i| seed >> i & 1 != 0).collect();
            let expected = alone.evaluate_with_operands(&inputs).unwrap();
            assert_eq!(copied.evaluate_with_operands(&inputs).unwrap(), expected);
        }

        // A block that is given up, one for other options and one that the
        // circuit never comes to change nothing.
        let ahead = PrebuiltBlocks::new();
        drop(ahead.announce(new(), forms[0].0, &forms[0].1));
        (ahead.announce(new().with_block_digest(), forms[1].0, &forms[1].1))
            .unwrap()
            .build();
        (ahead.announce(new(), add, &forms[1].1).unwrap()).build();
        assert!(ahead.announce(new(), add, &[0x80]).is_none());
        let (same, built_same) = counted_chain(new().with_prebuilt_blocks(&ahead));
        assert_eq!(built_same, built_alone);
        assert_eq!(ahead.unused(), 3);
        assert_eq!(digest(&same), digest(&alone));
    }

    #[test]
    fn an_announced_block_builds_in_a_builder_with_the_same_cache() {
        let circuit = |mut g: BinaryCircuitBuilder| {
            let body: BlockBody = |g, _, inputs, outputs| {
                outputs[0] = g.assign(inputs[0][0].clone(), None)?;
                Ok(())
            };
            let inputs = [g.input().unwrap()];
            g.repeated_block(&[], &[&inputs], &mut [BinaryWire::default()], body)
                .unwrap();
            g.build().unwrap()
        };
        let record = PrebuiltBlocks::recording();
        let expected = circuit(BinaryCircuitBuilder::new().with_prebuilt_blocks(&record));
        let [(body, form)] = record.built().try_into().unwrap();
        let ahead = PrebuiltBlocks::new();
        let builder = || BinaryCircuitBuilder::new().with_prebuilt_blocks(&ahead);
        let job = ahead.announce(builder(), body, &form).unwrap();

        let (done, wait) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || {
            job.build();
            let _ = done.send(());
        });
        wait.recv_timeout(core::time::Duration::from_secs(10))
            .expect("the announced block finishes building");
        worker.join().unwrap();

        assert_eq!(digest(&circuit(builder())), digest(&expected));
        assert_eq!(ahead.unused(), 0);
    }

    static BUILT_LEADING: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

    fn counted_leading(
        circuit: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        BUILT_LEADING.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        add(circuit, parameters, inputs, outputs)
    }

    /// Blocks that each begin with inputs of the circuit: a word that the
    /// block adds, and some that it does not read. Returns the circuit, how
    /// many inputs it has, and how many of the blocks `copy` left to build.
    fn leading_chain(mut g: BinaryCircuitBuilder, copy: bool) -> (BinaryCircuit, usize, usize) {
        let before = BUILT_LEADING.load(core::sync::atomic::Ordering::Relaxed);
        let x: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        let mut all = Vec::new();
        // The inputs that the block does not read, whether it reads its
        // word backwards, and whether it adds the output of the last block.
        let blocks = [
            (3, false, false),
            (3, false, true),
            (3, false, false),
            (3, true, false),
            (5, false, false),
            (3, false, false),
            (3, true, false),
            (0, false, false),
            (3, false, true),
        ];
        let mut last = x.clone();
        for temporary in [0, 1] {
            for (unread, backwards, chained) in blocks {
                let mut word: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
                for _ in 0..unread {
                    all.push(g.input().unwrap());
                }
                if backwards {
                    word.reverse();
                }
                let other = if chained { &last } else { &x };
                let mut outputs = vec![BinaryWire::default(); WIDTH];
                if copy {
                    g.repeated_block(&[temporary], &[&word, other], &mut outputs, counted_leading)
                        .unwrap();
                } else {
                    counted_leading(&mut g, &[temporary], &[&word, other], &mut outputs).unwrap();
                    g.projection_boundary();
                }
                all.extend(outputs.clone());
                last = outputs;
            }
        }
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        let built = BUILT_LEADING.load(core::sync::atomic::Ordering::Relaxed) - before;
        let circuit = g.build().unwrap();
        let inputs = circuit.input_count();
        (circuit, inputs, built)
    }

    /// How often [`with_inputs`] ran.
    static BUILT_WITH_INPUTS: core::sync::atomic::AtomicUsize =
        core::sync::atomic::AtomicUsize::new(0);

    /// A block that makes an input before its first gate, one between two
    /// gates and one after its last, and reads each of them.
    fn with_inputs(
        circuit: &mut BinaryCircuitBuilder,
        parameters: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        BUILT_WITH_INPUTS.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        let [a, b] = [inputs[0], inputs[1]];
        let first = circuit.input()?;
        let mut carry = circuit.and(&first, &a[0])?;
        for (i, output) in outputs.iter_mut().enumerate() {
            let made = circuit.input()?;
            let sum = circuit.xor(&circuit.xor(&a[i], &b[i])?, &made)?;
            carry = circuit.assign(sum.clone(), Some([carry, made]))?;
            *output = match (i + parameters[0]) % 3 {
                0 => circuit.derive(circuit.xor(&sum, &carry)?)?,
                1 => carry.clone(),
                _ => sum,
            };
        }
        let last = circuit.input()?;
        outputs[0] = circuit.xor(&outputs[0], &last)?;
        Ok(())
    }

    /// Blocks of [`with_inputs`] one after another. Returns the circuit and
    /// how often the function ran.
    fn inputs_chain(copy: bool, made: bool) -> (BinaryCircuit, usize) {
        let count = || BUILT_WITH_INPUTS.load(core::sync::atomic::Ordering::Relaxed);
        let before = count();
        let mut g = BinaryCircuitBuilder::new();
        let x: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        let y: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        let mut all = Vec::new();
        let blocks = [
            (0, &x, &y),
            (1, &x, &y),
            (0, &y, &x),
            (0, &x, &y),
            (1, &y, &x),
            (0, &x, &x),
        ];
        for (parameter, a, b) in blocks {
            let mut outputs = vec![BinaryWire::default(); WIDTH];
            let inputs = [&a[..], &b[..]];
            match (copy, made) {
                (true, true) => {
                    g.repeated_block_with_inputs(&[parameter], &inputs, &mut outputs, with_inputs)
                }
                (true, false) => g.repeated_block(&[parameter], &inputs, &mut outputs, with_inputs),
                (false, _) => with_inputs(&mut g, &[parameter], &inputs, &mut outputs)
                    .map(|()| g.projection_boundary()),
            }
            .unwrap();
            all.extend(outputs);
        }
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        (g.build().unwrap(), count() - before)
    }

    #[test]
    fn a_block_that_makes_inputs_is_copied_with_its_inputs() {
        // The tests run beside each other, and only this one counts here.
        let (built, all) = inputs_chain(false, true);
        assert_eq!(all, 6);
        // The first block of each parameter is built, and so is the last,
        // which reads the same wires twice. The other three are copies.
        let (copied, some) = inputs_chain(true, true);
        assert_eq!(some, 3);
        assert_eq!(digest(&copied), digest(&built));
        assert_eq!(copied.input_count(), built.input_count());
        // A block that was not said to make inputs is built every time.
        let (plain, every) = inputs_chain(true, false);
        assert_eq!(every, 6);
        assert_eq!(digest(&plain), digest(&built));
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..4 {
            let bits: Vec<_> = (0..built.input_count())
                .map(|_| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    seed & 1 != 0
                })
                .collect();
            assert_eq!(
                copied.evaluate_with_operands(&bits).unwrap(),
                built.evaluate_with_operands(&bits).unwrap()
            );
        }
    }

    #[test]
    fn blocks_that_begin_with_inputs_are_copied_and_built_ahead() {
        // The tests run beside each other, and only this one counts here.
        let new = BinaryCircuitBuilder::new;
        let (built, inputs, all) = leading_chain(new(), false);
        assert_eq!(all, 18);
        let record = PrebuiltBlocks::recording();
        let (copied, _, some) = leading_chain(new().with_prebuilt_blocks(&record), true);
        // Of each nine, the third and sixth are the first again, the
        // seventh is the fourth and the ninth is the second.
        assert_eq!(some, 10);
        assert_eq!(digest(&copied), digest(&built));
        let forms = record.built();
        assert_eq!(forms.len(), 10);

        let ahead = PrebuiltBlocks::new();
        let jobs: Vec<_> = (forms.iter())
            .map(|(body, form)| ahead.announce(new(), *body, form).unwrap())
            .collect();
        for job in jobs {
            job.build();
        }
        let (waited, _, none) = leading_chain(new().with_prebuilt_blocks(&ahead), true);
        assert_eq!(none, 0);
        assert_eq!(ahead.unused(), 0);
        assert_eq!(digest(&waited), digest(&built));
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..4 {
            let bits: Vec<_> = (0..inputs)
                .map(|_| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    seed & 1 != 0
                })
                .collect();
            let expected = built.evaluate_with_operands(&bits).unwrap();
            assert_eq!(copied.evaluate_with_operands(&bits).unwrap(), expected);
            assert_eq!(waited.evaluate_with_operands(&bits).unwrap(), expected);
        }
    }

    /// Inputs and then a gate are not only inputs, and the block is built.
    #[test]
    fn a_block_that_begins_with_a_gate_is_built_every_time() {
        let mut g = BinaryCircuitBuilder::new();
        let x: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        for _ in 0..3 {
            let word: Vec<_> = (0..WIDTH).map(|_| g.input().unwrap()).collect();
            g.and(&word[0], &word[1]).unwrap();
            let mut outputs = vec![BinaryWire::default(); WIDTH];
            g.repeated_block(&[0], &[&word, &x], &mut outputs, add)
                .unwrap();
        }
        assert!(g.templates.is_empty());
    }

    const WORD: usize = 32;

    /// The sum of two words, the first of them the XOR of two inputs: a word
    /// addition if the budget has one left, and a gate for each bit if not.
    fn word_sum(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let mut left: [BinaryWire; WORD] = core::array::from_fn(|_| BinaryWire::default());
        for (i, bit) in left.iter_mut().enumerate() {
            *bit = circuit.xor(&inputs[0][i], &inputs[1][i])?;
        }
        let right: [BinaryWire; WORD] = core::array::from_fn(|i| inputs[2][i].clone());
        if circuit.use_word_addition(2) {
            outputs.clone_from_slice(&circuit.add_words(&[&left, &right])?);
        } else {
            for (i, output) in outputs.iter_mut().enumerate() {
                let factors = [left[i].clone(), right[i].clone()];
                *output = circuit.assign(circuit.xor(&left[i], &right[i])?, Some(factors))?;
            }
        }
        Ok(())
    }

    /// Blocks of `word_sum` under a budget of `budget` additions. Some can
    /// be copied and some cannot. Returns the circuit and the number of
    /// templates.
    fn sums(copy: bool, budget: usize) -> (BinaryCircuit, usize) {
        let mut g = BinaryCircuitBuilder::new().with_word_additions(budget, 0);
        let [x, y, z, w]: [Vec<_>; 4] =
            core::array::from_fn(|_| (0..WORD).map(|_| g.input().unwrap()).collect());
        g.projection_boundary();
        let mut all = Vec::new();
        let mut block = |g: &mut BinaryCircuitBuilder, a: &[_], b: &[_], c: &[_]| {
            let mut outputs = vec![BinaryWire::default(); WORD];
            if copy {
                g.repeated_block(&[], &[a, b, c], &mut outputs, word_sum)
                    .unwrap();
            } else {
                word_sum(g, &[], &[a, b, c], &mut outputs).unwrap();
                g.projection_boundary();
            }
            all.extend(outputs.clone());
            outputs
        };
        // The first is built. The second has other inputs and is a copy.
        block(&mut g, &x, &y, &z);
        let second = block(&mut g, &y, &z, &x);
        // The third commits the operands of the first again, so it shares
        // their slots and is not a copy.
        block(&mut g, &x, &y, &z);
        // The outputs of a block are slots, as the inputs are.
        block(&mut g, &second, &w, &y);
        // An operand of the next block, committed before it.
        g.commit_word_operand(g.xor(&z[3], &w[3]).unwrap()).unwrap();
        g.projection_boundary();
        block(&mut g, &z, &w, &x);
        block(&mut g, &w, &x, &second);
        for wire in all {
            g.assign(wire, None).unwrap();
        }
        let templates = g.templates.len();
        (g.build().unwrap(), templates)
    }

    #[test]
    fn copied_blocks_with_word_additions_give_the_circuit_that_building_them_gives() {
        // No additions, budgets that run out part of the way, and budgets
        // that do not. A budget that runs out leaves a second template, for
        // the block built from gates.
        for (budget, expected) in [(0, 1), (2, 2), (4, 2), (6, 1), (usize::MAX, 1)] {
            let (built, _) = sums(false, budget);
            let (copied, templates) = sums(true, budget);
            assert_eq!(templates, expected, "budget {budget}");
            assert_eq!(digest(&copied), digest(&built), "budget {budget}");
            for seed in [0u128, !0, 0x5ac3_e1f0_937b_2d44_8c1e_66a0_19d7_b3f5] {
                let inputs: Vec<_> = (0..4 * WORD).map(|i| seed >> i & 1 != 0).collect();
                assert_eq!(
                    copied.evaluate_with_operands(&inputs).unwrap(),
                    built.evaluate_with_operands(&inputs).unwrap(),
                    "budget {budget}"
                );
            }
        }
    }

    #[test]
    fn a_prebuilt_block_remains_unused_until_it_is_copied() {
        let circuit = |mut g: BinaryCircuitBuilder, commit_operand| {
            let [x, y, z]: [Vec<_>; 3] =
                core::array::from_fn(|_| (0..WORD).map(|_| g.input().unwrap()).collect());
            g.projection_boundary();
            if commit_operand {
                g.commit_word_operand(g.xor(&x[0], &y[0]).unwrap()).unwrap();
                g.projection_boundary();
            }
            let mut outputs = vec![BinaryWire::default(); WORD];
            g.repeated_block(&[], &[&x, &y, &z], &mut outputs, word_sum)
                .unwrap();
            g.build().unwrap()
        };
        let new = || BinaryCircuitBuilder::new().with_word_additions(2, 0);
        let record = PrebuiltBlocks::recording();
        let expected = circuit(new().with_prebuilt_blocks(&record), false);
        let [(body, form)] = record.built().try_into().unwrap();
        let ahead = PrebuiltBlocks::new();
        ahead
            .announce(BinaryCircuitBuilder::new(), body, &form)
            .unwrap()
            .build();

        let fallback = circuit(new().with_prebuilt_blocks(&ahead), true);
        assert_eq!(digest(&fallback), digest(&circuit(new(), true)));
        assert_eq!(ahead.unused(), 1);

        let copied = circuit(new().with_prebuilt_blocks(&ahead), false);
        assert_eq!(digest(&copied), digest(&expected));
        assert_eq!(ahead.unused(), 0);
    }

    /// Commit the XOR of two inputs as a word operand, then use it.
    fn operand(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let [a, b, c] = [0, 1, 2].map(|i| &inputs[0][i]);
        let sum = circuit.commit_word_operand(circuit.xor(a, b)?)?;
        outputs[0] = circuit.assign(circuit.xor(&sum, c)?, None)?;
        Ok(())
    }

    /// Two blocks, the first without a gate.
    fn split(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        let [a, b] = [0, 1].map(|i| &inputs[0][i]);
        outputs[0] = circuit.derive(circuit.xor(a, b)?)?;
        circuit.projection_boundary();
        outputs[1] = circuit.and(a, b)?;
        Ok(())
    }

    /// A block without a gate.
    fn derivation(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        outputs[0] = circuit.derive(circuit.xor(&inputs[0][0], &inputs[0][1])?)?;
        Ok(())
    }

    #[test]
    fn a_block_that_cannot_be_copied_is_built_every_time() {
        for body in [operand as BlockBody, split] {
            let [built, copied] = [false, true].map(|copy| {
                let mut g = BinaryCircuitBuilder::new();
                let [x, y, z] = core::array::from_fn(|_| g.input().unwrap());
                let sum = g.commit_word_operand(g.xor(&x, &y).unwrap()).unwrap();
                g.projection_boundary();
                let mut all = Vec::new();
                for last in [sum, z] {
                    let inputs = [x.clone(), y.clone(), last];
                    let mut outputs = [BinaryWire::default(), BinaryWire::default()];
                    if copy {
                        g.repeated_block(&[], &[&inputs], &mut outputs, body)
                            .unwrap();
                    } else {
                        body(&mut g, &[], &[&inputs], &mut outputs).unwrap();
                        g.projection_boundary();
                    }
                    all.extend(outputs);
                }
                for wire in all {
                    g.assign(wire, None).unwrap();
                }
                digest(&g.build().unwrap())
            });
            assert_eq!(copied, built);
        }
    }

    /// A block that is an [`operand`] block and nothing else.
    fn around_operand(
        circuit: &mut BinaryCircuitBuilder,
        _: &[usize],
        inputs: &[&[BinaryWire]],
        outputs: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        circuit.repeated_block(&[], inputs, outputs, operand)
    }

    #[test]
    fn a_block_around_a_copied_block_is_built_every_time() {
        let [built, copied] = [false, true].map(|copy| {
            let mut g = BinaryCircuitBuilder::new();
            let inputs: [[_; 3]; 3] =
                core::array::from_fn(|_| core::array::from_fn(|_| g.input().unwrap()));
            g.projection_boundary();
            let mut all = Vec::new();
            // The second block copies the first inside it.
            for (inputs, body) in
                (inputs.iter()).zip([operand as BlockBody, around_operand, around_operand])
            {
                let mut outputs = [BinaryWire::default()];
                if copy {
                    g.repeated_block(&[], &[inputs], &mut outputs, body)
                        .unwrap();
                } else {
                    operand(&mut g, &[], &[inputs], &mut outputs).unwrap();
                    g.projection_boundary();
                }
                all.extend(outputs);
            }
            // The last block committed this operand, so it has a slot.
            let [x, y, _] = &inputs[2];
            all.push(g.commit_word_operand(g.xor(x, y).unwrap()).unwrap());
            for wire in all {
                g.assign(wire, None).unwrap();
            }
            digest(&g.build().unwrap())
        });
        assert_eq!(copied, built);
    }

    #[test]
    fn a_block_without_gates_leaves_a_temporary_product_open() {
        let mut g = BinaryCircuitBuilder::new();
        let x: Vec<_> = (0..2).map(|_| g.input().unwrap()).collect();
        g.projection_boundary();
        let mut outputs = [BinaryWire::default()];
        g.repeated_block(&[], &[&x], &mut outputs, derivation)
            .unwrap();
        g.transient(x[0].clone(), [x[0].clone(), x[1].clone()])
            .unwrap();
        g.projection_boundary();
        g.repeated_block(&[], &[&x], &mut outputs, derivation)
            .unwrap();
        assert!(g.build().is_err());
    }
}
