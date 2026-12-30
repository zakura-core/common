//! Evaluate a circuit's gates on packed bits.
//!
//! The carry chain of a word addition is a run of gates that read the same
//! wires, each moved one bit along from the gate before, and the bits of a
//! word's rotation or sum are derived forms that do the same. A [`Program`]
//! groups them, so that a group is evaluated a word at a time: the wires
//! whose values are settled before the group are read as words, and the
//! remaining dependence of each gate on the outputs of the gates before it
//! is solved as a prefix computation. The program also holds only what
//! evaluation reads, in the order it reads it, which the gate tables do not.

use alloc::{vec, vec::Vec};

use super::{Affine, BinaryCircuit, Wire, word_additions::Addition};

pub(super) const WORD: usize = u64::BITS as usize;

// The operations of a program, each followed by its operands.
/// The index of a word addition.
pub(super) const ADDITION: u32 = 0;
/// A count of consecutive derived forms, then the first form.
pub(super) const DERIVED: u32 = 1;
/// A count of consecutive gates, the derived forms before each with whether
/// the gates have a product in the top bit, the first output and the stride
/// of the outputs. Then the first gate's forms, each with its lags: the
/// derived forms, the linear form and the factors.
pub(super) const GATES: u32 = 2;

/// The top bit of a form's wire count holds its constant.
pub(super) const FLAG: u32 = 1 << (u32::BITS - 1);

/// The low `len` bits of a word, for at most a whole word.
fn low(len: usize) -> u64 {
    if len >= WORD {
        u64::MAX
    } else {
        (1 << len) - 1
    }
}

/// Every bit of a word set to `bit`.
fn all(bit: bool) -> u64 {
    u64::from(bit).wrapping_neg()
}

/// The signed distance from one table index to another.
pub(super) fn distance(from: u32, to: u32) -> i64 {
    i64::from(to) - i64::from(from)
}

/// Bits packed into words, lowest bit first.
#[derive(Clone, Debug)]
pub(crate) struct Bits(Vec<u64>);

impl Bits {
    pub(crate) fn new(len: usize) -> Self {
        // A spare word lets a window read the word after its first.
        Self(vec![0; len.div_ceil(WORD) + 1])
    }

    /// Make room for `len` bits, which keep whatever values they have.
    #[cfg(feature = "std")]
    pub(super) fn reserve(&mut self, len: usize) {
        let words = len.div_ceil(WORD) + 1;
        if self.0.len() < words {
            self.0.resize(words, 0);
        }
    }

    /// Replace the `len` bits from `at` by those of `from` from `start`.
    pub(crate) fn copy(&mut self, at: usize, from: &Self, start: usize, len: usize) {
        for done in (0..len).step_by(WORD) {
            let count = (len - done).min(WORD);
            self.write(at + done, count, from.window(start + done, count));
        }
    }

    /// Replace the bits from `at` by `values`.
    pub(crate) fn load(&mut self, at: usize, values: &[bool]) {
        for (i, values) in values.chunks(WORD).enumerate() {
            let (bytes, tail) = values.as_chunks::<8>();
            let mut word = 0;
            for (byte, lanes) in bytes.iter().enumerate() {
                // Multiplying moves the low bit of each lane into the top
                // byte, lowest lane first.
                let lanes = u64::from_le_bytes(lanes.map(u8::from));
                word |= (lanes.wrapping_mul(0x0102_0408_1020_4080) >> 56) << (byte * 8);
            }
            for (bit, &value) in tail.iter().enumerate() {
                word |= u64::from(value) << (bytes.len() * 8 + bit);
            }
            self.write(at + i * WORD, values.len(), word);
        }
    }

    /// Copy the bits from `at` to `values`, one to a `bool`.
    pub(crate) fn store(&self, at: usize, values: &mut [bool]) {
        self.store_words(at, values, false);
    }

    /// Copy the bits from `at` to `values`, which are all `false`. A block's
    /// slots mostly are when its evaluation starts, and a word of them
    /// without a bit set stays as it is.
    pub(crate) fn store_over_zeros(&self, at: usize, values: &mut [bool]) {
        self.store_words(at, values, true);
    }

    fn store_words(&self, at: usize, values: &mut [bool], zeros: bool) {
        for (i, values) in values.chunks_mut(WORD).enumerate() {
            let word = self.window(at + i * WORD, values.len());
            if zeros && word == 0 {
                continue;
            }
            let (bytes, tail) = values.as_chunks_mut::<8>();
            for (lanes, byte) in bytes.iter_mut().zip(word.to_le_bytes()) {
                *lanes = unpack_byte(byte);
            }
            let rest = bytes.len() * 8;
            for (bit, value) in tail.iter_mut().enumerate() {
                *value = word >> (rest + bit) & 1 != 0;
            }
        }
    }

    #[inline]
    pub(crate) fn get(&self, at: usize) -> bool {
        self.0[at / WORD] >> (at % WORD) & 1 != 0
    }

    #[inline]
    pub(crate) fn set(&mut self, at: usize, value: bool) {
        let word = &mut self.0[at / WORD];
        *word = *word & !(1 << (at % WORD)) | u64::from(value) << (at % WORD);
    }

    /// The `len` bits from `at`, for at most a word.
    #[inline]
    pub(crate) fn window(&self, at: usize, len: usize) -> u64 {
        let shift = at % WORD;
        let above = self.0[at / WORD + 1] << 1 << (WORD - 1 - shift);
        (self.0[at / WORD] >> shift | above) & low(len)
    }

    /// Replace the `len` bits from `at` by the low bits of `value`, which has
    /// no others.
    #[inline]
    pub(crate) fn write(&mut self, at: usize, len: usize, value: u64) {
        let shift = at % WORD;
        let word = &mut self.0[at / WORD];
        *word = *word & !(low(len) << shift) | value << shift;
        if shift + len > WORD {
            let word = &mut self.0[at / WORD + 1];
            *word = *word & !(low(len) >> (WORD - shift)) | value >> (WORD - shift);
        }
    }

    /// The bits that `count` consecutive members of a group read through a
    /// wire: the first reads `at` and each next one `by` further. At most a
    /// word.
    #[inline]
    fn gather(&self, at: usize, by: isize, count: usize) -> u64 {
        if by == 1 {
            return self.window(at, count);
        }
        (0..count).fold(0, |word, member| {
            let at = at.wrapping_add_signed(by * member as isize);
            word | u64::from(self.get(at)) << member
        })
    }

    /// The first `len` bits, one to a `bool`.
    pub(crate) fn unpack(&self, len: usize) -> Vec<bool> {
        let mut bits = Vec::with_capacity(len.next_multiple_of(WORD));
        for &word in &self.0[..len.div_ceil(WORD)] {
            for byte in word.to_le_bytes() {
                bits.extend(unpack_byte(byte));
            }
        }
        bits.truncate(len);
        bits
    }
}

/// The bits of a byte, lowest first.
#[inline]
fn unpack_byte(byte: u8) -> [bool; 8] {
    // Copy the byte to every lane and keep bit i in lane i.
    let copies = u64::from(byte) * 0x0101_0101_0101_0101;
    let lanes = (copies & 0x8040_2010_0804_0201).to_le_bytes();
    lanes.map(|lane| lane != 0)
}

/// A form in a program: the first of a group, whose later members read the
/// same wires, each moved by its stride.
#[derive(Clone, Copy)]
struct Form<'a> {
    constant: bool,
    // The earlier outputs of a run that the form reads: bit `i` is set for
    // the output of the gate `i + 1` before.
    lags: u64,
    // For each wire, where the first member reads it and its stride.
    wires: &'a [u32],
}

impl<'a> Form<'a> {
    /// Read a form at `*at`, which moves past it.
    fn read(code: &'a [u32], at: &mut usize, lagged: bool) -> Self {
        let head = code[*at];
        *at += 1;
        let mut lags = 0;
        if lagged {
            lags = u64::from(code[*at]) | u64::from(code[*at + 1]) << u32::BITS;
            *at += 2;
        }
        let wires = &code[*at..*at + 2 * (head & !FLAG) as usize];
        *at += wires.len();
        Self {
            constant: head & FLAG != 0,
            lags,
            wires,
        }
    }

    /// The sum of the settled wires for `len` members from `start`, a
    /// member to a bit.
    #[inline]
    fn word(&self, bits: &Bits, start: usize, len: usize) -> u64 {
        let wires = self.wires.as_chunks::<2>().0;
        let sum = wires.iter().fold(all(self.constant), |sum, &[at, by]| {
            let by = by as i32 as isize;
            let at = (at as usize).wrapping_add_signed(by * start as isize);
            sum ^ bits.gather(at, by, len)
        });
        sum & low(len)
    }
}

/// What evaluating one gate reads: the derived forms scheduled before it,
/// its linear form and the factors of its product, if it has one.
#[derive(Clone, Copy)]
struct Visit<'a> {
    output: u32,
    // Whether a derivation step starts at this gate, with the forms it adds.
    stepped: bool,
    derived: &'a [Affine],
    linear: &'a Affine,
    factors: &'a [Affine],
}

impl Visit<'_> {
    /// Whether the two gates read the same forms, up to their bases.
    fn alike(&self, other: &Self) -> bool {
        let same = |(a, b): (&Affine, &Affine)| a.span == b.span;
        self.stepped == other.stepped
            && self.derived.len() == other.derived.len()
            && self.factors.len() == other.factors.len()
            && same((self.linear, other.linear))
            && self.factors.iter().zip(other.factors).all(same)
            && self.derived.iter().zip(other.derived).all(same)
    }

    /// Whether `next` is as far from this gate as it is from `before`, in
    /// every table. The three gates are alike.
    fn even(&self, before: &Self, next: &Self) -> bool {
        let even = |((a, b), c): ((&Affine, &Affine), &Affine)| {
            distance(a.bases[0], b.bases[0]) == distance(b.bases[0], c.bases[0])
                && distance(a.bases[1], b.bases[1]) == distance(b.bases[1], c.bases[1])
        };
        distance(before.output, self.output) == distance(self.output, next.output)
            && even(((before.linear, self.linear), next.linear))
            && before
                .factors
                .iter()
                .zip(self.factors)
                .zip(next.factors)
                .all(even)
            && before
                .derived
                .iter()
                .zip(self.derived)
                .zip(next.derived)
                .all(even)
    }
}

/// A circuit's evaluation schedule, with consecutive gates and derived forms
/// that read alike grouped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Program(Vec<u32>);

/// Appends a circuit's schedule to a program, in evaluation order.
struct Compiler<'a> {
    circuit: &'a BinaryCircuit,
    code: Vec<u32>,
    // The next gate, derived form, derivation step, product and addition.
    gate: usize,
    derived: usize,
    step: usize,
    product: usize,
    addition: usize,
}

/// A wire that keeps its distance to each member of a group: its kind, zero
/// for a witness bit and one for a derived value, where the first member
/// reads it and how far the next member's read is from there.
type Moving = (usize, usize, i64);

impl BinaryCircuit {
    /// The wires of `form`, as the first member of its group reads them,
    /// with the stride of each kind from `by`.
    fn moving<'a>(&'a self, form: &'a Affine, by: [i64; 2]) -> impl Iterator<Item = Moving> + 'a {
        self.wires(form).map(move |wire| match wire {
            Wire::Witness(index) => (0, index as usize, by[0]),
            Wire::Derived(index) => (1, self.bits + index as usize, by[1]),
        })
    }
}

impl Compiler<'_> {
    /// One past the last bit with a value: every form reads below it.
    fn frontier(&self) -> usize {
        self.circuit.bits + self.derived
    }

    /// Append the additions scheduled before the next gate, or all that
    /// remain after the last.
    fn additions(&mut self) {
        let circuit = self.circuit;
        while let Some(add) = circuit.additions.get(self.addition)
            && (add.before_gate == self.gate || self.gate == circuit.gates.len())
        {
            self.code.extend([ADDITION, self.addition as u32]);
            self.addition += 1;
        }
    }

    /// The derivation step that starts at the next gate, as the index after
    /// its last form, and the gate's product.
    fn scheduled(&self) -> (Option<usize>, Option<usize>) {
        let circuit = self.circuit;
        let through = circuit
            .derivation_steps
            .get(self.step)
            .filter(|&&(first, _)| first as usize == self.gate)
            .map(|&(_, last)| last as usize + 1);
        let has_product = circuit.products.get(self.product) == Some(&(self.gate as u32));
        (through, has_product.then_some(self.product))
    }

    /// The number of gates from the next that read the same forms, each
    /// moved by a constant stride from the gate before. The additions before
    /// the next gate are appended already.
    fn run_len(&self) -> usize {
        let circuit = self.circuit;
        let (mut derived, mut step, mut product) = (self.derived, self.step, self.product);
        let mut visit = |gate: usize| {
            let stepped = circuit
                .derivation_steps
                .get(step)
                .filter(|&&(first, _)| first as usize == gate);
            let through = stepped.map_or(derived, |&(_, last)| last as usize + 1);
            let has_product = circuit.products.get(product) == Some(&(gate as u32));
            let visit = Visit {
                output: circuit.gates[gate].output,
                stepped: stepped.is_some(),
                derived: &circuit.derived[derived..through],
                linear: &circuit.gates[gate].linear,
                factors: if has_product {
                    &circuit.product_factors[product]
                } else {
                    &[]
                },
            };
            derived = through;
            step += usize::from(stepped.is_some());
            product += usize::from(has_product);
            visit
        };
        let mut last = visit(self.gate);
        let mut before = None;
        let mut len = 1;
        while self.gate + len < circuit.gates.len() && len < u32::MAX as usize {
            let gate = self.gate + len;
            // An addition writes its outputs between two gates.
            if circuit
                .additions
                .get(self.addition)
                .is_some_and(|add| add.before_gate == gate)
            {
                break;
            }
            let next = visit(gate);
            if !last.alike(&next) || before.is_some_and(|before| !last.even(&before, &next)) {
                break;
            }
            before = Some(last);
            last = next;
            len += 1;
        }
        len
    }

    /// Append a form that is evaluated alone, with room for lags if `lagged`.
    fn form(&mut self, form: &Affine, lagged: bool) -> Result<(), &'static str> {
        let head = self.code.len();
        self.code.push(0);
        if lagged {
            self.code.extend([0; 2]);
        }
        let mut wires = 0;
        for (_, at, _) in self.circuit.moving(form, [0; 2]) {
            if at >= self.frontier() {
                return Err("binary form reads a value before it is evaluated");
            }
            self.code.extend([at as u32, 0]);
            wires += 1;
        }
        self.code[head] = wires | if form.constant() { FLAG } else { 0 };
        Ok(())
    }

    /// Append the first form of a group of `count`, each member moved `by`
    /// from the one before, if every member reads settled wires or, in a
    /// run of gates, earlier outputs of the run. Those are at `outputs`: the
    /// first, and how far each is from the one before. Returns the form's
    /// lags, or `None` with the program in an unspecified state.
    fn moving_form(
        &mut self,
        form: &Affine,
        by: [i64; 2],
        count: usize,
        outputs: Option<(usize, i64)>,
    ) -> Option<u64> {
        let circuit = self.circuit;
        let last = count as i64 - 1;
        let reach = |at: usize, by: i64| {
            let end = at as i64 + by * last;
            (end.min(at as i64), end.max(at as i64))
        };
        let written = outputs.map(|(first, by)| reach(first, by));
        let head = self.code.len();
        self.code.push(0);
        if outputs.is_some() {
            self.code.extend([0; 2]);
        }
        let mut wires = 0;
        let mut lags = 0u64;
        for (kind, at, by) in circuit.moving(form, by) {
            let (low, high) = reach(at, by);
            // No member of the group changes what a settled wire reads: a
            // derived value from before the group, or a witness bit that
            // is not an output of the group.
            let settled = low >= 0
                && if kind == 0 {
                    high < circuit.bits as i64
                        && written.is_none_or(|written| high < written.0 || low > written.1)
                } else {
                    high < self.frontier() as i64
                };
            if settled && let Ok(by) = i32::try_from(by) {
                self.code.extend([at as u32, by as u32]);
                wires += 1;
                continue;
            }
            // Otherwise it has to read the output of the gate a fixed
            // number of gates before, at most a word back.
            let (first, apart) = outputs.filter(|&(_, apart)| kind == 0 && by == apart)?;
            let behind = first as i64 - at as i64;
            let lag = if apart == 0 { 0 } else { behind / apart };
            // The slots it reads before the run lie between `at` and the
            // first output, so they are witness bits if `at` is.
            if !(1..=WORD as i64).contains(&lag)
                || at >= circuit.bits
                || lag * apart != behind
                || lags >> (lag - 1) & 1 != 0
            {
                return None;
            }
            lags |= 1 << (lag - 1);
        }
        self.code[head] = wires | if form.constant() { FLAG } else { 0 };
        if outputs.is_some() {
            self.code[head + 1] = lags as u32;
            self.code[head + 2] = (lags >> u32::BITS) as u32;
        }
        Some(lags)
    }

    /// Append the derived forms up to `through`.
    fn derive(&mut self, through: usize) -> Result<(), &'static str> {
        let circuit = self.circuit;
        let strides =
            |a: &Affine, b: &Affine| [0, 1].map(|kind| distance(a.bases[kind], b.bases[kind]));
        while self.derived < through {
            let at = self.derived;
            let first = &circuit.derived[at];
            // Consecutive forms over the same wires, each moved by a
            // constant stride from the one before, as the bits of a word
            // are.
            let mut len = 1;
            let mut by = [0; 2];
            if at + 1 < through && circuit.derived[at + 1].span == first.span {
                by = strides(first, &circuit.derived[at + 1]);
                len = 2;
                while at + len < through
                    && circuit.derived[at + len].span == first.span
                    && strides(&circuit.derived[at + len - 1], &circuit.derived[at + len]) == by
                {
                    len += 1;
                }
            }
            let start = self.code.len();
            self.code.extend([DERIVED, len as u32]);
            if len > 1 && self.moving_form(first, by, len, None).is_some() {
                self.derived += len;
                continue;
            }
            // A form of the group reads another: append them one by one.
            self.code.truncate(start);
            for form in &circuit.derived[at..at + len] {
                self.code.extend([DERIVED, 1]);
                self.form(form, false)?;
                self.derived += 1;
            }
        }
        Ok(())
    }

    /// Append the next gate, after the additions and the derived forms
    /// scheduled before it.
    fn single(&mut self) -> Result<(), &'static str> {
        let circuit = self.circuit;
        self.additions();
        let (through, product) = self.scheduled();
        if let Some(through) = through {
            self.derive(through)?;
            self.step += 1;
        }
        let gate = &circuit.gates[self.gate];
        if gate.output as usize >= self.frontier() {
            return Err("binary gate output outside the evaluated bits");
        }
        let flag = if product.is_some() { FLAG } else { 0 };
        self.code.extend([GATES, 1, flag, gate.output, 0]);
        self.form(&gate.linear, true)?;
        if let Some(product) = product {
            let [left, right] = &circuit.product_factors[product];
            self.form(left, true)?;
            self.form(right, true)?;
            self.product += 1;
        }
        self.gate += 1;
        Ok(())
    }

    /// Append the next `count` gates, which form a run, as one group.
    /// Returns `false`, with nothing appended, if the run needs its gates
    /// evaluated one by one.
    fn run(&mut self, count: usize) -> bool {
        let circuit = self.circuit;
        let (through, product) = self.scheduled();
        let stepped = through.is_some();
        let through = through.unwrap_or(self.derived);
        let derived = through - self.derived;
        let gate = &circuit.gates[self.gate];
        let after = &circuit.gates[self.gate + 1];
        let first_output = gate.output as usize;
        let apart = distance(gate.output, after.output);
        let last_output = first_output as i64 + apart * (count as i64 - 1);
        let (Ok(output_stride), Ok(forms)) = (i32::try_from(apart), u32::try_from(derived)) else {
            return false;
        };
        // Every output is a witness bit: the first and the last bound the rest.
        let within = |at: i64| (0..circuit.bits as i64).contains(&at);
        if !within(first_output as i64) || !within(last_output) || forms & FLAG != 0 {
            return false;
        }
        let flag = if product.is_some() { FLAG } else { 0 };
        let start = self.code.len();
        self.code.extend([
            GATES,
            count as u32,
            forms | flag,
            gate.output,
            output_stride as u32,
        ]);
        let outputs = Some((first_output, apart));
        let by = |first: &Affine, second: &Affine| {
            [0, 1].map(|kind| distance(first.bases[kind], second.bases[kind]))
        };
        let second = &circuit.derived[through..through + derived];
        let mut regular = circuit.derived[self.derived..through]
            .iter()
            .zip(second)
            .all(|(first, second)| {
                self.moving_form(first, by(first, second), count, outputs)
                    .is_some()
            });
        // The gate's own forms may only read the output of the gate before.
        let mut own = |first: &Affine, second: &Affine| {
            self.moving_form(first, by(first, second), count, outputs)
                .is_some_and(|lags| lags <= 1)
        };
        regular = regular && own(&gate.linear, &after.linear);
        if let Some(product) = product {
            let [first, second] = [0, 1].map(|i| &circuit.product_factors[product + i]);
            regular = regular && own(&first[0], &second[0]) && own(&first[1], &second[1]);
        }
        if !regular {
            self.code.truncate(start);
            return false;
        }
        // Every gate of a run has a derivation step, or none has, and
        // likewise for a product.
        self.derived += count * derived;
        self.step += if stepped { count } else { 0 };
        self.product += if product.is_some() { count } else { 0 };
        self.gate += count;
        true
    }
}

impl Program {
    /// A program from its operations, which are those that [`Self::new`]
    /// appends for a circuit.
    pub(super) fn of_operations(code: Vec<u32>) -> Self {
        Self(code)
    }

    pub(super) fn new(circuit: &BinaryCircuit) -> Result<Self, &'static str> {
        // A program addresses a witness bit or a derived value in a word.
        circuit
            .bits
            .checked_add(circuit.derived.len())
            .filter(|&capacity| u32::try_from(capacity).is_ok())
            .ok_or("binary witness too large")?;
        if u32::try_from(circuit.additions.len()).is_err() {
            return Err("binary witness too large");
        }
        let mut compiler = Compiler {
            circuit,
            code: Vec::new(),
            gate: 0,
            derived: 0,
            step: 0,
            product: 0,
            addition: 0,
        };
        while compiler.gate < circuit.gates.len() {
            compiler.additions();
            let count = compiler.run_len();
            if count < 2 || !compiler.run(count) {
                for _ in 0..count {
                    compiler.single()?;
                }
            }
        }
        compiler.additions();
        compiler.code.shrink_to_fit();
        Ok(Self(compiler.code))
    }

    /// Evaluate the gates of `circuit`, which the program was made from, as
    /// `BinaryCircuit::evaluate_recording_products` does.
    pub(super) fn evaluate(
        &self,
        circuit: &BinaryCircuit,
        values: &[bool],
        record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if values.len() != circuit.inputs.len() {
            return Err("binary input length mismatch");
        }
        let mut bits = Bits::new(circuit.bits + circuit.derived.len());
        for (&slot, &value) in circuit.inputs.iter().zip(values) {
            bits.set(slot as usize, value);
        }
        self.run(&circuit.additions, circuit.bits, &mut bits, record);
        Ok(bits.unpack(circuit.bits))
    }

    /// Run the program on `bits`: the `slots` witness bits of the circuit it
    /// was made from, with the inputs set, and then room for its derived
    /// values. Every other witness bit and every derived value is written.
    pub(super) fn run(
        &self,
        additions: &[Addition],
        slots: usize,
        bits: &mut Bits,
        mut record: impl FnMut([bool; 2]),
    ) {
        let code = self.0.as_slice();
        // Where the next derived value goes.
        let mut frontier = slots;
        let mut forms = Vec::new();
        let mut words = Vec::new();
        let mut at = 0;
        while at < code.len() {
            let operation = code[at];
            at += 1;
            match operation {
                ADDITION => {
                    additions[code[at] as usize].evaluate_packed(bits, slots);
                    at += 1;
                }
                DERIVED => {
                    let count = code[at] as usize;
                    at += 1;
                    let form = Form::read(code, &mut at, false);
                    for start in (0..count).step_by(WORD) {
                        let len = (count - start).min(WORD);
                        bits.write(frontier + start, len, form.word(bits, start, len));
                    }
                    frontier += count;
                }
                GATES => {
                    let count = code[at] as usize;
                    let derived = (code[at + 1] & !FLAG) as usize;
                    let has_product = code[at + 1] & FLAG != 0;
                    let first_output = code[at + 2] as usize;
                    let output_stride = code[at + 3] as i32 as isize;
                    at += 4;
                    forms.clear();
                    for _ in 0..derived + if has_product { 3 } else { 1 } {
                        forms.push(Form::read(code, &mut at, true));
                    }
                    let (before, own) = forms.split_at(derived);
                    let carried: [bool; 3] =
                        core::array::from_fn(|i| own.get(i).is_some_and(|form| form.lags != 0));
                    // The outputs before the current gate, the most recent
                    // in the top bit. The first gates of the run read the
                    // slots before it in their place: a form with a lag of
                    // three reads the third, second and first slot before.
                    let read = forms.iter().fold(0, |read, form| read | form.lags);
                    let furthest = WORD - read.leading_zeros() as usize;
                    let mut recent = (0..furthest).fold(0u64, |recent, lag| {
                        let behind = output_stride * (lag as isize + 1);
                        let value = bits.get(first_output.wrapping_add_signed(-behind));
                        recent | u64::from(value) << (WORD - 1 - lag)
                    });
                    for start in (0..count).step_by(WORD) {
                        let len = (count - start).min(WORD);
                        // Each form's sum over its settled wires.
                        words.clear();
                        words.extend(before.iter().map(|form| form.word(bits, start, len)));
                        let linear = own[0].word(bits, start, len);
                        // Each output is an affine function of the output
                        // before: `fixed ^ (passed & before)`.
                        let (mut fixed, mut passed) = (linear, all(carried[0]));
                        let mut factors = [0; 2];
                        if has_product {
                            factors = [1, 2].map(|i| own[i].word(bits, start, len));
                            let [left, right] = factors;
                            let [left_carried, right_carried] = [all(carried[1]), all(carried[2])];
                            fixed ^= left & right;
                            passed ^= (left & right_carried)
                                ^ (right & left_carried)
                                ^ (left_carried & right_carried);
                        }
                        passed &= low(len);
                        // Compose the function of every gate with those of
                        // the gates before it, doubling the reach.
                        if passed != 0 {
                            for reach in [1, 2, 4, 8, 16, 32] {
                                fixed ^= passed & (fixed << reach);
                                passed &= passed << reach | low(reach);
                            }
                        }
                        let previous = all(recent >> (WORD - 1) != 0);
                        let outputs = (fixed ^ (passed & previous)) & low(len);
                        // The output of the gate `lag` before each gate.
                        let lagged = |lag: usize| {
                            let within = if lag < WORD { outputs << lag } else { 0 };
                            (within | recent >> (WORD - lag)) & low(len)
                        };
                        if has_product {
                            let previous = lagged(1);
                            let left = factors[0] ^ (previous & all(carried[1]));
                            let right = factors[1] ^ (previous & all(carried[2]));
                            for gate in 0..len {
                                record([left >> gate & 1 != 0, right >> gate & 1 != 0]);
                            }
                        }
                        for (form, word) in before.iter().zip(&mut words) {
                            let mut lags = form.lags;
                            while lags != 0 {
                                *word ^= lagged(lags.trailing_zeros() as usize + 1);
                                lags &= lags - 1;
                            }
                        }
                        if derived == 1 {
                            bits.write(frontier + start, len, words[0]);
                        } else {
                            for gate in 0..len {
                                for (form, word) in words.iter().enumerate() {
                                    let at = frontier + (start + gate) * derived + form;
                                    bits.set(at, word >> gate & 1 != 0);
                                }
                            }
                        }
                        if output_stride == 1 {
                            bits.write(first_output + start, len, outputs);
                        } else {
                            for gate in 0..len {
                                let offset = output_stride * (start + gate) as isize;
                                let at = first_output.wrapping_add_signed(offset);
                                bits.set(at, outputs >> gate & 1 != 0);
                            }
                        }
                        // Only a whole word is followed by another.
                        recent = outputs;
                    }
                    frontier += count * derived;
                }
                _ => unreachable!("a program holds only its own operations"),
            }
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::{BinaryCircuitBuilder, BinaryWire};

    type Word = Vec<BinaryWire>;

    /// A deterministic stream of bits and small numbers.
    struct Stream(u64);

    impl Stream {
        fn next(&mut self, below: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 20) as usize % below
        }
    }

    /// The sum of two words by a carry chain: a run of gates.
    fn add(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word, derive: bool) -> Word {
        let mut carry = BinaryWire::constant(false);
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let sum = a.clone().xor(b).unwrap().xor(&carry).unwrap();
                let left = a.clone().xor(b).unwrap();
                let right = a.clone().xor(&carry).unwrap();
                let sum = if derive { g.derive(sum).unwrap() } else { sum };
                carry = g.assign(a.clone(), Some([left, right])).unwrap();
                sum
            })
            .collect()
    }

    /// A sum bit that reads the carry of two gates before.
    fn add_delayed(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
        let mut carries = [BinaryWire::constant(false), BinaryWire::constant(true)];
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let sum = g.derive(a.clone().xor(&carries[0]).unwrap()).unwrap();
                let left = a.clone().xor(b).unwrap();
                let right = b.clone().xor(&carries[1]).unwrap();
                let carry = g.assign(carries[1].clone(), Some([left, right])).unwrap();
                carries = [carries[1].clone(), carry];
                sum
            })
            .collect()
    }

    /// A carry chain whose factors both read the carry, with two derived
    /// forms before each gate. Returns the sums and the other forms.
    fn add_majority(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> [Word; 2] {
        let mut carry = BinaryWire::constant(false);
        let mut words = [Word::new(), Word::new()];
        for (a, b) in a.iter().zip(b) {
            let left = a.clone().xor(&carry).unwrap();
            let right = b.clone().xor(&carry).unwrap();
            words[0].push(g.derive(left.clone().xor(b).unwrap()).unwrap());
            words[1].push(g.derive(a.clone().xor(b).unwrap()).unwrap());
            carry = g.assign(carry.clone(), Some([left, right])).unwrap();
        }
        words
    }

    /// Derived forms that each read the one before.
    fn prefix(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
        let mut word = vec![g.derive(a[0].clone().xor(&b[0]).unwrap()).unwrap()];
        for (i, bit) in a.iter().enumerate().skip(1) {
            let sum = word[i - 1].clone().xor(bit).unwrap();
            word.push(g.derive(sum).unwrap());
        }
        word
    }

    /// A chain whose gates read the output of two gates before, which a
    /// word cannot solve.
    fn add_far(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word) -> Word {
        let mut carries = [BinaryWire::constant(true), BinaryWire::constant(false)];
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let left = a.clone().xor(&carries[0]).unwrap();
                let right = b.clone().xor(&carries[1]).unwrap();
                let carry = g.assign(a.clone(), Some([left, right])).unwrap();
                carries = [carries[1].clone(), carry.clone()];
                carry
            })
            .collect()
    }

    fn xor(g: &mut BinaryCircuitBuilder, a: &Word, b: &Word, derive: bool) -> Word {
        a.iter()
            .zip(b)
            .map(|(a, b)| {
                let sum = a.clone().xor(b).unwrap();
                if derive { g.derive(sum).unwrap() } else { sum }
            })
            .collect()
    }

    /// A circuit of word operations over `width`-bit words, with its inputs.
    fn circuit(
        mut g: BinaryCircuitBuilder,
        width: usize,
        steps: usize,
        seed: u64,
    ) -> (BinaryCircuit, Vec<bool>) {
        let mut stream = Stream(seed | 1);
        let mut words: Vec<Word> = (0..4)
            .map(|_| (0..width).map(|_| g.input().unwrap()).collect())
            .collect();
        // Random bits seldom carry far: also add ones to a word of ones.
        let inputs = match seed % 4 {
            1 => vec![true; 4 * width],
            3 => (0..4 * width).map(|i| i % (2 * width) <= width).collect(),
            _ => (0..4 * width).map(|_| stream.next(2) == 1).collect(),
        };
        for _ in 0..steps {
            let [a, b, to] = [0; 3].map(|_| stream.next(words.len()));
            let (x, y) = (words[a].clone(), words[b].clone());
            words[to] = match stream.next(12) {
                9 => {
                    let [sum, other] = add_majority(&mut g, &x, &y);
                    words[a] = other;
                    sum
                }
                10 => add_far(&mut g, &x, &y),
                11 => prefix(&mut g, &x, &y),
                0 => add(&mut g, &x, &y, true),
                1 => add(&mut g, &x, &y, false),
                2 => add_delayed(&mut g, &x, &y),
                3 => xor(&mut g, &x, &y, true),
                4 => {
                    // Reads that move down while the outputs move up.
                    let reversed = y.iter().rev().cloned().collect();
                    add(&mut g, &x, &reversed, true)
                }
                5 => {
                    let mut rotated = xor(&mut g, &x, &y, true);
                    rotated.rotate_left(stream.next(width));
                    rotated
                }
                6 => {
                    // Outputs that do not follow one another.
                    let mut sum = add(&mut g, &x, &y, true);
                    for i in (0..width).step_by(3) {
                        sum[i] = g.and(&sum[i], &y[i]).unwrap();
                    }
                    sum
                }
                7 if width == 64 => {
                    let [x, y]: [[BinaryWire; 64]; 2] = [x, y].map(|word| word.try_into().unwrap());
                    g.add_words(&[&x, &y]).unwrap().to_vec()
                }
                _ => xor(&mut g, &x, &y, false),
            };
            if stream.next(4) == 0 {
                g.projection_boundary();
            }
        }
        // Read every word, so that each derived form is scheduled.
        for word in &words {
            for bit in word {
                g.assign(bit.clone(), None).unwrap();
            }
        }
        (g.build().unwrap(), inputs)
    }

    fn check(circuit: &BinaryCircuit, inputs: &[bool]) {
        let tables = circuit.expand();
        let mut pairs = Vec::new();
        let program = Program::new(&tables).unwrap();
        let bits = program.evaluate(&tables, inputs, |pair| pairs.push(pair));
        let mut expected = Vec::new();
        let reference = tables.evaluate_gates(inputs, |pair| expected.push(pair));
        assert_eq!(bits, reference);
        assert_eq!(pairs, expected);

        // A circuit held as blocks has the digest and witness of its tables.
        let digest = |circuit: &BinaryCircuit| {
            let mut hash = blake2s_simd::State::new();
            circuit.absorb(&mut hash);
            hash.finalize()
        };
        assert_eq!(digest(circuit), digest(&tables));
        let (bits, operands) = circuit.evaluate_with_operands(inputs).unwrap();
        assert_eq!(Ok(bits), reference);
        assert_eq!(operands, expected.into_iter().collect());
        if let Some(gates) = circuit.product_gates() {
            assert_eq!(gates, tables.products);
        }
    }

    /// The gates in the groups of more than one, and the derived forms.
    fn grouped(circuit: &BinaryCircuit) -> [usize; 2] {
        let Program(code) = Program::new(&circuit.expand()).unwrap();
        let mut grouped = [0; 2];
        let mut at = 0;
        while at < code.len() {
            let (operation, count) = (code[at], code[at + 1] as usize);
            at += 1;
            match operation {
                ADDITION => at += 1,
                DERIVED => {
                    at += 1;
                    Form::read(&code, &mut at, false);
                    grouped[1] += if count > 1 { count } else { 0 };
                }
                _ => {
                    let forms =
                        (code[at + 1] & !FLAG) + if code[at + 1] & FLAG != 0 { 3 } else { 1 };
                    at += 4;
                    for _ in 0..forms {
                        Form::read(&code, &mut at, true);
                    }
                    grouped[0] += if count > 1 { count } else { 0 };
                }
            }
        }
        grouped
    }

    #[test]
    fn packed_bits_read_and_write_across_words() {
        let mut bits = Bits::new(200);
        let mut expected = [false; 200];
        let mut stream = Stream(7);
        for _ in 0..2000 {
            let len = 1 + stream.next(64);
            let at = stream.next(200 - len + 1);
            let value = (stream.next(1 << 16) as u64) << 48
                | (stream.next(1 << 24) as u64) << 24
                | stream.next(1 << 24) as u64;
            let value = value & low(len);
            bits.write(at, len, value);
            for i in 0..len {
                expected[at + i] = value >> i & 1 != 0;
            }
            let len = 1 + stream.next(64);
            let at = stream.next(200 - len + 1);
            let window = (0..len).fold(0, |word, i| word | u64::from(expected[at + i]) << i);
            assert_eq!(bits.window(at, len), window);
            assert_eq!(
                bits.gather(at + len - 1, -1, len),
                window.reverse_bits() >> (64 - len)
            );
            let at = stream.next(200);
            bits.set(at, !expected[at]);
            expected[at] = !expected[at];
            assert_eq!(bits.get(at), expected[at]);
        }
        assert_eq!(bits.unpack(200), expected);
        assert_eq!(bits.unpack(131), expected[..131]);
    }

    #[test]
    fn programs_agree_with_the_gates_of_word_circuits() {
        let mut gates = [0; 2];
        for seed in 0..40 {
            for width in [1, 2, 3, 7, 32, 63, 64, 65, 130, 200] {
                let mut g = BinaryCircuitBuilder::new();
                if seed % 2 == 0 {
                    g = g.with_constant_folding();
                }
                if seed % 3 == 0 {
                    g = g.with_word_additions(4, 0);
                }
                let (circuit, inputs) = circuit(g, width, 12, seed * 977 + 13);
                check(&circuit, &inputs);
                let grouped = grouped(&circuit);
                gates = [gates[0] + grouped[0], gates[1] + grouped[1]];
            }
        }
        // The circuits have to exercise the groups, not only single gates.
        assert!(gates[0] > 20_000 && gates[1] > 20_000, "{gates:?}");
    }

    #[test]
    fn blocks_are_evaluated_a_word_at_a_time() {
        let mut totals = [0; 4];
        for seed in 0..40 {
            for width in [7, 64, 130] {
                let g = BinaryCircuitBuilder::new().with_word_additions(4, 0);
                let (circuit, inputs) = circuit(g, width, 12, seed * 977 + 13);
                // `check` compares the blocks with the tables. Here every
                // block has a program, so the programs are what it compares.
                check(&circuit, &inputs);
                // A circuit without a boundary keeps its tables.
                let Some(plan) = circuit.projection.as_ref() else {
                    continue;
                };
                let [blocks, programs, adding, tail] = plan.word_blocks(&circuit.additions);
                assert_eq!(programs, blocks);
                totals = [
                    totals[0] + blocks,
                    totals[1] + adding,
                    totals[2] + tail,
                    totals[3] + circuit.additions.len(),
                ];
            }
        }
        // The circuits have to reach a block with a word addition inside, and
        // a derived form that no gate of its block follows.
        let [blocks, adding, tail, additions] = totals;
        assert!(
            blocks > 300 && adding > 20 && tail > 500 && additions > adding,
            "{totals:?}"
        );
    }

    /// The steps of a shape make its program by comparing forms register by
    /// register, up to a length. A block with a longer form takes the
    /// program that the tables of its circuit make, and it evaluates the
    /// block as the gates do.
    #[test]
    fn a_block_with_a_long_form_takes_the_program_of_its_tables() {
        let mut g = BinaryCircuitBuilder::new().with_word_additions(4, 0);
        let [a, b]: [Word; 2] = [(); 2].map(|()| (0..64).map(|_| g.input().unwrap()).collect());
        g.projection_boundary();
        for round in 0..3 {
            let mut long = BinaryWire::constant(round == 1);
            for bit in &a[round..round + 40] {
                long = long.xor(bit).unwrap();
            }
            let long = g.derive(long).unwrap();
            let mut sum = add(&mut g, &a, &b, true);
            sum[round] = g.and(&sum[round], &long).unwrap();
            for bit in &sum {
                g.assign(bit.clone(), None).unwrap();
            }
            g.projection_boundary();
        }
        // A block without a long form, whose steps make its program.
        for bit in add(&mut g, &b, &a, false) {
            g.assign(bit, None).unwrap();
        }
        let circuit = g.build().unwrap();
        let inputs: Vec<bool> = (0..128).map(|i| i % 3 == 0 || i % 7 == 2).collect();
        check(&circuit, &inputs);
        let plan = circuit
            .projection
            .as_ref()
            .expect("a circuit held as blocks");
        let [blocks, programs, ..] = plan.word_blocks(&circuit.additions);
        assert_eq!(programs, blocks);
        let long = plan.blocks_with_a_long_form();
        assert!(long >= 3 && long < blocks, "{long} of {blocks}");
    }

    #[test]
    fn a_block_with_a_temporary_product_keeps_its_steps() {
        // Repeated blocks with a temporary product in each gate, which a
        // circuit keeps as blocks only if they align, and then an adder.
        let mut g = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut output = g.input().unwrap();
        for _ in 0..10 {
            g.projection_boundary();
            for _ in 0..65 {
                let [a, b] = [(); 2].map(|()| g.input().unwrap());
                let carry = g.transient(a.clone(), [output.clone(), b]).unwrap();
                output = g.assign(output, Some([a, carry])).unwrap();
            }
        }
        g.projection_boundary();
        let [a, b]: [Word; 2] = [(); 2].map(|()| (0..64).map(|_| g.input().unwrap()).collect());
        for bit in add(&mut g, &a, &b, true) {
            output = g.assign(bit.xor(&output).unwrap(), None).unwrap();
        }
        let circuit = g.build().unwrap();
        circuit.prepare_evaluation().unwrap();
        let plan = circuit.projection.as_ref().expect("aligned blocks");
        // Only the first input's block and the adder have a program.
        let [blocks, programs, ..] = plan.word_blocks(&circuit.additions);
        assert_eq!((blocks, programs), (12, 2));
        let tables = circuit.expand();
        let mut stream = Stream(41);
        for _ in 0..8 {
            let inputs: Vec<bool> = (0..circuit.input_count())
                .map(|_| stream.next(2) == 1)
                .collect();
            // A build with debug assertions also compares the operands.
            let (bits, _) = circuit.evaluate_with_operands(&inputs).unwrap();
            assert_eq!(Ok(bits), tables.evaluate_gates(&inputs, |_| {}));
        }
    }

    #[test]
    fn a_circuit_with_temporary_products_keeps_no_program() {
        let mut g = BinaryCircuitBuilder::new();
        let [x, y] = [(); 2].map(|()| g.input().unwrap());
        let product = g
            .transient(BinaryWire::constant(false), [x.clone(), y.clone()])
            .unwrap();
        g.assign(product, None).unwrap();
        let circuit = g.build().unwrap();
        assert_eq!(circuit.hidden.len(), 1);
        circuit.prepare_evaluation().unwrap();
        let mut pairs = Vec::new();
        let bits = circuit
            .evaluate_recording_products(&[true, true], |pair| pairs.push(pair))
            .unwrap();
        assert_eq!((bits.last(), pairs), (Some(&true), vec![[true, true]]));
        assert!(circuit.evaluation.get().is_none());
    }

    #[test]
    fn a_form_that_reads_only_a_far_output_reads_every_slot_before_the_run() {
        // The gate `lag` before the first gates of the run is a slot before
        // the run: with a lag of three, the second gate reads the slot two
        // before the first output, which no form reads at a lag of two.
        for lag in [2, 3, 5, 64] {
            for width in [lag + 1, 70, 150] {
                let mut g = BinaryCircuitBuilder::new();
                let [x, y]: [Word; 2] =
                    [(); 2].map(|()| (0..width).map(|_| g.input().unwrap()).collect());
                // The slots just before the first output.
                let mut recent: Word = (0..lag).map(|_| g.input().unwrap()).collect();
                let mut sums = Word::new();
                for (x, y) in x.iter().zip(&y) {
                    sums.push(g.derive(x.clone().xor(&recent[0]).unwrap()).unwrap());
                    recent.push(g.assign(y.clone(), None).unwrap());
                    recent.remove(0);
                }
                for sum in &sums {
                    g.assign(sum.clone(), None).unwrap();
                }
                let circuit = g.build().unwrap();
                assert_eq!(grouped(&circuit)[0], 2 * width);
                for seed in 0..20 {
                    let mut stream = Stream(seed + 1);
                    let mut inputs: Vec<_> =
                        (0..2 * width + lag).map(|_| stream.next(2) == 1).collect();
                    if seed == 0 {
                        // Only the slots before the run are set.
                        inputs[..2 * width].fill(false);
                        inputs[2 * width..].fill(true);
                    }
                    check(&circuit, &inputs);
                    let bits = circuit.evaluate(&inputs).unwrap();
                    for i in 0..width {
                        let before = if i < lag {
                            inputs[2 * width + i]
                        } else {
                            inputs[width + i - lag]
                        };
                        assert_eq!(bits[bits.len() - width + i], inputs[i] ^ before);
                    }
                }
            }
        }
    }

    #[test]
    fn a_carry_chain_is_one_group_and_a_wide_one_spans_words() {
        for width in [5, 64, 300] {
            let mut g = BinaryCircuitBuilder::new();
            let [a, b]: [Word; 2] =
                [(); 2].map(|()| (0..width).map(|_| g.input().unwrap()).collect());
            let sum = add(&mut g, &a, &b, true);
            for bit in &sum {
                g.assign(bit.clone(), None).unwrap();
            }
            let circuit = g.build().unwrap();
            // The first gate has no carry to read, and so is not alike.
            assert!(grouped(&circuit)[0] >= 2 * width - 2);
            for seed in 0..20 {
                let mut stream = Stream(seed + 1);
                let mut inputs: Vec<_> = (0..2 * width).map(|_| stream.next(2) == 1).collect();
                // A carry from the first bit through a number of the others.
                if seed < 10 {
                    let through = if seed < 5 {
                        width
                    } else {
                        1 + stream.next(width)
                    };
                    inputs[..through].fill(true);
                    inputs[width..].fill(false);
                    inputs[width] = true;
                }
                check(&circuit, &inputs);
                let bits = circuit.evaluate(&inputs).unwrap();
                // The sum bits were assigned to the last gates, in order.
                let mut carry = false;
                for i in 0..width {
                    let (x, y) = (inputs[i], inputs[width + i]);
                    assert_eq!(bits[bits.len() - width + i], x ^ y ^ carry);
                    carry = (x & y) | (carry & (x ^ y));
                }
            }
        }
    }
}
