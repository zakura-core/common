//! The binary circuit kept as compressed chunks of its evaluation schedule.
//!
//! Each chunk is an independent zstd frame of steps in evaluation order. A
//! wire is predicted from the same position of the chunk's last step with the
//! same tag (gate, product gate or derivation), shifted by the change in the
//! step's slot and derived-wire counters. Bit slices of one word operation
//! then encode as repeated small residuals, which the frame compresses well.

use crate::circuit::binary_circuit::word_additions::Bit;
#[cfg(feature = "device-key")]
use crate::circuit::binary_circuit::{Affine, BinaryCircuit, Scheduled, Wire};
use alloc::{vec, vec::Vec};

/// Steps per chunk, and wires plus word addition operand bits per chunk. They
/// bound the decoded chunk held during a walk, except that a single larger
/// step forms its own chunk.
#[cfg(feature = "device-key")]
const CHUNK_STEPS: usize = 1024;
#[cfg(feature = "device-key")]
const CHUNK_WIRES: usize = 16 * 1024;
/// Steps with more wires are coded by differences within the step, so the
/// predictor holds at most this many wires per tag.
const PREDICTED_WIRES: usize = 64;
/// Tag bit of a derived wire in a decoded wire list.
pub(crate) const DERIVED: u32 = 1 << 31;

const GATE: u8 = 1;
const PRODUCT_GATE: u8 = 2;
const DERIVATION: u8 = 3;
const ADDITION: u8 = 4;
/// The tags from [`GATE`] to [`DERIVATION`] predict their wires. Additions
/// code their bits against their output instead.
const PREDICTED_TAGS: usize = (DERIVATION - GATE + 1) as usize;

/// A form's constant bit and its range in [`Steps::wires`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct Form {
    pub(crate) constant: bool,
    start: u32,
    len: u32,
}

/// One scheduled step of a decoded chunk.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Step {
    Addition {
        output: u32,
        width: u32,
        carry_width: u32,
        operands: u32,
        start: u32,
    },
    Derived {
        index: u32,
        form: Form,
    },
    Gate {
        index: u32,
        output: u32,
        linear: Form,
        factors: Option<(u32, Form, Form)>,
    },
}

/// The buffers one walk of the schedule reuses for each chunk it decodes.
#[derive(Default)]
struct Scratch {
    steps: Steps,
    raw: Vec<u8>,
    decoder: ruzstd::decoding::FrameDecoder,
}

/// A decoded chunk.
#[derive(Default)]
pub(crate) struct Steps {
    pub(crate) steps: Vec<Step>,
    wires: Vec<u32>,
    bits: Vec<Bit>,
}

impl Steps {
    /// Wires of `form`, with [`DERIVED`] marking derived wires.
    pub(crate) fn wires(&self, form: Form) -> &[u32] {
        &self.wires[form.start as usize..][..form.len as usize]
    }

    fn clear(&mut self) {
        self.steps.clear();
        self.wires.clear();
        self.bits.clear();
    }
}

#[derive(Clone)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct Chunk {
    frame: Vec<u8>,
    raw: u32,
    gate: u32,
    product: u32,
    derived: u32,
    last_output: u32,
}

/// The binary circuit of a device key. See the module documentation.
#[derive(Clone)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct CompactBinary {
    chunks: Vec<Chunk>,
    pub(crate) bits: usize,
    pub(crate) gates: usize,
    pub(crate) products: usize,
    pub(crate) derived: usize,
    inputs: Vec<u32>,
    // Gate index deltas of the product gates, as varints.
    product_gates: Vec<u8>,
    /// The most keys a reverse walk's [`super::LiveMap`] holds at once, which
    /// sizes its table.
    pub(crate) live_peak: usize,
}

impl core::fmt::Debug for CompactBinary {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CompactBinary")
            .field("chunks", &self.chunks.len())
            .field("bytes", &self.heap_bytes())
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "device-key")]
fn varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

#[cfg(feature = "device-key")]
fn zigzag(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

fn unzigzag(value: u64) -> i64 {
    (value >> 1) as i64 ^ -((value & 1) as i64)
}

/// Reads bytes four at a time, since on the device a load from PSRAM costs the same whatever
/// its width.
struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    word: u32,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            at: 0,
            word: 0,
        }
    }

    fn byte(&mut self) -> u8 {
        if self.at.is_multiple_of(4) {
            let mut word = [0; 4];
            match self.bytes.get(self.at..self.at + 4) {
                Some(bytes) => word.copy_from_slice(bytes),
                None => {
                    let tail = &self.bytes[self.at..];
                    word[..tail.len()].copy_from_slice(tail);
                }
            }
            self.word = u32::from_le_bytes(word);
        }
        let byte = (self.word >> (8 * (self.at % 4))) as u8;
        self.at += 1;
        byte
    }

    fn varint(&mut self) -> u64 {
        let mut value = 0;
        let mut shift = 0;
        loop {
            let byte = self.byte();
            value |= u64::from(byte & 0x7f) << shift;
            if byte < 0x80 {
                return value;
            }
            shift += 7;
        }
    }
}

/// The last step of a tag: its slot and derived references, and where its wires start in the
/// chunk's wire list and how many there are.
#[derive(Clone, Copy)]
struct Previous {
    slot: u32,
    derived: u32,
    start: u32,
    len: u32,
}

/// The predictor state shared by the encoder and decoder of one chunk.
#[derive(Default)]
struct Predictor {
    // The last step of each tag, at `tag - GATE`.
    previous: [Option<Previous>; PREDICTED_TAGS],
}

impl Predictor {
    /// Predict wire `i` of a step from `previous`, the last step of its tag, whose wires are in
    /// `chunk`, when that step's wire `i` has the same kind.
    fn predict(
        previous: Option<Previous>,
        chunk: &[u32],
        references: [u32; 2],
        i: usize,
        kind: u32,
    ) -> Option<i64> {
        let previous = previous.filter(|previous| i < previous.len as usize)?;
        let wire = chunk[previous.start as usize + i];
        (wire & DERIVED == kind).then(|| {
            let shift = if kind == 0 {
                i64::from(references[0]) - i64::from(previous.slot)
            } else {
                i64::from(references[1]) - i64::from(previous.derived)
            };
            i64::from(wire & !DERIVED) + shift
        })
    }

    /// Record the `len` wires at `start` of the chunk's wire list as the last step of `tag`.
    fn remember(&mut self, tag: u8, references: [u32; 2], start: usize, len: usize) {
        let previous = Previous {
            slot: references[0],
            derived: references[1],
            start: start as u32,
            len: len as u32,
        };
        self.previous[usize::from(tag - GATE)] = Some(previous);
    }

    /// Encode the wires of `chunk` from `start`, the step just added to the chunk's wire list.
    #[cfg(feature = "device-key")]
    fn encode(
        &mut self,
        out: &mut Vec<u8>,
        tag: u8,
        references: [u32; 2],
        chunk: &[u32],
        start: usize,
    ) {
        let wires = &chunk[start..];
        if wires.len() > PREDICTED_WIRES {
            let mut previous = references.map(i64::from);
            for &wire in wires {
                let kind = usize::from(wire & DERIVED != 0);
                let value = i64::from(wire & !DERIVED);
                varint(out, zigzag(value - previous[kind]) << 1 | kind as u64);
                previous[kind] = value;
            }
            return;
        }
        let previous = self.previous[usize::from(tag - GATE)];
        for (i, &wire) in wires.iter().enumerate() {
            let kind = wire & DERIVED;
            let kind_bit = u64::from(kind != 0) << 1;
            let value = i64::from(wire & !DERIVED);
            let code = match Self::predict(previous, chunk, references, i, kind) {
                Some(predicted) => zigzag(value - predicted) << 2 | kind_bit,
                None => {
                    let base = references[usize::from(kind != 0)];
                    zigzag(i64::from(base) - value) << 2 | kind_bit | 1
                }
            };
            varint(out, code);
        }
        self.remember(tag, references, start, wires.len());
    }

    /// Decode a step of `len` wires onto the chunk's wire list `wires`.
    fn decode(
        &mut self,
        reader: &mut Reader<'_>,
        tag: u8,
        references: [u32; 2],
        len: usize,
        wires: &mut Vec<u32>,
    ) {
        if len > PREDICTED_WIRES {
            let mut previous = references.map(i64::from);
            for _ in 0..len {
                let code = reader.varint();
                let kind = (code & 1) as usize;
                previous[kind] += unzigzag(code >> 1);
                wires.push(previous[kind] as u32 | if kind == 1 { DERIVED } else { 0 });
            }
            return;
        }
        let start = wires.len();
        let previous = self.previous[usize::from(tag - GATE)];
        for i in 0..len {
            let code = reader.varint();
            let kind = if code & 2 != 0 { DERIVED } else { 0 };
            let residual = unzigzag(code >> 2);
            let value = if code & 1 == 0 {
                Self::predict(previous, wires, references, i, kind)
                    .expect("encoded against a previous step")
                    + residual
            } else {
                i64::from(references[usize::from(kind != 0)]) - residual
            };
            wires.push(value as u32 | kind);
        }
        self.remember(tag, references, start, len);
    }
}

#[cfg(feature = "device-key")]
#[derive(Default)]
struct Encoder {
    chunks: Vec<Chunk>,
    out: Vec<u8>,
    predictor: Predictor,
    steps: usize,
    // The chunk's wire list, which the predictor refers to.
    wires: Vec<u32>,
    // Operand bits of the chunk's word additions, which a walk decodes beside
    // the wires.
    bits: usize,
    gate: u32,
    product: u32,
    derived: u32,
    last_output: u32,
    start: (u32, u32, u32, u32),
}

#[cfg(feature = "device-key")]
impl Encoder {
    fn flush(&mut self) {
        let mut frame = zstd::bulk::compress(&self.out, 19).expect("zstd compression");
        frame.shrink_to_fit();
        let (gate, product, derived, last_output) = self.start;
        self.chunks.push(Chunk {
            frame,
            raw: self.out.len() as u32,
            gate,
            product,
            derived,
            last_output,
        });
        self.out.clear();
        self.predictor = Predictor::default();
        self.steps = 0;
        self.wires.clear();
        self.bits = 0;
        self.start = (self.gate, self.product, self.derived, self.last_output);
    }

    fn forms(circuit: &BinaryCircuit, forms: &[&Affine], wires: &mut Vec<u32>, out: &mut Vec<u8>) {
        for form in forms {
            let start = wires.len();
            circuit.fold_wires(form, (), |(), wire| {
                wires.push(match wire {
                    Wire::Witness(slot) => slot,
                    Wire::Derived(index) => index | DERIVED,
                })
            });
            let header = ((wires.len() - start) as u32) << 1 | u32::from(form.constant());
            varint(out, u64::from(header));
        }
    }

    fn step(&mut self, circuit: &BinaryCircuit, step: Scheduled<'_>) {
        // The wires or operand bits the step adds to the decoded chunk.
        let (wires, bits) = match &step {
            Scheduled::Addition(addition) => (0, addition.inputs().count() * addition.width),
            Scheduled::Derived { affine, .. } => (circuit.wires(affine).len(), 0),
            Scheduled::Gate { gate, factors, .. } => (
                circuit.wires(&gate.linear).len()
                    + factors.map_or(0, |(_, [l, r])| {
                        circuit.wires(l).len() + circuit.wires(r).len()
                    }),
                0,
            ),
        };
        let held = self.wires.len() + self.bits;
        if self.steps == CHUNK_STEPS || (self.steps > 0 && held + wires + bits > CHUNK_WIRES) {
            self.flush();
        }
        self.steps += 1;
        self.bits += bits;
        let start = self.wires.len();
        match step {
            Scheduled::Addition(addition) => {
                self.out.push(ADDITION);
                varint(
                    &mut self.out,
                    zigzag(i64::from(addition.output) - i64::from(self.last_output)),
                );
                varint(&mut self.out, addition.width as u64);
                varint(&mut self.out, addition.carry_width as u64);
                varint(&mut self.out, addition.inputs().count() as u64);
                for input in addition.inputs() {
                    for bit in input {
                        match *bit {
                            Bit::Constant(value) => varint(&mut self.out, u64::from(value)),
                            Bit::Witness { slot, inverted } => {
                                let delta = zigzag(i64::from(addition.output) - i64::from(slot));
                                varint(&mut self.out, 2 + (delta << 1 | u64::from(inverted)))
                            }
                        }
                    }
                }
                self.last_output =
                    addition.output + (addition.width + addition.carry_width) as u32 - 1;
            }
            Scheduled::Derived { index, affine } => {
                assert_eq!(index as u32, self.derived);
                self.out.push(DERIVATION);
                Self::forms(circuit, &[affine], &mut self.wires, &mut self.out);
                let references = [self.last_output, self.derived];
                self.predictor
                    .encode(&mut self.out, DERIVATION, references, &self.wires, start);
                self.derived += 1;
            }
            Scheduled::Gate {
                index,
                gate,
                factors,
            } => {
                assert_eq!(index as u32, self.gate);
                let tag = if factors.is_some() {
                    PRODUCT_GATE
                } else {
                    GATE
                };
                self.out.push(tag);
                varint(
                    &mut self.out,
                    zigzag(i64::from(gate.output) - i64::from(self.last_output)),
                );
                let mut forms = vec![&gate.linear];
                if let Some((_, [left, right])) = factors {
                    forms.extend([left, right]);
                }
                Self::forms(circuit, &forms, &mut self.wires, &mut self.out);
                let references = [gate.output, self.derived];
                self.predictor
                    .encode(&mut self.out, tag, references, &self.wires, start);
                self.last_output = gate.output;
                self.gate += 1;
                self.product += u32::from(factors.is_some());
            }
        }
    }
}

impl CompactBinary {
    /// Compress the schedule of `circuit`.
    #[cfg(feature = "device-key")]
    pub(crate) fn new(circuit: &BinaryCircuit) -> Self {
        let mut encoder = Encoder::default();
        let mut product_gates = Vec::new();
        let mut last_product_gate = 0;
        circuit.walk_forward(|step| {
            if let Scheduled::Gate {
                index,
                factors: Some(_),
                ..
            } = step
            {
                varint(&mut product_gates, (index - last_product_gate) as u64);
                last_product_gate = index;
            }
            encoder.step(circuit, step);
        });
        encoder.flush();
        product_gates.shrink_to_fit();
        let mut compact = Self {
            chunks: encoder.chunks,
            bits: circuit.bits,
            gates: encoder.gate as usize,
            products: encoder.product as usize,
            derived: encoder.derived as usize,
            inputs: circuit.inputs.clone(),
            product_gates,
            live_peak: 0,
        };
        // Replay the takes and adds of the projection's reverse walk on the
        // keys alone. The walk adds a derived wire's form only when the wire
        // has a weight, so adding it whenever the wire is live bounds the peak.
        let mut live = std::collections::HashSet::<u32>::new();
        let mut peak = 0;
        let walked = compact.for_each_backward(|steps, step| {
            match step {
                Step::Gate {
                    output,
                    linear,
                    factors,
                    ..
                } => {
                    live.remove(&output);
                    live.extend(steps.wires(linear));
                    if let Some((_, left, right)) = factors {
                        live.extend(steps.wires(left).iter().chain(steps.wires(right)));
                    }
                }
                Step::Derived { index, form } => {
                    if live.remove(&(index | DERIVED)) {
                        live.extend(steps.wires(form));
                    }
                }
                Step::Addition {
                    output,
                    width,
                    carry_width,
                    ..
                } => {
                    for slot in output..output + width + carry_width {
                        live.remove(&slot);
                    }
                }
            }
            peak = peak.max(live.len());
        });
        walked.expect("the schedule's own frames decode");
        compact.live_peak = peak;
        compact
    }

    /// Bytes held on the heap.
    pub(crate) fn heap_bytes(&self) -> usize {
        self.chunks
            .iter()
            .map(|c| c.frame.capacity())
            .sum::<usize>()
            + self.chunks.capacity() * size_of::<Chunk>()
            + self.inputs.capacity() * 4
            + self.product_gates.capacity()
    }

    /// Moves the schedule's zstd frames out, as the frame count, each frame's
    /// length and the frames, all lengths little-endian `u32`, leaving the
    /// chunks without frames. See [`super::DeviceKey::into_bytes_and_frames`].
    #[cfg(feature = "device-key")]
    pub(crate) fn take_frames(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(
            &u32::try_from(self.chunks.len())
                .expect("chunk count fits u32")
                .to_le_bytes(),
        );
        for chunk in &self.chunks {
            out.extend_from_slice(
                &u32::try_from(chunk.frame.len())
                    .expect("frame fits u32")
                    .to_le_bytes(),
            );
        }
        for chunk in &mut self.chunks {
            out.extend_from_slice(&core::mem::take(&mut chunk.frame));
        }
        out
    }

    /// Gate indices of the product gates, in order.
    pub(crate) fn product_gates(&self) -> impl Iterator<Item = usize> + '_ {
        let mut reader = Reader::new(&self.product_gates);
        let mut gate = 0;
        (0..self.products).map(move |_| {
            gate += reader.varint() as usize;
            gate
        })
    }

    /// Decodes chunk `index` into `scratch`. Fails when the chunk's frame was
    /// moved out of the key and doesn't come back as it was: nothing lends
    /// it, or what the device lends doesn't decode to the chunk's length.
    /// Another frame of that length is not caught, which is why a device
    /// authenticates its frames.
    fn decode(&self, index: usize, scratch: &mut Scratch) -> Result<(), &'static str> {
        let chunk = &self.chunks[index];
        let len = chunk.raw as usize;
        // Decoding overwrites the buffer, so it is zeroed only when it grows.
        if scratch.raw.len() < len {
            scratch.raw.resize(len, 0);
        }
        let mut decode = |frame: &[u8]| {
            scratch
                .decoder
                .decode_all(frame, &mut scratch.raw[..len])
                .ok()
        };
        // A device may keep the frames apart from the key, so they can
        // leave memory while the prover isn't walking the schedule.
        #[cfg(feature = "device-prover")]
        let written = match super::device() {
            Some(device) if chunk.frame.is_empty() => {
                let mut written = None;
                (device.schedule_frame)(index, &mut |frame| written = decode(frame));
                written
            }
            _ => decode(&chunk.frame),
        };
        #[cfg(not(feature = "device-prover"))]
        let written = decode(&chunk.frame);
        if written != Some(len) {
            return Err(if chunk.frame.is_empty() {
                "a schedule frame moved out of the key was not lent back as it was"
            } else {
                "a schedule frame of the key does not decode"
            });
        }
        let raw = &scratch.raw[..len];
        let steps = &mut scratch.steps;
        steps.clear();
        let mut reader = Reader::new(raw);
        let mut predictor = Predictor::default();
        let (mut gate, mut product, mut derived, mut last_output) =
            (chunk.gate, chunk.product, chunk.derived, chunk.last_output);
        let forms = |reader: &mut Reader<'_>, count: usize| {
            let mut headers = [(false, 0u32); 3];
            for header in &mut headers[..count] {
                let value = reader.varint() as u32;
                *header = (value & 1 != 0, value >> 1);
            }
            headers
        };
        while reader.at < raw.len() {
            match reader.byte() {
                ADDITION => {
                    let output = (i64::from(last_output) + unzigzag(reader.varint())) as u32;
                    let width = reader.varint() as u32;
                    let carry_width = reader.varint() as u32;
                    let operands = reader.varint() as u32;
                    let start = steps.bits.len() as u32;
                    for _ in 0..width * operands {
                        let value = reader.varint();
                        steps.bits.push(if value < 2 {
                            Bit::Constant(value == 1)
                        } else {
                            Bit::Witness {
                                slot: (i64::from(output) - unzigzag((value - 2) >> 1)) as u32,
                                inverted: (value - 2) & 1 != 0,
                            }
                        });
                    }
                    steps.steps.push(Step::Addition {
                        output,
                        width,
                        carry_width,
                        operands,
                        start,
                    });
                    last_output = output + width + carry_width - 1;
                }
                DERIVATION => {
                    let [(constant, len), ..] = forms(&mut reader, 1);
                    let start = steps.wires.len() as u32;
                    predictor.decode(
                        &mut reader,
                        DERIVATION,
                        [last_output, derived],
                        len as usize,
                        &mut steps.wires,
                    );
                    steps.steps.push(Step::Derived {
                        index: derived,
                        form: Form {
                            constant,
                            start,
                            len,
                        },
                    });
                    derived += 1;
                }
                tag @ (GATE | PRODUCT_GATE) => {
                    let output = (i64::from(last_output) + unzigzag(reader.varint())) as u32;
                    let count = if tag == PRODUCT_GATE { 3 } else { 1 };
                    let headers = forms(&mut reader, count);
                    let total: u32 = headers[..count].iter().map(|&(_, len)| len).sum();
                    let mut start = steps.wires.len() as u32;
                    predictor.decode(
                        &mut reader,
                        tag,
                        [output, derived],
                        total as usize,
                        &mut steps.wires,
                    );
                    let mut form = |(constant, len): (bool, u32)| {
                        let form = Form {
                            constant,
                            start,
                            len,
                        };
                        start += len;
                        form
                    };
                    let linear = form(headers[0]);
                    let factors = (tag == PRODUCT_GATE).then(|| {
                        let left = form(headers[1]);
                        let right = form(headers[2]);
                        product += 1;
                        (product - 1, left, right)
                    });
                    steps.steps.push(Step::Gate {
                        index: gate,
                        output,
                        linear,
                        factors,
                    });
                    last_output = output;
                    gate += 1;
                }
                tag => unreachable!("unknown step tag {tag}"),
            }
        }
        Ok(())
    }

    /// Visit every step in evaluation order. Fails at the first chunk whose
    /// frame doesn't come back, after visiting the chunks before it.
    pub(crate) fn for_each_forward(
        &self,
        mut visit: impl FnMut(&Steps, Step),
    ) -> Result<(), &'static str> {
        let mut scratch = Scratch::default();
        for chunk in 0..self.chunks.len() {
            self.decode(chunk, &mut scratch)?;
            for &step in &scratch.steps.steps {
                visit(&scratch.steps, step);
            }
        }
        Ok(())
    }

    /// Visit every step in reverse evaluation order. Fails as
    /// [`Self::for_each_forward`] does.
    pub(crate) fn for_each_backward(
        &self,
        mut visit: impl FnMut(&Steps, Step),
    ) -> Result<(), &'static str> {
        let mut scratch = Scratch::default();
        for chunk in (0..self.chunks.len()).rev() {
            self.decode(chunk, &mut scratch)?;
            for &step in scratch.steps.steps.iter().rev() {
                visit(&scratch.steps, step);
            }
        }
        Ok(())
    }

    /// `BinaryCircuit::evaluate_recording_products` from the compressed schedule.
    pub(crate) fn evaluate_recording_products(
        &self,
        values: &[bool],
        mut record: impl FnMut([bool; 2]),
    ) -> Result<Vec<bool>, &'static str> {
        if values.len() != self.inputs.len() {
            return Err("binary input length mismatch");
        }
        let mut bits = vec![false; self.bits];
        let mut derived = vec![false; self.derived];
        for (&slot, &value) in self.inputs.iter().zip(values) {
            bits[slot as usize] = value;
        }
        let read = |bits: &[bool], derived: &[bool], wire: u32| {
            if wire & DERIVED != 0 {
                derived[(wire & !DERIVED) as usize]
            } else {
                bits[wire as usize]
            }
        };
        let evaluate = |steps: &Steps, form: Form, bits: &[bool], derived: &[bool]| {
            steps
                .wires(form)
                .iter()
                .fold(form.constant, |sum, &wire| sum ^ read(bits, derived, wire))
        };
        self.for_each_forward(|steps, step| match step {
            Step::Addition {
                output,
                width,
                carry_width,
                operands,
                start,
            } => {
                let width = width as usize;
                let inputs = &steps.bits[start as usize..][..width * operands as usize];
                let total = inputs.chunks_exact(width).fold(0u128, |total, input| {
                    let word = input.iter().enumerate().fold(0u64, |word, (i, bit)| {
                        let value = match *bit {
                            Bit::Constant(value) => value,
                            Bit::Witness { slot, inverted } => bits[slot as usize] ^ inverted,
                        };
                        word | (u64::from(value) << i)
                    });
                    total + u128::from(word)
                });
                for i in 0..width + carry_width as usize {
                    bits[output as usize + i] = (total >> i) & 1 != 0;
                }
            }
            Step::Derived { index, form } => {
                derived[index as usize] = evaluate(steps, form, &bits, &derived);
            }
            Step::Gate {
                output,
                linear,
                factors,
                ..
            } => {
                let product = factors.is_some_and(|(_, left, right)| {
                    let a = evaluate(steps, left, &bits, &derived);
                    let b = evaluate(steps, right, &bits, &derived);
                    record([a, b]);
                    a & b
                });
                bits[output as usize] = evaluate(steps, linear, &bits, &derived) ^ product;
            }
        })?;
        Ok(bits)
    }

    /// Bit-packed variant of [`Self::evaluate_recording_products`] using `Vec<u64>`
    /// for both witness slots and derived wires (8x less RAM on devices).
    pub(crate) fn evaluate_packed_recording_products(
        &self,
        values: &[bool],
        mut record: impl FnMut([bool; 2]),
    ) -> Result<Vec<u64>, &'static str> {
        if values.len() != self.inputs.len() {
            return Err("binary input length mismatch");
        }
        let mut bits = vec![0u64; self.bits.div_ceil(64)];
        let mut derived = vec![0u64; self.derived.div_ceil(64)];
        #[inline]
        fn get_bit(words: &[u64], idx: usize) -> bool {
            (words[idx / 64] >> (idx % 64)) & 1 != 0
        }
        #[inline]
        fn set_bit(words: &mut [u64], idx: usize, val: bool) {
            let word = &mut words[idx / 64];
            let mask = 1u64 << (idx % 64);
            if val {
                *word |= mask;
            } else {
                *word &= !mask;
            }
        }
        for (&slot, &value) in self.inputs.iter().zip(values) {
            if value {
                set_bit(&mut bits, slot as usize, true);
            }
        }
        let read = |bits: &[u64], derived: &[u64], wire: u32| {
            if wire & DERIVED != 0 {
                get_bit(derived, (wire & !DERIVED) as usize)
            } else {
                get_bit(bits, wire as usize)
            }
        };
        let evaluate = |steps: &Steps, form: Form, bits: &[u64], derived: &[u64]| {
            steps
                .wires(form)
                .iter()
                .fold(form.constant, |sum, &wire| sum ^ read(bits, derived, wire))
        };
        self.for_each_forward(|steps, step| match step {
            Step::Addition {
                output,
                width,
                carry_width,
                operands,
                start,
            } => {
                let width = width as usize;
                let inputs = &steps.bits[start as usize..][..width * operands as usize];
                let total = inputs.chunks_exact(width).fold(0u128, |total, input| {
                    let word = input.iter().enumerate().fold(0u64, |word, (i, bit)| {
                        let value = match *bit {
                            Bit::Constant(value) => value,
                            Bit::Witness { slot, inverted } => {
                                get_bit(&bits, slot as usize) ^ inverted
                            }
                        };
                        word | (u64::from(value) << i)
                    });
                    total + u128::from(word)
                });
                for i in 0..width + carry_width as usize {
                    set_bit(&mut bits, output as usize + i, (total >> i) & 1 != 0);
                }
            }
            Step::Derived { index, form } => {
                let val = evaluate(steps, form, &bits, &derived);
                set_bit(&mut derived, index as usize, val);
            }
            Step::Gate {
                output,
                linear,
                factors,
                ..
            } => {
                let product = factors.is_some_and(|(_, left, right)| {
                    let a = evaluate(steps, left, &bits, &derived);
                    let b = evaluate(steps, right, &bits, &derived);
                    record([a, b]);
                    a & b
                });
                let val = evaluate(steps, linear, &bits, &derived) ^ product;
                set_bit(&mut bits, output as usize, val);
            }
        })?;
        Ok(bits)
    }
}

#[cfg(all(test, feature = "device-key"))]
pub(crate) mod tests {
    use super::{CHUNK_STEPS, CHUNK_WIRES, CompactBinary, PREDICTED_WIRES, Scratch, Step};
    use crate::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire};

    /// Bits per word of the additions [`schedule`] makes, and their operands.
    const WORD: usize = u64::BITS as usize;
    const OPERANDS: usize = 3;

    /// One [`schedule`]: its gates, the wires in each of a gate's forms, the
    /// gates between two additions (zero for none) and the additions that
    /// follow the last gate.
    pub(crate) type Shape = (usize, usize, usize, usize);

    /// Schedules with more than [`CHUNK_STEPS`] steps of few wires, with more
    /// wires in a step than the predictor holds, with enough wires to close
    /// chunks before `CHUNK_STEPS`, with additions between gates and with
    /// enough additions on their own to close chunks on their operand bits.
    pub(crate) const SHAPES: [Shape; 5] = [
        (600, 3, 0, 0),
        (60, 100, 0, 0),
        (150, 100, 0, 0),
        (300, 3, 5, 0),
        (8, 3, 0, 200),
    ];

    /// XOR `count` wires of `pool`, every `stride`-th from `start`, and a
    /// constant.
    fn xor_many(
        builder: &BinaryCircuitBuilder,
        pool: &[BinaryWire],
        start: usize,
        count: usize,
        stride: usize,
    ) -> BinaryWire {
        (0..count).fold(BinaryWire::constant(start % 2 == 1), |form, i| {
            builder
                .xor(&form, &pool[(start + i * stride) % pool.len()])
                .unwrap()
        })
    }

    /// A word of `pool`'s slots from `start`.
    fn word(pool: &[BinaryWire], start: usize) -> [BinaryWire; WORD] {
        std::array::from_fn(|bit| pool[(start + bit) % pool.len()].clone())
    }

    /// A builder with `inputs` input bits and a schedule of `shape` over
    /// them. Each gate's affine part and factors XOR earlier slots, and its
    /// left factor is a derived wire. Returns the builder and its slots so
    /// far: the inputs, then each gate's and addition's outputs.
    pub(crate) fn schedule(
        inputs: usize,
        (gates, width, add_every, additions): Shape,
    ) -> (BinaryCircuitBuilder, Vec<BinaryWire>) {
        let mut builder = BinaryCircuitBuilder::new();
        let mut pool: Vec<_> = (0..inputs).map(|_| builder.input().unwrap()).collect();
        for gate in 0..gates {
            if add_every != 0 && gate % add_every == add_every - 1 {
                let (a, b, c) = (word(&pool, gate), word(&pool, 3 * gate), word(&pool, 0));
                pool.extend(builder.add_words(&[&a, &b, &c]).unwrap());
            }
            let affine = xor_many(&builder, &pool, gate, width, 1);
            let left = xor_many(&builder, &pool, 2 * gate + 1, width + 3, 2);
            let left = builder.derive(left).unwrap();
            let right = xor_many(&builder, &pool, 5 * gate + 2, width / 2 + 1, 3);
            pool.push(builder.assign(affine, Some([left, right])).unwrap());
        }
        // Each addition takes the one before it, so no gate comes between.
        let (a, b) = (word(&pool, 0), word(&pool, WORD));
        let mut sum = word(&pool, 2 * WORD);
        for _ in 0..additions {
            sum = builder.add_words(&[&sum, &a, &b]).unwrap();
            pool.extend(sum.iter().cloned());
        }
        (builder, pool)
    }

    /// The circuit of `shape` over as many inputs as its additions read.
    fn circuit(shape: Shape) -> BinaryCircuit {
        schedule(OPERANDS * WORD, shape).0.build().unwrap()
    }

    // A decoded chunk holds at most `CHUNK_STEPS` steps, and at most
    // `CHUNK_WIRES` wires and addition operand bits unless it is one step.
    // The shapes close chunks on each of the three.
    #[test]
    fn chunks_keep_their_bounds() {
        let mut closed_on = [false; 3];
        for shape in SHAPES {
            let compact = CompactBinary::new(&circuit(shape));
            let mut scratch = Scratch::default();
            let mut wide_steps = false;
            for chunk in 0..compact.chunks.len() {
                compact.decode(chunk, &mut scratch).unwrap();
                let steps = &scratch.steps;
                let held = steps.wires.len() + steps.bits.len();
                assert!(steps.steps.len() <= CHUNK_STEPS, "{shape:?}");
                assert!(steps.steps.len() == 1 || held <= CHUNK_WIRES, "{shape:?}");
                wide_steps |= steps.steps.iter().any(|step| match *step {
                    Step::Gate {
                        linear, factors, ..
                    } => {
                        let factors = factors.map_or(0, |(_, left, right)| left.len + right.len);
                        (linear.len + factors) as usize > PREDICTED_WIRES
                    }
                    Step::Derived { form, .. } => form.len as usize > PREDICTED_WIRES,
                    Step::Addition { .. } => false,
                });
                // A chunk that isn't the last closed on one of its bounds.
                if chunk + 1 < compact.chunks.len() {
                    let full = steps.steps.len() == CHUNK_STEPS;
                    closed_on[0] |= full;
                    closed_on[1] |= !full && !steps.wires.is_empty();
                    closed_on[2] |= !full && steps.wires.is_empty();
                }
            }
            assert_eq!(wide_steps, shape.1 >= PREDICTED_WIRES, "{shape:?}");
        }
        assert_eq!(closed_on, [true; 3]);
    }

    // A compacted schedule evaluates to the bits and product operands of the
    // circuit it compacts, and keeps its product gates.
    #[test]
    fn compacted_schedules_evaluate_as_their_circuits() {
        for shape in SHAPES {
            let circuit = circuit(shape);
            let compact = CompactBinary::new(&circuit);
            let inputs: Vec<_> = (0..circuit.input_count())
                .map(|i| (i * i + i / 3) % 5 < 2)
                .collect();
            let mut expected_operands = Vec::new();
            let expected = circuit
                .evaluate_recording_products(&inputs, |pair| expected_operands.push(pair))
                .unwrap();
            let mut operands = Vec::new();
            let bits = compact
                .evaluate_recording_products(&inputs, |pair| operands.push(pair))
                .unwrap();
            assert_eq!(bits, expected, "{shape:?}");
            assert_eq!(operands, expected_operands, "{shape:?}");
            assert!(
                compact
                    .product_gates()
                    .eq(circuit.products.iter().map(|&gate| gate as usize)),
                "{shape:?}"
            );
            assert_eq!(
                compact.evaluate_recording_products(&inputs[1..], |_| ()),
                Err("binary input length mismatch")
            );
            let mut packed_operands = Vec::new();
            let packed = compact
                .evaluate_packed_recording_products(&inputs, |pair| packed_operands.push(pair))
                .unwrap();
            assert_eq!(packed_operands, expected_operands, "{shape:?}");
            let unpacked: Vec<bool> = (0..compact.bits)
                .map(|i| (packed[i / 64] >> (i % 64)) & 1 != 0)
                .collect();
            assert_eq!(unpacked, expected, "{shape:?}");
        }
    }
}
