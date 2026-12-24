//! BLAKE2 with alternating temporary carries for the Hinoki binary circuit.
//!
//! The digest is the same as for the ordinary layout. The circuit key changes.
//! Inputs are least-significant bit first within each byte. Use a single builder
//! for the prefix and all suffixes, and discard the builder on error.

use super::{
    BLOCK_WORDS, COUNTER_WORD, CompressionLayout, DIGEST_WORDS, State, Word, compress,
    constant_word, hash_blocks, initial_state, initial_state_s,
};
use hinoki::{BinaryCircuitBuilder, BinaryWire};

#[derive(Clone, Copy)]
pub(super) enum Block {
    Full,
    Dense,
    Terminal {
        minimum_words: usize,
        output_bits: usize,
        fixed_zero_byte: fn(usize) -> bool,
    },
}

impl Block {
    pub(super) fn prepare<const W: usize>(
        self,
        circuit: &mut BinaryCircuitBuilder,
        block: &mut [Word<W>; BLOCK_WORDS],
        state: &mut [Word<W>; BLOCK_WORDS],
        h: &mut State<W>,
        input_bits: usize,
    ) -> Result<usize, &'static str> {
        circuit.projection_boundary();
        // Use the same width for repeated inputs. Only whole words beyond
        // the actual message can be omitted from the mixing step.
        let minimum = match self {
            Self::Terminal { minimum_words, .. } => minimum_words,
            Self::Full | Self::Dense if W == 32 => BLOCK_WORDS - 1,
            Self::Full | Self::Dense => BLOCK_WORDS,
        };
        let words = input_bits.div_ceil(W).max(minimum);
        for (i, bit) in block[..words].iter_mut().flatten().enumerate() {
            if let Self::Terminal {
                fixed_zero_byte, ..
            } = self
                && fixed_zero_byte(i / 8)
                && bit.constant_value() == Some(false)
            {
                continue;
            }
            if matches!(self, Self::Dense) || circuit.wire_index(bit).is_err() {
                *bit = circuit.assign(core::mem::take(bit), None)?;
            }
        }
        // The dense layout assigns the entire counter and flag words.
        let counter_bits = if matches!(self, Self::Dense) { W } else { 16 };
        for (i, word) in [(COUNTER_WORD, counter_bits), (6, W)] {
            if i == 6 && matches!(self, Self::Terminal { .. }) {
                continue;
            }
            for bit in &mut state[DIGEST_WORDS + i][..word] {
                *bit = circuit.assign(core::mem::take(bit), None)?;
            }
        }
        for (word, input) in h.iter_mut().zip(state) {
            for bit in &mut *word {
                if circuit.wire_index(bit).is_err() {
                    *bit = circuit.assign(core::mem::take(bit), None)?;
                }
            }
            *input = word.clone();
        }
        circuit.projection_boundary();
        Ok(words)
    }

    pub(super) fn commit<const W: usize>(
        self,
        circuit: &mut BinaryCircuitBuilder,
        index: usize,
        mut word: Word<W>,
    ) -> Result<Word<W>, &'static str> {
        let take = match self {
            Self::Full | Self::Dense => W,
            Self::Terminal { output_bits, .. } => output_bits.saturating_sub(index * W),
        };
        for bit in word.iter_mut().take(take) {
            *bit = circuit.assign(core::mem::take(bit), None)?;
        }
        Ok(word)
    }
}

/// How to allocate inputs for repeated BLAKE2 blocks.
#[derive(Debug, Clone, Copy)]
pub enum Assignment {
    /// Reuse direct wires, with optional shorter terminal blocks.
    Reuse,
    /// Assign every input and keep every digest bit for layout comparisons.
    Dense,
}

impl Assignment {
    fn layout(self) -> CompressionLayout {
        CompressionLayout::Temporary(match self {
            Self::Dense => Block::Dense,
            Self::Reuse => Block::Full,
        })
    }

    /// Hash a byte-aligned message with personalized BLAKE2b-512.
    /// Returns an error for partial bytes, foreign wires or a full builder.
    pub fn hash(
        self,
        circuit: &mut BinaryCircuitBuilder,
        personalization: &[u8; 16],
        message: &[BinaryWire],
    ) -> Result<Vec<BinaryWire>, &'static str> {
        let h = initial_state(personalization, super::super::FULL_DIGEST_BYTES)
            .map(constant_word::<64>);
        Ok(hash_blocks(circuit, h, 0, message, self.layout())?
            .into_iter()
            .flatten()
            .collect())
    }

    /// Hash a byte-aligned message with personalized BLAKE2s-256.
    /// Returns an error for partial bytes, foreign wires or a full builder.
    pub fn hash_256s(
        self,
        circuit: &mut BinaryCircuitBuilder,
        personalization: &[u8; 8],
        message: &[BinaryWire],
    ) -> Result<Vec<BinaryWire>, &'static str> {
        Ok(hash_blocks(
            circuit,
            initial_state_s(personalization),
            0,
            message,
            self.layout(),
        )?
        .into_iter()
        .flatten()
        .collect())
    }

    /// Start an unpersonalized, padded BLAKE2b prefix with this assignment.
    pub fn blake2b(
        self,
        circuit: &mut BinaryCircuitBuilder,
        data: &[BinaryWire],
    ) -> Result<Prefix<64>, &'static str> {
        Prefix::new(
            circuit,
            initial_state(&[0; 16], super::super::FULL_DIGEST_BYTES).map(constant_word),
            data,
            self,
        )
    }

    /// Start an unpersonalized, padded BLAKE2s prefix with this assignment.
    pub fn blake2s(
        self,
        circuit: &mut BinaryCircuitBuilder,
        data: &[BinaryWire],
    ) -> Result<Prefix<32>, &'static str> {
        Prefix::new(circuit, initial_state_s(&[0; 8]), data, self)
    }
}

/// Hash a byte-aligned message with personalized BLAKE2b-512.
/// Returns an error for partial bytes, foreign wires or a full builder.
pub fn hash(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; 16],
    message: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    Assignment::Reuse.hash(circuit, personalization, message)
}

/// Hash a byte-aligned message with personalized BLAKE2s-256.
/// Returns an error for partial bytes, foreign wires or a full builder.
pub fn hash_256s(
    circuit: &mut BinaryCircuitBuilder,
    personalization: &[u8; 8],
    message: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    Assignment::Reuse.hash_256s(circuit, personalization, message)
}

/// Chaining state after one non-final, zero-padded block of ordinary message data.
#[derive(Debug)]
pub struct Prefix<const W: usize>(State<W>, Assignment);

impl<const W: usize> Prefix<W> {
    fn new(
        circuit: &mut BinaryCircuitBuilder,
        mut h: State<W>,
        data: &[BinaryWire],
        assignment: Assignment,
    ) -> Result<Self, &'static str> {
        if data.len() > BLOCK_WORDS * W || !data.len().is_multiple_of(8) {
            return Err("expected at most one block of whole prefix bytes");
        }
        for wire in data {
            circuit.validate(wire)?;
        }
        // Count the zero padding as part of the message.
        compress(
            circuit,
            &mut h,
            data,
            BLOCK_WORDS * W / 8,
            false,
            assignment.layout(),
        )?;
        Ok(Self(h, assignment))
    }
}

impl Prefix<64> {
    /// Start unpersonalized BLAKE2b-512 with a prefix padded to 128 bytes.
    /// Rejects oversized or partial bytes, foreign wires and builder errors.
    pub fn blake2b(
        circuit: &mut BinaryCircuitBuilder,
        data: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        Assignment::Reuse.blake2b(circuit, data)
    }

    /// Finish BLAKE2b-512. Rejects empty or partial-byte suffixes, foreign wires and builder errors.
    pub fn finish(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
    ) -> Result<Vec<BinaryWire>, &'static str> {
        if suffix.is_empty() {
            return Err("BLAKE2b requires data after a non-final prefix");
        }
        Ok(hash_blocks(
            circuit,
            self.0.clone(),
            super::BLOCK_BYTES,
            suffix,
            self.1.layout(),
        )?
        .into_iter()
        .flatten()
        .collect())
    }
}

impl Prefix<32> {
    /// Start unpersonalized BLAKE2s-256 with a prefix padded to 64 bytes.
    /// Rejects oversized or partial bytes, foreign wires and builder errors.
    pub fn blake2s(
        circuit: &mut BinaryCircuitBuilder,
        data: &[BinaryWire],
    ) -> Result<Self, &'static str> {
        Assignment::Reuse.blake2s(circuit, data)
    }

    /// Finish with one nonempty block. Commit only the first `output_bytes` of
    /// BLAKE2s-256. This does not change the digest length in the parameter block.
    /// `minimum_words` controls padding gates, never the bytes hashed. The
    /// predicate marks byte positions where literal zero bits may stay constants.
    /// Choose both from the public circuit shape, independently of the witness.
    ///
    /// Rejects invalid lengths, foreign wires and builder errors.
    pub fn finish(
        &self,
        circuit: &mut BinaryCircuitBuilder,
        suffix: &[BinaryWire],
        output_bytes: usize,
        minimum_words: usize,
        fixed_zero_byte: fn(usize) -> bool,
    ) -> Result<Vec<BinaryWire>, &'static str> {
        if suffix.is_empty()
            || suffix.len() > BLOCK_WORDS * 32
            || minimum_words > BLOCK_WORDS
            || !(1..=32).contains(&output_bytes)
        {
            return Err("invalid terminal BLAKE2s block or digest prefix length");
        }
        let output_bits = output_bytes * 8;
        let layout = match self.1 {
            Assignment::Dense => self.1.layout(),
            Assignment::Reuse => CompressionLayout::Temporary(Block::Terminal {
                minimum_words,
                output_bits,
                fixed_zero_byte,
            }),
        };
        let h = hash_blocks(circuit, self.0.clone(), BLOCK_WORDS * 4, suffix, layout)?;
        Ok(h.into_iter().flatten().take(output_bits).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::super::message_bits;
    use super::*;

    #[test]
    fn personalized_hashes_match_across_block_boundaries() {
        let data: Vec<u8> = (0..=128).collect();
        for len in [0, 63, 64, 65, 127, 128, 129] {
            let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
            let inputs: Vec<_> = message_bits(&data[..len]).collect();
            let msg: Vec<_> = inputs.iter().map(|_| circuit.input().unwrap()).collect();
            let s = b"Hinoki\0\0";
            let b = b"Hinoki\0\0\0\0\0\0\0\0\0\0";
            let actual = hash_256s(&mut circuit, s, &msg)
                .unwrap()
                .into_iter()
                .chain(hash(&mut circuit, b, &msg).unwrap());
            let expected = super::super::hash_256s(&mut circuit, s, &msg)
                .unwrap()
                .into_iter()
                .flatten()
                .chain(
                    super::super::hash(&mut circuit, b, &msg)
                        .unwrap()
                        .into_iter()
                        .flatten(),
                );
            let indices: Vec<_> = actual
                .zip(expected)
                .map(|(a, b)| {
                    (
                        circuit.wire_index(&a).unwrap(),
                        circuit.wire_index(&b).unwrap(),
                    )
                })
                .collect();
            assert_eq!(indices.len(), 256 + 512);
            let witness = circuit.build().unwrap().evaluate(&inputs).unwrap();
            assert!(
                indices.iter().all(|&(a, b)| witness[a] == witness[b]),
                "length {len}"
            );
        }
    }

    #[test]
    fn prefixes_count_padding_and_keep_the_full_digest_parameter() {
        let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
        let inputs: Vec<_> = (0..18).chain(0..40).collect();
        let wires: Vec<_> = message_bits(&inputs)
            .map(|_| circuit.input().unwrap())
            .collect();
        let (seed, suffix) = wires.split_at(18 * 8);
        let short = Prefix::blake2s(&mut circuit, seed).unwrap();
        let long = Prefix::blake2b(&mut circuit, seed).unwrap();
        // Marking bytes as fixed may only skip literal zeros, never inputs.
        let digest = short
            .finish(&mut circuit, suffix, 18, 10, |_| true)
            .unwrap();
        let wide = long.finish(&mut circuit, suffix).unwrap();
        let slots: Vec<_> = digest
            .iter()
            .chain(&wide)
            .map(|w| circuit.wire_index(w).unwrap())
            .collect();
        let bits = circuit
            .build()
            .unwrap()
            .evaluate(&message_bits(&inputs).collect::<Vec<_>>())
            .unwrap();
        // hashlib.blake2s(bytes(range(18)) + bytes(46) + bytes(range(40))).digest()[:18]
        let expected = [
            0x00, 0x73, 0x67, 0x7f, 0x74, 0xe6, 0x96, 0xe4, 0x15, 0x97, 0x24, 0x53, 0x99, 0x7f,
            0xe2, 0x7f, 0xa3, 0xe7,
        ];
        let mut msg = inputs[..18].to_vec();
        msg.resize(128, 0);
        msg.extend_from_slice(&inputs[18..]);
        let native = blake2b_simd::blake2b(&msg);
        assert!(
            slots
                .iter()
                .map(|&i| bits[i])
                .eq(message_bits(&expected).chain(message_bits(native.as_bytes())))
        );
    }

    #[test]
    fn reject_invalid_prefixes_and_suffixes() {
        let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
        let foreign = BinaryCircuitBuilder::new().input().unwrap();
        let byte = vec![foreign; 8];
        assert!(Prefix::blake2b(&mut circuit, &byte).is_err());
        assert!(Prefix::blake2s(&mut circuit, &vec![BinaryWire::default(); 65 * 8]).is_err());
        let prefix = Prefix::blake2s(&mut circuit, &[]).unwrap();
        for (suffix, bytes, words) in [
            (&byte[..0], 18, 10),
            (&byte[..1], 18, 10),
            (&byte[..], 33, 10),
            (&byte[..], 18, 17),
            (&byte[..], 18, 10),
        ] {
            assert!(
                prefix
                    .finish(&mut circuit, suffix, bytes, words, |_| false)
                    .is_err()
            );
        }
    }
}
