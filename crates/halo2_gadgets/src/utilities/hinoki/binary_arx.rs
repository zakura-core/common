//! Shared add, rotate, and XOR operations for binary hash gadgets.

use core::array;

use hinoki::{BinaryCircuitBuilder, BinaryWire};

pub(crate) type Word<const N: usize> = [BinaryWire; N];

pub(crate) fn constant_word<const N: usize>(value: u64) -> Word<N> {
    array::from_fn(|bit| BinaryWire::constant(value >> bit & 1 != 0))
}

pub(crate) fn try_word<const N: usize>(
    mut bit: impl FnMut(usize) -> Result<BinaryWire, &'static str>,
) -> Result<Word<N>, &'static str> {
    let mut word = array::from_fn(|_| BinaryWire::default());
    for (i, output) in word.iter_mut().enumerate() {
        *output = bit(i)?;
    }
    Ok(word)
}

pub(crate) fn commit_word<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    mut word: Word<N>,
) -> Result<Word<N>, &'static str> {
    for bit in &mut word {
        *bit = circuit.assign(core::mem::take(bit), None)?;
    }
    Ok(word)
}

/// Keep each bit of `word` as one wire, without committing it.
pub(crate) fn derive_word<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    mut word: Word<N>,
) -> Result<Word<N>, &'static str> {
    for bit in &mut word {
        *bit = circuit.derive(core::mem::take(bit))?;
    }
    Ok(word)
}

pub(crate) fn xor_rotated_right<const N: usize>(
    a: &Word<N>,
    b: &Word<N>,
    amount: usize,
) -> Result<Word<N>, &'static str> {
    // Each bit is made in the word, where it stays.
    let mut word: Word<N> = array::from_fn(|_| BinaryWire::default());
    for (i, bit) in word.iter_mut().enumerate() {
        let source = (i + amount) % N;
        a[source].xor_into(&b[source], bit)?;
    }
    Ok(word)
}

/// Replace `a` by [`xor_rotated_right`] of `a` and `b`, where it is kept.
fn xor_rotate_right<const N: usize>(
    a: &mut Word<N>,
    b: &Word<N>,
    amount: usize,
) -> Result<(), &'static str> {
    for (bit, other) in a.iter_mut().zip(b) {
        bit.xor_assign(other)?;
    }
    a.rotate_left(amount % N);
    Ok(())
}

fn is_zero<const N: usize>(word: &Word<N>) -> bool {
    word.iter().all(|bit| bit.constant_value() == Some(false))
}

/// Return `a + b`, first naming `b` in place if `name` is set (see `name_operand`).
pub(crate) fn add<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<N>,
    b: &mut Word<N>,
    name: bool,
) -> Result<Word<N>, &'static str> {
    if circuit.folds_constants() {
        if is_zero(a) {
            return Ok(b.clone());
        }
        if is_zero(b) {
            return Ok(a.clone());
        }
    }
    let words = circuit.use_word_addition(2);
    if name {
        name_operand(circuit, b, words)?;
    }
    if words {
        return circuit.add_words(&[a, b]);
    }
    // The builder makes the carries and the bits of the sum a word at a time.
    let mut sum = array::from_fn(|_| BinaryWire::default());
    circuit.add_with_carries(a, b, &mut sum)?;
    Ok(sum)
}

/// [`add`] of two words that names the second, as a part that a circuit
/// repeats: the sum and then the second word as it is named.
fn named_sum<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    _: &[usize],
    inputs: &[&[BinaryWire]],
    outputs: &mut [BinaryWire],
) -> Result<(), &'static str> {
    let &[a, b] = inputs else {
        return Err("a sum has two words");
    };
    let (Ok(a), Ok(b)) = (<&Word<N>>::try_from(a), <&Word<N>>::try_from(b)) else {
        return Err("a sum has two words");
    };
    let ([first, second], []) = outputs.as_chunks_mut::<N>() else {
        return Err("a sum returns two words");
    };
    *second = b.clone();
    *first = add(circuit, a, second, true)?;
    Ok(())
}

/// Return `a + b + c`, naming `b` in place first (see `name_operand`).
fn add_three<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<N>,
    b: &mut Word<N>,
    c: &Word<N>,
) -> Result<Word<N>, &'static str> {
    if circuit.folds_constants() {
        if is_zero(a) {
            return add(circuit, b, &mut c.clone(), false);
        }
        if is_zero(b) {
            return add(circuit, a, &mut c.clone(), false);
        }
        if is_zero(c) {
            return add(circuit, a, b, true);
        }
    }
    let words = circuit.use_word_addition(3);
    name_operand(circuit, b, words)?;
    if words {
        return circuit.add_words(&[a, b, c]);
    }
    // Carry-save addition writes a+b+c as parity + 2*majority.
    let parity = try_word::<N>(|i| a[i].clone().xor(&b[i])?.xor(&c[i]))?;
    let mut shifted = array::from_fn(|_| BinaryWire::default());
    circuit.carries_of_three(a, b, c, &mut shifted)?;
    add(circuit, &parity, &mut shifted, false)
}

/// How to allocate additions in one mixing step. Both layouts use the same
/// message order, XORs and rotations.
#[derive(Clone, Copy)]
pub(crate) enum Mixing {
    Standard,
    #[cfg(feature = "unstable-hinoki-temporary-products")]
    Temporary {
        final_use: bool,
    },
}

impl Mixing {
    /// Replace `a` by the sum of `a`, `b` and the message word if there is
    /// one, and name `b` where a sum names its second word. `scratch` has
    /// room for two words.
    ///
    /// The words stay where they are. A word of 64 wires is four kilobytes,
    /// and a mix that returned and moved each word it makes spent more on
    /// moving words than on making them.
    fn sum<const N: usize>(
        self,
        circuit: &mut BinaryCircuitBuilder,
        a: &mut Word<N>,
        b: &mut Word<N>,
        message: Option<&Word<N>>,
        scratch: &mut [BinaryWire],
    ) -> Result<(), &'static str> {
        match self {
            Self::Standard => {
                let [two, three] = circuit.word_additions_left();
                let folds = circuit.folds_constants();
                // A sum of two words that gets no word addition is repeated
                // where the mix around it may get one of three: that mix is
                // not repeated.
                let repeats = two == 0 && three != 0;
                match message {
                    // A sum with a message word that is zero is the sum of
                    // the other two words, unless one of those is zero too.
                    Some(word)
                        if !(folds && repeats && is_zero(word) && !is_zero(a) && !is_zero(b)) =>
                    {
                        if three != 0 && !(folds && (is_zero(a) || is_zero(b) || is_zero(word))) {
                            // What `add_three` does with a word addition.
                            let words = circuit.use_word_addition(3);
                            name_operand(circuit, b, words)?;
                            circuit.add_words_in_place(a, &[b, word])
                        } else {
                            *a = add_three(circuit, a, b, word)?;
                            Ok(())
                        }
                    }
                    _ if repeats => {
                        // The part returns the sum and then the second word
                        // as it is named.
                        let inputs = [&a[..], &b[..]];
                        circuit.repeated_part(&[], &inputs, scratch, named_sum::<N>)?;
                        let (sum, named) = scratch.split_at_mut(N);
                        a.swap_with_slice(sum);
                        b.swap_with_slice(named);
                        Ok(())
                    }
                    _ => {
                        *a = add(circuit, a, b, true)?;
                        Ok(())
                    }
                }
            }
            #[cfg(feature = "unstable-hinoki-temporary-products")]
            Self::Temporary { .. } => {
                let sum = add_temporary(circuit, a, b)?;
                *a = match message {
                    Some(word) => add_temporary(circuit, &sum, word)?,
                    None => sum,
                };
                Ok(())
            }
        }
    }

    pub(crate) fn mix<const N: usize>(
        self,
        circuit: &mut BinaryCircuitBuilder,
        state: &mut [Word<N>],
        [a, b, c, d]: [usize; 4],
        message: [Option<&Word<N>>; 2],
        [r0, r1, r2, r3]: [usize; 4],
    ) -> Result<(), &'static str> {
        // Two of the words of a mix, which are four different words.
        fn pair<const N: usize>(
            state: &mut [Word<N>],
            first: usize,
            second: usize,
        ) -> Result<(&mut Word<N>, &mut Word<N>), &'static str> {
            let [first, second] = (state.get_disjoint_mut([first, second]))
                .map_err(|_| "a mix takes four different words of the state")?;
            Ok((first, second))
        }
        // Where a repeated sum returns its two words.
        let mut scratch: [Word<N>; 2] =
            array::from_fn(|_| array::from_fn(|_| BinaryWire::default()));
        let scratch = scratch.as_flattened_mut();
        for (word, [s, t]) in message.into_iter().zip([[r0, r1], [r2, r3]]) {
            let (sum, addend) = pair(state, a, b)?;
            self.sum(circuit, sum, addend, word, scratch)?;
            let (word, sum) = pair(state, d, a)?;
            xor_rotate_right(word, sum, s)?;
            // With temporary carries a sum is not named, so this word would
            // gain the wires of a sum with every mix, and every later gate
            // of its lane would carry them all. Name each of its bits as
            // one wire, which commits nothing.
            #[cfg(feature = "unstable-hinoki-temporary-products")]
            if let Self::Temporary { .. } = self {
                circuit.derive_each(&mut state[d])?;
            }
            let (sum, addend) = pair(state, c, d)?;
            self.sum(circuit, sum, addend, None, scratch)?;
            let (word, sum) = pair(state, b, c)?;
            xor_rotate_right(word, sum, t)?;
            // An odd rotation moves temporary carries into the next addition.
            // Commit alternating bits unless this is the last use of the lane.
            #[cfg(feature = "unstable-hinoki-temporary-products")]
            if let Self::Temporary { final_use: false } = self
                && t % 2 == 1
            {
                for bit in state[b].iter_mut().step_by(2) {
                    *bit = circuit.assign(core::mem::take(bit), None)?;
                }
            }
        }
        Ok(())
    }
}

/// Alternate temporary and committed carries to bound the product depth.
#[cfg(feature = "unstable-hinoki-temporary-products")]
fn add_temporary<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<N>,
    b: &Word<N>,
) -> Result<Word<N>, &'static str> {
    let mut sum = array::from_fn(|_| BinaryWire::default());
    circuit.add_with_temporary_carries(a, b, &mut sum)?;
    Ok(sum)
}

/// Name each bit of `word`, an addend the caller keeps XORing, as one wire.
/// Without this, `state[b]` and `state[d]` in `mix` gain a wire with every mix
/// and every later gate carries the whole form. A word addition (`words`)
/// commits each operand bit anyway, so commit it here the same way and keep
/// it, which adds no bit. Otherwise derive it, which commits nothing.
fn name_operand<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    word: &mut Word<N>,
    words: bool,
) -> Result<(), &'static str> {
    if words {
        circuit.commit_word_operands(word)
    } else {
        circuit.derive_each(word)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// BLAKE3's word width.
    const WIDTH: usize = u32::BITS as usize;

    /// An addend whose bits all share one XOR form commits that form once,
    /// named or not.
    #[test]
    fn naming_a_repeated_form_adds_no_bit() {
        let bits = |name| {
            let mut circuit = BinaryCircuitBuilder::new().with_word_additions(1, 0);
            let a: Word<WIDTH> = try_word(|_| circuit.input()).unwrap();
            let (p, q) = (circuit.input().unwrap(), circuit.input().unwrap());
            let mut b: Word<WIDTH> = try_word(|_| p.clone().xor(&q)).unwrap();
            add(&mut circuit, &a, &mut b, name).unwrap();
            circuit.bit_count()
        };
        assert_eq!(bits(true), bits(false));
    }
}
