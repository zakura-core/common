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
    try_word(|i| {
        let source = (i + amount) % N;
        a[source].clone().xor(&b[source])
    })
}

fn is_zero<const N: usize>(word: &Word<N>) -> bool {
    word.iter().all(|bit| bit.constant_value() == Some(false))
}

fn carry(
    circuit: &mut BinaryCircuitBuilder,
    a: &BinaryWire,
    b: &BinaryWire,
    c: &BinaryWire,
) -> Result<BinaryWire, &'static str> {
    if circuit.folds_constants() {
        let fixed = |x, y, remaining: &BinaryWire| {
            if x == y {
                BinaryWire::constant(x)
            } else {
                remaining.clone()
            }
        };
        match (a.constant_value(), b.constant_value(), c.constant_value()) {
            (Some(x), Some(y), _) => return Ok(fixed(x, y, c)),
            (Some(x), _, Some(y)) => return Ok(fixed(x, y, b)),
            (_, Some(x), Some(y)) => return Ok(fixed(x, y, a)),
            _ => {}
        }
    }
    // In characteristic two, (a+b)(a+c)+a is the majority bit ab+ac+bc.
    circuit.assign(a.clone(), Some([a.clone().xor(b)?, a.clone().xor(c)?]))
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
    let mut carry_in = BinaryWire::default();
    try_word(|i| {
        let sum = a[i].clone().xor(&b[i])?.xor(&carry_in)?;
        if i + 1 < N {
            carry_in = carry(circuit, &carry_in, &a[i], &b[i])?;
        }
        circuit.derive(sum)
    })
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
    let mut b = b.clone();
    let sum = add(circuit, a, &mut b, true)?;
    for (output, bit) in outputs.iter_mut().zip(sum.into_iter().chain(b)) {
        *output = bit;
    }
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
    let mut shifted = try_word(|i| {
        if i == 0 {
            Ok(BinaryWire::default())
        } else {
            carry(circuit, &a[i - 1], &b[i - 1], &c[i - 1])
        }
    })?;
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
    fn sum<const N: usize>(
        self,
        circuit: &mut BinaryCircuitBuilder,
        a: &Word<N>,
        b: &mut Word<N>,
        message: Option<&Word<N>>,
    ) -> Result<Word<N>, &'static str> {
        match self {
            Self::Standard => match message {
                Some(word) => add_three(circuit, a, b, word),
                // Where a sum of two words gets no word addition and the
                // mix around it may get one of three, the mix is not
                // repeated, and this sum is.
                None if matches!(circuit.word_additions_left(), [0, three] if three != 0) => {
                    let mut sum = vec![BinaryWire::default(); 2 * N];
                    circuit.repeated_part(&[], &[&a[..], &b[..]], &mut sum, named_sum::<N>)?;
                    let mut bits = sum.into_iter();
                    let sum = array::from_fn(|_| bits.next().unwrap_or_default());
                    *b = array::from_fn(|_| bits.next().unwrap_or_default());
                    Ok(sum)
                }
                None => add(circuit, a, b, true),
            },
            #[cfg(feature = "unstable-hinoki-temporary-products")]
            Self::Temporary { .. } => {
                let sum = add_temporary(circuit, a, b)?;
                match message {
                    Some(word) => add_temporary(circuit, &sum, word),
                    None => Ok(sum),
                }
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
        for (word, [s, t]) in message.into_iter().zip([[r0, r1], [r2, r3]]) {
            let addend = state[a].clone();
            state[a] = self.sum(circuit, &addend, &mut state[b], word)?;
            state[d] = xor_rotated_right(&state[d], &state[a], s)?;
            let addend = state[c].clone();
            state[c] = self.sum(circuit, &addend, &mut state[d], None)?;
            state[b] = xor_rotated_right(&state[b], &state[c], t)?;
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
    let mut carry = BinaryWire::default();
    try_word(|i| {
        if circuit.folds_constants()
            && carry.constant_value() == Some(false)
            && b[i].constant_value() == Some(false)
        {
            return Ok(a[i].clone());
        }
        let parity = circuit.xor(&a[i], &b[i])?;
        let sum = circuit.xor(&parity, &carry)?;
        if i + 1 < N {
            let factors = [parity, circuit.xor(&a[i], &carry)?];
            carry = if i % 2 == 0 {
                circuit.transient(a[i].clone(), factors)?
            } else {
                circuit.assign(a[i].clone(), Some(factors))?
            };
        }
        circuit.derive(sum)
    })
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
    for bit in word {
        let form = core::mem::take(bit);
        *bit = if words {
            circuit.commit_word_operand(form)?
        } else {
            circuit.derive(form)?
        };
    }
    Ok(())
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
