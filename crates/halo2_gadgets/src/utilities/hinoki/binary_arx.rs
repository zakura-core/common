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
    carry_with(circuit, a, b, c, false)
}

fn carry_with(
    circuit: &mut BinaryCircuitBuilder,
    a: &BinaryWire,
    b: &BinaryWire,
    c: &BinaryWire,
    temporary: bool,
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
    let factors = [a.clone().xor(b)?, a.clone().xor(c)?];
    if temporary {
        circuit.transient(a.clone(), factors)
    } else {
        circuit.assign(a.clone(), Some(factors))
    }
}

/// Return `a + b`, committing the sum bits, so the carries are linear in them
/// and no output depends on a temporary product in `b`.
fn add_committed_sum<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<N>,
    b: &Word<N>,
) -> Result<Word<N>, &'static str> {
    let mut carry_in = BinaryWire::default();
    let mut sum: Word<N> = array::from_fn(|_| BinaryWire::default());
    sum[0] = circuit.derive(a[0].clone().xor(&b[0])?)?;
    for i in 1..N {
        let (x, y, z) = (&carry_in, &a[i - 1], &b[i - 1]);
        let linear = x.clone().xor(&a[i])?.xor(&b[i])?;
        let factors = [x.clone().xor(y)?, x.clone().xor(z)?];
        sum[i] = circuit.assign(linear, Some(factors))?;
        carry_in = sum[i].clone().xor(&a[i])?.xor(&b[i])?;
    }
    Ok(sum)
}

/// Return `a + b`, first naming `b` in place if `name` is set (see `name_operand`).
fn add<const N: usize>(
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
    let temporary = circuit.temporary_carries();
    let parity = try_word::<N>(|i| a[i].clone().xor(&b[i])?.xor(&c[i]))?;
    let mut shifted = try_word(|i| {
        if i == 0 {
            Ok(BinaryWire::default())
        } else {
            carry_with(circuit, &a[i - 1], &b[i - 1], &c[i - 1], temporary)
        }
    })?;
    if temporary {
        return add_committed_sum(circuit, &parity, &shifted);
    }
    add(circuit, &parity, &mut shifted, false)
}

pub(crate) fn mix<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    state: &mut [Word<N>],
    [a, b, c, d]: [usize; 4],
    x: &Word<N>,
    y: &Word<N>,
    rotations: [usize; 4],
) -> Result<(), &'static str> {
    let addend = state[a].clone();
    state[a] = add_three(circuit, &addend, &mut state[b], x)?;
    state[d] = xor_rotated_right(&state[d], &state[a], rotations[0])?;
    let addend = state[c].clone();
    state[c] = add(circuit, &addend, &mut state[d], true)?;
    state[b] = xor_rotated_right(&state[b], &state[c], rotations[1])?;
    let addend = state[a].clone();
    state[a] = add_three(circuit, &addend, &mut state[b], y)?;
    state[d] = xor_rotated_right(&state[d], &state[a], rotations[2])?;
    let addend = state[c].clone();
    state[c] = add(circuit, &addend, &mut state[d], true)?;
    state[b] = xor_rotated_right(&state[b], &state[c], rotations[3])?;
    Ok(())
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
