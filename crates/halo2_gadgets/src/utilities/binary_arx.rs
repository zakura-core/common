//! Shared add, rotate, and XOR operations for binary hash gadgets.

use core::array;

use halo2_proofs::plonk::hinoki::{BinaryCircuitBuilder, BinaryWire};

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

fn add<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<N>,
    b: &Word<N>,
) -> Result<Word<N>, &'static str> {
    if circuit.folds_constants() {
        if is_zero(a) {
            return Ok(b.clone());
        }
        if is_zero(b) {
            return Ok(a.clone());
        }
    }
    if circuit.use_word_addition(2) {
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

fn add_three<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<N>,
    b: &Word<N>,
    c: &Word<N>,
) -> Result<Word<N>, &'static str> {
    if circuit.folds_constants() {
        if is_zero(a) {
            return add(circuit, b, c);
        }
        if is_zero(b) {
            return add(circuit, a, c);
        }
        if is_zero(c) {
            return add(circuit, a, b);
        }
    }
    if circuit.use_word_addition(3) {
        return circuit.add_words(&[a, b, c]);
    }
    // Carry-save addition writes a+b+c as parity + 2*majority.
    let parity = try_word::<N>(|i| a[i].clone().xor(&b[i])?.xor(&c[i]))?;
    let shifted = try_word(|i| {
        if i == 0 {
            Ok(BinaryWire::default())
        } else {
            carry(circuit, &a[i - 1], &b[i - 1], &c[i - 1])
        }
    })?;
    add(circuit, &parity, &shifted)
}

pub(crate) fn mix<const N: usize>(
    circuit: &mut BinaryCircuitBuilder,
    state: &mut [Word<N>],
    [a, b, c, d]: [usize; 4],
    x: &Word<N>,
    y: &Word<N>,
    rotations: [usize; 4],
) -> Result<(), &'static str> {
    state[a] = add_three(circuit, &state[a], &state[b], x)?;
    state[d] = xor_rotated_right(&state[d], &state[a], rotations[0])?;
    state[c] = add(circuit, &state[c], &state[d])?;
    state[b] = xor_rotated_right(&state[b], &state[c], rotations[1])?;
    state[a] = add_three(circuit, &state[a], &state[b], y)?;
    state[d] = xor_rotated_right(&state[d], &state[a], rotations[2])?;
    state[c] = add(circuit, &state[c], &state[d])?;
    state[b] = xor_rotated_right(&state[b], &state[c], rotations[3])?;
    Ok(())
}

/// A carry produced at an even index feeds an odd bit.
/// Commit the following carry so no product consumes a temporary product.
fn ripple(
    circuit: &mut BinaryCircuitBuilder,
    a: &Word<64>,
    b: &Word<64>,
) -> Result<Word<64>, &'static str> {
    if circuit.folds_constants() {
        if is_zero(a) {
            return Ok(b.clone());
        }
        if is_zero(b) {
            return Ok(a.clone());
        }
    }
    let mut incoming = BinaryWire::default();
    try_word(|i| {
        let p = a[i].clone().xor(&b[i])?;
        let sum = p.clone().xor(&incoming)?;
        if i < 63 {
            let pair = [p, a[i].clone().xor(&incoming)?];
            incoming = if i % 2 == 0 {
                circuit.transient(a[i].clone(), pair)?
            } else {
                circuit.assign(a[i].clone(), Some(pair))?
            };
        }
        circuit.derive(sum)
    })
}

/// Same BLAKE2b G, using successive additions when the word budget runs out.
pub(crate) fn membership_mix(
    circuit: &mut BinaryCircuitBuilder,
    state: &mut [Word<64>],
    [a, b, c, d]: [usize; 4],
    message: [&Word<64>; 2],
    rotations: [usize; 4],
    terminal: bool,
) -> Result<(), &'static str> {
    for (half, m) in message.into_iter().enumerate() {
        state[a] = if !(circuit.folds_constants() && is_zero(m)) && circuit.use_word_addition(3) {
            circuit.add_words(&[&state[a], &state[b], m])?
        } else {
            let ab = ripple(circuit, &state[a], &state[b])?;
            ripple(circuit, &ab, m)?
        };
        state[d] = xor_rotated_right(&state[d], &state[a], rotations[2 * half])?;
        state[c] = ripple(circuit, &state[c], &state[d])?;
        let rotation = rotations[2 * half + 1];
        state[b] = xor_rotated_right(&state[b], &state[c], rotation)?;
        // An odd rotation moves temporary-dependent bits into even positions.
        // Only a subsequent mixture needs those positions materialized.
        if rotation % 2 == 1 && !(terminal && half == 1) {
            for bit in state[b].iter_mut().step_by(2) {
                *bit = circuit.assign(core::mem::take(bit), None)?;
            }
        }
    }
    Ok(())
}
