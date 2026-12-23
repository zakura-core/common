//! Full-output BLAKE2s and BLAKE2b. All node truncation happens after compression.
use super::{Builder, Layout, Wire, from_fn};
use alloc::vec::Vec;
const SIGMA: [[u8; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];
const LANES: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];
const IV_B: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];
type Word<const W: usize> = [Wire; W];
pub type State<const W: usize> = [Word<W>; 8];

pub(super) fn lit<const W: usize>(n: u64) -> Word<W> {
    from_fn(|i| Wire::constant((n >> i) & 1 == 1))
}
fn iv<const W: usize>() -> State<W> {
    assert!(W == 32 || W == 64);
    IV_B.map(|x| lit(x >> (64 - W)))
}
pub(super) fn initial<const W: usize>(personal: &[u8]) -> State<W> {
    assert!(personal.is_empty() || personal.len() == W / 4);
    let mut h = iv::<W>();
    let parameter = 0x01010000 | W as u64;
    for i in 0..W {
        h[0][i] = h[0][i].clone().xor(&lit::<W>(parameter)[i]).unwrap();
    }
    for (i, b) in personal.iter().enumerate() {
        for j in 0..8 {
            let k = i * 8 + j;
            if b >> j & 1 != 0 {
                let wire = &mut h[6 + k / W][k % W];
                *wire = wire.clone().xor(&Wire::constant(true)).unwrap();
            }
        }
    }
    h
}
pub(super) fn add<const W: usize>(g: &mut Builder, a: &Word<W>, b: &Word<W>) -> Word<W> {
    add_inner(g, a, b, false)
}
fn add_inner<const W: usize>(g: &mut Builder, a: &Word<W>, b: &Word<W>, layer: bool) -> Word<W> {
    let mut carry = Wire::constant(false);
    from_fn(|i| {
        // The low zero bits of a fixed address do not generate any carry.
        // Only literal constants qualify, never assigned private witness values.
        if g.folds_constants()
            && carry.constant_value() == Some(false)
            && b[i].constant_value() == Some(false)
        {
            return a[i].clone();
        }
        let p = g.xor(&a[i], &b[i]).unwrap();
        let sum = g.xor(&p, &carry).unwrap();
        if i + 1 < W {
            let other = g.xor(&a[i], &carry).unwrap();
            carry = if layer && i % 2 == 0 {
                g.transient(a[i].clone(), [p, other]).unwrap()
            } else {
                g.assign(a[i].clone(), Some([p, other])).unwrap()
            };
        }
        g.derive(sum).unwrap()
    })
}
fn xor<const W: usize>(a: &Word<W>, b: &Word<W>, r: usize) -> Word<W> {
    from_fn(|i| {
        let j = (i + r) % W;
        a[j].clone().xor(&b[j]).unwrap()
    })
}
fn compress<const W: usize>(
    layout: Layout,
    g: &mut Builder,
    h: &State<W>,
    bits: &[Wire],
    count: usize,
    last: bool,
    node_budget: Option<&core::cell::Cell<usize>>,
) -> State<W> {
    g.projection_boundary();
    assert!(bits.len() <= 16 * W);
    let m: [Word<W>; 16] = from_fn(|i| {
        from_fn(|j| {
            bits.get(i * W + j)
                .cloned()
                .unwrap_or_else(|| Wire::constant(false))
        })
    });
    let init = iv::<W>();
    let mut v: [Word<W>; 16] = from_fn(|i| {
        if i < 8 {
            h[i].clone()
        } else {
            init[i - 8].clone()
        }
    });
    v[12] = xor(&v[12], &lit(count as u64), 0);
    if last {
        v[14] = xor(&v[14], &lit(u64::MAX), 0);
    }
    // Materialize varying message and counter inputs with constrained affine gates.
    let mut m = m;
    let layer = true;
    let tuned = layout == Layout::Group64;
    let terminal_node = node_budget.is_some();
    // The first 64 eligible nodes share a short template. Later nodes use
    // the same padded template as parents. No witness value selects a layout.
    let use_short = tuned
        && bits.len() == 320
        && node_budget.is_some_and(|budget| {
            if let Some(remaining) = budget.get().checked_sub(1) {
                budget.set(remaining);
                true
            } else {
                false
            }
        });
    let words = match (W, bits.len()) {
        (32, 320) if use_short => 10,
        (32, _) => bits.len().div_ceil(W).max(15),
        _ => 16,
    };
    // A direct wire already has a slot. Keep assigning affine expressions
    // and varying address constants so repeated nodes share the same layout.
    let mut state = h.clone();
    for (i, bit) in m.iter_mut().take(words).flatten().enumerate() {
        let zero_address = terminal_node && matches!(i / 8, 0..=6 | 14..=16 | 18..=19);
        let zero_tail = terminal_node && i >= 464;
        if tuned && (zero_address || zero_tail) && bit.constant_value() == Some(false) {
            continue;
        }
        if tuned && g.wire_index(bit).is_ok() {
            continue;
        }
        *bit = g.assign(bit.clone(), None).unwrap();
    }
    for i in [12, 14] {
        for (j, bit) in v[i].iter_mut().enumerate() {
            // Node blocks are final. Keep the low counter bits variable
            // so both short input lengths can share the same rounds.
            if tuned && ((i == 14 && terminal_node) || (i == 12 && j >= 16)) {
                assert!(bit.constant_value().is_some());
                continue;
            }
            *bit = g.assign(bit.clone(), None).unwrap();
        }
    }
    for i in 0..8 {
        for bit in &mut state[i] {
            if g.wire_index(bit).is_err() {
                *bit = g.assign(bit.clone(), None).unwrap();
            }
        }
        v[i] = state[i].clone();
    }
    let h = &state;
    let plus = |g: &mut Builder, x: &Word<W>, y: &Word<W>| add_inner(g, x, y, layer);
    g.projection_boundary();
    let rotations = if W == 32 {
        [(16, 12), (8, 7)]
    } else {
        [(32, 24), (16, 63)]
    };
    let rounds = if W == 32 { 10 } else { 12 };
    for round in 0..rounds {
        let order = SIGMA[round % 10];
        for (i, [a, b, c, d]) in LANES.into_iter().enumerate() {
            for (half, (s, t)) in rotations.into_iter().enumerate() {
                let ab = plus(g, &v[a], &v[b]);
                let index = order[2 * i + half] as usize;
                v[a] = if index >= words {
                    ab
                } else {
                    plus(g, &ab, &m[index])
                };
                v[d] = xor(&v[d], &v[a], s);
                v[c] = plus(g, &v[c], &v[d]);
                v[b] = xor(&v[b], &v[c], t);
                if layer && t % 2 == 1 && !(round + 1 == rounds && i >= 4) {
                    for bit in v[b].iter_mut().step_by(2) {
                        *bit = g.assign(bit.clone(), None).unwrap();
                    }
                }
            }
        }
    }
    let mut out: State<W> = from_fn(|i| xor(&h[i], &xor(&v[i], &v[i + 8], 0), 0));
    let assigned = if terminal_node && tuned {
        super::NODE
    } else {
        8 * W
    };
    for bit in out.iter_mut().flatten().take(assigned) {
        *bit = g.assign(bit.clone(), None).unwrap();
    }

    g.projection_boundary();
    out
}
/// A final 22-byte address and one or two nodes after the seeded block.
/// Digest length stays at 256 bits. Only the node prefix leaves this function.
pub(super) fn short_node(
    layout: Layout,
    g: &mut Builder,
    h: State<32>,
    bits: &[Wire],
    budget: &core::cell::Cell<usize>,
) -> Vec<Wire> {
    assert!(matches!(bits.len(), 320 | 464));
    compress(layout, g, &h, bits, 64 + bits.len() / 8, true, Some(budget))
        .into_iter()
        .flatten()
        .take(super::NODE)
        .collect()
}

pub(super) fn seeded<const W: usize>(layout: Layout, g: &mut Builder, seed: &[Wire]) -> State<W> {
    compress(layout, g, &initial(&[]), seed, 2 * W, false, None)
}
pub(super) fn hash<const W: usize>(
    layout: Layout,
    g: &mut Builder,
    mut h: State<W>,
    prefix: usize,
    bits: &[Wire],
) -> Vec<Wire> {
    assert!(!bits.is_empty() && bits.len() % 8 == 0);
    let blocks = bits.chunks(16 * W);
    let n = blocks.len();
    let mut count = prefix;
    for (i, block) in blocks.enumerate() {
        count += block.len() / 8;
        h = compress(layout, g, &h, block, count, i + 1 == n, None);
    }
    h.into_iter().flatten().collect()
}
