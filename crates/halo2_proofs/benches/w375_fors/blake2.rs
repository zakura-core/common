//! Full-output BLAKE2s and BLAKE2b. All node truncation happens after compression.
use super::{Builder, Wire, from_fn};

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

fn lit<const W: usize>(n: u64) -> Word<W> {
    from_fn(|i| Wire::constant((n >> i) & 1 == 1))
}
fn iv<const W: usize>() -> State<W> {
    assert!(W == 32 || W == 64);
    IV_B.map(|x| lit(x >> (64 - W)))
}
fn initial<const W: usize>() -> State<W> {
    let mut h = iv::<W>();
    // Sequential, unkeyed mode with full-width output.
    let parameter = lit::<W>(0x01010000 | W as u64);
    for (bit, mask) in h[0].iter_mut().zip(parameter) {
        *bit = bit.clone().xor(&mask).unwrap();
    }
    h
}
fn add<const W: usize>(g: &mut Builder, a: &Word<W>, b: &Word<W>) -> Word<W> {
    // Match the alternating temporary carry schedule of the W375 fixture.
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
            carry = if i % 2 == 0 {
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
    g: &mut Builder,
    h: &State<W>,
    bits: &[Wire],
    count: usize,
    last: bool,
    used: usize,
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
    let words = bits.len().div_ceil(W);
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
                let ab = add(g, &v[a], &v[b]);
                let index = order[2 * i + half] as usize;
                v[a] = if index >= words {
                    ab
                } else {
                    add(g, &ab, &m[index])
                };
                v[d] = xor(&v[d], &v[a], s);
                v[c] = add(g, &v[c], &v[d]);
                v[b] = xor(&v[b], &v[c], t);
                if t % 2 == 1 && !(round + 1 == rounds && i >= 4) {
                    for bit in v[b].iter_mut().step_by(2) {
                        *bit = g.assign(bit.clone(), None).unwrap();
                    }
                }
            }
        }
    }
    // Final blocks only expose the requested prefix. All intermediate
    // chaining values and all compression rounds remain full width.
    let out = from_fn(|i| {
        let word = xor(&h[i], &xor(&v[i], &v[i + 8], 0), 0);
        from_fn(|j| {
            if i * W + j < used {
                g.assign(word[j].clone(), None).unwrap()
            } else {
                word[j].clone()
            }
        })
    });
    g.projection_boundary();
    out
}
pub fn seeded<const W: usize>(g: &mut Builder, seed: &[Wire]) -> State<W> {
    compress(g, &initial(), seed, 2 * W, false, 8 * W)
}
pub(super) fn hash_prefix<const W: usize>(
    g: &mut Builder,
    mut h: State<W>,
    prefix: usize,
    bits: &[Wire],
    used: usize,
) -> Vec<Wire> {
    assert!(used <= 8 * W);
    assert!(!bits.is_empty() && bits.len() % 8 == 0);
    let blocks = bits.chunks(16 * W);
    let n = blocks.len();
    let mut count = prefix;
    for (i, block) in blocks.enumerate() {
        count += block.len() / 8;
        h = compress(
            g,
            &h,
            block,
            count,
            i + 1 == n,
            if i + 1 == n { used } else { 8 * W },
        );
    }
    h.into_iter().flatten().take(used).collect()
}
