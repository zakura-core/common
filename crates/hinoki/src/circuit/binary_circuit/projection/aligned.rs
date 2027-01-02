//! Interleave repeated blocks over the low coordinates of both sumchecks.
//! Only the index assignments are part of the key. All weights are proof-local.

#[cfg(feature = "parallel-projection")]
pub(super) mod parallel;
pub(super) mod slots;
use super::{
    Plan, ProjectedSlots,
    execute::{Components, Weights},
};
use crate::{
    binary_field::{F128 as F, ProductSum},
    multicore::prelude::*,
    transcript::BufferedHasher,
};
use std::collections::HashMap;
use zakura_simd::{Operation, Simd};

/// Zero-`unsafe` `zakura-simd` `GF(2^128)` Karatsuba + `EOR3` helpers shared
/// by `aligned.rs` and `aligned/slots.rs`.
pub(super) mod gf_simd {
    use super::F;
    use zakura_simd::Simd;

    const POLY_DUP: u128 = 0x87 | (0x87u128 << 64);
    const MAX_LANES: usize = 4;

    #[inline(always)]
    pub(super) fn poly_vec<S: Simd>(s: S) -> S::U128 {
        s.u128_splat(POLY_DUP)
    }

    #[inline(always)]
    pub(super) fn prep_kara<S: Simd>(s: S, a: S::U128) -> S::U128 {
        s.u128_xor(a, s.u128_shr64(a))
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn acc_kara_pre<S: Simd>(
        s: S,
        lo: &mut S::U128,
        mid: &mut S::U128,
        hi: &mut S::U128,
        a: S::U128,
        ax: S::U128,
        b: S::U128,
        bx: S::U128,
    ) {
        *lo = s.u128_xor(*lo, s.u128_clmul_lo_lo(a, b));
        *hi = s.u128_xor(*hi, s.u128_clmul_hi_hi(a, b));
        *mid = s.u128_xor(*mid, s.u128_clmul_lo_lo(ax, bx));
    }

    #[inline(always)]
    pub(super) fn reduce_kara<S: Simd>(
        s: S,
        lo: S::U128,
        mid: S::U128,
        hi: S::U128,
        poly: S::U128,
    ) -> S::U128 {
        let cross = s.u128_eor3(mid, lo, hi);
        let upper = s.u128_clmul_hi_hi(hi, poly);
        let m = s.u128_xor(cross, upper);
        let spill = s.u128_xor(hi, s.u128_shr64(m));
        let lower = s.u128_clmul_lo_lo(spill, poly);
        s.u128_eor3(lo, lower, s.u128_shl64(m))
    }

    #[inline(always)]
    fn load_pair<S: Simd>(s: S, a0: u128, a1: u128) -> S::U128 {
        debug_assert!(S::U128_LANES == 2);
        let mut buf = [0u128; MAX_LANES];
        buf[0] = a0;
        buf[1] = a1;
        s.u128_load(&buf[..S::U128_LANES])
    }

    #[inline(always)]
    fn load_quad<S: Simd>(s: S, a0: u128, a1: u128, a2: u128, a3: u128) -> S::U128 {
        debug_assert!(S::U128_LANES == 4);
        let buf = [a0, a1, a2, a3];
        s.u128_load(&buf[..S::U128_LANES])
    }

    #[inline(always)]
    pub(super) fn store_vec<S: Simd>(s: S, v: S::U128, out: &mut [u128]) {
        let l = S::U128_LANES;
        if out.len() >= l {
            s.u128_store(v, &mut out[..l]);
            return;
        }
        let mut buf = [0u128; MAX_LANES];
        s.u128_store(v, &mut buf[..l]);
        out.copy_from_slice(&buf[..out.len()]);
    }

    #[inline(always)]
    pub(super) fn load_vec<S: Simd>(s: S, slice: &[u128]) -> S::U128 {
        let l = S::U128_LANES;
        if slice.len() >= l {
            return s.u128_load(&slice[..l]);
        }
        let mut buf = [0u128; MAX_LANES];
        buf[..slice.len()].copy_from_slice(slice);
        s.u128_load(&buf[..l])
    }

    /// Compact scale representation for fixed `terms` (`3` or `7`).
    /// On `U128_LANES == 1` (`Neon`/`NeonSha3`/`ArmV9`), keeps raw `[F; 7]`
    /// (112B) and runs fully unrolled `ProductSum::add` with zero call
    /// overhead or stack spills. On `U128_LANES >= 2` (`X86V3`/`X86V3C`/
    /// `X86V4C`), packs 2 or 4 terms per vector Karatsuba lane (`14` VPCLMULs
    /// for all 7 terms on `X86V3C`).
    #[derive(Clone, Copy)]
    pub(super) struct PackedScales<V> {
        b: [V; 4],
        bx: [V; 4],
    }

    impl<V: Copy> PackedScales<V> {
        #[inline(always)]
        pub(super) fn pack<S: Simd<U128 = V>>(s: S, scales: &[F], terms: usize) -> Self {
            let zero = s.u128_zero();
            let mut b = [zero; 4];
            let mut bx = [zero; 4];
            if S::U128_LANES == 2 {
                if terms == 3 {
                    b[0] = load_pair(s, scales[0].bits(), scales[1].bits());
                    b[1] = load_pair(s, scales[2].bits(), 0);
                    bx[0] = prep_kara(s, b[0]);
                    bx[1] = prep_kara(s, b[1]);
                } else {
                    debug_assert_eq!(terms, 7);
                    b[0] = load_pair(s, scales[0].bits(), scales[1].bits());
                    b[1] = load_pair(s, scales[2].bits(), scales[3].bits());
                    b[2] = load_pair(s, scales[4].bits(), scales[5].bits());
                    b[3] = load_pair(s, scales[6].bits(), 0);
                    bx[0] = prep_kara(s, b[0]);
                    bx[1] = prep_kara(s, b[1]);
                    bx[2] = prep_kara(s, b[2]);
                    bx[3] = prep_kara(s, b[3]);
                }
            } else if S::U128_LANES == 4 {
                if terms == 3 {
                    b[0] = load_quad(s, scales[0].bits(), scales[1].bits(), scales[2].bits(), 0);
                    bx[0] = prep_kara(s, b[0]);
                } else {
                    debug_assert_eq!(terms, 7);
                    b[0] = load_quad(
                        s,
                        scales[0].bits(),
                        scales[1].bits(),
                        scales[2].bits(),
                        scales[3].bits(),
                    );
                    b[1] = load_quad(s, scales[4].bits(), scales[5].bits(), scales[6].bits(), 0);
                    bx[0] = prep_kara(s, b[0]);
                    bx[1] = prep_kara(s, b[1]);
                }
            }
            Self { b, bx }
        }

        #[inline(always)]
        pub(super) fn dot<S: Simd<U128 = V>>(
            &self,
            s: S,
            coeffs: &[F],
            raw_scales: &[F],
            terms: usize,
            poly: V,
        ) -> F {
            if S::U128_LANES == 1 {
                let mut sum = super::ProductSum::default();
                if terms == 3 {
                    sum.add(coeffs[0], raw_scales[0]);
                    sum.add(coeffs[1], raw_scales[1]);
                    sum.add(coeffs[2], raw_scales[2]);
                } else {
                    debug_assert_eq!(terms, 7);
                    sum.add(coeffs[0], raw_scales[0]);
                    sum.add(coeffs[1], raw_scales[1]);
                    sum.add(coeffs[2], raw_scales[2]);
                    sum.add(coeffs[3], raw_scales[3]);
                    sum.add(coeffs[4], raw_scales[4]);
                    sum.add(coeffs[5], raw_scales[5]);
                    sum.add(coeffs[6], raw_scales[6]);
                }
                return sum.sum();
            }
            let c = F::slice_as_u128(&coeffs[..terms]);
            let mut lo = s.u128_zero();
            let mut mid = s.u128_zero();
            let mut hi = s.u128_zero();
            if terms == 3 {
                if S::U128_LANES == 2 {
                    let a0 = s.u128_load(&c[0..2]);
                    let a1 = load_pair(s, c[2], 0);
                    acc_kara_pre(
                        s,
                        &mut lo,
                        &mut mid,
                        &mut hi,
                        a0,
                        prep_kara(s, a0),
                        self.b[0],
                        self.bx[0],
                    );
                    acc_kara_pre(
                        s,
                        &mut lo,
                        &mut mid,
                        &mut hi,
                        a1,
                        prep_kara(s, a1),
                        self.b[1],
                        self.bx[1],
                    );
                } else {
                    let a0 = load_quad(s, c[0], c[1], c[2], 0);
                    acc_kara_pre(
                        s,
                        &mut lo,
                        &mut mid,
                        &mut hi,
                        a0,
                        prep_kara(s, a0),
                        self.b[0],
                        self.bx[0],
                    );
                }
            } else if S::U128_LANES == 2 {
                let a0 = s.u128_load(&c[0..2]);
                let a1 = s.u128_load(&c[2..4]);
                let a2 = s.u128_load(&c[4..6]);
                let a3 = load_pair(s, c[6], 0);
                acc_kara_pre(
                    s,
                    &mut lo,
                    &mut mid,
                    &mut hi,
                    a0,
                    prep_kara(s, a0),
                    self.b[0],
                    self.bx[0],
                );
                acc_kara_pre(
                    s,
                    &mut lo,
                    &mut mid,
                    &mut hi,
                    a1,
                    prep_kara(s, a1),
                    self.b[1],
                    self.bx[1],
                );
                acc_kara_pre(
                    s,
                    &mut lo,
                    &mut mid,
                    &mut hi,
                    a2,
                    prep_kara(s, a2),
                    self.b[2],
                    self.bx[2],
                );
                acc_kara_pre(
                    s,
                    &mut lo,
                    &mut mid,
                    &mut hi,
                    a3,
                    prep_kara(s, a3),
                    self.b[3],
                    self.bx[3],
                );
            } else {
                let a0 = s.u128_load(&c[0..4]);
                let a1 = load_quad(s, c[4], c[5], c[6], 0);
                acc_kara_pre(
                    s,
                    &mut lo,
                    &mut mid,
                    &mut hi,
                    a0,
                    prep_kara(s, a0),
                    self.b[0],
                    self.bx[0],
                );
                acc_kara_pre(
                    s,
                    &mut lo,
                    &mut mid,
                    &mut hi,
                    a1,
                    prep_kara(s, a1),
                    self.b[1],
                    self.bx[1],
                );
            }
            F::from_bits(s.u128_xor_fold(reduce_kara(s, lo, mid, hi, poly)))
        }
    }

    /// Multiply `[w0, w1, w2]` by scalar `q` using shared Karatsuba
    /// preprocessing and `S::U128_LANES`-wide carry-less multiply.
    #[inline(always)]
    pub(super) fn mul_3_by_q<S: Simd>(s: S, w: [F; 3], q: F, poly: S::U128) -> [F; 3] {
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        {
            let _ = (s, poly);
            crate::binary_field::independent_products(w, [q; 3])
        }
        #[cfg(not(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        )))]
        {
            let qv = s.u128_splat(q.bits());
            let qvx = prep_kara(s, qv);
            if S::U128_LANES == 1 {
                let mul1 = |x: F| {
                    let a = s.u128_splat(x.bits());
                    let ax = prep_kara(s, a);
                    let lo = s.u128_clmul_lo_lo(a, qv);
                    let hi = s.u128_clmul_hi_hi(a, qv);
                    let mid = s.u128_clmul_lo_lo(ax, qvx);
                    F::from_bits(s.u128_xor_fold(reduce_kara(s, lo, mid, hi, poly)))
                };
                return [mul1(w[0]), mul1(w[1]), mul1(w[2])];
            }
            let mut out = [0u128; 4];
            if S::U128_LANES == 2 {
                let a0 = load_pair(s, w[0].bits(), w[1].bits());
                let a1 = load_pair(s, w[2].bits(), 0);
                let r0 = reduce_kara(
                    s,
                    s.u128_clmul_lo_lo(a0, qv),
                    s.u128_clmul_lo_lo(prep_kara(s, a0), qvx),
                    s.u128_clmul_hi_hi(a0, qv),
                    poly,
                );
                let r1 = reduce_kara(
                    s,
                    s.u128_clmul_lo_lo(a1, qv),
                    s.u128_clmul_lo_lo(prep_kara(s, a1), qvx),
                    s.u128_clmul_hi_hi(a1, qv),
                    poly,
                );
                s.u128_store(r0, &mut out[0..2]);
                s.u128_store(r1, &mut out[2..4]);
            } else {
                let a0 = load_quad(s, w[0].bits(), w[1].bits(), w[2].bits(), 0);
                let r0 = reduce_kara(
                    s,
                    s.u128_clmul_lo_lo(a0, qv),
                    s.u128_clmul_lo_lo(prep_kara(s, a0), qvx),
                    s.u128_clmul_hi_hi(a0, qv),
                    poly,
                );
                s.u128_store(r0, &mut out[0..4]);
            }
            [
                F::from_bits(out[0]),
                F::from_bits(out[1]),
                F::from_bits(out[2]),
            ]
        }
    }

    /// Fill `out` with `Table(lo, hi).at(base + k)` for `k in 0..out.len()`,
    /// using `binary_field::mul_scalar_into` once per contiguous row segment.
    pub(super) fn fill_table_slice(lo: &[F], hi: &[F], base: usize, out: &mut [F]) {
        let width = lo.len();
        debug_assert!(width.is_power_of_two());
        let mask = width - 1;
        let shift = width.trailing_zeros();
        let mut pos = base;
        let mut rem = out;
        while !rem.is_empty() {
            let start = pos & mask;
            let take = rem.len().min(width - start);
            let scale = hi[pos >> shift];
            if scale == F::ZERO {
                rem[..take].fill(F::ZERO);
            } else if scale == F::ONE {
                rem[..take].copy_from_slice(&lo[start..start + take]);
            } else {
                crate::binary_field::mul_scalar_into(
                    &lo[start..start + take],
                    &mut rem[..take],
                    scale,
                );
            }
            pos += take;
            rem = &mut rem[take..];
        }
    }
}

/// Where a block's gates and products are in their sumchecks. Those of the
/// blocks of a group take turns, `width` apart from the `lane` of each.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Position {
    pub(super) gate: usize,
    pub(super) product: usize,
    pub(super) width: usize,
    pub(super) lane: usize,
    group: usize,
    pub(super) hidden: usize,
}

#[derive(Debug)]
pub(super) struct Layout {
    positions: Vec<Position>,
    groups: Vec<usize>,
    incoming_counts: Vec<usize>,
    coalesced_imports: Vec<Option<CoalescedImports>>,
    // A block can contribute to a temporary product of its own or through
    // an import of a derived register in an earlier block.
    temporary_dependencies: Vec<bool>,
    #[cfg(feature = "parallel-projection")]
    parallel: Option<parallel::Schedule>,
}

/// Routes that share a template component and destination may evaluate
/// it once against the sum of their lane scales.
#[derive(Debug)]
struct CoalescedImports {
    lane_sets: Vec<Vec<usize>>,
    routes: Vec<ImportRoute>,
}

#[derive(Debug)]
struct ImportRoute {
    owner: u32,
    register: u32,
    component: usize,
    scale: usize,
}

impl CoalescedImports {
    fn new(blocks: &[super::Block], ids: &[usize]) -> Option<Self> {
        let block = &blocks[ids[0]];
        let first = 1 + block.slots.len();
        let mut routes = Vec::new();
        let mut lane_sets = HashMap::new();
        let mut destinations = Vec::with_capacity(ids.len());
        for (component, _) in block.imports.iter().enumerate() {
            destinations.clear();
            destinations.extend(
                ids.iter()
                    .enumerate()
                    .map(|(lane, &id)| (blocks[id].imports[component], lane)),
            );
            destinations.sort_unstable();
            for run in destinations.chunk_by(|a, b| a.0 == b.0) {
                let ((owner, register), first_lane) = run[0];
                let scale = if run.len() == 1 {
                    first_lane
                } else {
                    let lanes: Vec<_> = run.iter().map(|&(_, lane)| lane).collect();
                    let next = lane_sets.len();
                    ids.len() + *lane_sets.entry(lanes).or_insert(next)
                };
                routes.push(ImportRoute {
                    owner,
                    register,
                    component: first + component,
                    scale,
                });
            }
        }
        if lane_sets.is_empty() {
            return None;
        }
        let mut ordered = vec![Vec::new(); lane_sets.len()];
        for (lanes, id) in lane_sets {
            ordered[id] = lanes;
        }
        routes.sort_unstable_by_key(|r| r.owner);
        Some(Self {
            lane_sets: ordered,
            routes,
        })
    }

    fn send<const N: usize>(
        &self,
        layout: &Layout,
        template: &Template<N>,
        pending: &mut [Vec<(usize, F)>],
    ) {
        let mut raw_scales = Vec::with_capacity(template.scales.len() + self.lane_sets.len());
        raw_scales.extend_from_slice(&template.scales);
        for lanes in &self.lane_sets {
            let mut sum = [F::ZERO; N];
            for &lane in lanes {
                for (out, &scale) in sum.iter_mut().zip(&template.scales[lane]) {
                    *out += scale;
                }
            }
            raw_scales.push(sum);
        }
        #[cfg(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        ))]
        {
            let terms = template.terms;
            for routes in self.routes.chunk_by(|a, b| a.owner == b.owner) {
                let queue = layout.pending_for(pending, routes[0].owner as usize);
                if terms == 7 {
                    queue.extend(routes.iter().map(|r| {
                        let c = &template.components[r.component].0;
                        let rs = &raw_scales[r.scale];
                        let mut sum = ProductSum::default();
                        sum.add(c[0], rs[0]);
                        sum.add(c[1], rs[1]);
                        sum.add(c[2], rs[2]);
                        sum.add(c[3], rs[3]);
                        sum.add(c[4], rs[4]);
                        sum.add(c[5], rs[5]);
                        sum.add(c[6], rs[6]);
                        (r.register as usize, sum.sum())
                    }));
                } else {
                    queue.extend(routes.iter().map(|r| {
                        let c = &template.components[r.component].0;
                        let rs = &raw_scales[r.scale];
                        let mut sum = ProductSum::default();
                        for (&t, &sc) in c[..terms].iter().zip(&rs[..terms]) {
                            sum.add(t, sc);
                        }
                        (r.register as usize, sum.sum())
                    }));
                }
            }
        }
        #[cfg(not(all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_feature = "aes",
            target_endian = "little"
        )))]
        {
            struct SendOp<'a, const N: usize> {
                imports: &'a CoalescedImports,
                layout: &'a Layout,
                template: &'a Template<N>,
                raw_scales: &'a [[F; N]],
                pending: &'a mut [Vec<(usize, F)>],
            }
            impl<const N: usize, S: Simd> Operation<S> for SendOp<'_, N> {
                type Output = ();
                fn portable(self, s: S) {
                    let poly = gf_simd::poly_vec(s);
                    let terms = self.template.terms;
                    let packed_scales: Vec<_> = if S::U128_LANES == 1 {
                        Vec::new()
                    } else {
                        self.raw_scales
                            .iter()
                            .map(|scale| gf_simd::PackedScales::pack(s, scale, terms))
                            .collect()
                    };
                    for routes in self.imports.routes.chunk_by(|a, b| a.owner == b.owner) {
                        let queue = self
                            .layout
                            .pending_for(self.pending, routes[0].owner as usize);
                        if S::U128_LANES == 1 {
                            queue.extend(routes.iter().map(|r| {
                                let c = &self.template.components[r.component].0;
                                let rs = &self.raw_scales[r.scale];
                                let mut sum = ProductSum::default();
                                for (&t, &sc) in c[..terms].iter().zip(&rs[..terms]) {
                                    sum.add(t, sc);
                                }
                                (r.register as usize, sum.sum())
                            }));
                        } else {
                            queue.extend(routes.iter().map(|r| {
                                let weight = packed_scales[r.scale].dot(
                                    s,
                                    &self.template.components[r.component].0[..terms],
                                    &self.raw_scales[r.scale],
                                    terms,
                                    poly,
                                );
                                (r.register as usize, weight)
                            }));
                        }
                    }
                }
            }
            zakura_simd::dispatch(SendOp {
                imports: self,
                layout,
                template,
                raw_scales: &raw_scales,
                pending,
            });
        }
    }
}

impl Layout {
    /// Reserve a block's incoming weights on the first write to its queue.
    /// Each import sends exactly one weight, and its owner is still pending.
    fn pending_for<'a>(
        &self,
        pending: &'a mut [Vec<(usize, F)>],
        owner: usize,
    ) -> &'a mut Vec<(usize, F)> {
        let queue = &mut pending[owner];
        if queue.capacity() == 0 {
            queue.reserve_exact(self.incoming_counts[owner]);
        }
        queue
    }
}

impl Plan {
    pub(super) fn grouped(&self, i: usize) -> bool {
        self.alignment
            .as_ref()
            .is_some_and(|a| a.positions[i].width > 1)
    }

    /// Where block `i` is in the sumchecks, with or without alignment.
    pub(super) fn position(&self, i: usize) -> Position {
        if let Some(layout) = &self.alignment {
            return layout.positions[i];
        }
        let block = &self.blocks[i];
        Position {
            gate: block.gate,
            product: block.product,
            width: 1,
            lane: 0,
            group: 0,
            hidden: block.hidden_start,
        }
    }

    pub(crate) fn is_aligned(&self) -> bool {
        self.alignment.is_some()
    }

    /// Groups formed, blocks in them, and the witness slots of those blocks.
    pub(in crate::circuit::binary_circuit) fn alignment_counts(&self) -> [usize; 3] {
        let Some(layout) = &self.alignment else {
            return [0; 3];
        };
        let (mut blocks, mut slots) = (0, 0);
        for (b, p) in self.blocks.iter().zip(&layout.positions) {
            if p.width > 1 {
                blocks += 1;
                slots += b.slots.len();
            }
        }
        [layout.groups.len(), blocks, slots]
    }

    pub(in crate::circuit::binary_circuit) fn align(&mut self) {
        let (gates, products, hidden_count) = (self.gates, self.products, self.temporaries);
        // A shared block must have no incoming derived contributions.
        // Writes to its final witness slots can still arrive independently.
        let mut candidates = HashMap::<_, Vec<usize>>::new();
        // Whether a block has one is all that is asked here, and a circuit
        // has an import for most of its gates. So this does not make the
        // list of what each block receives, which aligned execution has no
        // use for.
        let mut receives_derived = vec![false; self.blocks.len()];
        let mut incoming_counts = vec![0; self.blocks.len()];
        let mut temporary_dependencies = Vec::with_capacity(self.blocks.len());
        for block in &self.blocks {
            let mut needed = block.hidden_len != 0;
            for &(owner, register) in &block.imports {
                let (owner, register) = (owner as usize, register as usize);
                incoming_counts[owner] += 1;
                if !self.is_slot(owner, register) {
                    receives_derived[owner] = true;
                    needed |= temporary_dependencies[owner];
                }
            }
            temporary_dependencies.push(needed);
        }
        for (i, b) in self.blocks.iter().enumerate() {
            let end = self.blocks.get(i + 1);
            let ng = end.map_or(gates, |b| b.gate) - b.gate;
            let np = end.map_or(products, |b| b.product) - b.product;
            if ng < 64 || np < 64 || receives_derived[i] {
                continue;
            }
            // Program identity determines equality, never the order of blocks.
            let key = (
                ng,
                np,
                b.slots.len(),
                b.derived.len(),
                b.imports.len(),
                b.layered.as_ptr(),
                b.gates.as_ptr(),
                b.definitions.as_ptr(),
            );
            candidates.entry(key).or_default().push(i);
        }
        let mut runs = vec![];
        for members in candidates.values() {
            let mut rest = &members[..];
            // A lane must fit the low half of each factored equality table.
            // Keep the original layout for circuits without temporary products.
            let limit = if self.blocks[members[0]].hidden_len == 0 {
                64
            } else {
                let low = |n: usize| 1usize << n.next_power_of_two().ilog2().div_ceil(2);
                256.min(low(gates))
                    .min(low(products))
                    .min(low(hidden_count))
            };
            while rest.len() >= 8 && limit >= 8 {
                let width = 1 << rest.len().min(limit).ilog2();
                runs.push(&rest[..width]);
                rest = &rest[width..];
            }
        }
        if runs.is_empty() {
            return;
        }
        // Descending powers of two make every base a multiple of its width.
        runs.sort_unstable_by_key(|ids| (std::cmp::Reverse(ids.len()), ids[0]));
        let mut positions = vec![Position::default(); self.blocks.len()];
        let mut groups = vec![];
        let (mut gate, mut product) = (0, 0);
        let mut hidden = 0usize;
        let mut place = |ids: &[usize], group: usize, positions: &mut [Position]| {
            let first = ids[0];
            let b = &self.blocks[first];
            let end = self.blocks.get(first + 1);
            let width = ids.len();
            for (lane, &id) in ids.iter().enumerate() {
                positions[id] = Position {
                    gate,
                    product,
                    width,
                    lane,
                    group,
                    hidden,
                };
            }
            hidden += width * b.hidden_len;
            gate += width * (end.map_or(gates, |b| b.gate) - b.gate);
            product += width * (end.map_or(products, |b| b.product) - b.product);
        };
        let mut coalesced_imports = Vec::new();
        for ids in runs {
            place(ids, groups.len(), &mut positions);
            groups.push(ids[0]);
            if hidden_count != 0 {
                coalesced_imports.push(CoalescedImports::new(&self.blocks, ids));
            }
        }
        for i in 0..positions.len() {
            if positions[i].width == 0 {
                place(&[i], 0, &mut positions)
            }
        }
        assert_eq!((gate, product), (gates, products));
        // The runs of products are those of the positions before this.
        self.product_runs = Default::default();
        self.alignment = Some(Layout {
            positions,
            groups,
            incoming_counts,
            coalesced_imports,
            temporary_dependencies,
            #[cfg(feature = "parallel-projection")]
            parallel: None,
        });
    }

    pub(in crate::circuit::binary_circuit) fn absorb_alignment(
        &self,
        hash: &mut BufferedHasher<'_>,
    ) {
        if let Some(layout) = &self.alignment {
            hash.update(b"hinoki-interleaved-projections-v1");
            hash.update(&(self.blocks.len() as u64).to_le_bytes());
            for (b, p) in self.blocks.iter().zip(&layout.positions) {
                if b.hidden_len != 0 {
                    hash.update(b"hidden-order-v1");
                    for x in [p.hidden, b.hidden_start, b.hidden_len] {
                        hash.update(&(x as u64).to_le_bytes());
                    }
                }
                for value in [b.gate, b.product, p.gate, p.product, p.width, p.lane] {
                    hash.update(&(value as u64).to_le_bytes());
                }
            }
        }
    }
}

// Factored equality weights with an optional common scale on the high side.
#[derive(Clone, Copy)]
pub(super) struct Table<'a>(pub(super) &'a [F], pub(super) &'a [F]);
impl Weights for Table<'_> {
    #[inline]
    fn at(&self, i: usize) -> F {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        self.0[i & (width - 1)] * self.1[i >> width.trailing_zeros()]
    }
    // Four adjacent weights usually share the same high factor. A run
    // straddling a row boundary must use each index's own high factor.
    #[inline]
    fn four(&self, i: usize) -> [F; 4] {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        let start = i & (width - 1);
        if let Some(row) = self.0[start..].first_chunk::<4>() {
            let scale = self.1[i >> width.trailing_zeros()];
            crate::binary_field::independent_products(*row, [scale; 4])
        } else {
            std::array::from_fn(|k| self.at(i + k))
        }
    }

    #[inline]
    fn four_factored(&self, i: usize) -> Option<([F; 4], F)> {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        let start = i & (width - 1);
        self.0[start..]
            .first_chunk::<4>()
            .map(|&row| (row, self.1[i >> width.trailing_zeros()]))
    }
}

impl Table<'_> {
    // Summing equality weights over a coordinate eliminates that coordinate.
    // This also works at Boolean challenges, with no divisions.
    fn split(self, width: usize) -> (Vec<F>, Vec<F>) {
        assert!(width <= self.0.len());
        let mut lanes = vec![F::ZERO; width];
        let mut low = Vec::new();
        for chunk in self.0.chunks_exact(width) {
            let mut sum = F::ZERO;
            for (lane, &x) in lanes.iter_mut().zip(chunk) {
                *lane += x;
                sum += x
            }
            low.push(sum);
        }
        (lanes, low)
    }
}

struct Template<const N: usize> {
    components: Vec<Components<N>>,
    scales: Vec<[F; N]>,
    /// How many terms of a register can be other than zero: the first three
    /// for a group without temporary products, whose gates give it no more.
    terms: usize,
}

#[cfg(feature = "parallel-projection")]
impl<const N: usize> Template<N> {
    /// The weight of register `j` in `lane`.
    #[inline]
    fn weight(&self, j: usize, lane: usize) -> F {
        self.components[j].scaled_terms(&self.scales[lane], self.terms)
    }
}

impl<const N: usize> Components<N> {
    /// The weight in the lane that has these `scales`.
    #[inline]
    fn scaled(&self, scales: &[F; N]) -> F {
        let mut sum = ProductSum::default();
        for (&term, &scale) in self.0.iter().zip(scales) {
            sum.add(term, scale);
        }
        sum.sum()
    }

    /// [`Self::scaled`] when every term after the first `terms` is zero.
    #[cfg(feature = "parallel-projection")]
    #[inline]
    fn scaled_terms(&self, scales: &[F; N], terms: usize) -> F {
        if terms == N {
            return self.scaled(scales);
        }
        let mut sum = ProductSum::default();
        for (&term, &scale) in self.0[..terms].iter().zip(scales) {
            sum.add(term, scale);
        }
        sum.sum()
    }
}

/// The weights of the temporary products, in the order of their sumcheck, as
/// stretches of them one after another.
pub(crate) struct TemporaryWeights {
    len: usize,
    regions: Vec<(usize, RegionWeights)>,
    /// The registers of each group that the weights were read from, once
    /// every weight that the group gives itself has arrived: the terms that
    /// the gates give them. The projection after the layer starts from them.
    templates: Vec<Option<Vec<Components<3>>>>,
}

/// The weights of a stretch of temporary products.
pub(crate) enum RegionWeights {
    /// Those of a group, a row of lanes after another. A weight is the sum of
    /// the three products of a term of its row and that term of its lane's
    /// scales. The lanes are a power of two of them, two at least.
    Rows {
        rows: Vec<[F; 3]>,
        scales: Vec<[F; 3]>,
    },
    /// One for each product.
    Each(Vec<F>),
}

impl RegionWeights {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Rows { rows, scales } => rows.len() * scales.len(),
            Self::Each(weights) => weights.len(),
        }
    }
}

impl TemporaryWeights {
    /// The weights of `len` products from the stretches that start at the
    /// given products, or `None` unless they are in order, cover the
    /// products, each start at an even product, and have rows of a power of
    /// two of lanes. A pair of products is then in one row.
    pub(crate) fn new(len: usize, regions: Vec<(usize, RegionWeights)>) -> Option<Self> {
        let mut end = 0;
        for (start, weights) in &regions {
            let lanes = match weights {
                RegionWeights::Rows { scales, .. } => scales.len(),
                RegionWeights::Each(_) => 2,
            };
            if *start != end || start % 2 != 0 || lanes < 2 || !lanes.is_power_of_two() {
                return None;
            }
            end += weights.len();
        }
        (end == len).then_some(Self {
            len,
            regions,
            templates: Vec::new(),
        })
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The first product of each stretch, and the stretch.
    pub(crate) fn regions(&self) -> &[(usize, RegionWeights)] {
        &self.regions
    }

    /// The weight of product `i`.
    pub(crate) fn at(&self, i: usize) -> F {
        let region = self.regions.partition_point(|(start, _)| *start <= i) - 1;
        let (start, weights) = &self.regions[region];
        match weights {
            RegionWeights::Rows { rows, scales } => {
                let (row, lane) = ((i - start) / scales.len(), (i - start) % scales.len());
                Components(rows[row]).scaled(&scales[lane])
            }
            RegionWeights::Each(weights) => weights[i - start],
        }
    }
}

enum Templates {
    Ordinary(Vec<Template<3>>),
    Layered(Vec<Template<7>>),
}

impl Plan {
    pub(crate) fn aligned_project(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        self.layer_project(g, l, order, None, None)
    }

    pub(crate) fn layer_project(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
        hidden: Option<(&[F], &[F], F, F)>,
        weights: Option<&TemporaryWeights>,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let shared = order.is_some();
        // Choose the width once per proof. Ordinary circuits never allocate
        // or evaluate the four additional terms for temporary products.
        match (hidden, weights) {
            (None, _) => {
                let templates = self.group_templates(g, l, None)?;
                self.project_with(g, l, shared, None, &[], templates, Templates::Ordinary)
            }
            (Some(hidden), None) => {
                let templates = self.group_templates(g, l, Some(hidden))?;
                self.project_with(
                    g,
                    l,
                    shared,
                    Some(hidden),
                    &self.alignment.as_ref()?.coalesced_imports,
                    templates,
                    Templates::Layered,
                )
            }
            (Some(hidden), Some(weights)) => {
                let templates = self.layer_templates(g, l, hidden, weights)?;
                self.project_with(
                    g,
                    l,
                    shared,
                    Some(hidden),
                    &[],
                    templates,
                    Templates::Layered,
                )
            }
        }
    }

    /// The weight that the gates give each temporary product, in the order of
    /// their sumcheck. Those of a group stay the rows and lanes that they are
    /// products of.
    pub(crate) fn temporary_weights(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
    ) -> Option<TemporaryWeights> {
        const ZERO: Components<3> = Components([F::ZERO; 3]);
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);

        // Aligned groups receive no contributions to derived registers.
        // Evaluate their templates once and give each group its own weights.
        let mut needed_groups = vec![false; layout.groups.len()];
        for (&needed, p) in layout.temporary_dependencies.iter().zip(&layout.positions) {
            if needed && p.width > 1 {
                needed_groups[p.group] = true;
            }
        }
        let jobs: Vec<_> = layout.groups.iter().zip(needed_groups).collect();
        let groups: Vec<_> = jobs
            .into_par_iter()
            .map(|(&i, needed)| {
                if !needed {
                    return None;
                }
                let b = &self.blocks[i];
                let p = layout.positions[i];
                let (mut template, _) = b.evaluate_template::<3>(p, gates, products, None);
                let mut rows = vec![[F::ZERO; 3]; b.hidden_len];
                if b.hidden_len == 0 {
                    b.propagate(&mut template.components);
                } else {
                    b.layer_propagate(&mut template.components, |k, weight| {
                        rows[k] = weight.0;
                        [ZERO; 2]
                    });
                }
                Some((template, rows))
            })
            .collect();

        // The groups are first among the temporary products, one after
        // another, and the other blocks have theirs after them.
        let mut regions = Vec::new();
        let mut grouped = 0;
        for &i in &layout.groups {
            let p = layout.positions[i];
            let len = self.blocks[i].hidden_len * p.width;
            if len != 0 && p.hidden != grouped {
                return None;
            }
            grouped += len;
        }
        let mut each = vec![F::ZERO; self.temporaries.checked_sub(grouped)?];

        let mut pending = vec![Vec::new(); self.blocks.len()];
        let mut work = Vec::new();
        for (i, b) in self.blocks.iter().enumerate().rev() {
            if !layout.temporary_dependencies[i] {
                continue;
            }
            let p = layout.positions[i];
            if p.width > 1 {
                let (template, _) = groups[p.group].as_ref().expect("needed group");
                let imports = &template.components[b.imports_start()..];
                self.route_temporary_imports(layout, b, &mut pending, |j| {
                    imports[j].scaled(&template.scales[p.lane])
                });
                continue;
            }

            work.clear();
            work.resize(b.work_len(), F::ZERO);
            b.evaluate_at(&mut work, &gates, &products, p.gate, p.product);
            for (register, weight) in std::mem::take(&mut pending[i]) {
                work[register] += weight;
            }
            if b.hidden_len == 0 {
                b.propagate(&mut work);
            } else {
                let own = each.get_mut(p.hidden.checked_sub(grouped)?..)?;
                let own = own.get_mut(..b.hidden_len)?;
                b.layer_propagate(&mut work, |k, w| {
                    own[k] = w;
                    [F::ZERO; 2]
                });
            }
            self.route_temporary_imports(layout, b, &mut pending, |j| work[b.imports_start() + j]);
        }
        let mut templates = Vec::with_capacity(groups.len());
        for (&i, group) in layout.groups.iter().zip(groups) {
            let Some((template, rows)) = group else {
                templates.push(None);
                continue;
            };
            if !rows.is_empty() {
                let start = layout.positions[i].hidden;
                let scales = template.scales;
                regions.push((start, RegionWeights::Rows { rows, scales }));
            }
            templates.push(Some(template.components));
        }
        if !each.is_empty() {
            regions.push((grouped, RegionWeights::Each(each)));
        }
        let mut weights = TemporaryWeights::new(self.temporaries, regions)?;
        weights.templates = templates;
        Some(weights)
    }

    fn route_temporary_imports(
        &self,
        layout: &Layout,
        block: &super::Block,
        pending: &mut [Vec<(usize, F)>],
        weight: impl Fn(usize) -> F,
    ) {
        for (i, &(owner, register)) in block.imports.iter().enumerate() {
            let (owner, register) = (owner as usize, register as usize);
            if layout.temporary_dependencies[owner] && !self.is_slot(owner, register) {
                pending[owner].push((register, weight(i)));
            }
        }
    }

    /// The template of each group: its registers once every weight that the
    /// group gives itself has arrived, as the terms that a lane's scales
    /// multiply, with the slots and then the imports after the constant.
    fn group_templates<const N: usize>(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        hidden: Option<(&[F], &[F], F, F)>,
    ) -> Option<Vec<Template<N>>> {
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);
        // A group's registers are evaluated in storage that the next group
        // of the worker uses again, and only the slots and the imports are
        // kept. The registers of the groups together are several times what
        // is kept, and storage that large is new to the process each time.
        let longest = |layered: bool| {
            (layout.groups.iter().map(|&i| &self.blocks[i]))
                .filter(|b| (b.hidden_len != 0) == layered)
                .map(|b| b.work_len())
                .max()
                .unwrap_or(0)
        };
        let (max_work, max_layered_work) = (
            layout
                .groups
                .iter()
                .map(|&i| self.blocks[i].work_len())
                .max()
                .unwrap_or(0),
            longest(true),
        );
        let max_hidden = layout
            .groups
            .iter()
            .map(|&i| self.blocks[i].hidden_len)
            .max()
            .unwrap_or(0);
        // For N == 7 layered groups, evaluate gates using 3 components (48B/reg
        // instead of 112B/reg) and keep the 4 temporary-layer components in a
        // separate slice so zero-valued terms are never read or XORed.
        struct Scratch {
            low: Vec<Components<3>>,
            high: Vec<Components<4>>,
            q_buf: Vec<F>,
        }
        let template = |scratch: &mut Scratch, i: usize| -> Option<Template<N>> {
            let b = &self.blocks[i];
            let p = layout.positions[i];
            let kept = 1 + b.slots.len() + b.imports.len();
            scratch
                .low
                .reserve_exact(max_work.saturating_sub(scratch.low.len()));
            let (lanes, _) =
                b.evaluate_template_in::<3>(&mut scratch.low, p, gates, products, None);
            if b.hidden_len == 0 {
                b.propagate(&mut scratch.low);
                let (first, imports) = scratch.low.split_at(b.imports_start());
                let components = (first[..1 + b.slots.len()].iter().chain(imports))
                    .map(|register| {
                        let mut terms = [F::ZERO; N];
                        terms[..3].copy_from_slice(&register.0);
                        Components(terms)
                    })
                    .collect();
                let scales = (lanes.iter())
                    .map(|lane| {
                        let mut scales = [F::ZERO; N];
                        scales[..3].copy_from_slice(lane);
                        scales
                    })
                    .collect();
                return Some(Template {
                    components,
                    scales,
                    terms: N.min(3),
                });
            }
            let (hlo, hi, left, right) = hidden?;
            debug_assert_eq!(N, 7);
            let (hs, hl) = Table(hlo, hi).split(p.width);
            // Reuse gate/product lane sums already computed in `lanes` (`[x, y, xy]`).
            let scales = (lanes.iter().zip(hs))
                .map(|(lane, z)| {
                    super::Block::scales_of_lane(lane[0], lane[1], Some([left * z, right * z]))
                })
                .collect();
            scratch
                .high
                .reserve_exact(max_layered_work.saturating_sub(scratch.high.len()));
            scratch.high.clear();
            scratch.high.resize(b.work_len(), Components([F::ZERO; 4]));
            scratch
                .q_buf
                .reserve_exact(max_hidden.saturating_sub(scratch.q_buf.len()));
            scratch.q_buf.clear();
            scratch.q_buf.resize(b.hidden_len, F::ZERO);
            gf_simd::fill_table_slice(&hl, hi, p.hidden / p.width, &mut scratch.q_buf);

            struct PropOp<'a> {
                block: &'a super::Block,
                low: &'a mut [Components<3>],
                high: &'a mut [Components<4>],
                q_buf: &'a [F],
            }
            impl<S: Simd> Operation<S> for PropOp<'_> {
                type Output = ();
                fn portable(self, s: S) {
                    let poly = gf_simd::poly_vec(s);
                    let mut code = &*self.block.layered;
                    let mut cursor = self.block.hidden_len;
                    for j in (1 + self.block.slots.len()..self.block.imports_start()).rev() {
                        let w_lo = self.low[j].0;
                        let w_hi = self.high[j].0;
                        let hi_nz =
                            (w_hi[0].bits() | w_hi[1].bits() | w_hi[2].bits() | w_hi[3].bits())
                                != 0;
                        let header = code[0];
                        let nonlinear = header & super::PRODUCT != 0;
                        let n = (header & !super::PRODUCT) as usize;
                        let dsts = &code[1..1 + n];
                        code = &code[1 + n..];
                        if hi_nz {
                            for &idx in dsts {
                                let idx = idx as usize;
                                let lo_dst = &mut self.low[idx].0;
                                lo_dst[0] += w_lo[0];
                                lo_dst[1] += w_lo[1];
                                lo_dst[2] += w_lo[2];
                                let hi_dst = &mut self.high[idx].0;
                                hi_dst[0] += w_hi[0];
                                hi_dst[1] += w_hi[1];
                                hi_dst[2] += w_hi[2];
                                hi_dst[3] += w_hi[3];
                            }
                        } else {
                            for &idx in dsts {
                                let lo_dst = &mut self.low[idx as usize].0;
                                lo_dst[0] += w_lo[0];
                                lo_dst[1] += w_lo[1];
                                lo_dst[2] += w_lo[2];
                            }
                        }
                        if nonlinear {
                            cursor -= 1;
                            let q = self.q_buf[cursor];
                            let na = (code[0] & !super::PRODUCT) as usize;
                            for &idx in &code[1..1 + na] {
                                self.high[idx as usize].0[0] += q;
                            }
                            code = &code[1 + na..];
                            let nb = (code[0] & !super::PRODUCT) as usize;
                            let b_terms = gf_simd::mul_3_by_q(s, w_lo, q, poly);
                            for &idx in &code[1..1 + nb] {
                                let hi_dst = &mut self.high[idx as usize].0;
                                hi_dst[1] += b_terms[0];
                                hi_dst[2] += b_terms[1];
                                hi_dst[3] += b_terms[2];
                            }
                            code = &code[1 + nb..];
                        }
                    }
                    assert!(code.is_empty() && cursor == 0);
                }
            }
            zakura_simd::dispatch(PropOp {
                block: b,
                low: &mut scratch.low,
                high: &mut scratch.high,
                q_buf: &scratch.q_buf,
            });
            let mut components = Vec::with_capacity(kept);
            components.extend(
                scratch.low[..1 + b.slots.len()]
                    .iter()
                    .zip(&scratch.high[..1 + b.slots.len()])
                    .chain(
                        scratch.low[b.imports_start()..b.work_len()]
                            .iter()
                            .zip(&scratch.high[b.imports_start()..b.work_len()]),
                    )
                    .map(|(lo, hi)| {
                        Components(
                            [
                                lo.0[0], lo.0[1], lo.0[2], hi.0[0], hi.0[1], hi.0[2], hi.0[3],
                            ]
                            .as_slice()
                            .try_into()
                            .unwrap(),
                        )
                    }),
            );
            Some(Template {
                components,
                scales,
                terms: N,
            })
        };
        // A worker takes every group that is its number after a multiple of
        // the workers, one after another in one storage.
        let groups = &layout.groups;
        let workers = crate::multicore::current_num_threads().clamp(1, groups.len().max(1));
        let parts: Vec<Vec<_>> = (0..workers)
            .into_par_iter()
            .map(|worker| {
                let mut scratch = Scratch {
                    low: Vec::new(),
                    high: Vec::new(),
                    q_buf: Vec::new(),
                };
                let own = groups.iter().skip(worker).step_by(workers);
                own.map(|&i| template(&mut scratch, i)).collect()
            })
            .collect();
        let mut parts: Vec<_> = parts.into_iter().map(Vec::into_iter).collect();
        (0..groups.len())
            .map(|at| parts[at % workers].next()?)
            .collect()
    }

    /// [`Self::group_templates`] with a layer of temporary products, for the
    /// prover, which has `weights` from the same weights of the gates and
    /// products.
    ///
    /// The first three terms of a register are what the gates give it, and
    /// the layer adds to the other four only. The weights of the temporary
    /// products were made from the first three, which are kept there, so
    /// that only the other four are still to send through the group.
    fn layer_templates(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        (lo, hi, left, right): (&[F], &[F], F, F),
        weights: &TemporaryWeights,
    ) -> Option<Vec<Template<7>>> {
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);
        let jobs: Vec<_> = layout.groups.iter().enumerate().collect();
        jobs.into_par_iter()
            .map(|(group, &i)| {
                let b = &self.blocks[i];
                let p = layout.positions[i];
                let kept = weights.templates.get(group).and_then(Option::as_ref);
                // A group that no temporary product depends on has no layer
                // either, and its template is made here.
                let made = match kept {
                    Some(_) => None,
                    None if b.hidden_len == 0 => {
                        let (mut template, _) = b.evaluate_template::<3>(p, gates, products, None);
                        b.propagate(&mut template.components);
                        Some(template.components)
                    }
                    None => return None,
                };
                let first = kept.or(made.as_ref())?;
                if first.len() != b.work_len() {
                    return None;
                }
                let (hs, hl) = if b.hidden_len == 0 {
                    Default::default()
                } else {
                    Table(lo, hi).split(p.width)
                };
                let scales = super::Block::lane_scales(p.width, gates, products, &hs);
                let mut others = Vec::new();
                if b.hidden_len != 0 {
                    others.resize(b.work_len(), Components([F::ZERO; 4]));
                    b.layer_propagate_at(&mut others, |k, j, _| {
                        let q = Table(&hl, hi).at(p.hidden / p.width + k);
                        let scale = q * right;
                        let [x, y, z] = first[j].0.map(|term| term * scale);
                        [
                            Components([q * left, F::ZERO, F::ZERO, F::ZERO]),
                            Components([F::ZERO, x, y, z]),
                        ]
                    });
                }
                let kept = (0..1 + b.slots.len()).chain(b.imports_start()..b.work_len());
                let components = kept
                    .map(|j| {
                        let mut terms = [F::ZERO; 7];
                        terms[..3].copy_from_slice(&first[j].0);
                        if let Some(others) = others.get(j) {
                            terms[3..].copy_from_slice(&others.0);
                        }
                        Components(terms)
                    })
                    .collect();
                let terms = if b.hidden_len == 0 { 3 } else { 7 };
                Some(Template {
                    components,
                    scales,
                    terms,
                })
            })
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn project_with<const N: usize>(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        shared: bool,
        hidden: Option<(&[F], &[F], F, F)>,
        coalesced_imports: &[Option<CoalescedImports>],
        templates: Vec<Template<N>>,
        store: fn(Vec<Template<N>>) -> Templates,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);

        // The schedule covers circuits without temporary products only.
        #[cfg(feature = "parallel-projection")]
        if let Some(schedule) = &layout.parallel
            && hidden.is_none()
            && crate::multicore::current_num_threads() > 1
        {
            let tables = [gates, products];
            return Some(schedule.evaluate(self, layout, tables, shared, templates, store));
        }

        let bits = self
            .blocks
            .iter()
            .zip(&layout.positions)
            .filter(|(_, p)| p.width == 1 || !shared)
            .map(|(b, _)| b.slots.len())
            .sum();
        let mut buffer = Vec::with_capacity(bits);
        let mut scratch = Vec::new();
        #[cfg(test)]
        let mut storage = tests::StoragePaths::default();
        let mut offsets = vec![0; self.blocks.len()];
        let mut updates = Vec::new();
        let mut pending = vec![vec![]; self.blocks.len()];
        // Grouped blocks receive updates only to committed slots. Their
        // imports can be sent together before the reverse walk.
        for (imports, template) in coalesced_imports.iter().zip(&templates) {
            if let Some(imports) = imports {
                imports.send(layout, template, &mut pending);
            }
        }
        // Precompute `hi * left` and `hi * right` once for ungrouped temporary
        // products so each hidden product needs 2 multiplies instead of 3,
        // without allocating per-block `q` buffers that thrash L1 cache.
        let (hi_left, hi_right) = if let Some((_, hi, left, right)) = hidden {
            let mut hl = vec![F::ZERO; hi.len()];
            let mut hr = vec![F::ZERO; hi.len()];
            crate::binary_field::mul_scalar_into(hi, &mut hl, left);
            crate::binary_field::mul_scalar_into(hi, &mut hr, right);
            (hl, hr)
        } else {
            (Vec::new(), Vec::new())
        };
        let mut constant = F::ZERO;
        for (i, b) in self.blocks.iter().enumerate().rev() {
            let p = layout.positions[i];
            let n = b.slots.len();
            let start = buffer.len();
            offsets[i] = start;
            if p.width == 1 {
                let mut evaluate = |work: &mut [F]| {
                    b.evaluate_at(work, &gates, &products, p.gate, p.product);
                    if b.hidden_len == 0 {
                        let incoming = std::mem::take(&mut pending[i]);
                        constant += b.finish(work, incoming, |owner, register, weight| {
                            layout
                                .pending_for(&mut pending, owner)
                                .push((register, weight));
                        });
                    } else {
                        for (reg, w) in std::mem::take(&mut pending[i]) {
                            work[reg] += w;
                        }
                        let (lo, _, _, _) = hidden?;
                        let width = lo.len();
                        let mask = width - 1;
                        let shift = width.trailing_zeros();
                        b.layer_propagate(work, |k, w| {
                            let idx = p.hidden + k;
                            let row = lo[idx & mask];
                            let col = idx >> shift;
                            let [a, qr] = crate::binary_field::independent_products(
                                [row; 2],
                                [hi_left[col], hi_right[col]],
                            );
                            [a, qr * w]
                        });
                        for (&(owner, r), &w) in b.imports.iter().zip(&work[b.imports_start()..]) {
                            layout
                                .pending_for(&mut pending, owner as usize)
                                .push((r as usize, w));
                        }
                        constant += work[0];
                    }
                    Some(())
                };
                // Keep the returned buffer sized for outputs. Only blocks that
                // outgrow its unfinished tail need separate temporary storage.
                let base = start.saturating_sub(1);
                if b.work_len() > bits - base {
                    scratch.clear();
                    scratch.resize(b.work_len(), F::ZERO);
                    #[cfg(test)]
                    {
                        storage.scratch = true;
                    }
                    evaluate(&mut scratch)?;
                    buffer.extend_from_slice(&scratch[1..1 + n]);
                    continue;
                }
                // Register zero holds the constant. Borrow the last finished
                // slot for it, or shift just the initial block into place.
                buffer.resize(base + b.work_len(), F::ZERO);
                let work = &mut buffer[base..];
                let saved = std::mem::replace(&mut work[0], F::ZERO);
                #[cfg(test)]
                {
                    storage.in_place = true;
                }
                evaluate(work)?;
                if start == 0 {
                    work.copy_within(1..1 + n, 0);
                } else {
                    work[0] = saved;
                }
                buffer.truncate(start + n);
                continue;
            }
            let t = &templates[p.group];
            let coalesced = coalesced_imports.get(p.group).is_some_and(Option::is_some);
            #[cfg(all(
                target_arch = "aarch64",
                target_feature = "neon",
                target_feature = "aes",
                target_endian = "little"
            ))]
            {
                let terms = t.terms;
                let rs = &t.scales[p.lane];
                let combine = |j: usize| {
                    let c = &t.components[j].0;
                    let mut sum = ProductSum::default();
                    if terms == 7 {
                        sum.add(c[0], rs[0]);
                        sum.add(c[1], rs[1]);
                        sum.add(c[2], rs[2]);
                        sum.add(c[3], rs[3]);
                        sum.add(c[4], rs[4]);
                        sum.add(c[5], rs[5]);
                        sum.add(c[6], rs[6]);
                    } else {
                        for (&term, &sc) in c[..terms].iter().zip(&rs[..terms]) {
                            sum.add(term, sc);
                        }
                    }
                    sum.sum()
                };
                constant += combine(0);
                if shared {
                    if !pending[i].is_empty() {
                        updates.push((i, std::mem::take(&mut pending[i])));
                    }
                } else {
                    buffer.resize(start + n, F::ZERO);
                    let output = &mut buffer[start..];
                    for (j, w) in output.iter_mut().enumerate() {
                        *w = combine(j + 1);
                    }
                    for (register, weight) in std::mem::take(&mut pending[i]) {
                        output[register - 1] += weight;
                    }
                }
                if !coalesced {
                    let mut first = 1 + n;
                    for run in b.imports.chunk_by(|a, b| a.0 == b.0) {
                        layout.pending_for(&mut pending, run[0].0 as usize).extend(
                            run.iter()
                                .enumerate()
                                .map(|(j, &(_, r))| (r as usize, combine(first + j))),
                        );
                        first += run.len();
                    }
                }
            }
            #[cfg(not(all(
                target_arch = "aarch64",
                target_feature = "neon",
                target_feature = "aes",
                target_endian = "little"
            )))]
            {
                struct CombineOp<'a, const N: usize> {
                    template: &'a Template<N>,
                    lane: usize,
                    slots: usize,
                    shared: bool,
                    imports: &'a [(u32, u32)],
                    coalesced: bool,
                    layout: &'a Layout,
                    pending: &'a mut [Vec<(usize, F)>],
                    output: Option<&'a mut [F]>,
                    block_id: usize,
                    updates: &'a mut Vec<(usize, Vec<(usize, F)>)>,
                }
                impl<const N: usize, S: Simd> Operation<S> for CombineOp<'_, N> {
                    type Output = F;
                    fn portable(self, s: S) -> F {
                        let t = self.template;
                        let terms = t.terms;
                        let raw_scales = &t.scales[self.lane];
                        let poly = gf_simd::poly_vec(s);
                        let packed = if S::U128_LANES == 1 {
                            None
                        } else {
                            Some(gf_simd::PackedScales::pack(s, raw_scales, terms))
                        };
                        let combine = |j: usize| {
                            let c = &t.components[j].0;
                            if let Some(ref p) = packed {
                                p.dot(s, &c[..terms], raw_scales, terms, poly)
                            } else {
                                let mut sum = ProductSum::default();
                                for (&term, &sc) in c[..terms].iter().zip(&raw_scales[..terms]) {
                                    sum.add(term, sc);
                                }
                                sum.sum()
                            }
                        };
                        let c0 = combine(0);
                        if self.shared {
                            if !self.pending[self.block_id].is_empty() {
                                self.updates.push((
                                    self.block_id,
                                    std::mem::take(&mut self.pending[self.block_id]),
                                ));
                            }
                        } else if let Some(output) = self.output {
                            for (j, w) in output.iter_mut().enumerate() {
                                *w = combine(j + 1);
                            }
                            for (register, weight) in
                                std::mem::take(&mut self.pending[self.block_id])
                            {
                                output[register - 1] += weight;
                            }
                        }
                        if !self.coalesced {
                            let mut first = 1 + self.slots;
                            for run in self.imports.chunk_by(|a, b| a.0 == b.0) {
                                self.layout
                                    .pending_for(self.pending, run[0].0 as usize)
                                    .extend(
                                        run.iter()
                                            .enumerate()
                                            .map(|(j, &(_, r))| (r as usize, combine(first + j))),
                                    );
                                first += run.len();
                            }
                        }
                        c0
                    }
                }
                let output = if shared {
                    None
                } else {
                    buffer.resize(start + n, F::ZERO);
                    Some(&mut buffer[start..])
                };
                constant += zakura_simd::dispatch(CombineOp {
                    template: t,
                    lane: p.lane,
                    slots: n,
                    shared,
                    imports: &b.imports,
                    coalesced,
                    layout,
                    pending: &mut pending,
                    output,
                    block_id: i,
                    updates: &mut updates,
                });
            }
        }
        assert_eq!(buffer.len(), bits);
        Some((
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: Some(std::borrow::Cow::Owned(offsets)),
                shared: shared.then_some(slots::Shared {
                    templates: store(templates),
                    updates,
                    #[cfg(test)]
                    storage,
                }),
            },
            constant,
        ))
    }
}

impl super::Block {
    fn evaluate_template<const N: usize>(
        &self,
        position: Position,
        gates: Table<'_>,
        products: Table<'_>,
        hidden: Option<(Table<'_>, [F; 2])>,
    ) -> (Template<N>, Vec<F>) {
        let mut components = Vec::new();
        let terms = if hidden.is_some() { N } else { N.min(3) };
        let (scales, hl) =
            self.evaluate_template_in(&mut components, position, gates, products, hidden);
        (
            Template {
                components,
                scales,
                terms,
            },
            hl,
        )
    }

    /// The registers of a group from its gates, in `components`, which is
    /// cleared first, with the scales of its lanes and the weights of the
    /// temporary products that its lanes share.
    fn evaluate_template_in<const N: usize>(
        &self,
        components: &mut Vec<Components<N>>,
        position: Position,
        gates: Table<'_>,
        products: Table<'_>,
        hidden: Option<(Table<'_>, [F; 2])>,
    ) -> (Vec<[F; N]>, Vec<F>) {
        let width = position.width;
        let (gs, gl) = gates.split(width);
        let (ls, ll) = products.split(width);
        let (hs, hl) = hidden.map_or_else(Default::default, |(table, _)| table.split(width));
        let scales = (gs.into_iter().zip(ls).enumerate())
            .map(|(lane, (x, y))| {
                let layer = hidden.map(|(_, [left, right])| {
                    let z = hs[lane];
                    [left * z, right * z]
                });
                Self::scales_of_lane(x, y, layer)
            })
            .collect();
        // The first three components seed the gates. The remaining four
        // carry the temporary layer's left factor and weighted right factor.
        components.clear();
        components.resize(self.work_len(), Components([F::ZERO; N]));
        self.evaluate_at(
            components,
            &Table(&gl, gates.1),
            &Table(&ll, products.1),
            position.gate / width,
            position.product / width,
        );
        (scales, hl)
    }

    /// The three gate scales and the four scales for a temporary layer.
    fn scales_of_lane<const N: usize>(x: F, y: F, layer: Option<[F; 2]>) -> [F; N] {
        let mut scales = [F::ZERO; N];
        let xy = x * y;
        scales[..3].copy_from_slice(&[x, y, xy]);
        if let Some([left, right]) = layer {
            scales[3..].copy_from_slice(&[left, right * x, right * y, right * xy]);
        }
        scales
    }

    /// The scales of each lane of a group of `width` blocks, with a layer of
    /// temporary products if `hidden` has its lanes.
    fn lane_scales<const N: usize>(
        width: usize,
        gates: Table<'_>,
        products: Table<'_>,
        hidden: &[F],
    ) -> Vec<[F; N]> {
        let (gs, _) = gates.split(width);
        let (ls, _) = products.split(width);
        (gs.into_iter().zip(ls).enumerate())
            .map(|(lane, (x, y))| Self::scales_of_lane(x, y, hidden.get(lane).map(|&z| [z; 2])))
            .collect()
    }

    fn layer_propagate<C: super::execute::Coefficient>(
        &self,
        work: &mut [C],
        mut weights: impl FnMut(usize, C) -> [C; 2],
    ) {
        self.layer_propagate_at(work, |k, _, w| weights(k, w))
    }

    /// Send the weight of each derived register on, from the last one, and
    /// for a temporary product also the two weights that `weights` gives for
    /// the product, the register and its weight.
    fn layer_propagate_at<C: super::execute::Coefficient>(
        &self,
        work: &mut [C],
        mut weights: impl FnMut(usize, usize, C) -> [C; 2],
    ) {
        let mut code = &*self.layered;
        let mut cursor = self.hidden_len;
        for j in (1 + self.slots.len()..self.imports_start()).rev() {
            let w = work[j];
            let nonlinear = code[0] & super::PRODUCT != 0;
            let mut send = |v: C| {
                let n = (code[0] & !super::PRODUCT) as usize;
                for &idx in &code[1..1 + n] {
                    work[idx as usize] += v;
                }
                code = &code[1 + n..];
            };
            send(w);
            if nonlinear {
                cursor -= 1;
                for v in weights(cursor, j, w) {
                    send(v);
                }
            }
        }
        assert!(code.is_empty() && cursor == 0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batched_weights_match_individual_lookups_across_rows() {
        let high = [F::ONE, F::ZERO, F::from_bits(u128::MAX), F::from_bits(7)];
        let low = std::array::from_fn::<_, 8, _>(|i| F::from_bits((i as u128 + 1) << 120));
        for width in [1, 2, 4, 8] {
            let table = Table(&low[..width], &high);
            for i in 0..=width * high.len() - 4 {
                assert_eq!(table.four(i), std::array::from_fn(|k| table.at(i + k)));
            }
        }
    }

    #[test]
    fn gf_simd_dot_and_mul3_consistent_across_all_backends() {
        struct CheckOp {
            c3: [F; 3],
            s3: [F; 3],
            c7: [F; 7],
            s7: [F; 7],
            q: F,
        }
        impl<S: Simd> Operation<S> for CheckOp {
            type Output = (F, F, [F; 3]);
            fn portable(self, s: S) -> Self::Output {
                let poly = gf_simd::poly_vec(s);
                let p3 = gf_simd::PackedScales::pack(s, &self.s3, 3);
                let p7 = gf_simd::PackedScales::pack(s, &self.s7, 7);
                (
                    p3.dot(s, &self.c3, &self.s3, 3, poly),
                    p7.dot(s, &self.c7, &self.s7, 7, poly),
                    gf_simd::mul_3_by_q(s, self.c3, self.q, poly),
                )
            }
        }
        let mut seed = 0x243f_6a88_85a3_08d3_u128;
        let mut next = || {
            seed = seed
                .wrapping_mul(0x2545_f491_4f6c_dd1d)
                .wrapping_add(0x9e37_79b9_7f4a_7c15);
            F::from_bits(seed ^ (seed.rotate_left(61)))
        };
        for _ in 0..16 {
            let c3 = std::array::from_fn(|_| next());
            let s3 = std::array::from_fn(|_| next());
            let c7 = std::array::from_fn(|_| next());
            let s7 = std::array::from_fn(|_| next());
            let q = next();
            let expected = (
                c3.iter()
                    .zip(&s3)
                    .fold(F::ZERO, |acc, (&a, &b)| acc + a * b),
                c7.iter()
                    .zip(&s7)
                    .fold(F::ZERO, |acc, (&a, &b)| acc + a * b),
                c3.map(|a| a * q),
            );
            zakura_simd::check_consistent(|| CheckOp { c3, s3, c7, s7, q });
            let actual = zakura_simd::dispatch(CheckOp { c3, s3, c7, s7, q });
            assert_eq!(actual, expected);
        }
    }

    impl Plan {
        /// The sumcheck positions of the gates, of their products and of the
        /// temporary products, in the order the circuit was built.
        pub(crate) fn permutations(&self) -> [Vec<u32>; 3] {
            let mut positions = [(); 3].map(|()| Vec::new());
            for i in 0..self.blocks.len() {
                let p = self.position(i);
                let next = self.blocks.get(i + 1);
                let ends = next.map_or([self.gates, self.products, self.temporaries], |b| {
                    [b.gate, b.product, b.hidden_start]
                });
                let firsts = [p.gate, p.product, p.hidden];
                for ((map, end), first) in positions.iter_mut().zip(ends).zip(firsts) {
                    let count = end - map.len();
                    map.extend((0..count).map(|k| (first + p.lane + k * p.width) as u32));
                }
            }
            positions
        }
    }

    use super::super::PRODUCT;
    use crate::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire};

    // The ripple-carry addition of the BLAKE2 gadget: each carry is
    // x + (x + y)(x + carry), and each sum bit is a derived form.
    fn add(b: &mut BinaryCircuitBuilder, x: &[BinaryWire], y: &[BinaryWire]) -> Vec<BinaryWire> {
        let mut carry = BinaryWire::constant(false);
        (0..x.len())
            .map(|i| {
                let p = x[i].clone().xor(&y[i]).unwrap();
                let sum = p.clone().xor(&carry).unwrap();
                if i + 1 < x.len() {
                    let other = x[i].clone().xor(&carry).unwrap();
                    carry = b.assign(x[i].clone(), Some([p, other])).unwrap();
                }
                b.derive(sum).unwrap()
            })
            .collect()
    }

    fn rotate_xor(x: &[BinaryWire], y: &[BinaryWire], r: usize) -> Vec<BinaryWire> {
        (0..x.len())
            .map(|i| {
                let j = (i + r) % x.len();
                x[j].clone().xor(&y[j]).unwrap()
            })
            .collect()
    }

    // Identical blocks shaped like half a BLAKE2 mixing step over 64-bit
    // words. Each block reads only the committed outputs of the block
    // before it, so all of them qualify for groups. Adding a fresh word
    // to a sum computed in the same block compiles into one merged carry
    // run per addition.
    fn mixing_blocks(blocks: usize) -> BinaryCircuit {
        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut state: Vec<Vec<BinaryWire>> = (0..5)
            .map(|_| (0..64).map(|_| b.input().unwrap()).collect())
            .collect();
        b.projection_boundary();
        for _ in 0..blocks {
            let [x, y, z, w, m] = &state[..] else {
                unreachable!()
            };
            let xy = add(&mut b, x, y);
            let x = add(&mut b, &xy, m);
            let w = rotate_xor(w, &x, 32);
            let z = add(&mut b, z, &w);
            let y = rotate_xor(y, &z, 24);
            let m = rotate_xor(m, &z, 7);
            state = [x, y, z, w, m]
                .iter()
                .map(|word| {
                    word.iter()
                        .map(|bit| b.assign(bit.clone(), None).unwrap())
                        .collect()
                })
                .collect();
            b.projection_boundary();
        }
        b.build().unwrap()
    }

    // Weight every gate, left factor and right factor (product weight times
    // gate weight) straight from the circuit's own forms, then substitute
    // the derived forms in reverse. No compiled instruction is read.
    fn direct_walk(c: &BinaryCircuit, g: &[F], l: &[F]) -> (Vec<F>, F) {
        use super::super::super::{Affine, Wire};
        fn spread(
            c: &BinaryCircuit,
            f: &Affine,
            w: F,
            slots: &mut [F],
            derived: &mut [F],
            constant: &mut F,
        ) {
            if f.constant() {
                *constant += w;
            }
            for wire in c.wires(f) {
                match wire {
                    Wire::Witness(i) => slots[i as usize] += w,
                    Wire::Derived(i) => derived[i as usize] += w,
                }
            }
        }
        let mut slots = vec![F::ZERO; c.bits];
        let mut derived = vec![F::ZERO; c.derived.len()];
        let mut constant = F::ZERO;
        let mut p = 0;
        for (i, (gate, factors)) in c.gates_with_products().enumerate() {
            slots[gate.output as usize] += g[i];
            spread(
                c,
                &gate.linear,
                g[i],
                &mut slots,
                &mut derived,
                &mut constant,
            );
            if let Some([left, right]) = factors {
                spread(c, left, l[p], &mut slots, &mut derived, &mut constant);
                spread(
                    c,
                    right,
                    l[p] * g[i],
                    &mut slots,
                    &mut derived,
                    &mut constant,
                );
                p += 1;
            }
        }
        for (i, f) in c.derived.iter().enumerate().rev() {
            let w = derived[i];
            spread(c, f, w, &mut slots, &mut derived, &mut constant);
        }
        (slots, constant)
    }

    #[test]
    fn grouped_imports_can_return_to_an_earlier_block() {
        use crate::binary_field::equality_table;

        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let x = b.input().unwrap();
        let z = b.input().unwrap();
        b.projection_boundary();
        let y = b.input().unwrap();
        b.projection_boundary();
        for _ in 0..8 {
            for _ in 0..64 {
                b.assign(x.clone(), Some([y.clone(), z.clone()])).unwrap();
            }
            b.projection_boundary();
        }
        let circuit = b.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        assert_eq!(plan.alignment_counts()[1], 8);
        assert_eq!(
            plan.blocks.last().unwrap().imports,
            [(0, 1), (1, 1), (0, 2)]
        );

        let lanes = equality_table(&[F::from_bits(2); 3]);
        let gates = equality_table(&[F::from_bits(3); 6]);
        let products = equality_table(&[F::from_bits(5); 6]);
        let [g, l, _] = plan.permutations();
        let expand = |indices: &[u32], high: &[F]| {
            indices
                .iter()
                .map(|&i| Table(&lanes, high).at(i as usize))
                .collect::<Vec<_>>()
        };
        let (expected, constant) = direct_walk(
            &circuit.expand(),
            &expand(&g, &gates),
            &expand(&l, &products),
        );
        let (actual, value) = plan
            .aligned_project((&lanes, &gates), (&lanes, &products), None)
            .unwrap();
        assert_eq!(value, constant);
        assert!(actual.ordered().flatten().copied().eq(expected));
    }

    // The gate offset within its block and the length of each merged carry run.
    fn carry_runs(block: &super::super::Block) -> Vec<(usize, usize)> {
        let mut runs = Vec::new();
        let mut i = 0;
        for page in block.gates.iter() {
            let mut code = &page[..];
            while !code.is_empty() {
                if code[0] == PRODUCT {
                    runs.push((i, code[1] as usize));
                    i += code[1] as usize;
                    code = &code[6..];
                } else if code[0] & PRODUCT != 0 {
                    i += 1;
                    code = &code[4..];
                } else {
                    code = &code[1..];
                    let mut forms = 1;
                    while forms > 0 {
                        let header = code[0];
                        forms += if header & PRODUCT != 0 { 1 } else { -1 };
                        code = &code[1 + (header & !PRODUCT) as usize..];
                    }
                    i += 1;
                }
            }
        }
        runs
    }

    #[derive(Default)]
    pub(super) struct StoragePaths {
        pub(super) scratch: bool,
        pub(super) in_place: bool,
    }

    #[test]
    fn grouped_carry_runs_match_a_direct_walk_in_both_slot_orders() {
        // The extra block needs more temporary registers than fit in the
        // packed output and sends contributions back into the last group.
        check_carry_runs(mixing_blocks(24));
        let packed = check_carry_runs(mixing_blocks(25));
        assert!(packed.scratch, "packed projection must use scratch space");
        assert!(packed.in_place, "packed projection must reuse output space");
    }

    fn check_carry_runs(circuit: BinaryCircuit) -> StoragePaths {
        let plan = circuit.projection.as_ref().unwrap();
        let layout = plan.alignment.as_ref().unwrap();
        let low = 64;
        let gate_count = circuit.gate_count();
        let product_count = circuit.product_count();
        // The first 24 mixing blocks form groups of 16 and 8. Each grouped block
        // has merged carry runs; some of their groups of four straddle a
        // row of the reduced table and some fit inside one.
        let widths: Vec<_> = layout.positions.iter().map(|p| p.width).collect();
        assert_eq!(widths.iter().filter(|&&w| w == 16).count(), 16);
        assert_eq!(widths.iter().filter(|&&w| w == 8).count(), 8);
        let (mut straddle, mut inside) = (0, 0);
        for (block, p) in plan.blocks.iter().zip(&layout.positions) {
            if p.width == 1 {
                continue;
            }
            let runs = carry_runs(block);
            assert!(runs.iter().any(|&(_, n)| n >= 64 / 2), "{runs:?}");
            let row = low / p.width;
            for (offset, n) in runs {
                for k in (0..n / 4 * 4).step_by(4) {
                    let index = p.gate / p.width + offset + k;
                    if index % row + 4 > row {
                        straddle += 1;
                    } else {
                        inside += 1;
                    }
                }
            }
        }
        assert!(straddle > 0 && inside > 0, "{straddle} {inside}");

        let [g, l, _] = plan.permutations();
        let mut seed = 0x9e37_79b9_7f4a_7c15_u128;
        let mut next = || {
            seed = seed
                .wrapping_mul(0x2545_f491_4f6c_dd1d)
                .wrapping_add(0x6a09_e667);
            F::from_bits(seed ^ (seed << 64))
        };
        // Grouping sums the low half over the lane coordinates, so it must
        // be an equality table. The high half can be any weights.
        let mut table = |n: usize| {
            let point: Vec<F> = (0..low.trailing_zeros()).map(|_| next()).collect();
            let lo: Vec<F> = (0..low)
                .map(|i| {
                    (point.iter().enumerate()).fold(F::ONE, |acc, (bit, &r)| {
                        acc * if i >> bit & 1 == 1 { r } else { F::ONE + r }
                    })
                })
                .collect();
            let hi: Vec<F> = (0..n.div_ceil(low)).map(|_| next()).collect();
            (lo, hi)
        };
        let gates = table(gate_count);
        let products = table(product_count);
        // Packing ordinary blocks must not reserve the extra coefficients
        // used to check temporary products.
        let order = plan.slot_order(low, 0, |_| true).unwrap();
        let (packed, _) = plan
            .aligned_project(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                Some(&order),
            )
            .unwrap();
        assert!(matches!(
            packed.shared.unwrap().templates,
            Templates::Ordinary(_)
        ));
        let at = |(lo, hi): &(Vec<F>, Vec<F>), i: usize| Table(lo, hi).at(i);
        let (expected, constant) = plan.project(
            |i| at(&gates, g[i] as usize),
            |i| at(&products, l[i] as usize),
        );
        let (actual, value) = plan
            .aligned_project((&gates.0, &gates.1), (&products.0, &products.1), None)
            .unwrap();
        assert_eq!(value, constant);
        let expected: Vec<F> = expected.ordered().flatten().copied().collect();
        let actual: Vec<F> = actual.ordered().flatten().copied().collect();
        assert_eq!(actual.len(), expected.len());
        if let Some(i) = (0..actual.len()).find(|&i| actual[i] != expected[i]) {
            panic!("slot {i} differs from the block-by-block projection");
        }
        // The block-by-block projection shares the carry loop with the
        // grouped one, so also compare with a walk of the circuit's forms.
        let g: Vec<F> = g.iter().map(|&i| at(&gates, i as usize)).collect();
        let l: Vec<F> = l.iter().map(|&i| at(&products, i as usize)).collect();
        let (walked, walked_constant) = direct_walk(&circuit.expand(), &g, &l);
        assert_eq!(walked_constant, constant);
        assert_eq!(actual.len(), walked.len());
        if let Some(i) = (0..actual.len()).find(|&i| actual[i] != walked[i]) {
            panic!("slot {i} differs from a direct walk");
        }

        // Start partway through a column. Weight the direct walk one slot at
        // a time, independently of how the verifier combines a whole group.
        let base = low / 2;
        let order = plan.slot_order(low, base, |_| true).unwrap();
        let (rows, columns) = table(base + walked.len());
        let (packed, value) = plan
            .aligned_project(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                Some(&order),
            )
            .unwrap();
        assert_eq!(value, walked_constant);
        let reordered = order.reorder(&walked);
        let (shared, individual) = reordered.split_at(order.prefix);
        assert!(!shared.is_empty() && !individual.is_empty());
        assert!(packed.ordered().flatten().eq(individual));
        let mut expected = F::ZERO;
        for (i, &weight) in shared.iter().enumerate() {
            let address = base + i;
            expected += weight * rows[address % low] * columns[address / low];
        }
        assert_eq!(
            packed.shared_value(&rows, &columns, |i| base + order.index(i)),
            expected
        );
        packed.shared.unwrap().storage
    }
}
