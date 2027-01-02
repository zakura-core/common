//! End-to-end demonstration of the "Many Too Many" pattern: a single generic
//! SHA-256 compression kernel with zero `unsafe` and zero `#[cfg(target_arch)]`,
//! specializing only the leaf round/schedule/layout operations for `X86V4C`
//! (Intel SHA-NI) and `Neon` (ARMv8 SHA2).
//!
//! Verified on every host machine via [`check_dispatch`] against all 5 emulated
//! backends (including Intel SHA-NI via `EmulatedX86V4C` on Apple Silicon!),
//! the host's native backend, and the independent `sha2` crate.

use alloc::format;
use proptest::prelude::*;
use sha2::{Digest, Sha256};

use crate::{Neon, Operation, Simd, X86V4C, check_dispatch};

const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

const K: [u32; 64] = [
    0x428A_2F98,
    0x7137_4491,
    0xB5C0_FBCF,
    0xE9B5_DBA5,
    0x3956_C25B,
    0x59F1_11F1,
    0x923F_82A4,
    0xAB1C_5ED5,
    0xD807_AA98,
    0x1283_5B01,
    0x2431_85BE,
    0x550C_7DC3,
    0x72BE_5D74,
    0x80DE_B1FE,
    0x9BDC_06A7,
    0xC19B_F174,
    0xE49B_69C1,
    0xEFBE_4786,
    0x0FC1_9DC6,
    0x240C_A1CC,
    0x2DE9_2C6F,
    0x4A74_84AA,
    0x5CB0_A9DC,
    0x76F9_88DA,
    0x983E_5152,
    0xA831_C66D,
    0xB003_27C8,
    0xBF59_7FC7,
    0xC6E0_0BF3,
    0xD5A7_9147,
    0x06CA_6351,
    0x1429_2967,
    0x27B7_0A85,
    0x2E1B_2138,
    0x4D2C_6DFC,
    0x5338_0D13,
    0x650A_7354,
    0x766A_0ABB,
    0x81C2_C92E,
    0x9272_2C85,
    0xA2BF_E8A1,
    0xA81A_664B,
    0xC24B_8B70,
    0xC76C_51A3,
    0xD192_E819,
    0xD699_0624,
    0xF40E_3585,
    0x106A_A070,
    0x19A4_C116,
    0x1E37_6C08,
    0x2748_774C,
    0x34B0_BCB5,
    0x391C_0CB3,
    0x4ED8_AA4A,
    0x5B9C_CA4F,
    0x682E_6FF3,
    0x748F_82EE,
    0x78A5_636F,
    0x84C8_7814,
    0x8CC7_0208,
    0x90BE_FFFA,
    0xA450_6CEB,
    0xBEF9_A3F7,
    0xC671_78F2,
];

/// Two-register SHA-256 working state kept in each backend's preferred lane
/// layout (`[a,b,c,d], [e,f,g,h]` on portable/NEON; `[f,e,b,a], [h,g,d,c]` on
/// Intel SHA-NI).
type State<S> = (<S as Simd>::U32x4, <S as Simd>::U32x4);

/// Loads the canonical 8-word state into each backend's preferred register layout.
#[inline(always)]
fn load_state<S: Simd>(words: [u32; 8]) -> impl Operation<S, Output = State<S>> {
    struct Load([u32; 8]);
    impl<S: Simd> Operation<S> for Load {
        type Output = State<S>;

        #[inline(always)]
        fn portable(self, simd: S) -> State<S> {
            (
                simd.u32x4_load(&self.0[0..4]),
                simd.u32x4_load(&self.0[4..8]),
            )
        }

        #[inline(always)]
        fn x86_v4c(self, simd: S) -> State<S>
        where
            S: X86V4C,
        {
            // SHA-NI expects state0 = [F, E, B, A] and state1 = [H, G, D, C].
            let [a, b, c, d, e, f, g, h] = self.0;
            (
                simd.u32x4_load(&[f, e, b, a]),
                simd.u32x4_load(&[h, g, d, c]),
            )
        }
    }
    Load(words)
}

/// Converts a backend's preferred state layout back to canonical `[a..h]` order.
#[inline(always)]
fn store_state<S: Simd>(state: State<S>) -> impl Operation<S, Output = [u32; 8]> {
    struct Store<S: Simd>(State<S>);
    impl<S: Simd> Operation<S> for Store<S> {
        type Output = [u32; 8];

        #[inline(always)]
        fn portable(self, simd: S) -> [u32; 8] {
            let mut out = [0u32; 8];
            simd.u32x4_store(self.0.0, &mut out[0..4]);
            simd.u32x4_store(self.0.1, &mut out[4..8]);
            out
        }

        #[inline(always)]
        fn x86_v4c(self, simd: S) -> [u32; 8]
        where
            S: X86V4C,
        {
            let mut s0 = [0u32; 4];
            let mut s1 = [0u32; 4];
            simd.u32x4_store(self.0.0, &mut s0);
            simd.u32x4_store(self.0.1, &mut s1);
            // s0 = [F, E, B, A], s1 = [H, G, D, C]
            [s0[3], s0[2], s1[3], s1[2], s0[1], s0[0], s1[1], s1[0]]
        }
    }
    Store(state)
}

/// Computes four SHA-256 rounds.
#[inline(always)]
fn rounds4<S: Simd>(state: State<S>, wk: S::U32x4) -> impl Operation<S, Output = State<S>> {
    struct Rounds4<S: Simd>(State<S>, S::U32x4);
    impl<S: Simd> Operation<S> for Rounds4<S> {
        type Output = State<S>;

        #[inline(always)]
        fn portable(self, simd: S) -> State<S> {
            let mut abcd = [0u32; 4];
            let mut efgh = [0u32; 4];
            let mut w = [0u32; 4];
            simd.u32x4_store(self.0.0, &mut abcd);
            simd.u32x4_store(self.0.1, &mut efgh);
            simd.u32x4_store(self.1, &mut w);
            let next_abcd = crate::emulated::shared::sha256_h(abcd, efgh, w);
            let next_efgh = crate::emulated::shared::sha256_h2(efgh, abcd, w);
            (simd.u32x4_load(&next_abcd), simd.u32x4_load(&next_efgh))
        }

        #[inline(always)]
        fn x86_v4c(self, simd: S) -> State<S>
        where
            S: X86V4C,
        {
            let (s0, s1) = self.0;
            // First two rounds consume low two lanes of `wk`; result becomes new s0.
            let next_s1 = simd.sha256_rounds2(s1, s0, self.1);
            // Next two rounds consume high two lanes of `wk` moved into low half.
            let wk_hi = simd.u32x4_shuffle::<0xEE>(self.1);
            let next_s0 = simd.sha256_rounds2(s0, next_s1, wk_hi);
            (next_s0, next_s1)
        }

        #[inline(always)]
        fn neon(self, simd: S) -> State<S>
        where
            S: Neon,
        {
            let (abcd, efgh) = self.0;
            let next_abcd = simd.sha256_h(abcd, efgh, self.1);
            let next_efgh = simd.sha256_h2(efgh, abcd, self.1);
            (next_abcd, next_efgh)
        }
    }
    Rounds4(state, wk)
}

/// Expands four words of the SHA-256 message schedule.
#[inline(always)]
fn msg_schedule4<S: Simd>(
    w0: S::U32x4,
    w1: S::U32x4,
    w2: S::U32x4,
    w3: S::U32x4,
) -> impl Operation<S, Output = S::U32x4> {
    struct Schedule4<S: Simd>(S::U32x4, S::U32x4, S::U32x4, S::U32x4);
    impl<S: Simd> Operation<S> for Schedule4<S> {
        type Output = S::U32x4;

        #[inline(always)]
        fn portable(self, simd: S) -> S::U32x4 {
            let mut a = [0u32; 4];
            let mut b = [0u32; 4];
            let mut c = [0u32; 4];
            let mut d = [0u32; 4];
            simd.u32x4_store(self.0, &mut a);
            simd.u32x4_store(self.1, &mut b);
            simd.u32x4_store(self.2, &mut c);
            simd.u32x4_store(self.3, &mut d);
            let t = crate::emulated::shared::sha256_su0(a, b);
            let out = crate::emulated::shared::sha256_su1(t, c, d);
            simd.u32x4_load(&out)
        }

        #[inline(always)]
        fn x86_v4c(self, simd: S) -> S::U32x4
        where
            S: X86V4C,
        {
            let t = simd.sha256_msg1(self.0, self.1);
            let w_minus_7 = simd.u32x4_align::<1>(self.3, self.2);
            let t = simd.u32x4_add(t, w_minus_7);
            simd.sha256_msg2(t, self.3)
        }

        #[inline(always)]
        fn neon(self, simd: S) -> S::U32x4
        where
            S: Neon,
        {
            let t = simd.sha256_su0(self.0, self.1);
            simd.sha256_su1(t, self.2, self.3)
        }
    }
    Schedule4(w0, w1, w2, w3)
}

#[inline(always)]
fn compress_block<S: Simd>(simd: S, state: State<S>, block: &[u8; 64]) -> State<S> {
    let mut w = [
        simd.u32x4_load_be(&block[0..16]),
        simd.u32x4_load_be(&block[16..32]),
        simd.u32x4_load_be(&block[32..48]),
        simd.u32x4_load_be(&block[48..64]),
    ];

    let mut s = state;
    for group in 0..16 {
        let idx = group & 3;
        if group >= 4 {
            let next = simd.execute(msg_schedule4::<S>(
                w[idx],
                w[(idx + 1) & 3],
                w[(idx + 2) & 3],
                w[(idx + 3) & 3],
            ));
            w[idx] = next;
        }
        let k = simd.u32x4_load(&K[group * 4..group * 4 + 4]);
        let wk = simd.u32x4_add(w[idx], k);
        s = simd.execute(rounds4::<S>(s, wk));
    }

    (simd.u32x4_add(state.0, s.0), simd.u32x4_add(state.1, s.1))
}

#[derive(Clone, Copy)]
struct Sha256Hash<'a>(&'a [u8]);

impl<S: Simd> Operation<S> for Sha256Hash<'_> {
    type Output = [u8; 32];

    #[inline(always)]
    fn portable(self, simd: S) -> [u8; 32] {
        let mut state = simd.execute(load_state::<S>(IV));

        let (chunks, rem) = self.0.as_chunks::<64>();
        for block in chunks {
            state = compress_block(simd, state, block);
        }

        let bit_len = (self.0.len() as u64).wrapping_mul(8);
        let mut pad = [0u8; 128];
        pad[..rem.len()].copy_from_slice(rem);
        pad[rem.len()] = 0x80;

        let total_pad_blocks = if rem.len() < 56 { 1 } else { 2 };
        let len_offset = total_pad_blocks * 64 - 8;
        pad[len_offset..len_offset + 8].copy_from_slice(&bit_len.to_be_bytes());

        let first: &[u8; 64] = pad[0..64]
            .try_into()
            .expect("first padding block is 64 bytes");
        state = compress_block(simd, state, first);
        if total_pad_blocks == 2 {
            let second: &[u8; 64] = pad[64..128]
                .try_into()
                .expect("second padding block is 64 bytes");
            state = compress_block(simd, state, second);
        }

        let words = simd.execute(store_state::<S>(state));
        let mut digest = [0u8; 32];
        for (i, w) in words.into_iter().enumerate() {
            digest[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
        }
        digest
    }
}

proptest! {
    #[test]
    fn sha256_all_backends_match_reference_crate(msg in prop::collection::vec(any::<u8>(), 0..256)) {
        // Exercises EmulatedScalar, EmulatedX86V3, EmulatedX86V4C (SHA-NI!),
        // EmulatedNeon, EmulatedArmV9, and the host's native backend.
        let got = check_dispatch(Sha256Hash(&msg));
        let expected: [u8; 32] = Sha256::digest(&msg).into();
        prop_assert_eq!(got, expected);
    }
}
