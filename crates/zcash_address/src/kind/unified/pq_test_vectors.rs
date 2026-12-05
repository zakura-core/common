//! Post-quantum Unified Address vectors, generated outside this crate.
//!
//! Written by `scripts/generate_pq_ua_test_vectors.py`, which implements Bech32m,
//! F4Jumble and the ZIP 316 item encoding from their specifications rather than
//! calling this crate, and checks its F4Jumble against the upstream vectors in
//! `f4jumble/test_vectors.rs` before emitting anything. Edit the generator, not
//! this file.
//!
//! The post-quantum typecode is provisional, so these vectors are a regression
//! fence for the encoding this crate produces today, not a durable
//! interoperability claim. They move when the ZIP process assigns the code.

/// One address, with the receivers it carries and the string it encodes to.
pub(super) struct TestVector {
    /// A name for the case, used in assertion messages.
    pub(super) name: &'static str,
    /// Each receiver as `(typecode, data)`, in ascending typecode order.
    pub(super) receivers: &'static [(u32, &'static [u8])],
    /// The raw item encoding with the padded HRP appended, before F4Jumble.
    pub(super) padded: &'static [u8],
    /// The encoded address for each network, as `(hrp, address)`.
    pub(super) encoded: &'static [(&'static str, &'static str)],
}

pub(super) const TEST_VECTORS: &[TestVector] = &[
    // The allowed mixed Bonsai case: Bonsai alongside an Orchard-protocol receiver.
    TestVector {
        name: "orchard_and_pq_bonsai",
        receivers: &[
            // orchard
            (
                0x03,
                &[
                    0xf8, 0xf0, 0xbf, 0x50, 0x8a, 0xeb, 0x74, 0xe5, 0x1f, 0xe1, 0xd7, 0x3d, 0x9d,
                    0x89, 0x51, 0x74, 0x88, 0xae, 0x43, 0x33, 0x63, 0x26, 0x6c, 0xf6, 0xe6, 0xf7,
                    0x30, 0x1b, 0x4b, 0x68, 0x01, 0x72, 0xae, 0x95, 0x9f, 0x6e, 0x22, 0xc4, 0xb0,
                    0x7d, 0x6c, 0x3b, 0x1c,
                ],
            ),
            // pq_bonsai
            (
                0x04,
                &[
                    0xdd, 0xcc, 0x54, 0xe6, 0x44, 0xff, 0xe0, 0x28, 0x49, 0x59, 0x53, 0xe4, 0x61,
                    0x61, 0xa7, 0x37, 0xfb, 0x9d, 0x40, 0xea, 0xf9, 0xb7, 0x84, 0x23, 0xc6, 0x4b,
                    0x0e, 0xd0, 0x24, 0xcd, 0x32, 0xeb,
                ],
            ),
        ],
        padded: &[
            0x03, 0x2b, 0xf8, 0xf0, 0xbf, 0x50, 0x8a, 0xeb, 0x74, 0xe5, 0x1f, 0xe1, 0xd7, 0x3d,
            0x9d, 0x89, 0x51, 0x74, 0x88, 0xae, 0x43, 0x33, 0x63, 0x26, 0x6c, 0xf6, 0xe6, 0xf7,
            0x30, 0x1b, 0x4b, 0x68, 0x01, 0x72, 0xae, 0x95, 0x9f, 0x6e, 0x22, 0xc4, 0xb0, 0x7d,
            0x6c, 0x3b, 0x1c, 0x04, 0x20, 0xdd, 0xcc, 0x54, 0xe6, 0x44, 0xff, 0xe0, 0x28, 0x49,
            0x59, 0x53, 0xe4, 0x61, 0x61, 0xa7, 0x37, 0xfb, 0x9d, 0x40, 0xea, 0xf9, 0xb7, 0x84,
            0x23, 0xc6, 0x4b, 0x0e, 0xd0, 0x24, 0xcd, 0x32, 0xeb, 0x75, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ],
        encoded: &[
            (
                "u",
                "u16ashwgec6whvt45fhmwnwq8jazvjd8d3253wz0e4p8kd7f62fat5uam27c7f4quth6nqhwpdpyvckxayavv8yt9cffp7vv728py9efv254m0erlvu79rmx35dl9vx6fsdptf45afxvxlx834uwrjuwgg37nl0z",
            ),
            (
                "utest",
                "utest1wjn3hmv27jegr9rqfpwlrrlclhkz6amzs67jn2f4lk96h86rk0xlxyusdkwmahq5a4y5cyrycd2p0tt47dhnzrkjlcy8t2775seg9jhh8zevgl8qkujd5xk0k5u3s7nzl430qqgwap9x037l5xhmqnkaee9vtn",
            ),
            (
                "uregtest",
                "uregtest1unpfhv2nvayf6gt2mt425z062gw842y8ve93dlyrhtlj5zhg964nwasrh592lppqjp2qg906jvntex43zfj0vnee3jyfdssr0pj0eg0s4qj2kr0ec8xhd0a9zgrc92w52k5xcf6gzy0nrue30jpy8lawe0q32g",
            ),
        ],
    },
];
