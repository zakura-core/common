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
                    0xce, 0xcb, 0xe5, 0xe6, 0x89, 0xa4, 0x53, 0xa3, 0xfe, 0x10, 0xcc, 0xf7, 0x61,
                    0x7e, 0x6c, 0x1f, 0xb3, 0x82, 0x81, 0x9d, 0x7f, 0xc9, 0x20, 0x0a, 0x1f, 0x42,
                    0x09, 0x2a, 0xc8, 0x4a, 0x30, 0x37, 0x8f, 0x8c, 0x1f, 0xb9, 0x0d, 0xff, 0x71,
                    0xa6, 0xd5, 0x04, 0x2d,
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
            0x03, 0x2b, 0xce, 0xcb, 0xe5, 0xe6, 0x89, 0xa4, 0x53, 0xa3, 0xfe, 0x10, 0xcc, 0xf7,
            0x61, 0x7e, 0x6c, 0x1f, 0xb3, 0x82, 0x81, 0x9d, 0x7f, 0xc9, 0x20, 0x0a, 0x1f, 0x42,
            0x09, 0x2a, 0xc8, 0x4a, 0x30, 0x37, 0x8f, 0x8c, 0x1f, 0xb9, 0x0d, 0xff, 0x71, 0xa6,
            0xd5, 0x04, 0x2d, 0x04, 0x20, 0xdd, 0xcc, 0x54, 0xe6, 0x44, 0xff, 0xe0, 0x28, 0x49,
            0x59, 0x53, 0xe4, 0x61, 0x61, 0xa7, 0x37, 0xfb, 0x9d, 0x40, 0xea, 0xf9, 0xb7, 0x84,
            0x23, 0xc6, 0x4b, 0x0e, 0xd0, 0x24, 0xcd, 0x32, 0xeb, 0x75, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ],
        encoded: &[
            (
                "u",
                "u14pgtd4k6fleu5wl7mj53r5rf6864nj4jy6jft0z75d9738cg24yzdlevh9668tukvtxkptdad8ljwdwhwuq83csn66tws88v8japcha270k302y5cqrpf896qxjhha8n3d8yl4agan366refzncdh7p6rdzhe4",
            ),
            (
                "utest",
                "utest1h0gfhfenrc6hd3988ftnr9dygcumecwqugclvd3cv2cnx6a4f64rjttf3anm3qa6evwqm5j8hc365cjqclnyavaxtfdcw89zs5dc7wgsa543euq0wpgdsag2vadtxcynzjek5r3p9da8ws23jrs5whm6yp4knm",
            ),
            (
                "uregtest",
                "uregtest1gnp39t859jwunsefnlavzkq8g63eqd6ce8gsqeg40cjsfyvwmkzv5nuwk24hpyxv6s39vqc02mhcf36mlz779t2gvwv09exr55j35s4xuzyvjtyw0jf8stdd92976zk99usfkmwx7w8ltxytukr8vfvexh2nd5",
            ),
        ],
    },
];
