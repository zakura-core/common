# Kemeleon delivery benchmark

Optimized standard decoded a ciphertext **150.66× faster** than the original
byte-at-a-time implementation in one Apple M5 Pro run. A tagged receive was
**6.11× faster**. A scan decodes once per output, so trying more addresses
reduces the share of time spent decoding.

## Which codec runs

With `hybrid-delivery`, [note delivery](../crates/zcash_keys/src/hybrid/delivery/encryption.rs)
uses `encode_compact` and `decode_compact`. The payload holds a 1,658-byte encoding
and the 32-byte tag. The [original implementation](../crates/zcash_keys/src/hybrid/delivery/kemeleon/benchmark/baseline.rs)
compiles only for tests. Both new codecs use the same [radix conversion](../crates/zcash_keys/src/hybrid/delivery/kemeleon/radix.rs).
The [checked-in tables](../crates/zcash_keys/src/hybrid/delivery/kemeleon/radix/tables.rs) store
powers, rounding offsets and reciprocals. A test recomputes every value with
`num-bigint` and checks each 64-bit word. Only tests need this dependency.

A rejected compact encoding requires fresh encapsulation. The wallet discards
both the ciphertext and shared secret and makes up to 64 attempts per output.

Both formats are variable-time experiments following
[Kemeleon draft 02, sections 4.3 and 5.1](https://www.ietf.org/archive/id/draft-irtf-cfrg-kemeleon-02.html#section-5.1).
The caller must know which format to decode. Every fixed-length input decodes,
including random filler. Successful decoding alone does not authenticate a note.

## Historical results

Rust 1.97.1, release mode. Times are microseconds. Each speedup divides the
original median by the corresponding optimized median.

| Operation | Original | Standard | Speedup | Compact | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Encode one attempt | 279.27 | 33.46 | 8.35× | 37.58 | 7.43× |
| Decode | 1474.96 | 9.79 | 150.66× | 25.29 | 58.32× |
| Send including retries | 448.56 | 193.71 | 2.32× | 204.31 | 2.20× |
| Receive a tagged match | 1756.02 | 287.50 | 6.11× | 302.90 | 5.80× |
| Miss across 10 addresses | 1881.67 | 413.44 | 4.55× | 427.71 | 4.40× |
| Miss across 50 addresses | 3585.33 | 2124.29 | 1.69× | 2135.56 | 1.68× |
| Miss across 100 addresses | 5793.04 | 4333.85 | 1.34× | 4339.85 | 1.33× |

Compact required 2,069 encapsulations for 1,200 sends (58.0% acceptance).
Original and standard each required 1,200. Mean send times were 463.14 µs
for original, 195.36 µs for standard and 235.05 µs for compact.

| 95th percentile | Original | Standard | Compact |
| --- | ---: | ---: | ---: |
| Encode one attempt | 434.71 | 39.54 | 39.33 |
| Decode | 1496.67 | 10.04 | 25.67 |
| Send including retries | 592.38 | 208.54 | 343.38 |
| Receive a tagged match | 1782.79 | 306.08 | 321.50 |
| Miss across 10 addresses | 1911.21 | 449.92 | 451.92 |
| Miss across 50 addresses | 3640.79 | 2194.58 | 2182.83 |
| Miss across 100 addresses | 5861.21 | 4417.04 | 4399.62 |

## Reproduction

Run at [the original benchmark revision](https://github.com/zakura-core/common/commit/ab263d4b)
with the pinned toolchain to reproduce the three-way comparison. At that
revision the benchmark padded compact encodings to the old payload length.
The current benchmark measures only the unpadded compact delivery path.

```sh
cargo test --locked --release -p zakura-keys --features hybrid-delivery --lib kemeleon::benchmark:: -- --include-ignored --test-threads 1 --nocapture
```

The [harness](../crates/zcash_keys/src/hybrid/delivery/kemeleon/benchmark/delivery.rs) at that revision rotated the
three cases through each position over three rounds. Per case and round it
discards eight warmups, measures 400 outputs and uses the first 50 for each
miss window. That gives 1,200 outputs and 150 misses per window per case.
The 95th percentile uses nearest rank.

The standalone encoding measurement uses identical ciphertexts across cases
and counts a rejected compact call as one attempt. Send measures the full
delivery path including fresh encapsulations. All cases hash 1,952 bytes.
Tagged receive includes reading and checking the tag and trying one key.
Misses use a fresh candidate per window and reuse the decoded ciphertext
across addresses. Measurements exclude address preparation, tag index search,
private information retrieval, database access and proof generation.

Tests compare standard against the original implementation and existing
delivery vectors. Compact checks include exact integer comparisons, carry
boundaries, a locally calculated known answer and round trips. Independent
compact interoperability and mobile performance remain unverified.
