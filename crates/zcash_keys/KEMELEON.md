# Kemeleon delivery benchmark

Compact would save **262 bytes per output** with a shorter wire format.
In one desktop run, it added **16.11 µs** to the median tagged receive.
The current wallet still sends 1,952 bytes including the tag.

This benchmark compares optimized standard and compact ML-KEM-1024 ciphertext encodings
from [Kemeleon draft 02, sections 4.3 and 5.1](https://www.ietf.org/archive/id/draft-irtf-cfrg-kemeleon-02.html#section-5.1).
Both use experimental variable-time arithmetic that recursively splits and
combines base-3329 digits. Only the tests compile these implementations.
The wallet keeps its original codec.

[The delivery harness](src/hybrid/delivery/kemeleon/benchmark/delivery.rs)
measures both formats through the same note encryption and receive functions.
[The codec tests](src/hybrid/delivery/kemeleon/benchmark.rs) check the
[radix conversion](src/hybrid/delivery/kemeleon/benchmark/radix.rs) separately.

## Reproduction

Run from the workspace root with the pinned toolchain.

```sh
cargo test --locked --release -p zakura-keys --features hybrid-delivery --lib kemeleon::benchmark:: -- --include-ignored --test-threads 1 --nocapture
```

## Results

Apple M5 Pro, Rust 1.97.1, one release run. Times are microseconds per output.

| Operation | Standard median | Compact median | Standard p95 | Compact p95 |
| --- | ---: | ---: | ---: | ---: |
| Send | 191.98 | 202.60 | 202.00 | 339.46 |
| Receive a tagged match | 288.27 | 304.38 | 300.54 | 317.29 |
| Decode only | 10.25 | 26.33 | 10.50 | 26.62 |
| Miss across 10 addresses | 417.69 | 431.17 | 446.46 | 435.86 |
| Miss across 50 addresses | 2107.08 | 2120.23 | 2164.92 | 2198.25 |
| Miss across 100 addresses | 4324.44 | 4340.50 | 4378.17 | 4346.93 |

Compact took 2,024 encapsulations for 1,200 sends (59.3% acceptance).
Standard took 1,200. Fresh encapsulation after rejection raises compact
send latency, particularly at the 95th percentile. Mean send time was
231.77 µs for compact and 193.30 µs for standard.

Compact encodes a ciphertext in 1,658 bytes versus 1,920. Including the
32-byte tag, the potential saving is 262 of 1,952 bytes (13.4%).
This benchmark pads compact outputs to the existing payload size so both
paths hash the same number of bytes. Real savings require a wire change.

## Method

The benchmark alternates format order across four rounds. Each round discards
eight warmup outputs per format, then measures 300 sends, matched receipts
and decodes. The first 40 measured outputs also exercise each miss window.
That gives 1,200 outputs and 160 misses per window for each format.
The p95 uses nearest rank. Each receive prepares a fresh candidate. A tagged
match reads and checks the tag and tries one key. A miss tries every address
in the window, decoding the ciphertext once. Address keys are prepared before
timing. Times exclude searching a tag index, private information retrieval,
database access and proof generation. These measurements cover one desktop
CPU and do not predict mobile performance.

Tests compare the standard codec with the existing implementation and check
compact conversion against exact integer arithmetic at carry boundaries.
Local round trips do not demonstrate independent interoperability.
