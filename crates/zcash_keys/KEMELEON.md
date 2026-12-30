# Kemeleon delivery benchmark

Compare the optimized standard and compact ML-KEM-1024 ciphertext encodings
from [Kemeleon draft 02, sections 4.3 and 5.1](https://www.ietf.org/archive/id/draft-irtf-cfrg-kemeleon-02.html#section-5.1).
Both use experimental variable-time arithmetic that recursively splits and
combines base-3329 digits. Only the tests compile these implementations.
The public wallet still uses its original codec.

Run from the workspace root with the pinned toolchain.

```sh
cargo test --locked --release -p zakura-keys --features hybrid-delivery --lib kemeleon::benchmark:: -- --include-ignored --test-threads 1 --nocapture
```

## Results

Apple M5 Pro, Rust 1.97.1, one release run. Times are microseconds per output.

| Operation | Standard median | Compact median | Standard p95 | Compact p95 |
| --- | ---: | ---: | ---: | ---: |
| Send | 192.31 | 201.92 | 205.96 | 336.62 |
| Receive a tagged match | 288.21 | 304.90 | 304.88 | 324.08 |
| Decode only | 10.33 | 26.83 | 10.54 | 27.17 |
| Miss across 10 addresses | 413.40 | 430.77 | 449.00 | 464.96 |
| Miss across 50 addresses | 2111.10 | 2130.19 | 2166.92 | 2209.96 |
| Miss across 100 addresses | 4337.04 | 4353.38 | 4419.33 | 4475.46 |

Compact took 2,024 encapsulations for 1,200 sends (59.3% acceptance).
Standard took 1,200. Fresh encapsulation after rejection raises compact
send latency, particularly at the 95th percentile. Mean send time was
231.12 µs for compact and 193.94 µs for standard.

Compact encodes a ciphertext in 1,658 bytes versus 1,920. Including the
32-byte tag, the potential saving is 262 of 1,952 bytes (13.4%).
This benchmark pads compact outputs to the existing payload size so both
paths hash the same number of bytes. Real savings require a wire change.

## Method

Four rounds alternate format order. Each starts with eight warmup
samples excluded from the report. Per format, 1,200 sends, matched receipts
and decodes and 160 misses per window are measured with synthetic inputs.
The p95 uses nearest rank. Each receive prepares a fresh candidate. A tagged
match tries one key. A miss tries every address with one cached decode.
Address keys are prepared before timing. Times exclude tag lookup, PIR,
database access and proof generation. These measurements cover one desktop
CPU and do not predict mobile performance.

Tests compare the standard codec with the existing implementation and check
compact conversion against exact integer arithmetic at carry boundaries.
Local round trips do not demonstrate independent interoperability.
