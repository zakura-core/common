# 0005 · Should optimized Hinoki builds keep a callable dot product?

**Accepted · B.** Keep [`binary_field::dot`](../../crates/hinoki/src/binary_field.rs)
callable on x86-64 with both `experimental-field` and target feature
`pclmulqdq`. This covers the two optimized builds selected by
[decision 0004](0004-hinoki-release-builds.md). Other configurations retain
the compiler's usual inlining policy.

We chose a reusable machine-code contract because several callers perform
the same operation. The local tests below found a cost for very short
slices and no clear difference in mean proving time. Revisit if small
dot products dominate a workload or a compiler introduces new clones.
The release check must verify actual call targets even with this attribute.

## Why this matters now

In [trace packing](../../crates/hinoki/src/pcs/ring_switch/trace_packing.rs),
`reduce` first computes `dot(sumcheck, claim.sumcheck_weights)`. This
field element contributes to all 128 entries of the [initial row](../Spec/TraceInitial.lean).
The kernel theorem accepts arbitrary initial entries. To prove the actual
caller, we need to show how those entries were computed.

Before this change both releases contained a named [binary_field::dot](../../crates/hinoki/src/binary_field.rs).
The compiler also emitted the mask dot product directly inside `reduce`.
A proof of the named function alone would miss those instructions.
The AVX2 mask calculation included 256-bit groups, a smaller group and
a possible last element. The PCLMUL-only prefix had its own loop.
See the original layouts in commit `f87d8ca8`.

| Option | Change | Consequence for verification and users |
| --- | --- | --- |
| A. Keep current code | Prove both inlined loops in place. | Keeps current optimizations and checked layouts. Later callers may require separate proofs of the same operation under new register assignments and length specializations. |
| B. Keep `dot` callable on optimized x86-64 | Apply `inline(never)` to `binary_field::dot` only with `experimental-field` and target PCLMULQDQ on x86-64. | Reuse a checked function contract across callers. Verify real call targets, pointer and length arguments, stack and return. May change performance elsewhere in Hinoki and requires rebinding both release builds. |
| C. Extract only the trace-packing call | Place this one mask calculation behind a private non-inlined wrapper. | Limits the Rust change to this caller. The wrapper may contain another specialized copy of `dot`, so its proof may have limited reuse. |

B offers the most reuse across Hinoki. In the trial both `reduce` symbols
contain three direct calls to `dot`, including the one before
`accumulate_shifted`. Across each entire ELF, the count of direct calls
and jumps targeting the named `dot` changes from 2 to 18 for AVX2 and
from 15 to 18 for PCLMUL-only. These are static instruction counts.
They do not count runtime invocations or prove that inlining disappeared
everywhere.

## Local trial

An isolated archive of `7ff21286` was built with the [two commands](../coverage.json)
and the same toolchain. The only experimental edit added `#[inline(never)]`
above `pub(super) fn dot`. The accepted change restricts the
attribute to the optimized configurations. Rebuilding without that edit in the same directory
reproduced both pre-change release SHA-256 digests.

| Build | `reduce` bytes, A → B | Bytes from entry through kernel call | Median self-check time |
| --- | ---: | ---: | ---: |
| AVX2 | 5,097 → 3,949 | 1,032 → 472 | 106.9 → 106.1 ms |
| PCLMUL-only | 4,866 → 3,761 | 873 → 490 | 184.8 → 181.4 ms |

To reproduce the sizes use `nm -S` and `objdump -d -Mintel` on the
unstripped files. Subtract the address of `reduce` from the instruction
address just after the call to `accumulate_shifted`. This excludes
the body of any called function. The trial AVX2 `dot` is 207 bytes and
calls `add_pairs_128` or `add_pairs_256`. The PCLMUL-only `dot` is 495
bytes and contains its own loop. Those paths still require proof under B.

Each executable passed the self-check. Measurements include process startup,
one warm-up per executable, then 24 timed invocations each with alternating
order, `RAYON_NUM_THREADS=1` and CPU affinity fixed to logical CPU 4.
The middle 50% of times overlapped for each pair. These measurements cannot
resolve small performance changes or characterize heavy prover workloads.

## Proof performance on the Bonsai BLAKE2b workload

We compared A and B in isolated builds of `f87d8ca8` on an AMD Ryzen 7 PRO
8840HS. Within each pair, the only field-code difference was the attribute
on `dot`. Both experiments below used the release target features in
[decision 0004](0004-hinoki-release-builds.md). Each percentage is the
time A saved relative to B, computed as `100 × (1 − A/B)` before rounding.
Positive numbers favor A. The [paired measurements](0005-timings.csv)
record elapsed time for each sample.

We used the aligned layout of the [Bonsai benchmark](../../crates/halo2_gadgets/benches/bonsai_blake2b.rs)
with 2,261,208 slots, 48 grouped blocks and 32,768 packed words. This
exercises real proof generation and verification for the BLAKE2b portion
of the circuit with synthetic inputs. It excludes a full Bonsai signature.

| Build | Operation | A mean | B mean | Time saved by A | Approx. 95% interval |
| --- | --- | ---: | ---: | ---: | ---: |
| AVX2 | Prove and encode | 245.27 ms | 245.79 ms | 0.21% | −1.45% to 1.64% |
| AVX2 | Decode and verify | 20.85 ms | 20.86 ms | 0.08% | −1.87% to 2.06% |
| PCLMUL-only | Prove and encode | 269.25 ms | 269.44 ms | 0.07% | −1.49% to 1.82% |
| PCLMUL-only | Decode and verify | 23.96 ms | 23.74 ms | −0.94% | −3.40% to 1.11% |

Each process kept its key in memory. After two warm-ups per process we
alternated A-first and B-first for 32 pairs per build, with one Rayon
worker pinned to logical CPU 4. Timers excluded setup and waiting between
requests. Proof randomness stayed enabled and every proof verified.
Approximate 95% intervals for the difference in means, relative to B,
included zero in all four comparisons (4,000 paired bootstrap resamples).
For example, the AVX2 proving data are consistent with A taking 1.45%
longer or saving 1.64%. These runs cannot rule out small changes or
predict parallel throughput.

Build the benchmark with `unstable-hinoki,hinoki/experimental-field,hinoki/multicore`.
Without `multicore`, A and B produced identical `.text` sections for each
backend. We excluded that preliminary comparison. With the release features,
the lengths through the kernel call matched the self-check table above.
The two versions of `reduce` contained zero and three direct calls to `dot`,
respectively.

## Isolated dot performance

A separate Rust harness compiled the same field modules with both versions
of `dot`. The disassembly showed an inlined loop for A and a call for B.
The harness passed dynamic slices through `black_box`, consumed the result
through `black_box` and checked that both results agreed. Each observation
averaged `floor(2,000,000 / elements)` calls on the same inputs. We report
medians of 32 alternating pairs after two warm-up pairs on logical CPU 4.

| Elements | AVX2 A / B (ns) | Time saved by A | PCLMUL-only A / B (ns) | Time saved by A |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 5.521 / 6.430 | 14.14% | 8.243 / 8.917 | 7.56% |
| 32 | 27.788 / 28.493 | 2.48% | 51.930 / 52.490 | 1.07% |
| 128 | 103.074 / 103.761 | 0.66% | 201.072 / 200.490 | −0.29% |
| 4,096 | 3,205.633 / 3,206.803 | 0.04% | 6,477.609 / 6,449.697 | −0.43% |

On four elements the saving was less than one nanosecond per invocation.
At 128 elements and above the median differences were below 1% in either
direction. Compiler context and cache locality matter, so these percentages
apply only to the isolated loop.

## Recomputing the tables

Run this from `fv/` with Python 3. The proof table compares means and
resamples complete A/B pairs. The isolated table compares medians of
the per-call timings. Rounding happens after computing each percentage.

```python
import csv
import random
from collections import defaultdict
from statistics import mean, median

groups = defaultdict(list)
with open("decisions/0005-timings.csv", newline="") as source:
    for row in csv.DictReader(source):
        pairs = groups[row["build"], row["workload"], row["unit"]]
        assert int(row["pair"]) == len(pairs) + 1
        pairs.append((float(row["A_default"]), float(row["B_noinline"])))

def saving(pairs, statistic):
    a, b = map(statistic, zip(*pairs))
    return 100 * (1 - a / b)

rng = random.Random(123)
for (build, workload, unit), pairs in groups.items():
    assert len(pairs) == 32
    proof = unit == "ms"
    statistic = mean if proof else median
    a, b = map(statistic, zip(*pairs))
    digits = 2 if proof else 3
    print(build, workload, unit, f"{a:.{digits}f}", f"{b:.{digits}f}",
          f"{saving(pairs, statistic):.2f}%")
    if proof:
        samples = sorted(saving(rng.choices(pairs, k=len(pairs)), mean)
                         for _ in range(4000))
        print(f"  95% interval {samples[100]:.2f}% to {samples[3899]:.2f}%")
```
