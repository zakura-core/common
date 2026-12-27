# 0006 · Where should the prover row proof start?

**Accepted.** Keep [`trace_packing::reduce`](../../crates/hinoki/src/pcs/ring_switch/trace_packing.rs)
callable and inline `build_prover_row` into it. The `#[inline(never)]`
on `reduce` applies only on x86-64 with `experimental-field` and target
feature `pclmulqdq`. This includes the two [release builds](0004-hinoki-release-builds.md).
The extracted helper has `#[inline(always)]`. The ELF check must still
confirm the emitted instructions and call targets for every build.

## The boundary a reviewer should look for

At `a92afe17` the compiler folded `reduce` into `reduce_terminal` in
both executables. The prover row had no separate symbol. A change to the
outer protocol could then change the stack layout and register allocation
for the row. Keeping `reduce` callable gives the checker a smaller,
named function in which to locate the same operation on each backend.

Start with a field element `mask_eval` and four inputs from the caller —
128 seeds, the target, lane weights and slices. In the linked builds,
the [first dot call](0005-hinoki-dot.md) returns `mask_eval` in RDX:RAX.
The [prover row](../Hinoki/RowEntry.lean) starts immediately after the call, at offset `+0x76`
inside `reduce`. The [initial row](../Spec/TraceInitial.lean) adds the
seed square, seed, dual element times the mask and a term selected by
the corresponding target bit. Then [`accumulate_shifted`](../Spec/TracePacking.lean)
adds the slice contributions to these 128 entries.

The row contract takes the **value** of the mask as an input. Showing
that the caller passed the correct slices to `dot`, that its result is
the intended mask and that the prover branch was entered remains a
separate caller obligation. Inside `reduce`, the row ends when control
returns from `accumulate_shifted`. The rest of the protocol is outside
this contract.

| Option | Implication for the proof | Production trade-off |
| --- | --- | --- |
| Keep the original inlining | Locate the row inside `reduce_terminal` and track the surrounding protocol's stack and registers. | Preserves compiler freedom. Unrelated caller edits can require a new proof of this range. |
| **Keep `reduce` callable and inline the row** | Locate the row relative to a named symbol. Reuse the existing `dot` and `accumulate_shifted` call boundaries. | Adds a call to `reduce` in these builds. The compiler can still construct the row directly in the frame of `reduce`. |
| Give `build_prover_row` its own non-inlined function | Obtain a dedicated row entry and return, including the ABI for a 2048-byte result. | May add argument passing or a row copy. Check the actual result placement and performance before switching. |

## What changed in the linked code

We built an archive of `a92afe17` and the production Rust changes in
`ae0ab346` with the same locked [Cargo commands](../coverage.json) and
Rust 1.97.1. The timing run preceded a test-only addition in `ae0ab346`.
Rebuilding with that test present reproduced both measured release
executables byte for byte. We did not benchmark a separate non-inlined
builder.

| Static observation | AVX2 | PCLMUL-only |
| --- | ---: | ---: |
| `reduce_terminal` bytes, before → after | 5,824 → 2,012 | 5,975 → 2,093 |
| New `reduce` symbol, bytes | 3,900 | 3,717 |
| Call to `accumulate_shifted`, before, relative to `reduce_terminal` | `+0x7f8` | `+0x863` |
| Call to `accumulate_shifted`, after, relative to `reduce` | `+0x1b1` | `+0x1c4` |
| `accumulate_shifted` bytes, both builds | 372 | 388 |
| Whole `.text` section bytes, before → after | 2,719,301 → 2,718,101 | 2,710,469 → 2,710,309 |
| Unstripped ELF bytes, before → after | 4,910,144 → 4,909,552 | 4,888,240 → 4,887,944 |
| Stripped ELF bytes, before → after | 3,396,696 → 3,395,512 | 3,384,840 → 3,384,584 |

Use `nm -S` for symbol extents and `objdump -d -Mintel` for direct calls.
Subtract the address of the containing function from the call instruction's
address. In both new binaries `reduce_terminal` calls `reduce`, which
calls `dot` at `+0x71` and `accumulate_shifted` at the offset above.
Neither has a separate `build_prover_row` symbol. Use `size -A` for
section sizes and `strip --strip-all -o` to produce a stripped copy.

## Local timing trial

The [48 paired observations](0006-timings.csv) measure wall-clock time
for an entire successful `hinoki-self-check` process, including startup.
The host was an AMD Ryzen 7 PRO 8840HS with CPU affinity set to logical
CPU 4 and `RAYON_NUM_THREADS=1`. For each backend, run 26 pairs, alternating
which executable runs first. Start with the baseline first. Discard the
first two pairs as warm-ups. Each recorded duration uses the difference
of two Python `time.monotonic_ns()` readings around `subprocess.run` with
captured output. Require a successful exit and the self-check success message.

| Backend | Before median [Q1, Q3], ms | After median [Q1, Q3], ms | Median paired change, ms | Faster after |
| --- | ---: | ---: | ---: | ---: |
| AVX2 | 104.70 [94.05, 120.48] | 100.93 [95.20, 111.99] | −2.54 | 13/24 |
| PCLMUL-only | 112.17 [102.61, 126.10] | 114.36 [105.06, 147.54] | +1.35 | 10/24 |

Use `statistics.quantiles(values, n=4)` with Python's default exclusive
method for each column. For the paired change take the median of
`after_ms - before_ms` within each backend. Builds were running in the
background. The broad overlap and mixed signs leave small speed changes
unresolved. These process timings cannot isolate the cost of a call or
establish performance on a representative prover workload.

Revisit if a new compiler moves or duplicates the builder, the extra call
affects a production workload, or another caller needs the row as a
separate function.
