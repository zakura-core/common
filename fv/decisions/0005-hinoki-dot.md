# 0005 · Should optimized Hinoki builds keep a callable dot product?

**Open for review.** Recommendation B would change Rust code generation
in the two optimized builds selected by [decision 0004](0004-hinoki-release-builds.md).
The checked release files still use the current Rust source.

## Why this matters now

In [trace packing](../../crates/hinoki/src/pcs/ring_switch/trace_packing.rs),
`reduce` first computes `dot(sumcheck, claim.sumcheck_weights)`. This
field element contributes to all 128 entries of the [initial row](../Spec/TraceInitial.lean).
The kernel theorem accepts arbitrary initial entries. To prove the actual
caller, we need to show how those entries were computed.

Both releases already contain a named [binary_field::dot](../../crates/hinoki/src/binary_field.rs).
The compiler also emits the mask dot product directly inside `reduce`.
A proof of the named function alone would miss those instructions.
The [AVX2 prefix](../Hinoki/ReducePrefix.lean) includes 256-bit groups,
a smaller group and a possible last element. The
[PCLMUL-only prefix](../Hinoki/Pcl/ReducePrefix.lean) has its own loop.
Both currently decode in the model.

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
above `pub(super) fn dot`. The proposed target restriction would keep
other builds unchanged. Rebuilding without that edit in the same directory
reproduced both recorded release SHA-256 digests.

| Build | `reduce` bytes, current → trial | Bytes from entry through kernel call | Median self-check time |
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

Before adopting B, compare representative prover workloads, confirm the
target restriction and recheck both linked images. Prove the new calls
against the shared dot-product specification. An inline attribute alone
gives no machine-code guarantee. Revisit if the cost of a call becomes
significant or a compiler introduces new clones.
