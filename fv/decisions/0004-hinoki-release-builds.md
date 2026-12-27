# 0004 · Which x86-64 Hinoki executables will ship?

**Open for review.** Decide which binaries the independent proof-system
release will distribute. This decision determines the first release checks
and proof order. It leaves the broader [#1127 plan](../../fv-pr-1127-plan.md)
and the remaining platforms in the [inventory](../Inventory.md).

## What changes with the build

In [binary_field.rs](../../crates/hinoki/src/binary_field.rs),
`opt_f_enabled()` is a constant expression. With `experimental-field`
on x86-64, `pclmulqdq` enables the optimized branch. AVX2 and VPCLMULQDQ
add 256-bit kernels where implemented. The choice happens at compilation.
A person installing the AVX2 build cannot switch it to the portable path
by running it on an older CPU.

All three Linux x86-64 builds below passed the native self-check on the
same compatible host at revision `cd4347a5`. The sizes are ELF symbol sizes
in bytes. They indicate distinct proof obligations, not relative speed.

| Target features | `reduce` | `accumulate_shifted` | Evidence for trace packing |
| --- | ---: | ---: | --- |
| `+pclmulqdq,+avx2,+vpclmulqdq` | 5,097 | 372 | The linked proof runs from the last four caller instructions through return under the stated contract. |
| `+pclmulqdq` | 4,866 | 388 | The weight update matches the same 34 bytes. The product and surrounding kernel need another proof. |
| `-pclmulqdq,-avx2,-vpclmulqdq` | 22,585 | Absent | The source computes the coordinate masks directly in the other branch. The rolling-weight kernel theorem does not cover this link. |

The [reference command](../Inventory.md#hinoki-proof-system-release)
builds the first configuration. Change only the value after
`-C target-feature=` to reproduce the other two. Preserve each executable
before building another configuration in the same Cargo target directory.
The [kernel check](../scripts/check_elf.py) rejects both other configurations
when invoked with `--require-kernel`.

## Release options

| Option | First release scope | Consequences |
| --- | --- | --- |
| A. AVX2 build only | Require PCLMULQDQ, AVX2 and VPCLMULQDQ. | Smallest initial proof surface. Excludes machines missing any required feature. |
| B. Both optimized builds | Offer the PCLMUL-only build as a separate executable alongside AVX2. | Extends support to machines with PCLMULQDQ that lack the wider instructions. Requires another kernel proof and a clear installation choice. |
| C. Include portable x86-64 | Offer a portable build as well. | Includes machines without PCLMULQDQ. Requires the direct polynomial path and its caller to meet the same specification. |

B is the proposed choice if the release targets a range of x86-64 prover
machines. A fits a deployment with a known CPU fleet. C is appropriate
if baseline x86-64 support is a release requirement. A single executable
with runtime dispatch would be a separate production change.

Revisit when deployment targets, CPU requirements, dispatch strategy or
packaging change. AArch64 and the separate `zakurad` release need their
own target decisions.
