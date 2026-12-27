# 0004 · Which x86-64 Hinoki executables will ship?

**Accepted · B.** The independent Hinoki proof-system release will offer
two separate optimized executables. Choose one at installation time based
on the CPU and OS. This keeps support for machines with PCLMULQDQ but
without AVX2 or VPCLMULQDQ. It also gives each release file its own checked
instruction sequence. The [#1127 plan](../../fv-pr-1127-plan.md) and
[inventory](../Inventory.md) retain the wider platform scope.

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
| `+pclmulqdq` | 4,866 | 388 | The linked proof runs from the last three caller instructions through return under the same external copy contract. |
| `-pclmulqdq,-avx2,-vpclmulqdq` | 22,585 | Absent | The source computes the coordinate masks directly in the other branch. The rolling-weight kernel theorem does not cover this link. |

Run `./scripts/check.sh` in `fv/`. The [builder](../scripts/build_hinoki.py)
uses separate Cargo directories and checks each staged file against the
requested backend before installing both names in `target/fv-release/`.
Use `--backend avx2` or `--backend pclmul` to enforce the choice on a
separately supplied file. [Backends.agree](../Hinoki/Backends.lean)
relates the two caller contracts. The [inventory](../Inventory.md#hinoki-proof-system-release)
lists file names and flags. Packaging must retain this distinction.

## Release options

| Option | First release scope | Consequences |
| --- | --- | --- |
| A. AVX2 build only | Require PCLMULQDQ, AVX2 and VPCLMULQDQ. | Smallest initial proof surface. Excludes machines missing any required feature. |
| B. Both optimized builds | Offer the PCLMUL-only build as a separate executable alongside AVX2. | Extends support to machines with PCLMULQDQ that lack the wider instructions. Requires another kernel proof and a clear installation choice. |
| C. Include portable x86-64 | Offer a portable build as well. | Includes machines without PCLMULQDQ. Requires the direct polynomial path and its caller to meet the same specification. |

A single executable with runtime dispatch would be a separate production
change. Neither file targets a machine without PCLMULQDQ.

Revisit when deployment targets, CPU requirements, dispatch strategy or
packaging change. AArch64 and the separate `zakurad` release need their
own target decisions.
