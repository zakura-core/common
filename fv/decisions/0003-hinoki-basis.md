# 0003 · Connect the dual basis to the linked program

**Accepted · Option A.** Ship the trace mask and dual array as one
immutable object. Keep the old constructor as an independent test.
The [kernel theorem](../Hinoki/AccumulateShifted.lean) works for every
table and both [CPU modes](0002-hinoki-bit-scan.md).

## Why the source of the table matters

In the previous version of [trace_packing.rs](../../crates/hinoki/src/pcs/ring_switch/trace_packing.rs),
`reduce` forced `BASIS` before passing `&basis.dual` to `accumulate_shifted`.
The compiler used a fixed address for the array. At kernel entry the code
expected 128 field elements there. On disk the same address started with a
relocation for the initializer function pointer.

[The ELF check](../scripts/check_elf.py) verified that address, the initial
object, its relocation and the initializer's machine code. The proof uses
the bytes in memory **when the kernel starts**. A matching initializer
digest alone tells us neither what it computes nor when it ran.

| Option | Evidence needed | Cost and remaining trust |
| --- | --- | --- |
| **A. Link an immutable table** | Generate the trace mask and dual array. Have Lean check their mathematical properties and compare the certified bytes with the linked read-only data. | Changes production Rust. Recheck code layout, relocations, artifact binding, size and performance. Keep the current constructor as an independent test. |
| B. Keep a caller contract | Specify the initialized values as a premise at the caller boundary. Check the mathematical table separately and compare it with the Rust constructor in tests. | Keeps the binary unchanged. Correct initialization and publication in the actual process remain trusted. |
| C. Prove runtime initialization | Follow the compiled constructor through the trace computations and matrix inversion. Establish when the caller can read the result and account for synchronization. | Keeps production Rust unchanged. Requires new machine proofs and an explicit model or trusted contract for synchronization. |

The table depends only on fixed field parameters. With A the checker can
inspect the data the routine reads. The [generator](../scripts/generate_basis.py)
writes the Rust and Lean literals. The [trace proof](../Spec/BasisTrace.lean)
and [duality proof](../Spec/Duality.lean) independently validate those values.
The [binding](../Hinoki/Basis.lean) relates the 2,064 bytes in the executable
to exactly the two 64-bit loads used for each field element. The
[linked theorem](../Hinoki/LinkedBasis.lean) applies those proofs to the
table in memory and shows it is preserved on return.

## What to verify under any choice

1. The trace mask encodes the field trace on each polynomial basis vector.
2. For every pair of indices `i, j`, the trace of `X^i * dual[j]` is one
   exactly when `i = j`. This is the coordinate rule exercised by
   `trace_dual_extracts_each_coordinate`.
3. The table read by the kernel agrees with those elements in the correct
   order and encoding. Each entry is 16 little-endian bytes. The caller
   must also establish the remaining buffer and stack premises.

Revisit the binding if the polynomial, representation, initializer,
linker layout or target changes.
