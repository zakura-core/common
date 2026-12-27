# 0003 · Connect the dual basis to the linked program

**Open for review.** The options below concern the source of the table.
The [kernel theorem](../Hinoki/AccumulateShifted.lean) works for every
table and both [CPU modes](0002-hinoki-bit-scan.md).

## Why this needs a decision

In [trace_packing.rs](../../crates/hinoki/src/pcs/ring_switch/trace_packing.rs),
`reduce` forces `BASIS` before passing `&basis.dual` to `accumulate_shifted`.
The compiler uses a fixed address for the array. At kernel entry the code
expects 128 field elements there. On disk the same address starts with a
relocation for the initializer function pointer.

[The ELF check](../scripts/check_elf.py) verifies that address, the initial
object, its relocation and the initializer's machine code. The proof uses
the bytes in memory **when the kernel starts**. A matching initializer
digest alone tells us neither what it computes nor when it ran.

| Option | Evidence needed | Cost and remaining trust |
| --- | --- | --- |
| **A. Link an immutable table** | Generate the trace mask and dual array. Have Lean check their mathematical properties and compare the certified bytes with the linked read-only data. | Changes production Rust. Recheck code layout, relocations, artifact binding, size and performance. Keep the current constructor as an independent test. |
| B. Keep a caller contract | Specify the initialized values as a premise at the caller boundary. Check the mathematical table separately and compare it with the Rust constructor in tests. | Keeps the binary unchanged. Correct initialization and publication in the actual process remain trusted. |
| C. Prove runtime initialization | Follow the compiled constructor through the trace computations and matrix inversion. Establish when the caller can read the result and account for synchronization. | Keeps production Rust unchanged. Requires new machine proofs and an explicit model or trusted contract for synchronization. |

A is the proposed choice if a production change is acceptable. The table
depends only on fixed field parameters. An immutable table lets the checker
inspect the data the routine will read. A generator can then be outside the
trust base if Lean independently validates its output. Check the actual
linked layout again because the compiler may move or specialize the kernel.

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
