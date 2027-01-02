# Shifted-scalar multiplication

The x86 fixed-scalar helpers in
[Hinoki](../../crates/hinoki/src/binary_field_x86.rs) use a different product
from the earlier three-product Karatsuba implementation. The independent
reference remains [Spec.F128.mul](../Spec/BinaryField/Product.lean).

## Arithmetic

[ShiftedScalar.shifted](../Kernels/BinaryField/ShiftedScalar.lean) proves that
the two precomputed limbs encode multiplication of the scalar by X⁶⁴.
For a low-limb multiplier, the two carry-less products of the scalar limbs
need one fold. Bilinearity lets the two low-limb multipliers share that
fold. `value_eq` proves the resulting five-product formula for all four input
limbs using the processor model's low and high carry-less operations.

[ShiftedScalarPacked](../Kernels/BinaryField/ShiftedScalarPacked.lean)
checks the immediate selections and packing for one lane. The two-lane
theorem allows different scalars in the two lanes. The low lane of a
broadcast setup also works for an odd tail. For a short scalar the first
packed operand equals the original scalar.

## AVX2 linked wrapper

[ShiftedAvx.All](../Artifacts/HinokiSelfCheck/ShiftedAvxAll.lean) starts at
the linked `mul_scalar_into` entry and follows the instructions through RET.
Its [entry conditions](../Artifacts/HinokiSelfCheck/ShiftedAvxDispatch.lean)
require equal lengths, mapped code, stack space, aligned nonwrapping
buffers and the polynomial word. The input and destination may coincide
exactly or be disjoint. The postcondition gives each output element, the
return PC, stack pointer, preserved registers, and a byte frame outside the
destination and 24-byte stack frame. `unchanged` specializes that frame to
the input bytes for separate slices. The trace depends on the public
addresses and element count.

| Offset from entry | Checked path |
| --- | --- |
| 0–29 | Stack spills, equal-length guard and length dispatch |
| 98–220 | Empty branch and single-element product, including VPBLENDD and the short return |
| 29–98, 220–388 | Broadcast, shifted-scalar setup and four-element groups |
| 388–499 | Optional two-element group with its loop exit |
| 499–587 | Optional odd product, stack restoration, VZEROUPPER and RET |

The [entry witnesses](../Artifacts/HinokiSelfCheck/ShiftedAvxWitness.lean)
cover all lengths from 0 to 4096 for a concrete pair of buffers. The
correctness theorem uses the general entry conditions. The [image
checker](../scripts/shifted_scalar.py) binds the code and the RIP-relative
word in the self-check executable. `linkedResidue` checks its address in
Lean. These claims concern the modeled machine and those linked bytes.
Other call sites, timing, and host feature support require separate evidence.

## Linked callers

The [novel basis proof](../Artifacts/HinokiSelfCheck/ShiftedCaller.lean)
checks `scaled_at_into` from its first PUSH to RET on both backends.
It derives the factors from the point, weight and supplied basis tables.
The [entry reads](../Callers/Hinoki/NovelBasis/StartMeta.lean) interpret
the 32-byte basis object as two slice descriptors. The normalizers start
at byte 0 and the inverses at byte 16. Each stores a pointer then a length.
These offsets describe the linked code. Rust can change them in another build.
At log size zero the only output is the seed weight and the code does
not read the basis pointer. The [weights proof](../Artifacts/HinokiSelfCheck/ShiftedWeightsStack.lean)
checks one invocation of the forward projection closure in
`BinaryWeights::evaluate`, including the calls on each chunk and the
[empty range](../Artifacts/HinokiSelfCheck/ShiftedWeightsStackEnd.lean).
The proofs include register restoration and trace agreement under their
public input assumptions. Table generation and scheduling are outside
these caller contracts.

[Audit.ShiftedCallers](../Audit/ShiftedCallers.lean) checks both sets of
theorems and witnesses. The [caller checker](../scripts/shifted_callers.py)
binds the four caller symbols and their direct CALL targets to the linked
wrappers. Pass the AVX2 binary first and the PCLMUL-only binary second.

```sh
python3 -B fv/scripts/shifted_callers.py --test "$avx2" "$pclmul"
```

## PCLMUL-only wrapper

[ShiftedPcl.pclAll](../Artifacts/HinokiSelfCheck/ShiftedPcl.lean) proves
the result, return address, stack restoration, preserved registers and
memory outside scratch and output for every valid length. The empty
path takes nine modeled instructions. A nonempty call takes 24 plus 19
per element. The [loop](../Kernels/BinaryField/X86/ShiftedPclLoop.lean)
tracks the next byte offset and establishes that a store cannot destroy
a later input. The proof includes exact aliasing and separate slices.
The linked witness uses seven nonzero inputs.

## Call sites inside larger functions

The [site checker](../scripts/shifted_sites.py) expects 11 direct calls in
each executable. Two occur inside the complete caller proofs above.
For the other nine, start at the first instruction that prepares the
arguments. Follow the actual CALL into the multiplier and stop at the
instruction immediately after the CALL. That is the scope of each
[execution theorem](../Artifacts/HinokiSelfCheck/ShiftedSiteKernel.lean).

| Enclosing code | Calls per build | What the proof checks or assumes |
| --- | ---: | --- |
| TopStage | 1 | The length loaded from the descriptor must match R14. |
| Trace packing | 1 | Both builds load the source through RBX. The destination comes from R8 on AVX2 and RDX on PCLMUL. |
| BEEP deferred weights | 1 | The descriptor supplies the source and scalar. The PCLMUL path requires RBP and R15 to agree on the length. |
| BEEP split | 1 | With RAX twice RSI, both halves have RSI elements. The expansion theorem derives the two slices from one allocation. |
| BEEP prefix | 4 | Three paths in `prove_or_verify` and one in `interleaved_factors_prefix` select the smaller of two unsigned lengths. |
| BitZ verifier | 1 | R10 gives the length. A pointer in the stack frame supplies the scalar for two stack-resident slices. |

For example, the [prefix proof](../Artifacts/HinokiSelfCheck/ShiftedPrefix.lean)
distinguishes the number of elements to multiply from the offset of the
destination. If RDX is 9 and RCX is 8, the conditional move selects 8
elements. The destination still starts 9 elements after the base pointer.
At 16 bytes per element that is a 144-byte offset. The address calculation
uses 64-bit machine arithmetic. The caller must supply valid, disjoint
slices at the resulting addresses.

The [return contract](../Callers/Hinoki/ScalarSites/Direct.lean) relates
each output to its original input, restores the stack pointer and
preserves bytes outside the destination and 32 bytes below the incoming
stack pointer. That scratch space includes the pushed return address.
The proofs also give the modeled instruction and memory events.

Concrete states exercise the [first four sites](../Artifacts/HinokiSelfCheck/ShiftedSiteWitness.lean),
[both prefix comparison outcomes](../Artifacts/HinokiSelfCheck/ShiftedPrefixWitness.lean)
and [BitZ](../Artifacts/HinokiSelfCheck/ShiftedBitz.lean) in each build.
They show the entry conditions can hold. Establishing those conditions
on every path from the enclosing function's entry remains separate work.
A direct-call scan also cannot establish coverage of indirect or inlined uses.
