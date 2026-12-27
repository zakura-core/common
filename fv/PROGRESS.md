# Verification progress for #1127

The [plan](../fv-pr-1127-plan.md) defines the milestones.
[Inventory.md](Inventory.md) maps the five families to callers, selectors
and build configurations. [coverage.json](coverage.json) records the
artifacts and the ranges tied to the machine proofs.
See the [guide](README.md) for reproduction and review.

**Current boundary.** [Decision 0004](decisions/0004-hinoki-release-builds.md)
selects two Linux x86-64 executables. For each, the proof starts at the
last 21 bytes of argument setup and call in `reduce` and returns to the
following instruction. [Backends.agree](Hinoki/Backends.lean) proves
equal outputs on the same **arbitrary initial values, weights and slices**
with independent BMI1 settings. Both use the certified dual elements from
read-only memory. Entry assumptions include the caller's stack and buffers,
stable mappings, a resolved copy target and an external contract for libc.
Earlier control flow and buffer construction in `reduce` remain open.
The Hinoki proof-system release is independent of `zakurad`. Packaging and
release CI remain open. Pasta follows Hinoki.

| Milestone | Evidence and remaining work |
| --- | --- |
| M0 · model and pilot | [ZakuraCommon](lakefile.toml) pins [Lean 4.37.1](lean-toolchain). [Machine/Smoke.lean](Machine/Smoke.lean) exercises the symbolic checker on the first two instructions. The instruction report below explains the choice. |
| M1 · leaf | [`Hinoki.mulByX_correct`](Hinoki/MulByX.lean) proves the nine instructions for all input limbs and unspecified flag values. [`Hinoki.update_weight`](Hinoki/Row.lean) derives slot bounds and preserves the other 127 array entries under its caller assumptions. |
| M2 · callable kernel and release check | [`hinoki-self-check`](../crates/hinoki/src/bin/hinoki-self-check.rs) supplies a linked `accumulate_shifted`. Both checks cover the kernel, table, selected links and a stripped copy. Release CI remains open. Segment proofs and outstanding obligations are listed below. |
| M3 · family entry | Four caller instructions establish the kernel contract in both releases. The earlier mask call reaches the selected helper or loop path. Prove the earlier buffer setup and branch selection. |
| M4–M5 · rollout | Cover the five families and both target architectures, audit the [#1123 regression](https://github.com/zakura-core/common/pull/1123), then close the release matrix. |

## Toolchain and audit

The [vendored model and local change log](vendor/crypto-notes/README.md)
identify Anthropic's upstream revision, license, selected modules and
compatibility edits. [Bootstrap](scripts/bootstrap.py) checks the SHA-256 of
the [Bonsai BLAKE2 specification](https://github.com/valargroup/bonsai/blob/8f165aa0dbd513a04cb371cb289a1f0c69ebb321/fv/BonsaiSpec/Concrete/Blake2.lean)
for the separate [BonsaiSpec dependency](deps/BonsaiSpec/lakefile.toml).
The build includes that module's tests. Both BLAKE2 backend proofs remain
open. [Audit.lean](Audit.lean) checks the named proof dependencies for
unexpected axioms.

## Hinoki instruction report

In the reference AVX2 self-check ELF, `trace_packing::accumulate_shifted` starts
at virtual address `0x11ad50`. The [source update](../crates/hinoki/src/pcs/ring_switch/trace_packing.rs)
`*weight = weight.mul_by_x()` occupies the half-open range
`[+0x73, +0x95)` relative to this symbol. Its 34 bytes start at virtual
address `0x11adc3` and file offset `0x119dc3`. All five links in the
manifest contain this leaf at the same offset relative to the function.

| Artifact | CPU features in addition to the target defaults | Function bytes | Weight update VA | Binding |
| --- | --- | ---: | --- | --- |
| `hinoki-self-check-avx2` | PCLMULQDQ, AVX2, VPCLMULQDQ | 372 | `0x11adc3` | Caller segment, kernel and table |
| `hinoki-self-check-pclmul` | PCLMULQDQ | 388 | `0x108b83` | Caller segment, kernel and table |
| `bonsai_blake2b` benchmark | PCLMULQDQ, AVX2, VPCLMULQDQ | 372 | `0x1dbaa3` | Weight update |
| `bonsai_blake2b` benchmark | PCLMULQDQ | 388 | `0x94b23` | Weight update |
| Hinoki release-test executable | PCLMULQDQ, AVX2, VPCLMULQDQ | 372 | `0x5687c3` | Weight update |

[Decode.lean](Hinoki/Decode.lean) checks the following instructions at
hexadecimal offsets relative to the leaf. There is no leaf prologue,
branch, call, literal pool or data load.

| Offset | Bytes | Intel operands | Effect |
| --- | --- | --- | --- |
| 00 | 49 89 f1 | mov r9,rsi | copy high limb |
| 03 | 49 0f a4 f9 01 | shld r9,rdi,1 | shift high limb with carry from low |
| 08 | 49 01 e0 | add r8,rsp | compute destination |
| 0b | 48 01 ff | add rdi,rdi | shift low limb |
| 0e | 48 c1 fe 3f | sar rsi,63 | broadcast old top bit |
| 12 | 81 e6 87 00 00 00 | and esi,0x87 | reduction mask, zero extended |
| 18 | 48 31 fe | xor rsi,rdi | reduced low limb |
| 1b | 4d 89 48 08 | mov [r8+8],r9 | store high 8 bytes |
| 1f | 49 89 30 | mov [r8],rsi | store low 8 bytes |

These nine encodings have checked decoding and semantics in the local
model. The original upstream decoder also covered them. See upstream's [SailX86.decode_refines and simulates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/README.md).
This package checks the small model. It does not rebuild the separate Sail
proofs or assert hardware equivalence. PF and AF are outside the relation.
The [model assumptions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/SOUNDNESS.md)
include a single uninterrupted core, stable mappings and available CPU/OS
features. Applying the upstream Sail result additionally needs its user-mode
system configuration, code/data below 2^47, resident 4 KiB pages, separate
writable data and executable code pages, DF clear and 14 bytes of readable
executable lookahead. No timing claim is made.

### Pilot selection

The first two XORs in `binary_field::interpolate` in the release-test ELF
implement field addition in six bytes, but neither benchmark retained the
function as a symbol. The complete 134-byte interpolation originally had
six undecoded instructions. The multiply-by-X leaf survives all five links
and exercises both polynomial reduction and memory stores.

## M2 work in the enclosing kernel

The reference executable is built from the public Hinoki API. Its native
self-check generates a proof, encodes and decodes it, accepts the expected
public bit and rejects a changed bit. This is a smoke test. The Lean proof
is about the machine instructions of `accumulate_shifted` in this executable.

### What the outer theorem establishes

For AVX2 start with [`ReduceCall.Valid`, `correct` and `Result`](Hinoki/ReduceCall.lean).
At `reduce + 0x1c3` the weight pointer is at `[rsp + 0x50]` and the slice
pointer is in RBX. [Caller.correct](Hinoki/Caller.lean) constructs the output
pointer at `rsp + 0x120`, reloads the weight pointer, copies RBX to RDX and
calls the kernel. The first 15 instructions reach libc. Every permitted
return from libc takes the machine back through the kernel to
`reduce + 0x1d8` with the caller's original RSP. The frame allows changes
only to the output and declared stack workspace.
`ReduceCall.possible` exhibits a consistent layout with nonzero initial
weight and slice, both code regions, the GOT slot and the certified table.

For PCLMUL-only, [Caller.correct](Hinoki/Pcl/Caller.lean) starts at
`reduce + 0x1d5`, loads the weight pointer from `[rsp + 0x50]` and sets
the output to `rsp + 0x110`. R14 supplies the slices via RDX. The first 15 steps
reach libc. `Hinoki.Pcl.ReduceCall.correct` gives the continuation at
`reduce + 0x1ea`. The [specializer](scripts/specialize_pcl.py) instantiates
the shared proof sources for this layout during bootstrap. Both builds
have checked witnesses for the caller premises and share [Libc.Post](Hinoki/Libc.lean).

[LinkedBasis.Result](Hinoki/LinkedBasis.lean) includes the arithmetic
result with the fixed dual basis, the trace identity and preservation of
the entire table. The underlying theorem also works on arbitrary tables.

Read [`AccumulateShifted.Valid`, `correct` and `Result`](Hinoki/AccumulateShifted.lean)
together with [`Entry.Valid`](Hinoki/Entry.lean). They require mapped code,
a resolved copy target, stack space, aligned slices and basis, and a
writable output separate from the inputs, code, GOT slot, return word
and stack workspace. `AccumulateShifted.possible` gives an example with
first weight, slice and table element all equal to one. Its 4096 bytes of
scratch illustrate consistency and impose no upper bound on actual libc use.

* The first 11 instructions save five registers, allocate a local row,
  prepare a 2048-byte copy and call the target in the GOT. CALL produces
  two events. [`Entry.correct`](Hinoki/Entry.lean) establishes
  [`Libc.Args`](Hinoki/Libc.lean) and exhibits a consistent return state.
* For every return satisfying [`Libc.Post`](Hinoki/Libc.lean), five setup
  instructions lead into [`Slices.correct`](Hinoki/Slices.lean). It accounts
  for 128 slices of 128 lanes, including each conditional contribution.
  Seven more instructions restore saved registers and return. The exact
  instruction count after the copy is `5 + (body base s).length + 7`.
  The body trace depends on the weights.
* The returned output equals [`Spec.TracePacking.accumulate`](Spec/TracePacking.lean)
  applied to the four entry arrays. Memory outside the output and stack
  footprint is preserved. The caller's saved address becomes the instruction
  pointer, RSP advances past that word and the modeled callee-saved registers
  are restored.
* [`ZeroKernel.correct`](Hinoki/ZeroKernel.lean) gives a simpler independent
  check for zero weights. It needs fewer separation premises, proves that
  every output byte is unchanged and counts 312,332 steps after the copy.

[Decision 0001](decisions/0001-hinoki-indirect-call.md) records the choice
to model the indirect call and the two alternatives. The [extension](Machine/Indirect.lean)
preserves successful runs of the upstream interpreter. The ELF check binds
the signed displacement and GOT address to [`Call.slot`](Hinoki/Call.lean).
The runtime binding, libc behavior and scratch budget still require review.

### Proof map

Offsets below are hexadecimal relative to the AVX2 `accumulate_shifted`. Each link gives
the precise preconditions and trace.

| Entry | Proof | Role |
| --- | --- | --- |
| `+0x00` | [Prologue](Hinoki/Prologue.lean) | Save registers, reserve stack space and prepare copy arguments. |
| `+0x1e` | [Call](Hinoki/Call.lean) | Read the target from the GOT, push the return address and transfer control. |
| `+0x24` | [Setup](Hinoki/Setup.lean) | Establish the basis address and reduction constant. |
| `+0x40` | [NextRow](Hinoki/NextRow.lean) | Advance the slice pointer offset or enter the epilogue. |
| `+0x50` | [StartRow](Hinoki/StartRow.lean) | Read an aligned slice, prepare the two vector inputs and jump over padding. |
| `+0x9e` | [Load](Hinoki/Load.lean), [Branch](Hinoki/Branch.lean), [Iteration](Hinoki/Iteration.lean) | Select the zero or nonzero path from the actual indexed load. |
| `+0xb6` | [Product](Hinoki/Product.lean), [Carryless](Hinoki/Carryless.lean) | Relate the compiled vector instructions to [schoolbook multiplication and reduction](Spec/Product.lean). |
| `+0x107` | [ProductExit](Hinoki/ProductExit.lean), [Contribution](Hinoki/Contribution.lean) | Pass the computed product and loaded weight to the coordinate loop. |
| `+0x120` | [SelectBit](Hinoki/SelectBit.lean), [Coordinates](Hinoki/Coordinates.lean), [Nonzero](Hinoki/Nonzero.lean) | Select the lowest set bit, visit every selected entry once, then advance the working row. |
| `+0x139` | [Accumulate](Hinoki/Accumulate.lean) | XOR two contribution limbs into a slot under a local separation premise. |
| `+0x142` | [ClearBit](Hinoki/ClearBit.lean) | Clear exactly the selected bit, strictly decrease the mask and loop or exit. |
| `+0x70` | [Advance](Hinoki/Advance.lean), [Row](Hinoki/Row.lean) | Update the selected weight and test for row completion. |
| `+0x9e`, `+0x50` | [Lane](Hinoki/Lane.lean), [Visit](Hinoki/Visit.lean), [Slices](Hinoki/Slices.lean) | Compose both branches and carry the updated arrays through both loops. |
| `+0x9e`, `+0x50` | [ZeroRow](Hinoki/ZeroRow.lean), [ZeroSlices](Hinoki/ZeroSlices.lean) | Induct over remaining zero weights and arbitrary slices. |
| `+0x163` | [Epilogue](Hinoki/Epilogue.lean) | Restore registers and return. |

[Kernel.lean](Hinoki/Kernel.lean) checks the 372-byte image. The
[388-byte image](Hinoki/Pcl/Kernel.lean) has its own [row setup](Hinoki/Pcl/StartRow.lean),
[product](Hinoki/Pcl/Product.lean) at `+0xb6` and [extraction](Hinoki/Pcl/ProductExit.lean)
at `+0x10d`. Its coordinate loop begins at `+0x130`, [XORs](Hinoki/Pcl/Accumulate.lean)
at `+0x149` use R9 for the low limb and R10 for the high limb, and the
epilogue begins at `+0x173`. Its basis is at `0x438a0`.

Each check binds the 21 caller bytes and target, the `memcpy@GLIBC_2.14`
import and the read-only table. All 21 AVX2 and 17 PCLMUL-only negative cases passed.
Eleven change the leaf, kernel entry, product lane, two displacements, dual
array, trace mask, import relocation, earlier caller bytes, argument setup
or direct call target.
One changes stripped code and one supplies the wrong backend. Four change
the three calls to `dot` and its body. Four more change the AVX2 helper
targets and bodies. The three
diagnostic links still pass the leaf-only check. A separate test changed
an AVX2 dual element and another flipped the PCLMUL lane selector at kernel
`+0xce`. Lean rejected both even with updated manifest hashes.

### Immutable basis and AVX2 artifact identity

[Decision 0003](decisions/0003-hinoki-basis.md) records the production
change at `cd4347a5`. The 2,064 bytes at `0x43990` in that build (now `0x43910`) are in a read-only
segment, with no overlapping relocations. Only two displacements changed
in the 372-byte kernel. Lean checks all 129 little-endian elements against
the ELF, [the mask for every field element](Spec/BasisTrace.lean) and
[all 16,384 pairings](Spec/Duality.lean). The [memory proof](Hinoki/Basis.lean)
connects each group of 16 bytes to the CPU model's loads.

The unstripped executable shrank from 4,776,368 to 4,773,520 bytes.
Twelve alternating runs per executable with one Rayon thread, after one
warm-up each, gave median self-check times of 92.8 ms before and 91.9 ms
after. The observed ranges overlap. This measures the whole self-check,
including process startup, and cannot establish a kernel speedup.

GNU strip 2.47.20260726 produced a 3,320,192-byte copy. Both executables
passed the native self-check. [The manifest](coverage.json) records the current release
digests. The check compares program headers and file-backed segment data
through the last program region. It permits only section table metadata
changes in that prefix. The final distributed package remains unchecked.

The original decoder accepted 81 of the 91 instructions in the AVX2
benchmark under an exploratory comparison of GNU objdump boundaries,
`X86.decode` and `Core.sem`. The AVX2 self-check has the same instruction
layout. The [local decoder rows](vendor/crypto-notes/EXTENSIONS.md)
and the two-access call now cover all 91 instruction boundaries, including
the 12-byte padding skipped by the jump at `+0x62`.

| Offsets | Form | Obligation |
| --- | --- | --- |
| 1e | Indirect call through the `memcpy` slot | Check loader resolution, libc behavior and stack budget for deployment. |
| 64 | Padding NOP | StartRow proves the jump at 62 skips this padding. |
| bc, c2, d3, d9, f4 | VEX carry-less products | Product.correct checks the three products and two reduction folds against Spec.F128.mul. |
| fa | VPSLLDQ by 8 | ProductEnd.correct accounts for the byte shift in the final reduction. |
| 120, 125 | 64-bit TZCNT or BSF | [Decision 0002](decisions/0002-hinoki-bit-scan.md) covers both interpretations. Review the local BSF semantics and the nonzero premise. |

[Decoder tests](Hinoki/DecoderTests.lean) exercise the product, shift and
count encodings individually. Local decoder extensions do not inherit the
upstream Sail proof. [PclTests](Hinoki/PclTests.lean) covers legacy MOVDQA,
PCLMULQDQ, PSLLDQ and the 14-byte NOP. The release PCLMUL-only layout
checks all 94 boundaries, including the skipped padding at `+0x62` and
the executed NOP at `+0x122` on the nonzero path.

### Nonzero coordinates and the CPU baseline

[`Coordinates.correct`](Hinoki/Coordinates.lean) starts with a nonzero
128-bit mask in R15:R11 and an arbitrary contribution in R9:R10. Its trace
records the two read-modify-writes for each bit. The final array equals
the original array with the contribution XORed into precisely the selected
entries. Strict decrease of the mask proves termination.
[`Nonzero.correct`](Hinoki/Nonzero.lean) also proves that the output
writes preserve the separate weight array and that multiplying the current
weight by X preserves the output. The caller must supply the actual weight
in the mask and RSI:RDI, its index and byte offset, and the buffer layout.

The [existing workflow](../.github/workflows/hinoki-field-256.yml) and
[reference build](Inventory.md) enable PCLMULQDQ, AVX2 and VPCLMULQDQ.
Neither explicitly requires BMI1. [Decision 0002](decisions/0002-hinoki-bit-scan.md)
keeps those flags. [`Machine.Scan.run`](Machine/Scan.lean) takes the CPU
mode as a parameter. The same bytes execute as TZCNT with BMI1 and BSF
without it. [`SelectBit.selected_eq`](Hinoki/SelectBit.lean) proves that
an arbitrary scan result for a zero limb cannot change the selected index.
The machine proof covers the actual TEST and conditional move through
`SelectBit.correct`, `Coordinates.correct` and `Nonzero.correct` for both
modes. The local BSF interpretation has no independent Sail proof.

Before decision 0003, a diagnostic rebuild with `,+bmi1` appended to the reference target features
passed the native self-check. Both kernels were 372 bytes. The only kernel
differences were offsets `0x20`, `0x21`, `0x29` and `0x2a` in the two
RIP-relative displacements. The scan loop was identical. The checker
rejected the alternate build because the basis initializer also changed.
The reference target features remain unchanged.

### Reproduce the native comparisons

Run this from the workspace root on a compatible host.

```sh
RUSTFLAGS='-C target-feature=+pclmulqdq,+avx2,+vpclmulqdq' \
  cargo test --locked --release -p zakura-hinoki --features experimental-field \
  --target x86_64-unknown-linux-gnu --lib trace_packing::tests
CARGO_TARGET_DIR=target/fv-pclmul RUSTFLAGS='-C target-feature=+pclmulqdq' \
  cargo test --locked --release -p zakura-hinoki --features experimental-field \
  --target x86_64-unknown-linux-gnu --lib trace_packing::tests
```

All three tests passed. `linked_basis_matches_constructor` compares every
generated constant with the old constructor. `shifted_row_matches_direct_polynomial_products`
compares rolling weights with direct polynomial products on a test input.
`trace_dual_extracts_each_coordinate` checks all 128 × 128 pairings using
the Rust mask. Both full library runs passed 237 tests each with one timing
harness ignored. Both checked release files passed the native self-check
on the same AVX2-capable machine.

The PCLMUL-only executable and the three trace packing tests also passed
under QEMU 11.1.3 with the wider vector features and BMI1 disabled. After
`./fv/scripts/check.sh`, reproduce the executable test with

```sh
RAYON_NUM_THREADS=1 qemu-x86_64-static \
  -cpu qemu64,+pclmulqdq,-avx,-avx2,-vpclmulqdq,-bmi1 \
  target/fv-release/hinoki-self-check-pclmul
```

This exercises a different CPU configuration under emulation. Native tests
on an older machine remain a deployment check.

## M3 work in the caller

Both prefix images start at the first instruction of `trace_packing::reduce`.
Lean checks instruction lengths, the availability of modeled operations
and adjacency to the proved call. The ELF check compares every prefix byte
and rejects overlapping relocations. These checks do not prove a run
from `reduce` entry.

| Image | Prefix bytes | Boundaries | Initialization loop, relative to entry |
| --- | ---: | ---: | --- |
| [AVX2](Hinoki/ReducePrefix.lean) | 451 | 99 | `[0xd0, 0x1c3)` |
| [PCLMUL-only](Hinoki/Pcl/ReducePrefix.lean) | 469 | 104 | `[0xd0, 0x1d5)` |

The [initial row spec](Spec/TraceInitial.lean) takes the mask dot product
as a parameter. It proves the selected constant is X¹²¹ with field trace
one. [TargetBit.initial_value](Hinoki/TargetBit.lean) proves the two-limb
bit selection and the reduced square formula for every row index and
every input. Connecting that arithmetic to registers, loads and stores
is still open.

[Decision 0005](decisions/0005-hinoki-dot.md) keeps `dot` callable in both
optimized releases and records the proof and isolated loop timings.
[DotCall](Hinoki/DotCall.lean) proves the three instructions at
`reduce + 0x81` transfer control to the linked function with two equal
lengths and return address `reduce + 0x8c`. It assumes the register inputs.
[DotGuard](Hinoki/DotGuard.lean) composes this transfer with the spills
and length comparison. Ten AVX2 instructions reach `dot + 0x1d` and eight
PCLMUL-only instructions reach `dot + 0x17` without taking the panic
branch. Both preserve the return address. The code and stack assumptions
have witnesses for any length register. Neither slice has been read yet.

[MaskDispatch](Hinoki/MaskDispatch.lean) extends the same run from
`reduce + 0x81`. It proves the following for every unsigned length in RSI.

| Release | Steps | Destination | Arguments at the destination |
| --- | ---: | --- | --- |
| AVX2 | 21 | `add_pairs_128` for 0 or 1, otherwise `add_pairs_256` | Both slice descriptors, the [zeroed 48-byte accumulator](Hinoki/DotSetup.lean) and the [helper return address](Hinoki/DotHelperCall.lean). Requires 88 bytes of stack space below the original RSP. |
| PCLMUL-only | 10 | `dot + 0x1d` for 0 or 1, otherwise `dot + 0x3c` | Both pointers, their common length and the return address in `reduce`. |

The checker resolves all three calls in each `reduce`. Lean checks the
[207 AVX2 bytes](Hinoki/Dot.lean), [495 PCLMUL-only bytes](Hinoki/Pcl/Dot.lean)
and both AVX2 helpers ([368](Hinoki/AddPairs128.lean) and
[483 bytes](Hinoki/AddPairs256.lean)) against the ELF.
[DotDispatch](Hinoki/DotDispatch.lean) proves the initial comparisons
inside the helpers separately. A continuous proof into their loops still
needs the code and buffer layout at the destination.

[DotProduct](Hinoki/DotProduct.lean) proves that merging two or four
independent streams and reducing once gives the [scalar dot product](Spec/Dot.lean)
for every common length. This includes zero, a remaining pair in the wide
loop and the odd final element. `dot_congr` proves that elements outside
the two slices cannot affect the mathematical answer. It makes no claim
about the addresses accessed by the machine code.

### Remaining kernel obligations

- Derive the earlier caller premises in `reduce`, including the provenance of
  the weight and slice pointers, the selected branch and initialization
  of the output. Prove the selected dot product, including any tail.
- Justify the external call and trace assumptions for the release. Check the
  actual packaged executable after distribution processing. Before submitting
  the PR, add CI jobs on machines supporting each selected backend.
