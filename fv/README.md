# Reading a machine-code proof in ZakuraCommon

Suppose you change a Rust field operation to process two elements at a time.
Your tests agree with the scalar version. How do you know that the compiler
emitted code that gives the same answer for **every** input, or that the
last load stays inside the slice?

We write one mathematical definition in Lean and prove that each implementation
meets it. This is called **refinement**. A proof takes a particular sequence
of machine instructions, describes the states in which it can start, and
guarantees a result for every such state. A separate check connects those
instructions to bytes in a linked executable.

This guide follows one line from Hinoki's
[trace packing loop](../crates/hinoki/src/pcs/ring_switch/trace_packing.rs)
through both checks.

```rust
*weight = weight.mul_by_x();
```

The decision records explain how the model handles
[the call to memcpy](decisions/0001-hinoki-indirect-call.md),
[bit scans on different CPUs](decisions/0002-hinoki-bit-scan.md),
[the immutable table](decisions/0003-hinoki-basis.md),
[the two release builds](decisions/0004-hinoki-release-builds.md),
[keeping the dot product callable](decisions/0005-hinoki-dot.md) and
[where the prover row begins](decisions/0006-hinoki-prover-row.md).
For the list of theorems and their limits, see [PROGRESS.md](PROGRESS.md).
For build configurations and the versions of each operation a program can
select, see [Inventory.md](Inventory.md).

## Run the check

From `fv/` on x86-64 Linux, use the workspace Rust toolchain, Bash, Python
3.9+, curl, GNU `readelf`, GNU `strip` and elan. Elan selects the version in
[lean-toolchain](lean-toolchain). The first build can take several minutes.

```sh
./scripts/check.sh
```

The [Hinoki self-check](../crates/hinoki/src/bin/hinoki-self-check.rs)
generates, encodes, decodes and verifies a proof for a small binary AND
circuit. The script builds it twice in release mode with `experimental-field`.
Look in `../target/fv-release/` (or `fv-release/` in your Cargo target
directory) for the two checked executables.

| File | Required CPU features beyond the x86-64 target defaults |
| --- | --- |
| `hinoki-self-check-pclmul` | PCLMULQDQ |
| `hinoki-self-check-avx2` | PCLMULQDQ, AVX2 and VPCLMULQDQ |

The choice is made when compiling the field code. Pick the executable
that your CPU and OS support. Checking bytes needs neither feature set.
Running the executable is a separate smoke test. For example, on a
machine with PCLMULQDQ, run `../target/fv-release/hinoki-self-check-pclmul`.

The [CI workflow](../.github/workflows/hinoki-fv.yml) runs this check
on two separate runners. Each checks **both** binaries, probes the CPU
and OS, then runs its assigned executable and matching Rust library tests.
Missing CPU support fails the job. The workflow fixes the container image
and the Rust toolchain and dependency paths. Even changing the length of
a path embedded in a panic message can move a table relative to the code
that reads it. Use the workflow's environment when investigating a mismatch.

To inspect an existing build, supply the executable with its symbols intact.
This skips the Rust build. Symbols give the names and addresses used to
find the code. Use `--backend` to require a particular kernel, even on a
renamed file. The two release filenames also enforce the matching backend.
A bare path with another name lets the checker select a manifest entry by
symbol and size, including diagnostic files with only a weight-update proof.

```sh
./scripts/check.sh --backend pclmul ../target/fv-release/hinoki-self-check-pclmul
./scripts/check.sh --backend avx2 ../target/fv-release/hinoki-self-check-avx2
```

A release may remove symbols to reduce the executable size. The default
check strips a temporary copy and compares the program headers and program
data with the unstripped file. Within this region, only the location,
count and name-table index of the ELF sections may change. A different
section table and symbol data beyond that region are allowed. To check
an actual packaged copy, extract it and supply both paths in this order.

```sh
./scripts/check.sh --backend pclmul --stripped /path/to/distributed/hinoki-self-check-pclmul \
  ../target/fv-release/hinoki-self-check-pclmul
```

Keep the two printed digests with the release record. The comparison
establishes a link between the supplied files. It cannot identify which
file was published.

To work on a proof without building Rust, run the two commands below.
By default the first command fetches the pinned file once and rechecks its
digest on subsequent runs. To use a local Bonsai checkout instead, pass
`--bonsai /path/to/bonsai`. Use `--check` to verify the cache
and generated proof sources offline.

```sh
python3 scripts/bootstrap.py
lake build
```

### What the script does

```text
 Rust + Cargo.lock + target features          Lean specification + CPU model
                |                                           |
      cargo build --release × 2                        lake build
                |                                           |
      two linked Linux executables               two builds, one row specification
                |                                           |
      readelf + check_elf.py                   code and table byte lists
                |                                           |
            bytes found   -------- Lean checks = --------   bytes proved
```

1. [The generator](scripts/generate_basis.py) recomputes the constants and
   checks that the Rust and Lean files are current.
   [Bootstrap](scripts/bootstrap.py) prepares the pinned Bonsai BLAKE2
   specification and generates the shared parts of the second proof. The [processor model](vendor/crypto-notes/README.md)
   lives in this tree. Lake, Lean's build tool, checks the definitions and
   proofs. [Audit.lean](Audit.lean) checks the expected theorem statement
   and the logical assumptions used by the named results.
2. [check.sh](scripts/check.sh) invokes [the builder](scripts/build_hinoki.py),
   which gets each linked executable path from Cargo in a separate directory.
   The linker can move code and decide which routines survive. An assembly
   listing from an earlier compilation step would miss those decisions.
3. [check_elf.py](scripts/check_elf.py) opens the Linux executable format
   (ELF). It looks up `accumulate_shifted` using [coverage.json](coverage.json).
   It checks that the function occupies executable, read-only file-backed
   memory and that the file offsets agree with the loader's address mapping.
   A relocation is a patch the loader applies to a program. The checker
   rejects relocations that could overwrite the covered instructions.
4. For the weight update, the checker extracts the covered bytes and compares
   their digest with the manifest. It gives Lean the bytes themselves as a
   list of numbers. Lean proves that the list equals the one used by the
   theorem. For each release file, Lean also compares the whole enclosing
   function (372 or 388 bytes) and checks the offsets of the copy target slot
   and the basis table. Lean checks all 2,064 table bytes, the prefix
   of `reduce` that contains the row loop, and the next 20 bytes that call
   the kernel. The checker verifies that both the loop and the kernel
   address the same table.

   The script also checks three calls to `dot` and the two AVX2 helper
   targets and bodies. **Decoding** checks the instruction boundaries
   and model support. An **execution proof** follows the branches taken
   from a specified entry state. For example, [mask dispatch](Hinoki/MaskDispatch.lean)
   follows the first call to the selected implementation. The
   [row proof](Hinoki/BuildRow.lean) starts at that call's return address
   with the returned value as an input. There is a gap between these two
   runs. A matching byte list alone says nothing about the value returned.
5. The script tests the checker itself. It flips a bit in a temporary copy
   of the code and requires that copy to fail for a covered-byte mismatch.
   For each release it tries changing the product, caller, data and
   links independently and supplying the wrong backend. Each change must
   fail for the expected reason. The original stays intact. Both staged
   files must pass before the builder updates either release name.

### Reading the output

For example, suppose the checker finds 34 bytes at virtual address
`0x2b39f3` and file offset `0x2b29f3`. The first number locates the update
in the linked image. The second tells you where the bytes came from on disk.
The whole-file SHA-256 identifies the build. The label `unrecorded ELF`
means the digest differs from the reference. The check can still pass if
all covered regions and bindings match. For example, a different binary
can contain the same update even at a different address because that
sequence has no calls or references relative to its instruction pointer.

For either release file, the script also checks the surrounding function
and its connections to the caller, the copy routine and the data it uses.
Keep two questions separate when reviewing the output.

* **Did this code change?** A byte comparison can catch even a one-bit
  change in an instruction or its target.
* **What does this code do?** Only a theorem with a stated entry, exit and
  contract answers this. A match for the enclosing function does not extend
  a proof of one update to its entire loop.

A mismatch calls for examining the new instructions and their surroundings.
Changing a digest alone cannot prove the new bytes correct. Rerun the
artifact check after rebuilding, even when the Rust diff looks unrelated.

## Work through the arithmetic

In [`F128`](../crates/hinoki/src/binary_field.rs), a `u128` holds the
coefficients of a polynomial. Bit 0 represents 1, bit 1 represents X, and
bit 127 represents X¹²⁷. Each coefficient is zero or one. Adding two ones
gives zero, so addition is XOR. Multiplying by X moves every coefficient
up one bit.

What happens to bit 127? The field uses the polynomial
`X^128 + X^7 + X^2 + X + 1`. In this field, `X^128` can be replaced by
`X^7 + X^2 + X + 1`. Setting bits 7, 2, 1 and 0 gives `0x87`.
[Spec/F128.lean](Spec/F128.lean) expresses that rule directly.

```lean
def mulByX (a : Element) : Element := add (a <<< 1) (if a.msb then residue else 0)
```

Here `Element` is a fixed-width 128-bit value and `msb` is its top bit.
The theorem `mulByX_reduce` checks that this rule agrees with shifting
into 129 bits, reducing by the full polynomial and obtaining a result that
fits in 128 bits.

Try the two boundary cases below. The machine holds the input in two 64-bit
pieces called **limbs**. RSI holds the high limb and RDI the low limb.

| Input | Expected result | What can go wrong |
| --- | --- | --- |
| Only bit 63 set | Only bit 64 set | Shifting each limb independently loses the bit crossing between them. |
| Only bit 127 set | `0x87` | Discarding the highest bit without reduction gives zero. |

Try the spec directly in Lean.

```sh
lake env lean --stdin <<'LEAN'
import Spec.F128
#eval Spec.F128.mulByX (1 <<< 63)
#eval Spec.F128.mulByX (1 <<< 127)
LEAN
```

Lean prints `0x00000000000000010000000000000000#128` and
`0x00000000000000000000000000000087#128`. These are 2⁶⁴ and 135,
with `#128` indicating the width. This is a quick way to check your
understanding. The proof must also cover every other input.

[Decode.lean](Hinoki/Decode.lean) checks how the processor model decodes
the bytes. For example, `49 0f a4 f9 01` shifts the high limb left by one
and fills its bottom bit from the top of the low limb. Later instructions
turn the original top bit into a mask and select either `0x87` or zero.
The [`limbs` theorem](Hinoki/MulByX.lean) connects that calculation to
`mulByX` for all 2¹²⁸ inputs.

## Read the theorem like a Rust contract

After building, ask Lean to show the statement and the definitions it uses.

```sh
lake env lean --stdin <<'LEAN'
import Audit
#check Hinoki.mulByX_correct
#print Hinoki.Post
#print Hinoki.trace
#print Hinoki.preserved
#print axioms Hinoki.mulByX_correct
LEAN
```

Start at [`mulByX_correct`](Hinoki/MulByX.lean). Everything before the
conclusion describes inputs and **preconditions**. The input `s` is a
snapshot of the machine, including registers, memory and the address
`s.rip` of the instruction to execute. The argument `u` supplies values
for results the processor leaves unspecified, such as an overflow flag.
The theorem works for every choice of those values.

| Premise | What must hold at entry |
| --- | --- |
| `mapped` | Memory at the instruction pointer contains the [proved bytes](Hinoki/Bytes.lean). |
| `fits` | The code range fits in the 64-bit address space without wrapping around. |
| `bound` | The 16-byte destination beginning at `slot s` also fits. The machine computes this address by adding R8 to the stack pointer RSP. |
| `sep` | The destination and code ranges do not overlap. Writing the result must leave the instructions intact. |

The model represents memory as a function from addresses to bytes. For a
real run, the caller and OS must also supply executable code and a writable
destination. The leaf takes its input entirely from registers, so it makes
no assumption about the old contents of the destination.

The conclusion reads as follows.

```lean
∃ t, runM X86.fetch .standard 9 u s = some (t, trace s.rip (slot s)) ∧ Post s.rip s t
```

Read `∃ t` as “there is a final state” and `∧` as “and”. Think of
`runM` as a CPU interpreter returning a Rust `Option<(State, Vec<Event>)>`.
It fetches and decodes instructions from the machine's memory. Getting
`some` means all nine steps succeeded in the model. Each event records
the instruction address and any data access. `Post` is the **postcondition**,
the promise about the state on exit.

| Question | Where to look | What the example guarantees |
| --- | --- | --- |
| Where does execution continue? | `Post.exitPC` | At the instruction 34 bytes past the start, just before the loop comparison. |
| Which value was computed? | `Post.result`, `Post.stored` | R9 and RSI together hold the answer. Reading the destination as two little-endian limbs gives the same answer. |
| What memory did the code access? | `trace` | Seven instructions with no data access, then two eight-byte stores, high limb first. No data loads. |
| What memory could have changed? | `Post.frame` | Every byte outside the 16-byte slot has its original value. |
| Which registers can the next step rely on? | `Post.pointer`, `Post.doubled`, `Post.registers` and `preserved` | R8 holds the destination, RDI the doubled low limb. Only RSI, RDI, R8, R9 and four modeled flags may change. |

Why check both the trace and the **frame** (the unchanged part of memory)?
A stray read leaves no trace in the final state. Even a stray write can
be hidden by a second write that restores the old value. The event list
makes both accesses visible. [Stores.lean](Hinoki/Stores.lean) also proves
that after the first store the CPU can still fetch the second instruction
of the pair from unchanged code.

## How the proofs compose

A **leaf** covers a fixed sequence of instructions. A **kernel** here means
a hot computational routine, including its loops, tails and return. Lean
also has a *kernel*, the small trusted checker that validates a proof.
A **family** groups implementations of related operations, including scalar
fallbacks, vector versions and the code that chooses between them.

```text
Release matrix · each shipped artifact, target and CPU feature set
└── Hinoki binary field · one specification per operation
    ├── callers and feature selection
    ├── accumulate_shifted · AVX2 build
    │   ├── copy weights onto the stack
    │   ├── for each slice and weight
    │   │   ├── form the field product dual * slice
    │   │   ├── XOR the contribution into selected entries
    │   │   └── update the weight with mul_by_x  ← our example
    │   └── restore the stack and return
    ├── accumulate_shifted · PCLMUL-only build
    └── slice kernels such as mul_scalar_into
```

This is a map of proof boundaries. Each step must provide the facts the
next step needs. For a callable function the application binary interface
(ABI) specifies how a caller passes arguments and which registers it expects
back. A full function proof must account for the stack, preserved registers
and the return address. The inlined update ends inside its caller, so its
contract ends at the comparison.

For example, [`update_weight`](Hinoki/Row.lean) places the update inside an
array of 128 weights. Given a 2048-byte stack array separate from the code
and an offset of `16 * i` for an in-range index `i`, it derives the slot
bounds and separation required by `mulByX_correct`. It shows that the selected
entry gets its product and the other 127 entries keep their values.
Look closely at one additional premise.

```lean
(loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i)
```

Here `++` joins the two limbs. Register numbers 6 and 7 are RSI and RDI,
and 4 is the stack pointer RSP. The registers must hold **the current
value of the selected entry**. A proof of the surrounding loop has to
show that [the loads](Hinoki/Load.lean) supply this value and that
intervening instructions, including [updates to other memory](Hinoki/Accumulate.lean),
preserve it.

### Follow a path all the way to return

Imagine every weight starts at zero. The loop still reads every slice.
It skips each contribution because a zero weight has no set bits.
Multiplication by X keeps each weight at zero, so the same reasoning
works for the next slice. The expected result is easy to state even for
arbitrary slice data. Every byte of the output array should stay the same.

Try reading [`ZeroKernel.correct`](Hinoki/ZeroKernel.lean) from outside in.

```sh
lake env lean --stdin <<'LEAN'
import Audit
#print Hinoki.ZeroKernel.Entry
#check Hinoki.ZeroKernel.correct
#print Hinoki.Call.Post
#print Hinoki.Libc.Args
#print Hinoki.Libc.Post
#print Hinoki.ZeroKernel.Result
LEAN
```

Read `Entry` as the caller's obligations. Find the `zero` field before you
interpret the conclusion. Then look for the two occurrences of `Indirect.run`. This interpreter extends `runM` to
record more than one data access per instruction.

```text
entry ── 10 steps ──► call site at +0x1e
                           │
                     one CALL instruction
                     1. read target from the GOT
                     2. push return address +0x24
                           │
                     libc entry at the loaded target
                           │
                     external memcpy contract
                           │
                     resume at +0x24
                           │
                     312,332 steps through setup, loops and return
```

The global offset table (GOT) is where the loader writes the function
pointer. The first run proves that the caller reads that pointer, saves
the address of the following instruction and arrives at the loaded target
with valid arguments. You can check both addresses in the trace.

The loader must supply the right target. The second run works for **any**
state satisfying the libc contract on return. The contract gets the
continuation from the saved stack word. The proof gives both runs exact
memory-access logs. It cannot tell you what libc read internally, how much
stack it needs or whether it returns. The [decision record](decisions/0001-hinoki-indirect-call.md)
explains why the external assumption starts at libc entry.

Finally, read `Result`. The output guarantee is a statement about bytes
at addresses in the caller's buffer. The frame covers other memory too.

### Try a weight that changes the output

Let the first weight be `0b101` and all others be zero. During the first
slice, bits 0 and 2 select two output positions. Each gets the same field
product added to its old value. During the second slice the weight is
`0b1010`, so this time positions 1 and 3 receive a new product.

| Slice | Weight on entry | Product | Positions updated | Weight for next slice |
| --- | --- | --- | --- | --- |
| 0 | 5 | `dual[0] * slices[0]` | 0 and 2 | 10 |
| 1 | 10 | `dual[0] * slices[1]` | 1 and 3 | 20 |

This is the whole rule in [`Spec.TracePacking`](Spec/TracePacking.lean).
`update` acts on one weight, `visit` processes the 128 weights in order
and `slices` repeats that process for all 128 slices. Each step takes the
**previous step's** values and weights. Only the values are returned.
The [multiplication spec](Spec/Product.lean) splits the two polynomials
into halves, multiplies all four pairs and reduces the result. The
[machine proof](Hinoki/Product.lean) shows how the compiled code gets
the same answer using three products for expansion and two for reduction.

Now look at the outer contract for arbitrary weights.

```sh
lake env lean --stdin <<'LEAN'
import Audit
#print Hinoki.Entry.Valid
#print Hinoki.AccumulateShifted.Valid
#check Hinoki.AccumulateShifted.possible
#check Hinoki.AccumulateShifted.correct
#print Hinoki.AccumulateShifted.Result
#print Spec.TracePacking.accumulate
LEAN
```

Read [`AccumulateShifted.correct`](Hinoki/AccumulateShifted.lean) with
the same two runs in mind. `Scan.run` adds a choice of CPU mode to the
interpreter. The second run has five setup steps, the length of the
[loop trace](Hinoki/Slices.lean) and seven steps to return. A weight
with two set bits requires two visits to the coordinate loop. That is
why the step count depends on the input. The trace describes accesses
even when a product happens to be zero.

To review `Result.output`, read `view mem p` as 128 consecutive little-endian
field elements starting at address `p`. Look up the four arrays on the
right-hand side in the **entry** state, before any memory changes.

| Rust input | Location in the AVX2 build |
| --- | --- |
| `values` | RDI, register 7. The same buffer holds the returned result. |
| `lane_weights` | RSI, register 6. The copy on the stack changes during the loop. |
| `dual` | The address of `BASIS`, at function start minus `0x26eca0`. |
| `slices` | RDX, register 2. |

Why does a four-argument Rust function have only three input pointers in
registers? This build addresses the constant `BASIS` directly. The general
theorem works for any table. [`LinkedBasis.correct`](Hinoki/LinkedBasis.lean)
specializes it to the exact table in this executable.

### How to review a generated constant

Think of a dual element as a way to ask for one particular bit of a
polynomial. If you multiply a polynomial by `dual[3]` and apply the
**field trace**, the answer should be its coefficient of X³. On the
single-term inputs X², X³ and X⁴, the expected answers are 0, 1 and 0.

The field trace is an arithmetic function. It sums the element and its
next 127 successive squares. This differs from an execution trace, the
list of events we used to check memory accesses.

```text
 mathematical trace  ──►  mask selects bits 121 and 127
                                     │
   all pairs (i, j)  ──►  Tr(X^i × dual[j]) = 1 exactly when i = j
                                     │
                      128 elements + one mask
                                     │
                  129 × 16 little-endian bytes
                                     │
              read-only bytes in the executable
```

Read [`absolute_eq`](Spec/BasisTrace.lean) to see why the parity of two
bits computes the field trace for **every** element. Then read
[`duality`](Spec/Duality.lean) for the 16,384 coordinate checks.
[`Basis.read`](Hinoki/Basis.lean) connects each group of 16 file bytes
to the two words the machine model reads. The ELF checker requires a
read-only mapping and rejects any relocation that touches this table.

```sh
lake env lean --stdin <<'LEAN'
import Audit
#check Spec.Basis.absolute_eq
#check Hinoki.LinkedBasis.trace
#print Hinoki.LinkedBasis.Valid
#print Hinoki.LinkedBasis.Result
#check Hinoki.LinkedBasis.correct
LEAN
```

A generator bug could put the same wrong number in both source files.
Lean checks the mathematical identities independently, so matching files
alone cannot make the proof pass. When changing the field parameters,
run `python3 scripts/generate_basis.py` from `fv/` to regenerate both files.
Review the new field definition, proofs and linked layout together.

### Follow the row from the Rust inputs to the kernel

Find `build_prover_row` in [trace_packing.rs](../crates/hinoki/src/pcs/ring_switch/trace_packing.rs).
It is inlined, so there is no function symbol to search for. In both builds
the first instruction of the operation sits at `reduce + 0x76`, just after
the mask call. Think of that point as a breakpoint in a debugger.

| Rust value at the breakpoint | Where to look in these builds |
| --- | --- |
| `seeds` | R15 points to 128 field elements. |
| `mask_eval` | RDX holds the high 64 bits and RAX the low 64. |
| `claim.target` | Read 16 bytes starting at `RBP + 0x20`. |
| `claim.lane_weights` | Read an 8-byte pointer at `RBP + 0x30`, then follow it to 128 field elements. |
| `slices` | R14 points to 128 field elements. |

These offsets describe the layout emitted for this Rust `Claim`. Check
them again after recompiling. [The input contract](Hinoki/RowEntry.lean)
also requires alignment, room for the arrays and stack, and separation
of the inputs from the memory that the code writes.

Read [`proverRow`](Spec/ProverRow.lean) as two operations on one buffer.

```text
 seeds, evaluated mask, target bits, dual table
                     │
              initialize 128 slots
                     │
              row on the stack ◄── weights, slices, dual table
                     │
              accumulate_shifted
                     │
              updated row on the stack
```

For slot `i`, [initialization](Spec/TraceInitial.lean) XORs together the
seed squared, the seed, the dual element times the mask, and X¹²¹ if
target bit `i` is set. Try a seed of one, a zero mask and a set target
bit. The first two terms cancel and the product vanishes, leaving X¹²¹.
With all lane weights zero, the kernel leaves that value in place.

The proof tracks which slots have already been written. After `n`
iterations, the first `n` slots contain the specified initial values.
The remaining slots can still contain anything. Once `n = 128`,
[`BuildRow.ready`](Hinoki/BuildRow.lean) establishes the preconditions
of the [four instructions](Hinoki/Caller.lean) that call the kernel.
Here is the AVX2 version.

```text
mov rsi, [rbp + 0x30]      load the pointer to the weights
lea rdi, [rsp + 0x120]     compute the address of the newly filled row
mov rdx, r14               copy the slice pointer
call accumulate_shifted    push the next instruction's address and jump
```

Only the first instruction reads a pointer from memory. The second
computes an address and the third copies a register. [`ReduceCall.correct`](Hinoki/ReduceCall.lean)
carries the proof through the call and back. [`BuildRow.Result`](Hinoki/BuildRow.lean)
relates the final row to the inputs at the breakpoint, so a load of a
stale slot would have to give the right answer for every possible
previous value of that slot.

### What a call proof buys us

Where did the mask come from? Earlier in the same Rust function,
`dot(sumcheck, claim.sumcheck_weights)` computes a field element.
Rust passes two slices as two pointer and length pairs. Read the
[two instructions](Hinoki/DotCall.lean) starting at offset `0x6e` in
either release.

```text
mov rsi, rcx     give the first slice the same length as the second
call dot         save reduce + 0x76 on the stack and jump
```

The proof starts with pointers in RDI and RDX and a common length in RCX.
Look at `DotCall.Post.equal`. It explains why the two lengths agree at
entry to `dot`, where Rust asserts that they match. In [DotGuard.lean](Hinoki/DotGuard.lean),
`mask_avx2` and `mask_pclmul` take this one step further. They prove the
comparison falls through in both binaries and the stack stores leave
the return address intact. You can check the assumptions by reading
`Valid` alongside `avx2_possible` and `pclmul_possible`. To establish the result
of the Rust expression, we still need to show where the pointers came
from, what the callee reads and which value it returns. Checking the
target address prevents us from applying a theorem about the wrong code.

Look at [MaskDispatch.lean](Hinoki/MaskDispatch.lean) for the next branch.
From `reduce + 0x6e` the AVX2 run takes 20 instructions and the
PCLMUL-only run takes nine. AVX2 handles short inputs separately.
For a slice of length one, the proof follows the left branch below.
For a slice of length three, it follows the right branch.

```text
                  dot on AVX2
                       │
             zero 48 bytes on stack
                       │
              is length below 2?
               ╱              ╲
             yes               no
              │                 │
        add_pairs_128      add_pairs_256
```

Both callees receive the same kind of arguments. The `Helper.zero`
clause guarantees that all three 16-byte accumulators start at zero.
Try matching it to the two overlapping 32-byte stores in
[the setup proof](Hinoki/DotSetup.lean). In the PCLMUL-only binary, the
length test selects between two paths within `dot` itself.

### Why both dot product loops can share one specification

Read [the scalar definition](Spec/Dot.lean) as a Rust loop that starts
at zero and XORs in one field product at a time. For five elements that
means five multiplications, each followed by a reduction. The optimized
loops keep three partial products per stream. The wide loop processes
four elements together, combines the streams with XOR and adds the
fifth element. It reduces the result just once.

The key equality is `finish_combine` in [DotProduct.lean](Hinoki/DotProduct.lean).
It says that combining partial products and then reducing gives the same
answer as reducing each separately and XORing the answers. See
`narrow_correct` and `wide_correct` for how this works at every length.
A separate machine proof has to show that register contents actually
represent these partial products and each load stays within its slice.

### How to compare the two executables

Imagine passing the same arrays to both builds. Their memory addresses
can differ. Even the registers holding the product can differ. Compare
the **contents** of the arrays before and after the calls.

| Question | AVX2 | PCLMUL-only |
| --- | --- | --- |
| Where is the output? | `rsp + 0x120` | `rsp + 0x110` |
| Where is the pointer to weights? | `[rbp + 0x30]` | `[rbp + 0x30]` |
| Where is the table relative to the kernel? | `-0x26eca0` | `-0x106dd0` |
| Which register supplies the slice pointer to RDX? | R14 | R14 |
| How many instructions initialize the row? | 14 + 128 × 51 | 14 + 128 × 56 |
| How many more reach libc? | 15 | 15 |
| Where does the kernel return in `reduce`? | `+0x1b6` | `+0x1c9` |
| Which registers hold the low and high product halves? | R10, R9 | R9, R10 |

```sh
lake env lean --stdin <<'LEAN'
import Audit
#check Hinoki.Family.correct
#print Hinoki.Family.Compatible
#print Hinoki.Family.Valid
#print Hinoki.Family.Result
#check Hinoki.Family.possible
#check Hinoki.Family.agree
#print Hinoki.BuildRow.Valid
#print Hinoki.BuildRow.Result
#check Hinoki.BuildRow.correct
#check Hinoki.Pcl.BuildRow.correct
#print Hinoki.Backends.SameInputs
#check Hinoki.ReduceCall.correct
#check Hinoki.Pcl.ReduceCall.correct
#check Hinoki.Backends.agree
LEAN
```

Start with [`Hinoki.Family.correct`](Hinoki/Family.lean). Select a build
and read the required environment alongside its `BuildRow.Valid`. Both
builds must produce the same mathematical `proverRow` for the same inputs.
`Family.possible` provides a concrete layout for the same nonzero input
in each build. `Family.agree` compares the resulting rows even when the
two stacks and output addresses differ. The proof stops at the instruction
after the call to `accumulate_shifted`.
It assumes the mask value and entry state. It does not cover all of
`reduce` or the surrounding protocol.

To isolate the kernel, [`SameInputs`](Hinoki/Backends.lean) asks for identical initial values,
weights and slices. The two proofs already fix the same basis. Each
call must satisfy its own preconditions, including a valid stack and
separate buffers. For any two returns allowed by the shared
[copy contract](Hinoki/Libc.lean), `agree` gives both caller results
and equality of all 128 output elements. It allows different access
traces and different CPU modes. It says nothing about the code that
filled the arrays before this point.

Read the [second caller](Hinoki/Pcl/Caller.lean) and
[legacy product](Hinoki/Pcl/Product.lean) to see where the instructions
differ. For common loops, [the generator](scripts/specialize_pcl.py)
copies the source into `Hinoki/Pcl/` and adjusts imports, offsets and
register references. To edit these files, change the original or the
generator and rerun bootstrap. Lean checks the generated proofs against
the [second byte list](Hinoki/Pcl/Kernel.lean). Each build has to prove
its own result against the same [loop definition](Spec/TracePacking.lean).

### How the CPU interprets a bit scan

Suppose only bit 70 of a weight is set. In Rust, `weight.trailing_zeros()`
on the underlying `u128` would give 70. The machine scans the two 64-bit
halves separately. The high half has bit 6 set. The low half is zero.

| CPU | Scan of the low half | Scan of the high half | Index used |
| --- | --- | --- | --- |
| With BMI1, using TZCNT | 64 | 6 | 64 + 6 = 70 |
| Without BMI1, using BSF | Unspecified | 6 | 64 + 6 = 70 |

Why is the unspecified value harmless? The code tests the **original low
half** to choose which result to keep. In this example it discards the low
scan and uses the high result plus 64. If the entire weight were zero,
neither half would provide a valid index. The [earlier branch](Hinoki/Branch.lean)
skips the scans in that case.

Look for the CPU mode `bmi1` in [the interpreter](Machine/Scan.lean) and
the nonzero input premise in [the scan proof](Hinoki/SelectBit.lean).
The [decision record](decisions/0002-hinoki-bit-scan.md) explains which
flags also differ and how the code avoids depending on them.

### How correct arithmetic can still produce a wrong row

A **slice kernel** operates on slices, for example
[`mul_scalar_into(src, dst, scalar)`](../crates/hinoki/src/binary_field.rs).
It needs contracts for lengths, overlapping memory, full vector chunks and
any elements left over. Its [`scaled_at_into` caller](../crates/hinoki/src/pcs/commitment.rs)
illustrates a different loop with the same need for fresh inputs.

```text
Stage 0    read out[0]       ──► write out[1]
                                         │
Stage 1    read out[0..2]    ◄───────────┘
           multiply each     ──► write out[2..4]
```

Within each call, the input and output slices are disjoint. Across calls,
stage 1 needs the value stage 0 just wrote. In [#1123](https://github.com/zakura-core/common/pull/1123),
after inlining, LLVM applied the per-call fact across loop iterations.
It moved a load above the store that should have supplied its value. A
stale zero then propagated to the output. The fix used `#[inline(never)]`
to keep the assumption local to a call. A proof of multiplication alone
would have accepted the stale zero as a perfectly valid input.

The same principle applies to numeric ranges. Pasta's
[`partial_reduce`](../crates/pasta_curves/src/deferred.rs) promises a
result below `2^449 < R * p`, where `p` is the field modulus and `R = 2^256`.
That bound lets the next Montgomery reduction consume the result. Checking
that two values agree modulo `p` would leave this obligation unanswered.

## What a human reviews

Start with the outermost theorem that covers the operation you care about.
Lean checks that the contracts of the lemmas it uses fit together. You can
therefore concentrate on what that theorem promises and how it applies to
the program. For the prover row, begin with [`Family.correct`](Hinoki/Family.lean)
and follow the selected build into [`BuildRow.correct`](Hinoki/BuildRow.lean).

1. **Math.** Do [the field encoding](Spec/F128.lean), [product](Spec/Product.lean),
   [row initialization](Spec/TraceInitial.lean) and [loop spec](Spec/TracePacking.lean)
   capture the intended operation?
   Check the bit order, reduction polynomial and which mask selects each output.
2. **Inputs.** Can real callers satisfy every precondition? An impossible
   premise makes any conclusion vacuously true. Identify which facts still
   depend on a caller, the loader or the operating system.
3. **Outputs.** For the row, read `BuildRow.Result` and `BuildRow.before`.
   For the kernel, read `Result`, `Entry.beforeEvents` and `afterEvents`.
   For a leaf, read `Post`, `trace` and `preserved`. Follow
   their definitions. Do they guarantee the memory accesses, value ranges
   and exit state the next operation needs?
4. **Binding.** Did [the parser](scripts/check_elf.py) select the right
   executable, symbol and offsets? Lean checks the extracted bytes. We
   trust Python and GNU readelf to locate them and the loader to map them.
5. **Trust.** [The audit](Audit.lean) allows only `propext`,
   `Classical.choice` and `Quot.sound` in the listed proofs. It catches
   unfinished proofs using `sorry` and extra axioms introduced by native
   evaluation. Review the [processor model](vendor/crypto-notes/README.md)
   and its [hardware assumptions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/SOUNDNESS.md)
   as well. The model assumes stable mappings and uninterrupted execution.

A theorem about a linked region leaves several separate questions open.
It does not establish that all Rust source is free from undefined behavior,
that a verifier makes the right accept/reject decision, that execution is
constant-time, or that another build uses the same instructions.
