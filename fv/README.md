# Reading a proof about a Hinoki release binary

Start with a Rust call that fills a slice by multiplying each input by a
fixed field element. At the source level you would expect the following
relationship, using the input values from before the call.

```rust
for i in 0..src.len() {
    assert_eq!(dst[i], original_src[i] * factor);
}
```

The compiler may combine several elements into one vector, inline a helper,
or move a length into a different register. A proof about one build only
applies to another build if the relevant machine code and its dependencies
still match. The checks here connect [the field specification](Spec/BinaryField/Product.lean)
to two linked x86-64 versions of `mul_scalar_into` and their callers.

The [architecture decision](decisions/0000-verification-architecture.md)
explains why the proof spans crate boundaries. Lean checks the import
direction at the start of each run. The [build decision](decisions/0010-pclmul-codegen.md)
records the codegen setting for the PCLMUL-only executable.

## Run the review

From the repository root, use the pinned Rust and Lean toolchains, GNU
binutils and Python 3.11+ on x86-64 Linux. The reference builds use Fedora
45. The linker, startup objects and dependency paths can affect the layout.

```sh
./fv/scripts/check.sh
```

The command checks the [six-byte example](#a-machine-proof-in-six-bytes),
builds the Lean package, checks the public theorems' axioms and links
separate AVX2/VPCLMUL and PCLMUL-only binaries. To check files you already
have, pass their unstripped paths in that order.

```sh
./fv/scripts/check.sh --images "$avx2" "$pclmul"
```

```text
field multiplication + register, stack and buffer conditions
                         |
             Lean runs the modeled CPU
                         |
          result, return address, preserved state
                 and ordered access trace
                         |
             proofs use exact byte lists
                         |
           compare bytes and call targets  <---- ELF reader
                         |                           ^
          require changed inputs to fail             |
                         |                 two release builds
           compare stripped loadable bytes           ^
                         |                           |
              target/fv-release/              Rust self-check
```

The two paths meet at the byte comparison. A successful `lake build` in
`fv/` checks the committed images. The [release checker](scripts/check_shifted.py)
then reads the executables, checks their mapped sections and relocations,
and reruns comparisons after flipping selected bytes in memory. A changed
compiler can cause a failure even when the Rust source remains correct.
Compare the disassembly and the contract before updating a fixture.

The checker reads both binaries without executing them. On a matching
CPU, run `target/fv-release/hinoki-self-check-avx2` or
`target/fv-release/hinoki-self-check-pclmul` to generate and verify a
sample proof. That runtime test also checks rejection of the wrong public
bit. It exercises one circuit. Lean quantifies over all inputs satisfying
the stated preconditions of the selected functions.

## What to review

1. Read the [arithmetic guide](coverage/shifted-scalar.md). Is the bit
   order right? Does the reduction polynomial agree with Hinoki?
2. Check the preconditions in [PCLMUL](Artifacts/HinokiSelfCheck/ShiftedPcl.lean)
   and [AVX2](Artifacts/HinokiSelfCheck/ShiftedAvxDispatch.lean).
   The wrappers allow disjoint or identical slices, aligned to 16 bytes.
   They require equal lengths, enough scratch space and a readable return
   address. Look for assumptions that a real caller cannot meet.
3. Inspect the [caller results](Audit/ShiftedCallers.lean) and
   [call site guide](coverage/shifted-scalar.md#call-sites-inside-larger-functions).
   Two proofs start at function entry. Nine start inside larger functions,
   where you must check the incoming register and memory assumptions.
   Follow the definitions of the postconditions. The trace records modeled events.
   It gives no wall-clock bound or hardware timing guarantee.
4. Review the Python extraction of [wrappers](scripts/shifted_scalar.py),
   [complete caller images](scripts/shifted_callers.py) and
   [call sites](scripts/shifted_sites.py). Check the selected symbol,
   placement, code and constant bytes, and the resolved call destination.
   A scan of direct references cannot rule out indirect calls.
5. Review the [local CPU changes](vendor/crypto-notes/README.md) and
   [audit](Audit/Shifted.lean). Lean checks that the contracts compose.
   People must still judge whether the model, specification and selected
   artifact describe the intended deployment.

The [worked example below](#a-machine-proof-in-six-bytes) is a short way
to practice those checks. Its scope is a single instruction.

## A machine proof in six bytes

What does `66 0f 3a 44 d9 00` compute? In the x86-64 model, this instruction
reads the low 64 bits of XMM3 and XMM1, multiplies two polynomials over
GF(2), and puts all 128 result bits in XMM3. Bit *i* stands for the
coefficient of *Xⁱ*. For instance, multiplying `0b11` by itself gives
`0b101` because the two copies of the middle term cancel.

To run just the fixture after building the Lean package, use
`lake env python3 scripts/check_pclmul.py` from `fv/`. The checker
assembles and links [one instruction](fixtures/pclmul.s) without running
it. The fixture requires no hardware support for PCLMULQDQ.

The check has two inputs. Follow the arrows to see where a change to
the assembly or the specification would show up.

```text
polynomial multiplication     x86 decoder and execution model
             |                            |
             +--------> Pclmul.correct <--+
                             |
                      six input bytes
                             |
                             v
pclmul.s -> as -> ld -> ELF bytes equal the theorem input?  (Lean)
                             |
                      flip the final bit
                             |
                             v
                       equality must fail
```

If the assembler emits a different instruction, the proof can still be
true about the original six bytes. The equality check catches that mismatch.
If the specification describes the wrong operation, both checks could pass.
That is why review starts with the math.

### Read the proof

1. [Product.lean](Spec/BinaryField/Product.lean) defines multiplication as
   the XOR of shifted copies of the first input. The degree bound ensures
   that two 64-bit words suffice. This is the product before field reduction.
2. [Carryless.lean](Kernels/BinaryField/Carryless.lean) proves that the
   processor model's low-to-high scan computes the same polynomial.
3. [Pclmul.correct](Kernels/BinaryField/X86/Pclmul.lean) uses the
   [decoder and execution step](Machine/X86/Instruction.lean). For every
   initial state and every suffix after the six bytes, the next instruction
   pointer is RIP + 6. All other register locations and memory are preserved.
   The event records the instruction address and no data access.
4. [Audit.lean](Audit.lean) checks the transitive axiom dependencies of
   the degree bound and execution theorem. It permits only `propext`,
   `Classical.choice` and `Quot.sound`. Run the following from `fv/` after
   building to read the exact statement and its dependencies.

```sh
lake env lean --stdin <<'LEAN'
import Audit
#check Kernels.BinaryField.X86.Pclmul.correct
#print axioms Kernels.BinaryField.X86.Pclmul.correct
LEAN
```

### What connects the proof to a file?

The [checker](scripts/check_pclmul.py) extracts the complete executable
segment of the static ELF, which starts at its entry point. Lean checks
that those bytes equal the theorem input. The checker then flips the last
byte in memory, selecting the high limb of XMM3. It requires Lean to reject
the equality for this second image.

Reviewers must trust the Lean toolchain, the specification, the
[processor model and local decoder row](vendor/crypto-notes/README.md),
and the Python code that selects bytes from this fixture. The theorem takes
an explicit instruction stream. Applying it to hardware also assumes those
bytes at RIP, a valid execution environment and PCLMULQDQ support.
The scope ends after one modeled instruction. Rust builds, callers, loader
behavior and physical timing are outside the claim.
