# A machine proof in six bytes

What does `66 0f 3a 44 d9 00` compute? In the x86-64 model, this instruction
reads the low 64 bits of XMM3 and XMM1, multiplies two polynomials over
GF(2), and puts all 128 result bits in XMM3. Bit *i* stands for the
coefficient of *Xⁱ*. For instance, multiplying `0b11` by itself gives
`0b101` because the two copies of the middle term cancel.

## Run the check

On x86-64 Linux, use Bash, GNU binutils (`as` and `ld`), Python 3.11+
and elan with [Lean 4.37.1](lean-toolchain). From the repository root run

```sh
./fv/scripts/check.sh
```

After toolchain installation the package builds offline. From `fv/`,
`lake build` runs just the Lean proofs and axiom audit. The full check also
assembles and links a [one-instruction fixture](fixtures/pclmul.s). It never
runs that file, so the check needs no CPU support for PCLMULQDQ.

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

## Read the proof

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

## What connects the proof to a file?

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
