# 0000 · Organize machine verification by contract

**Accepted.** Common owns one Lean package, `ZakuraCommon`, under `fv/`.
A proof belongs to the lowest layer that can state its contract without
naming a particular consumer. Rust modules stay with the team that maintains
their API. A protocol argument such as a sampling bound belongs with the
protocol. The proof that a compiled caller satisfies a field routine’s
buffer contract belongs here.

## Why share a verification project?

Consider a deferred inner product in Pasta used by Hinoki. A mathematician
can describe its answer without choosing an instruction set. An assembly
author needs an accumulator representation, carry bounds and a precise
calling convention. A caller must show that the two slices have equal
length, and a release engineer must locate the chosen implementation in a
particular binary. Each of these claims can change independently.

The same operation can appear several times in a single executable.
Inlining can move an operation into a loop whose output becomes its next
input. A source package is a convenient unit of maintenance. The relevant
unit of machine verification is the code reached in a particular build.

## Dependencies

An arrow points from a module to a dependency it may import. Tests and
audits sit above their subjects. The release checker also consumes build
records and files outside Lean.

```mermaid
flowchart TD
    A[Audit] --> R[Artifacts]
    R --> C[Callers]
    R --> K[Kernels]
    C --> K
    C --> S[Spec]
    K --> S
    K --> M[Machine]
    M --> I[Vendored ISA]
    S --> B[Shared mathematical dependencies]
```

| Layer | Contract and review question |
| --- | --- |
| `Spec` | What result and representation bounds does the operation promise? Keep addresses, register names and CPU features out. Import shared specifications such as BonsaiSpec here. |
| `Machine` | What does executing these instructions mean? Provide reusable ISA extensions, memory and ABI rules. Keep application fixtures in tests. |
| `Kernels` | Which implementations satisfy the operation contract under which preconditions? Share lemmas across callers. Include reads, writes, tails, flags and preserved state. |
| `Callers` | How does a consumer establish those preconditions and use the result? Include feature selection, loop invariants, aliasing across calls and inlined sites. |
| `Artifacts` | Which compiled occurrences, constants, relocations and call targets are present? Instantiate the proofs for each executable and state remaining environment assumptions. |
| `Audit` | Which public theorem statements, definitions, axioms and artifact checks support each reported claim? |

A kernel may depend on an ISA and a particular instruction sequence. Its
caller supplies the layout and proves that the sequence is present. Share
a proof across different bytes only through a checked relation, for example
a register-parametric decoding lemma. A changed instruction requires fresh
evidence. Keep release addresses and executable names out of the shared spec.

## Alternatives

| Organization | Benefit | Cost |
| --- | --- | --- |
| Shared ISA package and proofs in each crate | Independent ownership and upstream distribution | Cross-crate callers still need shared contracts, coordinated toolchains and a release-level verifier |
| One workspace verification project with directed imports | One review path from a binary to the math, including cross-crate calls | Requires enforced import boundaries and links from Rust documentation |
| Separate verification repository | Independent releases of tools and proofs | Implementation changes need coordinated revisions across repositories |

Choose the second approach. Split out a library when it has independent
consumers or an upstream maintainer willing to own the contract. Keep the
caller and release checks with their consumers. For example, a SIMD hash
compression proof can travel upstream while transcript personalization,
nonce ordering and final executable checks stay here.

## Design references

- [s2n-bignum](https://github.com/awslabs/s2n-bignum/blob/main/SOUNDNESS.md) explains how proofs attach to object bytes and what the loader must get right.
- [mlkem-native](https://github.com/pq-code-package/mlkem-native/tree/main/proofs/hol_light) combines shared ISA infrastructure with implementation proofs and downstream binary checks.
- [EverCrypt](https://project-everest.github.io/assets/evercrypt.pdf) separates a common contract from the choice of optimized implementation.
- [LNSym](https://github.com/leanprover/LNSym) separates Lean semantics, specifications, native proofs and tests.
- [seL4 verification manifests](https://github.com/seL4/verification-manifest) coordinate proof, toolchain and release revisions.
