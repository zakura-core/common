# 0001 · Model the indirect call to memcpy

**Decision for #1127 M2 · Option B, accepted provisionally.** Keep the
Hinoki executable unchanged. Extend the x86-64 model to execute its
memory-indirect call. Give the libc routine an explicit contract starting
at the target that the loader put in the global offset table (GOT).

## Why this matters

The AVX2 link of `accumulate_shifted` copies 128 weights to a 2 KiB stack
array. At offset `+0x1e`, the six bytes `ff 15 e4 e5 20 00` encode
`call qword ptr [rip+0x20e5e4]`. That one instruction accesses two different
addresses. The [upstream step](../vendor/crypto-notes/Isa/Run.lean) records
one data address. Losing either access would leave the caller's control
flow or its stack changes unexplained.

| Option | Trade-off |
| --- | --- |
| A. Accept a contract for the entire call | Keep the release binary and trust the indirect call, dynamic binding and libc copy. This is the smallest proof change, but leaves both caller-side accesses outside the trace. |
| **B. Extend the processor model** | **Prove the indirect call's two memory accesses and narrow the external function contract to libc.** The local instruction semantics need review and tests. |
| C. Force an inline copy | Remove the external call at this site. This changes the generated code, requires a fresh binary proof and may affect performance. |

B preserves the release code and lets a reviewer follow the argument all
the way from the call bytes to the callee's entry state. It also lets the
proof recover the continuation from the actual saved stack word.

## What a reviewer should check

1. [The extension](../Machine/Indirect.lean) only handles a decoder miss for
   the unprefixed `FF 15 disp32` form. It sign-extends the little-endian
   displacement. Existing successful runs keep the same events and states.
   Compare the instruction with **CALL, near absolute indirect**, and
   **RIP-relative addressing** in the [Intel SDM](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html).
   This addition has no independent Sail correspondence proof.
2. [The call proof](../Hinoki/Call.lean) fetches from current memory.
   RIP for address calculation is the next instruction, at `base + 0x24`.
   First read eight bytes at `base + 0x20e608`. Then write `base + 0x24`
   to the eight bytes at `RSP - 8`. Both events carry the call's PC.
   The callee starts at the loaded target with RSP decremented by eight.
   The [overlap test](../Machine/IndirectTests.lean) puts the pointer where
   the stack write lands, so reversing the two accesses would change the target.
3. [The ELF checker](../scripts/check_elf.py) checks the slot and the
   `memcpy@GLIBC_2.14` relocation. The loader must resolve the slot to an
   implementation satisfying [the libc contract](../Hinoki/Libc.lean).
   A matching import alone cannot establish the runtime target or its behavior.
4. Check the source and destination bounds, disjointness, alignment,
   scratch allowance and callee-saved registers at the [composed entry](../Hinoki/ZeroKernel.lean).
   The external routine's internal accesses, stack consumption and
   termination remain assumptions. The hardware must support the modeled
   execution environment, including ordinary stack and control-flow behavior.

## When to revisit

Revisit on a linker, ABI, target, libc or processor-model change. Prefer
upstream multi-access semantics when available and rerun the conformance
checks. Reconsider A if the release explicitly accepts a broader trusted
boundary. Reconsider C if a measured inline implementation simplifies the
release or if the deployment cannot justify the dynamic binding. Any change
should record the new scope here and run [the binary check](../README.md).
