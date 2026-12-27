# 0002 · Keep the CPU baseline for Hinoki's bit scans

**Decision for #1127 M2 · Option A.** Keep the release flags and check the
same instruction bytes on CPUs with and without BMI1. Pass the CPU's
interpretation of the two scans to the execution proof.

## Why a disassembly is insufficient

The [AVX2 self-check build](../Inventory.md) requests PCLMULQDQ, AVX2 and
VPCLMULQDQ. It makes no explicit BMI1 requirement. At offsets `+0x120`
and `+0x125` in [the linked kernel](../Hinoki/Kernel.lean), a disassembler
prints `tzcnt r12,r11` and `tzcnt r13,r15`. Both instructions use the
register form of `F3 REX.W 0F BC /r`. BMI1 determines the meaning of these
bytes. A processor without BMI1 can execute them as `BSF` (bit scan forward).

| Option | Consequences |
| --- | --- |
| **A. Prove both interpretations** | Keep the existing build and CPU requirements. Model both scans, including arbitrary BSF results for zero inputs, and check that the loop selects a valid result in each mode. |
| B. Require BMI1 | Use TZCNT semantics throughout. Establish the stronger requirement on every machine allowed to run this code. A build with `+bmi1` also needs new artifact checks and a review of the changed code. |

A keeps the deployment contract stable. The [diagnostic BMI1 build](../PROGRESS.md#nonzero-coordinates-and-the-cpu-baseline)
left the scan loop unchanged but changed other bytes checked by the release
script, including the basis initializer used before [decision 0003](0003-hinoki-basis.md).

## Why either result works

For a nonzero word, both instructions return the index of its least
significant set bit. For zero, TZCNT returns 64 and BSF leaves the destination
unspecified. Their flags can also differ on nonzero inputs. For the input
`1`, both scans return index zero. TZCNT sets the zero flag because its
result is zero. BSF clears that flag because its input is nonzero.

Hinoki scans **both** 64-bit halves of one nonzero 128-bit mask, even when
one half is zero. The instructions after the scans are what make this safe.

1. Add 64 to the high-half candidate using a 32-bit register.
2. `test r11,r11` sets the zero flag from the original low half. The
   conditional move that follows uses this fresh flag.
3. If the low half is nonzero, take its index. Otherwise the high half
   must be nonzero, so keep its adjusted index. The selected index is
   between 0 and 127. Shifting it left by four gives the byte offset
   of a 16-byte element.

An unused result can participate in intermediate arithmetic. For example,
if only bit 3 is set, the high scan may supply an arbitrary number to the
addition. The conditional move replaces that candidate with 3 before the
offset is formed.

## Review boundary

Compare the TZCNT and BSF entries in the [Intel SDM, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
with [the local semantics](../Machine/Scan.lean) and
[model notes](../vendor/crypto-notes/EXTENSIONS.md). Check that
`Machine.Scan.run` uses the same CPU mode throughout the run and permits
every unspecified destination and modeled flag value. The extension has
no independent Sail correspondence proof.

Read [SelectBit](../Hinoki/SelectBit.lean) for the instruction sequence and
the nonzero premise. [ClearBit](../Hinoki/ClearBit.lean) relates the loop
tail to the same bit index. [Coordinates](../Hinoki/Coordinates.lean) and
[Nonzero](../Hinoki/Nonzero.lean) carry that result through the loop and
weight update. The decision concerns these two scans. It does not establish
CPU feature availability elsewhere in the executable, or constant-time
execution.

## When to revisit

Revisit if the release raises its CPU baseline, if the compiler changes the
scan encoding or how it uses the results and flags, or if upstream adds
feature-aware semantics. Check both the nonzero-mask premise and the
overwrite of the scan flags again after any such change. Rerun the
[binary check](../README.md#run-the-check) on the intended release artifact.
