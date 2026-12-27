# Local x86-64 decoder and interpreter changes

## VEX and bit scan decoder rows

[Decode.lean](Isa/X86/Decode.lean) appends three register forms to the upstream
tables. Earlier matches keep priority. The new rows reuse the existing
[scalar](Isa/X86/Scalar.lean) and [vector](Isa/X86/Vector.lean) semantics.
The reference is [Intel SDM, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html).
The instruction links below give the operand tables.

| Form | Encoding | Model interpretation |
| --- | --- | --- |
| [VPCLMULQDQ](https://www.felixcloutier.com/x86/pclmulqdq) | VEX.128 or VEX.256, 66.0F3A.WIG 44 /r ib | ModRM.reg selects the destination. Immediate bits 0 and 4 select the limbs of VEX.vvvv and ModRM.r/m, respectively. Multiply those limbs without carries. |
| [VPSLLDQ](https://www.felixcloutier.com/x86/pslldq) | VEX.128.66.0F.WIG 73 /7 ib | VEX.vvvv selects the destination. Shift ModRM.r/m left by the immediate in bytes, filling with zero. Counts of 16 or more produce zero. |
| [TZCNT](https://www.felixcloutier.com/x86/tzcnt) | F3 REX.W 0F BC /r | Count trailing zeros in ModRM.r/m into ModRM.reg. Zero input gives 64 and sets CF. Zero result sets ZF. SF and OF are unspecified. |

All three require ModRM.mod = 3. The VEX forms ignore W and clear destination
bits above the vector width. They require AVX with OS vector state enabled.
The VEX.128 product requires PCLMULQDQ. VEX.256 requires VPCLMULQDQ
and computes one independent product in each 128-bit half. The release target or its dispatch must
establish the vector feature requirements. The decoder row alone gives
the BMI1 interpretation of the scan. The execution proof also accounts
for the alternative interpretation described below.

[DecoderTests.lean](../../Hinoki/DecoderTests.lean) checks the five products,
one shift and two counts from the AVX2 benchmark's `accumulate_shifted`.
It compares decoded operands, lengths and complete micro-operations, runs
boundary inputs and checks rejection of truncated or unsupported forms.
Run `lake build +Hinoki.DecoderTests` from `fv/`.

## Earlier instructions in reduce

[ReduceTests](../../Hinoki/ReduceTests.lean) checks all eight distinct
VEX.256 product encodings in the original AVX2 prefix and executes a case with
different values in the upper and lower halves. The decoder also accepts
the exact 12-byte padding sequence `66 66 66 2e 0f 1f 84 00 00 00 00 00`
in the AVX2 prefix and kernel. It advances the PC without a data access.

Three additional byte sequences use existing scalar semantics.

| Exact bytes | Instruction | Effect used by the proof |
| --- | --- | --- |
| `4d 0f a5 c2` | SHLD R10, R8, CL | Both releases after decision 0005 shift R10, filling from R8, with the count and flags as below. |
| `4d 0f a5 cb` | [SHLD](https://www.felixcloutier.com/x86/shld) R11, R9, CL | Use the low six bits of CL to shift R11 left, filling from R9. Zero leaves the destination unchanged. The model permits arbitrary flag values, even at count zero. |
| `f6 c1 40` | [TEST](https://www.felixcloutier.com/x86/test) CL, 0x40 | Set ZF when bit six is clear. This determines which 64-bit limb contains the target bit. |

The tests check the modeled flag writes, counts 0, 63, 64 and 127, and
truncated instructions. The local rows have no independent Sail proof.

## Clearing the AVX2 dot product accumulators

Two rows in `hinokiVex` reuse the existing vector semantics.
VEX.128.0F.WIG 57 /r (VXORPS) accepts register operands only.
XOR of XMM0 with itself clears the low 128 bits and VEX clears the
upper lanes. VEX.256.0F.WIG 11 /r (VMOVUPS) accepts memory destinations
only and requires the reserved encoded vvvv field to be all ones.
[ReduceTests.clears](../../Hinoki/ReduceTests.lean) checks the decoded
operations for the two 32-byte stores at RSP + 32 and RSP + 16. Their
16-byte overlap leaves 48 bytes initialized. It also checks truncated
instructions and a reserved-field violation. These rows have no
independent Sail proof.

## Legacy SSE and alignment padding

The PCLMUL-only build uses legacy instructions. They leave bits above bit
127 of the destination unchanged. For example, shifting XMM5 by eight
bytes puts its old low half in its high half, clears its low half and
leaves the rest of the physical vector register untouched. This matters
when reusing the existing vector operations for legacy instructions.

[Decode.lean](Isa/X86/Decode.lean) adds three legacy rows after upstream
matches and one exact byte sequence to `longNops`. The legacy prefix
parser accepts a mandatory `66` followed by an optional REX for the
three SSE forms. The executable requires SSE2 and PCLMULQDQ, OS support
for the vector state, and a processor accepting the long NOP below.

| Form | Encoding | Model interpretation |
| --- | --- | --- |
| [MOVDQA](https://www.felixcloutier.com/x86/movdqa:vmovdqa32:vmovdqa64) | `66 0F 6F /r` with memory source | Load 16 bytes at a 16-byte aligned address into the destination. The existing register move remains in the upstream table. |
| [PCLMULQDQ](https://www.felixcloutier.com/x86/pclmulqdq) | `66 0F 3A 44 /r ib` with register source | Immediate bit 0 selects a limb of the old destination, bit 4 a limb of the other source. Write the two halves of the carry-less product to the destination. |
| [PSLLDQ](https://www.felixcloutier.com/x86/pslldq) | `66 0F 73 /7 ib` with register destination | Shift the old destination left by the immediate in bytes. Zero-fill, producing zero for counts of at least 16. |

The existing `sseMove` and `sse i true clmul` implement the first two
forms. [Syntax.lean](Isa/X86/Syntax.lean) adds the `pslldq` mnemonic.
[Vector.lean](Isa/X86/Vector.lean) applies the existing `shiftBytes`
through `sse i true`. The wrapper uses the destination as the first source
and limits writes to the two 64-bit lanes of the XMM register.

[LLVM's x86 padding code](https://github.com/llvm/llvm-project/blob/main/llvm/lib/Target/X86/MCTargetDesc/X86AsmBackend.cpp)
can emit a long [NOP](https://www.felixcloutier.com/x86/nop) with extra
prefixes. The model recognizes the exact 14 bytes
`66 66 66 66 66 2e 0f 1f 84 00 00 00 00 00` at offsets `+0x62` and
`+0x122` in the 388-byte kernel. It advances the PC without a data access.
The first occurrence is skipped. The second executes on the nonzero path.
The decoder makes no general assumption about arbitrary repeated prefixes.

Run `lake build +Hinoki.PclTests` from `fv/` to check [the legacy
fixtures](../../Hinoki/PclTests.lean). They check the operands and complete
micro-operations, including every write. The execution cases exercise
upper-lane preservation, aligned and misaligned loads, product selection
and shift boundaries. Rejection cases cover incomplete bytes, wrong
prefixes, unsupported operands and altered padding.

**Trust boundary.** Upstream's Sail correspondence was proved for its own
decoder. There is no Sail refinement for these local rows. The fixtures
check the Lean model and do not establish that these instructions are reached
in a particular ELF. The original 34-byte weight update uses none of them.

## Memory-indirect CALL

[Decision 0001](../../decisions/0001-hinoki-indirect-call.md) describes the
separate [interpreter extension](../../Machine/Indirect.lean) for unprefixed
`FF 15 disp32`. An upstream decode miss can now yield one instruction with
two data events. The first event records the target address and loaded
pointer. The second comes from upstream `X86.pushWord`. Both refer to the
same instruction PC. The local observer records the target explicitly.
There is no Sail equivalence or timing claim for this extension.

## Bit scanning with and without BMI1

[Decision 0002](../../decisions/0002-hinoki-bit-scan.md) keeps the release
features unchanged. The [local interpreter](../../Machine/Scan.lean)
takes a `bmi1` argument. For the five-byte `F3 REX.W 0F BC /r` register
form, the CPU mode selects the behavior below. In particular, the bytes
`f3 4d 0f bc e3` and `f3 4d 0f bc ef` in Hinoki scan R11 into R12 and R15
into R13, respectively.

| CPU mode | Result for a nonzero source | Result for zero | Modeled flags |
| --- | --- | --- | --- |
| `true` · [TZCNT](https://www.felixcloutier.com/x86/tzcnt) | Index of the first set bit from the low end | 64 | CF indicates a zero source. ZF indicates a zero result. SF and OF are unspecified. |
| `false` · [BSF](https://www.felixcloutier.com/x86/bsf) | Same index | Unspecified | ZF indicates a zero source. CF, SF and OF are unspecified. |

The extension reuses the decoder for the operands and next PC. It switches
to BSF only when BMI1 is absent, the first byte at the current PC is
`F3`, and the decoded instruction is TZCNT with two 64-bit register
operands. All other steps use [Indirect.step](../../Machine/Indirect.lean).
`Scan.native` proves equality with `Indirect.run` in BMI1 mode.
`Scan.lift` lets a proof reuse an ordinary run in either mode when each
event points to an instruction starting with a byte other than `F3` and
the run preserves the code image.

Unspecified values come from the run's arbitrary choices. A zero source
under BSF can produce any destination word. AF and PF are outside this
model. The [selection proof](../../Hinoki/SelectBit.lean) relies on a
nonzero pair of limbs and a fresh TEST of the original low limb. The
proof uses neither scan's flags to choose the index. This local
interpretation has no independent Sail proof. The [execution tests](../../Hinoki/ScanTests.lean) check both modes
against the same instruction bytes, including different flag values on
input 1, discarded undefined results and the last slot.
