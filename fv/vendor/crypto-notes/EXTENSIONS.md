# Local x86-64 decoder and interpreter changes

## Decoder rows

[Decode.lean](Isa/X86/Decode.lean) appends three register forms to the upstream
tables. Earlier matches keep priority. The new rows reuse the existing
[scalar](Isa/X86/Scalar.lean) and [vector](Isa/X86/Vector.lean) semantics.
The reference is [Intel SDM, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html).
The instruction links below give the operand tables.

| Form | Encoding | Model interpretation |
| --- | --- | --- |
| [VPCLMULQDQ](https://www.felixcloutier.com/x86/pclmulqdq) | VEX.128.66.0F3A.WIG 44 /r ib | ModRM.reg selects the destination. Immediate bits 0 and 4 select the limbs of VEX.vvvv and ModRM.r/m, respectively. Multiply those limbs without carries. |
| [VPSLLDQ](https://www.felixcloutier.com/x86/pslldq) | VEX.128.66.0F.WIG 73 /7 ib | VEX.vvvv selects the destination. Shift ModRM.r/m left by the immediate in bytes, filling with zero. Counts of 16 or more produce zero. |
| [TZCNT](https://www.felixcloutier.com/x86/tzcnt) | F3 REX.W 0F BC /r | Count trailing zeros in ModRM.r/m into ModRM.reg. Zero input gives 64 and sets CF. Zero result sets ZF. SF and OF are unspecified. |

All three require ModRM.mod = 3. The VEX forms ignore W and clear destination
bits above 127. They require AVX with OS vector state enabled, and the VEX.128
product also requires PCLMULQDQ. The release target or its dispatch must
establish the vector feature requirements. The decoder row alone gives
the BMI1 interpretation of the scan. The execution proof also accounts
for the alternative interpretation described below.

[DecoderTests.lean](../../Hinoki/DecoderTests.lean) checks the five products,
one shift and two counts from the AVX2 benchmark's `accumulate_shifted`.
It compares decoded operands, lengths and complete micro-operations, runs
boundary inputs and checks rejection of truncated or unsupported forms.
Run `lake build +Hinoki.DecoderTests` from `fv/`.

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
