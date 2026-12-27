# Local x86-64 decoder rows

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
product also requires PCLMULQDQ. The TZCNT interpretation requires BMI1.
Without BMI1 the same bytes can execute as BSF, whose zero-input behavior
differs. The model assumes these platform conditions. The release target or
its dispatch must establish them for any path using these rows.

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
