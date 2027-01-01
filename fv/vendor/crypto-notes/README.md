# Processor model provenance

The Lean sources under `Isa/` come from Anthropic PBC's
[crypto-notes, note 000015](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa)
at `a9d52cd52f439085d5bcb306a8c318cd258878e9`.
Copyright © 2026 Anthropic PBC. Distributed under the [MIT license](LICENSE-MIT).
Read the upstream [soundness limits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/SOUNDNESS.md).
The separate Sail correspondence proofs are outside this package.

## Local change log

- Kept the 41 modules needed by `Isa.LinkSound`. The shared image,
  fetch and linking definitions import both architecture models.
  All AArch64 sources match the upstream hashes. [Link.lean](Isa/Link.lean)
  omits a trailing space for the repository whitespace check.
- Appended one legacy register row in [X86/Decode.lean](Isa/X86/Decode.lean)
  after the upstream rows. It recognizes `66 [REX] 0F 3A 44 /r ib` with
  register operands. The old destination and source supply the limbs
  selected by immediate bits 0 and 4 respectively. The upstream
  [vector semantics](Isa/X86/Vector.lean) already handle this operation.
  The [execution proof](../../Kernels/BinaryField/X86/Pclmul.lean)
  checks the exact encoding with immediate zero.
- Appended four legacy rows for shifted scalar multiplication in
  [X86/Decode.lean](Isa/X86/Decode.lean). MOVDQA memory loads and stores
  use the existing 16-byte alignment requirement. PSLLDQ acts on a
  register with a byte immediate. MOVSD accepts only `F2 0F 10 CB`,
  copying the low 64 bits of XMM3 into XMM1.
- Appended two VEX rows for 128- and 256-bit VPCLMULQDQ and VPSLLDQ.
  The product reads its immediate after the complete register or memory
  operand, including any SIB and displacement. The shift accepts only
  a register source. The decoder also recognizes the exact 12-byte
  padding NOP at offset 228 in the AVX2 wrapper.
- Added PSLLDQ and MOVSD to [X86/Syntax.lean](Isa/X86/Syntax.lean) and
  [X86/Vector.lean](Isa/X86/Vector.lean). PSLLDQ uses the existing
  byte shift through the legacy SSE wrapper. MOVSD preserves every
  destination bit above bit 63. The [MOVSD checks](../../Machine/X86/ShiftedMove.lean)
  include the decoded writes and three rejected encodings.

The local extensions require independent review against the ISA. The
linked execution proofs concern this processor model and its observer.

## Compare with upstream

[UPSTREAM.sha256](UPSTREAM.sha256) records hashes before the local edits.
From this directory, point `source_dir` at the pinned checkout and run

```sh
source_dir=/path/to/crypto-notes/notes/000015-processor-model/lean
lock=$PWD/UPSTREAM.sha256
(cd "$source_dir" && sha256sum --check "$lock")
while read -r hash file; do
  diff -u "$source_dir/$file" "$file"
done < "$lock"
```
