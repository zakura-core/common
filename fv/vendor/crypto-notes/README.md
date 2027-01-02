# Processor model provenance

The Lean sources under `Isa/` come from Anthropic PBC's
[crypto-notes, note 000015](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa)
at `a9d52cd52f439085d5bcb306a8c318cd258878e9`.
Copyright © 2026 Anthropic PBC. Distributed under the [MIT license](LICENSE-MIT).
Read the upstream [soundness limits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/SOUNDNESS.md).
The separate Sail correspondence proofs are outside this package.

## Local change log

- Kept the 23 files needed to import `Isa.X86.Decode` and `Isa.Run`.
  The shared interpreter dispatches on both architectures and imports
  AArch64 syntax and semantics. Upstream Lean linter warnings remain visible.
- Appended one legacy register row in [X86/Decode.lean](Isa/X86/Decode.lean)
  after the upstream rows. It recognizes `66 [REX] 0F 3A 44 /r ib` with
  register operands. The old destination and source supply the limbs
  selected by immediate bits 0 and 4 respectively. The upstream
  [vector semantics](Isa/X86/Vector.lean) already handle this operation.
  The [execution proof](../../Kernels/BinaryField/X86/Pclmul.lean)
  checks the exact encoding with immediate zero. The local row needs
  independent review against the ISA.

## Compare with upstream

[UPSTREAM.sha256](UPSTREAM.sha256) records hashes before the local edit.
From this directory, point `source_dir` at the pinned checkout and run

```sh
source_dir=/path/to/crypto-notes/notes/000015-processor-model/lean
lock=$PWD/UPSTREAM.sha256
(cd "$source_dir" && sha256sum --check "$lock")
while read -r hash file; do
  diff -u "$source_dir/$file" "$file"
done < "$lock"
```
