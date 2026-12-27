# Processor model from Anthropic

The Lean source under `Isa/` is from Anthropic PBC's
[crypto-notes, note 000015](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa)
at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Copyright © 2026 Anthropic PBC.
This copy uses the [MIT license](LICENSE-MIT). Read the upstream
[soundness limits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/SOUNDNESS.md)
before interpreting any execution result. We do not vendor or check the
separate Sail correspondence proofs.

## Local change log

### Lean 4.37.1

* Kept 63 files, the transitive imports of `Isa.LinkSound` and
  `Isa.Example` after the import adjustment below. The common fetch and
  linking machinery needs both x86-64 and AArch64 definitions.
* Changed only the import in `Isa/Example.lean` for compatibility.
  The example uses `Sym.check` with `decide +kernel` and now imports
  `Isa.Sym.Sound`. This avoids loading the optional `Isa.Kernel.Executor`
  metaprogramming machinery, whose explicit `Decidable.rec` calls in
  `Kernel/Copies.lean` no longer type-check on newer Lean. The example,
  its proof, the semantics and the checker soundness statements remain
  unchanged by the port. Upstream deprecation and linter warnings are
  left visible to keep the diff small.
* Removed a trailing space in `Isa/Link.lean` to pass `git diff --check`.

### Hinoki x86-64 decoding

* [Local decoder additions](EXTENSIONS.md) in `Isa/X86/Decode.lean`
  recognize selected VEX.128 register forms and 64-bit TZCNT. These
  changes reuse upstream operations. They require separate review and
  are outside the upstream Sail proof. The [scan interpreter](../../Machine/Scan.lean)
  selects TZCNT with BMI1 and BSF without it for the two Hinoki scans.
  See [decision 0002](../../decisions/0002-hinoki-bit-scan.md).
* The [PCLMUL-only additions](EXTENSIONS.md#legacy-sse-and-alignment-padding)
  cover legacy MOVDQA loads, register PCLMULQDQ, register PSLLDQ and one
  exact 14-byte NOP in `Isa/X86/Decode.lean`. `Isa/X86/Syntax.lean` adds the
  PSLLDQ mnemonic and `Isa/X86/Vector.lean` applies the existing byte shift
  through the legacy SSE wrapper. The [fixtures](../../Hinoki/PclTests.lean)
  check preservation of the upper vector lanes and the alignment requirement.
  These extensions have no independent Sail correspondence proof.
* [Caller additions](EXTENSIONS.md#earlier-instructions-in-reduce) in
  `Isa/X86/Decode.lean` extend the product row to VEX.256 and recognize
  three exact scalar encodings and one 12-byte NOP. The callable `dot`
  adds VEX.128 VXORPS and VEX.256 VMOVUPS stores. The existing scalar
  and vector operations supply the semantics. See the
  [caller fixtures](../../Hinoki/ReduceTests.lean) for the checked forms.

## Reproduce or update

[UPSTREAM.sha256](UPSTREAM.sha256) lists the original, unpatched files,
relative to `notes/000015-processor-model/lean`. To compare a checkout at
the pinned revision, from this directory run

```sh
source_dir=/path/to/crypto-notes/notes/000015-processor-model/lean
lock=$PWD/UPSTREAM.sha256
(cd "$source_dir" && sha256sum --check "$lock")
while read -r hash file; do
  diff -u "$source_dir/$file" "$file"
done < "$lock"
```

On upgrades, review upstream changes, regenerate the list from the new
import closure, reapply any still-needed edits, record them here and run
`../../scripts/check.sh`. The hashes identify the upstream baseline.
The local sources are tracked in Git and checked by Lean on every build.
