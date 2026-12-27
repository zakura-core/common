# Machine-code verification for common

**M1 · Hinoki binary field.** [`Hinoki.mulByX_correct`](Hinoki/MulByX.lean)
proves the 34-byte inlined weight update in three linked x86-64 Linux
diagnostic builds. [`Hinoki.update_weight`](Hinoki/Row.lean) lifts the result
to a conditional update of one entry in a 128-element stack array.
[coverage.json](coverage.json) identifies the builds and theorem.
[Inventory.md](Inventory.md) tracks all five families and the pending choice
of a production binary. No release artifact is certified.

## Run

Use Bash, Python 3.9+, curl, GNU readelf, elan with Lean 4.34.1 and the
workspace Rust toolchain on x86-64 Linux. From this directory run

```sh
./scripts/check.sh
```

The script verifies the pinned sources, runs `lake build`, builds the
`bonsai_blake2b` benchmark with the AVX2 configuration in the manifest,
checks the ELF, and requires a copy with a flipped covered bit to fail.
It never runs the benchmark. Cargo may fetch locked dependencies. For an
existing unstripped artifact, pass one or more paths to the script instead.
To check the proofs alone, run

```sh
python3 scripts/bootstrap.py
lake build
```

The cold build can take several minutes, particularly `Isa.Sym.KernelCheck`
and `Isa.Kernel.Fast`. Upstream linter and deprecation warnings are expected.
For offline bootstrap use `--crypto-notes /path/to/crypto-notes --bonsai /path/to/bonsai`
with checkouts of the revisions below. `--check` only verifies a populated cache.
The lock covers each source file. A mismatched file fails even on a cache hit.

## Proof and trust boundary

* [Spec/F128.lean](Spec/F128.lean) defines the polynomial basis and proves
  equivalence to reduction of a 129-bit product by a monic polynomial.
  The executable examples include bit 63, bit 127 and all ones.
  Hinoki's `field_products_match_a_bitwise_reference` independently exercises
  the Rust operation on every basis element with multiplier 2.
* [Machine/Smoke.lean](Machine/Smoke.lean) runs the upstream symbolic checker
  on the first two instructions from the linked bytes. [Machine/Segment.lean](Machine/Segment.lean)
  uses `Isa.Link.stepM_at` to transfer checked micro-operations to `runM`,
  which fetches from the current memory. [Hinoki/Decode.lean](Hinoki/Decode.lean)
  checks all nine encodings with kernel reduction. [Hinoki/Stores.lean](Hinoki/Stores.lean)
  proves that the second store is still fetched from intact code.
* [Audit.lean](Audit.lean) checks the theorem type and rejects dependencies
  outside `propext`, `Classical.choice` and `Quot.sound` for the named exports,
  upstream example and soundness theorems. This includes rejecting `sorryAx`
  and native-evaluation axioms. The audit runs as part of the default build.
* [check_elf.py](scripts/check_elf.py) uses Python and GNU readelf to locate
  the named local function and check its executable section, unique file-backed
  RX load, position within the function, supported dynamic relocations and
  leaf digest. It passes the actual byte literals to Lean to prove equality with
  `Hinoki.image.bytes`. The ELF parsing, symbol identification, runtime mapping
  and connection to the Rust source are external to Lean. Use the script on
  trusted build outputs. It recognizes the recorded build shapes only.
  A whole-file digest mismatch is reported as an unrecorded rebuild and
  establishes only the matching leaf. The proof quantifies over the load
  address, and the leaf has no relative references or external targets.
  Surrounding code, symbol reachability, stripping and packaging remain open.

### Pinned dependencies

[crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model)
at `a9d52cd52f439085d5bcb306a8c318cd258878e9` supplies the import closure
of `Isa.Example`, `Isa.LinkSound` and `Isa.Sym.Sound` under MIT or CC0-1.0.
[Bonsai](https://github.com/valargroup/bonsai/blob/8f165aa0dbd513a04cb371cb289a1f0c69ebb321/fv/BonsaiSpec/Concrete/Blake2.lean)
at `8f165aa0dbd513a04cb371cb289a1f0c69ebb321` supplies just the Apache-2.0
pure BLAKE2 module and embedded tests. Both are fetched into `.lake/model`
from [sources.lock](sources.lock), with no patches or upstream binaries.
Lean 4.36.0 built `LinkSound` but rejected the explicit `Decidable.rec`
applications in `Isa/Kernel/Copies.lean` required by the example.
The model's own 4.34.1 checks both projects' selected sources.
This is a compatibility check for the hash spec. Neither hash backend
has a machine proof yet.

## Instruction report

The 256-bit benchmark's `trace_packing::accumulate_shifted` starts at
`0x193210`. The leaf is `[+0x73,+0x95)` relative to that symbol, starting at
`0x193283`. All three builds have identical leaf bytes at that relative offset.
The [source update](../crates/hinoki/src/pcs/ring_switch/trace_packing.rs)
is `*weight = weight.mul_by_x()`. Offsets below are relative to the leaf.
There is no leaf prologue, branch, call, literal pool or data load.

| Offset | Bytes | Intel operands | Effect |
| --- | --- | --- | --- |
| 00 | 49 89 f1 | mov r9,rsi | copy high limb |
| 03 | 49 0f a4 f9 01 | shld r9,rdi,1 | shift high limb with carry from low |
| 08 | 49 01 e0 | add r8,rsp | compute destination |
| 0b | 48 01 ff | add rdi,rdi | shift low limb |
| 0e | 48 c1 fe 3f | sar rsi,63 | broadcast old top bit |
| 12 | 81 e6 87 00 00 00 | and esi,0x87 | reduction mask, zero extended |
| 18 | 48 31 fe | xor rsi,rdi | reduced low limb |
| 1b | 4d 89 48 08 | mov [r8+8],r9 | store high 8 bytes |
| 1f | 49 89 30 | mov [r8],rsi | store low 8 bytes |

All nine have checked decoding and semantics and fall within the scope of
upstream's [SailX86.decode_refines and simulates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/README.md).
This package checks the small model. It does not rebuild the separate Sail
proofs or assert hardware equivalence. PF and AF are outside the relation.
The [model assumptions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/SOUNDNESS.md)
include a single uninterrupted core, stable mappings and available CPU/OS
features. Applying the upstream Sail result additionally needs its user-mode
system configuration, code/data below 2^47, resident 4 KiB pages, separate
writable data and executable code pages, DF clear and 14 bytes of readable
executable lookahead. No timing claim is made.

**Segment contract.** Start with all 34 bytes mapped at RIP and the high and
low limbs in RSI and RDI. Every input pattern is legal. The caller owns a
writable 16-byte slot at RSP + R8 (machine addition), disjoint from the code.
Neither region may wrap. The modeled stores impose no extra alignment.
No prior slot contents are needed. For every choice of undefined results,
the exact nine-event trace has just the two data stores shown. Execution
reaches RIP + 34 at the comparison. R9:RSI and the little-endian slot hold the
product, R8 holds the slot address and RDI holds the doubled low limb.
The frame preserves every other modeled location except CF, ZF, SF and OF,
including RSP and all callee-saved registers, and every byte outside the slot.
This is an internal Rust segment. Function entry, return and stack restoration
belong to the enclosing kernel.

## Next boundary

Two other candidates were checked in the release-test ELF. The two XORs
at entry to `binary_field::interpolate` implement addition in six bytes,
but that symbol was inlined in both benchmark builds. The full 134-byte
interpolation has six undecoded instructions (five VPCLMULQDQ and one
VPSLLDQ). The chosen leaf survives both benchmark links, exercises reduction
and stores, and needs no decoder changes.

The proposed enclosing kernel is `accumulate_shifted`. The conditional row
proof needs the 2048-byte stack array, R8 equal to 16 times the lane index
and RSI:RDI equal to the corresponding weight. The caller proof must establish
these through both the zero-coordinate branch and the set-bit loop. It also
needs the initial copy, the dual basis, both nested loops, contribution
products, XOR updates, the epilogue and the actual call binding.

An exploratory comparison of GNU objdump instruction boundaries with
`X86.decode` and `Core.sem` accepted 81 of 91 instructions in the AVX2
benchmark. The unrecognized encodings start at these offsets from the
function entry.

| Offsets (hex) | Remaining work |
| --- | --- |
| 1e | RIP-relative indirect call through the memcpy GOT slot, including linkage and a 2048-byte copy contract |
| 64 | padding NOP skipped by the jump at 62, establish unreachability |
| bc, c2, d3, d9, f4 | VEX carry-less products with immediate 00, 11 or 01 |
| fa | VPSLLDQ by 8 |
| 120, 125 | TZCNT on 64-bit registers |

The PCLMUL-only build accepted 81 of 94, with additional legacy MOVDQA
and padding gaps and legacy product/shift encodings. The source publisher
in this repo supplies no linked executable. The inspected node lockfile
omits Hinoki, and the ordinary Orchard recovery feature tree leaves
`experimental-field` off. Choose the production consumer and enabled build
before extending the ISA or introducing a release gate for this kernel.
