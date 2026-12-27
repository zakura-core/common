# Release inventory for #1127

The source survey starts from common `9e958c4c4ab6844920b2d6cb115faddc3c4b4aa5`.
The two Hinoki proof-system release executables use the Rust sources at
`ae0ab346`. Other downstream observations refer to the revisions named below.
A feature edge can put a crate in a build while leaving an operation dead,
inlined, cloned or specialized in the final executable. See
[PROGRESS.md](PROGRESS.md) for which regions have a machine proof and
[coverage.json](coverage.json) for the recorded links.

## Where to check the bytes

[Publication](../.github/workflows/publish-crates.yml) runs the
[crate publisher](../.github/scripts/publish_crates.py) on Ubuntu with
[Rust 1.97.1](../rust-toolchain.toml). It verifies new packages with
`cargo publish --registry crates-io --locked --dry-run --keep-going` and then
uploads each verified version with `--locked --no-verify`. The delivered objects
are source packages. The binaries below have separate build and distribution
paths. A benchmark or test can supply useful comparison bytes. Only a check
on the artifact being distributed establishes which bytes users receive.

### Hinoki proof-system release

The immediate consumer is [`hinoki-self-check`](../crates/hinoki/src/bin/hinoki-self-check.rs)
in [`zakura-hinoki` 0.4.0](../crates/hinoki/Cargo.toml). From the workspace root, run
`./fv/scripts/check.sh` to build and check both Linux System V x86-64
executables. Cargo uses `--release --locked --features experimental-field`
with the default `std` and `multicore` features. Paths below use Cargo's
default target directory. The [builder](scripts/build_hinoki.py) follows
Cargo's target directory when overridden.

| Checked file under `target/fv-release/` | Rust target features added | Cargo target directory |
| --- | --- | --- |
| `hinoki-self-check-avx2` | `+pclmulqdq,+avx2,+vpclmulqdq` | `target/` |
| `hinoki-self-check-pclmul` | `+pclmulqdq` | `target/fv-pclmul/` |

Both exercise the public prover, proof encoding and verification.
Both keep [`binary_field::dot` callable](decisions/0005-hinoki-dot.md).
In AVX2, lengths 0 and 1 select `add_pairs_128` and longer slices select
`add_pairs_256`. PCLMUL-only uses its own loop inside `dot`.
[Decision 0006](decisions/0006-hinoki-prover-row.md) keeps `reduce`
callable and inlines `build_prover_row`. The [family theorem](Hinoki/Family.lean)
covers this operation after the mask call, with the mask value as an input.
The row loop and `accumulate_shifted` read the same [immutable basis](decisions/0003-hinoki-basis.md).
[coverage.json](coverage.json) records both binaries, their exact flags and
their distinct function sizes. Hinoki deployment is independent of the node
lockfile. The [release options](decisions/0004-hinoki-release-builds.md)
also cover a portable diagnostic link with no `accumulate_shifted` symbol.
Check the actual packaged executable against its unstripped counterpart.

The [machine-proof workflow](../.github/workflows/hinoki-fv.yml) checks
both files in each job, then runs one backend per machine after a native
feature probe. A missing CPU feature fails the job. Fork PRs and merge
groups use GitHub-hosted runners. For trusted AVX2 jobs the repository can
set `HINOKI_VPCLMUL_RUNNER` to a suitable Linux x64 runner label.

### Node release

The downstream candidate for the other families is
[zakura at 796c8415](https://github.com/zakura-core/zakura/tree/796c84157bfa2283aedd1de3425e66dfe17f26ab).
Its [release workflow](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/.github/workflows/release-binaries.yml)
selects the following builds. Both archives contain `./bin/zakurad`.

| Build | Platform and target triple | Format and platform ABI | Archive |
| --- | --- | --- | --- |
| X | linux/amd64, `x86_64-unknown-linux-gnu` | ELF64 LE, System V AMD64 | `zakurad-${tag}-linux-x86_64.tar.gz` |
| A | linux/arm64, `aarch64-unknown-linux-gnu` | ELF64 LE, AAPCS64 | `zakurad-${tag}-linux-aarch64.tar.gz` |

The workflow runs `docker buildx build --platform … --target release --file
./docker/Dockerfile` with `FEATURES` and `SHORT_SHA` as build arguments and
copies `/usr/local/bin/zakurad` from that stage. The
[Dockerfile](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/docker/Dockerfile)
uses `rust:1.97.1-trixie` and runs

```sh
RUSTFLAGS="-C link-arg=-Wl,--compress-debug-sections=zlib" \
  cargo build --locked --release --features "${FEATURES}" --package zakura --bin zakurad
```

The [release profile](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/Cargo.toml)
sets ThinLTO, unwind, four codegen units by default and one for registry
dependencies. The workflow defaults `RUST_PROD_FEATURES` to
[`default-release-binaries`](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/crates/zakurad/Cargo.toml),
which includes `x86_64-asm`. Cargo defaults are also active. The actual variable,
image digest, compiler and linker versions, full flags and feature resolution
must come from the job being checked. Retain symbol information from that link,
check code, data, address mapping and call targets, and compare the archive
member with the checked executable. Inspect Rust calling conventions at each
boundary before assigning argument and return registers.

## Consumer and target matrix

X and A below denote the Linux platform columns above. The node profile
and archive names apply only to `zakurad`. For Hinoki, X includes the
separate proof-system target. The node
[lockfile](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/Cargo.lock)
pins **registry** Pasta and Equihash `6.0.0-rc.1` versus this workspace's
`8.0.0-alpha.8`. Udon `0.4.0-rc.1` appears in both, with source identity still
to check. Hinoki is absent from that downstream lockfile. The node observations
come from manifests, source and the lockfile. Its locked Orchard version was
unavailable in the offline registry cache, so the downstream feature tree
remains unconfirmed.

| Family and package | Callers in common | X | A | Downstream status |
| --- | --- | --- | --- | --- |
| Hinoki binary field, `zakura-hinoki` 0.4.0 | Self-check, Orchard recovery proofs and key-switch prover → Hinoki PCS and sumcheck | Scalar, PCLMULQDQ, optional 128/256-bit kernels | Scalar or PMULL | `hinoki-self-check` on X with both optimized builds under [decision 0004](decisions/0004-hinoki-release-builds.md) |
| Pasta, `zakura-pasta-curves` | Orchard legacy, Halo2, Hinoki → field operators, FFT, evaluator and curve batches | Scalar, BMI2+ADX, AVX2 | Scalar or AArch64 assembly | Candidate `zakurad` via Orchard/Halo2, version differs |
| Udon, `zakura-udon` | Orchard `backend-sensei` → Sensei → native fields and trait adapters | Scalar, BMI2+ADX, AVX2 | Scalar or AArch64 assembly | Sensei and Udon are locked, but the inspected node requests `backend-halo2`. Confirm an enabled consumer |
| Hinoki BLAKE2s, `zakura-hinoki` 0.4.0 | Self-check and recovery prover → opening work, sumcheck, commitment, transcript and stream expansion | AVX2 or dependency | NEON or dependency | Inspect `hinoki-self-check` and its CPU dispatch to establish hash backend reachability |
| Equihash BLAKE2b, `zakura-equihash` | `solver` → Tromp initial table generation | AVX2, AVX-512F or dependency | Dependency | Candidate `zakurad` via `zakura-chain` with `internal-miner`, absent from default release features. Verification is a separate path |

Recheck the local feature edges with the following command for each target
and each feature set separately. Combining them changes Cargo feature unification.

```sh
cargo tree --locked --target "$target" -p zakura-orchard --no-default-features \
  --features "$features" -e normal -f '{p} {f}' --prefix none
```

| `features` | Observed target dependencies in this checkout |
| --- | --- |
| `backend-halo2,circuit,multicore,std,x86_64-asm` | Pasta with `deferred,glv,multicore,sqrt-table,x86_64-asm`, plus `aarch64-asm` on A |
| `backend-sensei,circuit,multicore,std,x86_64-asm` | Udon with `poseidon,sqrt-table-large,traits,x86_64-asm`, plus `aarch64-asm` on A |
| `recovery-proofs,multicore,std` | Hinoki with `multicore,std,unstable-temporary-products` on both, without `experimental-field` |

## Branches and proof boundaries

### Hinoki binary field

[`F128`](../crates/hinoki/src/binary_field.rs) stores polynomial coefficient
`i` in bit `i` of a little-endian `u128`, modulo
`X^128 + X^7 + X^2 + X + 1`. Addition and subtraction use XOR. Cover
`mul_by_x`, multiplication, squaring, inversion, low-limb products,
`independent_products`, `ProductSum` and reduction. The selectors are compile-time.

| Target and predicate | Implementation |
| --- | --- |
| X or A without the corresponding carry-less target feature | Portable `carryless_portable`, `product_parts` and reduction |
| X with `pclmulqdq` | 64×64 carry-less products even without `experimental-field` |
| X with `experimental-field` and `pclmulqdq` | [128-bit helpers](../crates/hinoki/src/binary_field_x86.rs), one element per vector |
| Same plus `avx2` and `vpclmulqdq` | 256-bit kernels where implemented, two elements per vector, with 128-bit helpers for tails and reduction |
| A with `aes` | NEON PMULL/PMULL2 and reduction, with separate `sha3` and ordinary XOR paths |

Audit `mul_slices`, `mul_assign_slice`, `square_slice`, `mul_scalar_into`,
`mul_scalar_in_place`, `mul_and_xor_scalar`, `mul_add_scalar_into` and both bind
helpers. Include dot, fold, batch, GKR, coset/row, word-image, ring-switch and
product-strip kernels selected in the same module. The callers include
[commitment](../crates/hinoki/src/pcs/commitment.rs),
[trace packing](../crates/hinoki/src/pcs/ring_switch/trace_packing.rs),
[binary sumcheck](../crates/hinoki/src/proof/reductions/binary_sumcheck.rs),
GKR and BEEP. In `NovelBasis::scaled_at_into`, iteration `i` reads the first
`2^i` elements and fills the next `2^i`. The next iteration consumes both
halves. Prove the initialized prefix invariant, including zero rounds, and
check the compiled dependence and the #1123 regression separately.

### Pasta and Udon

The [Pasta](../crates/pasta_curves/build.rs) and [Udon](../crates/udon/build.rs)
build scripts select code at compile time. For each of `Fp` and `Fq`, distinguish
four 64-bit little-endian limbs in Montgomery scale `2^256` from protocol bytes.
Pasta returns canonical residues at the field boundary. Udon carries
[`Loose` below `2p` and `Reduced` below `p`](../crates/udon/src/field/pasta/representation.rs).

| Selection | Pasta | Udon |
| --- | --- | --- |
| X scalar assembly | `!portable && (x86_64-asm || (bmi2 && adx))` | Same |
| X AVX2 | `avx2 || (x86_64-asm && !portable)` | `!portable && (avx2 || x86_64-asm)` |
| A scalar assembly | `aarch64-asm` on 64-bit LE Unix or bare metal | Same |
| Otherwise | Portable paths per operation, including const methods | Rust arithmetic and separate portable butterfly multiply |

Here lowercase ISA names denote resolved target features. Forcing x86 assembly
requires AVX2 as well as BMI2 and ADX for the corresponding vector paths. The
[node startup check](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/crates/zakurad/src/bin/zakurad/cpu_features.rs)
checks BMI2 and ADX. AVX2 and OS vector state remain separate obligations.
`portable` leaves global compiler target features intact.

* Pasta [field wrappers](../crates/pasta_curves/src/fields/fp.rs) select
  add/sub operators, runtime multiply and square. Include both moduli,
  parameter blocks and the distinct inherent const methods. The
  [deferred](../crates/pasta_curves/src/deferred.rs) path uses Rust or
  AArch64 `mul_accumulate` and `partial_reduce`. Bound the eight-limb sum and carry.
  [AVX2](../crates/pasta_curves/src/arithmetic.rs) requires `sqrt-table` for
  batch square roots and FFT butterflies, additionally `glv` for chord
  additions and `deferred` for folds. Check four-lane radix-`2^29` transforms,
  two-vector chord groups, the 248-term fold limit, type/length checks and
  scalar fallbacks in Halo2 FFTs, `DeferredBuffer` and curve batches.
* Udon [field wrappers](../crates/udon/src/field/pasta/mod.rs), encoding, FFT
  butterflies and `ProductSum` use loose add/sub, wrapping subtraction,
  Montgomery multiply, square, wide reduction, repeated squares, conversion
  and the two architectures' product accumulation and partial reduction.
  The [AVX2 backend](../crates/udon/src/field/x86_64_avx2/mod.rs) supports
  four or eight square-root exponentiation lanes, optional `sqrt-table-large`
  finishing powers and eight-pair chord groups in curve reduction. Cover
  scalar interleaving, conversion to/from scale `2^261`, and exceptional pairs.
* On A, both [Pasta](../crates/pasta_curves/src/asm/pasta_mul-armv8.S) and
  [Udon](../crates/udon/src/asm/pasta_mul-armv8.S) call C ABI assembly for
  `from_mont_pasta`, `sqr_n_mont_pasta` and `sqr_n_mul_mont_pasta`, prefixed
  `pasta_curves_` and `zakura_udon_` respectively. Include positive loop counts,
  readable parameters and input arrays, writable results, stack and return
  authentication. Active PAC needs semantics or a reviewed assumption.

### Hinoki BLAKE2s

* [Opening work](../crates/hinoki/src/transcript/mod.rs) selects a special
  search at 12–32 bits, with parallel search possible from 17 bits.
  [Sumcheck](../crates/hinoki/src/proof/reductions/sumcheck.rs) uses 10 bits.
  X with `std` and runtime AVX2 uses [eight lanes](../crates/hinoki/src/transcript/blake2s_avx2.rs)
  after scalar prefix compression. A with target NEON uses
  [four lanes](../crates/hinoki/src/transcript/blake2s_neon.rs). Other paths
  use `blake2s_simd`. Check the two nonce positions (79 and 72 preceding bytes),
  little-endian carries, selected digest words, final group and first-valid order.
* On A with NEON, `hash_padded` serves salted Merkle leaves and parents,
  `hash_blocks` serves four complete 256 KiB chunks in `ChunkedSection::digests`,
  and `blake2xs_four` serves [stream expansion](../crates/hinoki/src/suite.rs).
  Prove counter values fit `u32`, correct zero padding and last-block flags,
  index bounds and transposition. X uses dependency batches for chunks,
  Merkle batches with `merkle-batches` and degree eight, and stream batches
  with `xof-batches` and target AVX2. Include partial batches and short reads.

### Equihash BLAKE2b

[`solver`](../crates/equihash/Cargo.toml) enables `std` and
`blake2b_simd/std`. `tromp::solve_200_9` and its cancellable form reach
[`initial`](../crates/equihash/src/tromp/solver.rs), which probes
[`try_generate_words`](../crates/equihash/src/blake2b.rs) before falling back
to `initial_compact` and `generate`.

| Target and predicate | Result |
| --- | --- |
| X with runtime AVX2, prefix length ≤ 2048, length mod 128 ≤ 124, digest length 1–64 | [Native context](../crates/equihash/src/blake2b/native.rs) with scalar prefix compression. Four contiguous digests per AVX2 batch unless AVX-512F is detected |
| Same and runtime AVX-512F | Eight digests per compact batch with a 50-byte transpose specialization, or full eight-lane word batches indexed by batch, word and lane |
| A or failed context creation | Clone the dependency state per index, update and finalize. A failed word probe leaves the destination unchanged |

Check `ZcashPoW`, `n`, `k`, digest length, input then nonce, the 128-bit
counter and final flag, and each little-endian `u32` index without overflow.
Cover fixed (word, bit shift) pairs (1, 32) and (13, 0), variable shifts for
those words and general insertion. Check compact tails and the defined bytes
in the last output word. For (200, 9) each digest holds two 25-byte pieces.

The node's [solution check](https://github.com/zakura-core/zakura/blob/796c84157bfa2283aedd1de3425e66dfe17f26ab/crates/zakura-chain/src/work/equihash.rs)
calls `is_valid_solution`. This checkout's [verifier](../crates/equihash/src/leaf_hash.rs)
has its own scalar, four-lane AVX2 and NEON/NEON+SHA3 implementations for a
108+32-byte prefix. Decide separately whether to include these in #1127.

## Dependencies and remaining scope

Both [locked](../Cargo.lock) BLAKE2 dependencies are 1.0.4. In each crate's
`src/guts.rs`, X selects AVX2 then SSE4.1 then portable, via target features
or runtime detection with `std`. A uses portable. BLAKE2s uses SSE4.1 for
single-message SIMD and four jobs, AVX2 for eight. BLAKE2b single-message
compression uses AVX2 or portable. Its two- and four-job paths require an
actual multi-job caller before counting them as reachable. Until verified,
assume parameter initialization, ordered updates, counters, finalization,
digest length, lane order and buffer framing at these dependency calls.
Recheck feature unification in each executable and record any agreed exclusions.

[Common CI](../.github/workflows/ci.yml) includes release tests, cross-builds
and [a dedicated Hinoki 256-bit job](../.github/workflows/hinoki-field-256.yml).
Decide which additional artifacts ship before extending X/A to Darwin
(`aarch64-apple-darwin`, Mach-O, Apple arm64), Windows
(`x86_64-pc-windows-msvc`, PE/COFF, Win64), bare metal, 32-bit or Wasm.
The `thumbv7em-none-eabihf` device build (`device-prover`, no std) requires
firmware C ABI `halo2_hinoki_clmul64` and `halo2_hinoki_f128_mul` with correct
products returned in four registers and no access to caller memory. This
requires a firmware artifact and an ISA beyond X/A.
