# CPU backend configuration

The Rust target selects the default CPU kernels for Hinoki and Pasta. A wallet
using Orchard's `closed-pool-recovery` or `zakura-primitives/pq-shielded-transaction`
gets the matching kernels through its normal proving features, including with
dependency defaults and multicore disabled. Orchard forwards `std` to Hinoki
when both are in use.

For an accelerated release, set `-C target-cpu` or `-C target-feature` for the
oldest CPU the release supports. For example, an x86-64 build for CPUs with
PCLMULQDQ, AVX2, ADX and BMI2 can use
`RUSTFLAGS="-C target-feature=+pclmulqdq,+avx2,+adx,+bmi2"`. Add
`+vpclmulqdq` to that feature list only for releases that require it.
`target-cpu=native` uses the build machine's CPU. Use the plain target for a
generic release. [Rust codegen options](https://doc.rust-lang.org/rustc/codegen-options/index.html)

## Portable override

Enable `portable` on the crate you consume. `zakura-primitives` forwards it to
Orchard. Orchard forwards it to its active Hinoki and Orchard Legacy
dependencies. Halo 2 forwards it to Pasta and Halo 2 Gadgets also forwards it
to Hinoki when enabled. Hinoki forwards the override to Pasta. The override
leaves optional dependencies inactive until a proving or device feature
enables them.

To check the transaction crate with the portable backends, use the same
wallet feature and add `portable`.

```console
cargo check --locked -p zakura-primitives --no-default-features \
  --features pq-shielded-transaction,portable
```

If Cargo unifies `portable` with assembly features such as `x86_64-asm` or
`aarch64-asm`, the portable path wins for the affected crate instance.
`--all-features` includes `portable`. Use the individual features to exercise
the accelerated paths. [Cargo feature unification](https://doc.rust-lang.org/cargo/reference/features.html#feature-unification)

The override controls the kernels listed below. Rust and LLVM can still emit
instructions from the selected target, including through auto-vectorization.
The Common wallet build also selects BLAKE2s from the Rust target.
Other dependencies, such as `blake2b_simd`, use their own dispatch policies
for ordinary hashing. The Rust target defines the binary's CPU floor.

## Hinoki

| Backend and supported target | Cargo and ISA requirements | Selection and fallback |
| --- | --- | --- |
| x86-64 scalar and 128-bit binary-field kernels | PCLMULQDQ | Build-time selection. Other builds use the Rust field arithmetic. |
| x86-64 256-bit binary-field kernels | PCLMULQDQ, AVX2 and VPCLMULQDQ | Build-time selection. An available 128-bit kernel handles tails and serves as the narrower fallback. |
| x86-64 prime-field bit sumcheck | `std` and AVX2 | Build-time selection. The fallback uses scalar limb mixing. |
| x86-64 BLAKE2s Merkle batches and nonce search | `std` and AVX2 | Build-time selection. The fallback hashes one message or checks one nonce at a time. |
| x86-64 BLAKE2Xs output and key-digest chunk batches | `std` and AVX2 | Build-time selection. The fallback hashes one output block or chunk at a time. |
| Little-endian AArch64 binary-field kernels and commitment evaluation | NEON and `aes` (PMULL). The optional `sha3` feature provides EOR3. | Build-time selection, including in `no_std` builds. Without `sha3`, the kernel computes the three-input XOR with two NEON XORs and uses the narrower FFT path. Without `aes`, field arithmetic uses Rust. |
| Little-endian AArch64 prime-field bit sumcheck | NEON | Build-time selection. The fallback uses scalar limb mixing. |
| Little-endian AArch64 BLAKE2s batches | NEON | Build-time selection for Merkle hashes, XOF output, key-digest chunks and nonce search. The fallback processes one at a time. |
| 32-bit Arm firmware field arithmetic, including `thumbv7em-none-eabihf` | `device-prover` with `std` disabled. The firmware supplies `halo2_hinoki_clmul64` and `halo2_hinoki_f128_mul`. | The device build resolves the symbols at link time. Enable `portable` to use the Rust field arithmetic without those symbols. |

`experimental-field`, `xof-batches` and `merkle-batches` are compatibility
aliases for `std`. The Rust target selects the kernels for all three.

On Apple arm64, the default target enables NEON, PMULL and EOR3.
`-C target-feature=-sha3` keeps PMULL and NEON, and
`-C target-feature=-aes,-sha3` keeps NEON hashing while selecting Rust
field arithmetic. Generic AArch64 Linux enables NEON and uses the Rust binary
field. The table refers to `aes` and `sha3` as Rust ISA feature names.
[Rust target features](https://doc.rust-lang.org/reference/attributes/codegen.html#the-target_feature-attribute)

## Pasta

| Backend and supported target | Cargo and ISA requirements | Selection and fallback |
| --- | --- | --- |
| x86-64 Montgomery field assembly on 64-bit targets | ADX and BMI2 | Build-time selection. The legacy `x86_64-asm` override forces it and also enables the AVX2 kernels. Use that Cargo feature only when all three ISA features are guaranteed. The fallback uses Rust Montgomery arithmetic. |
| x86-64 batch square roots, FFT butterflies, deferred folds and affine batch operations | AVX2 and `sqrt-table`. Operations for GLV or deferred accumulation also require their respective Cargo features. | Selected by the target or the legacy `x86_64-asm` override. Scalar field and curve operations provide the fallback. |
| Little-endian AArch64 Montgomery and deferred arithmetic on 64-bit Unix and bare-metal targets | `aarch64-asm` and baseline AArch64 integer instructions. Cargo enables `aarch64-asm` by default. Deferred accumulation also requires `deferred`. | Build-time selection. The build script assembles and links the native archive. The fallback uses Rust. |
| Prepared GLV table prefetch | `glv` code, with `aarch64-asm` on Apple arm64 or `x86_64-asm` and target features AVX-512F, IFMA and VL on x86-64. The hints use baseline PRFM or SSE instructions. | Build-time selection. The x86 target features reflect the measured CPU profile. The fallback reads the same table without prefetch hints. |

## Compatibility checks

The backend matrix checks the wallet transaction feature with defaults
disabled and verifies the same stored Hinoki proofs across generic and
accelerated x86-64, Apple arm64, and generic Linux arm64. It checks the
shared-top-stage commitment with debug assertions enabled. Device builds
cover both the firmware-linked and portable configurations on
`thumbv7em-none-eabihf`. A firmware proof requires the firmware's final
link and execution.
