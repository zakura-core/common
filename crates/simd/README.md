# `zakura-simd`

Token-based portable and target-specialized SIMD abstractions for Zakura, modeled on Commonware's *"Many Too Many"* (`commonware-simd`) architecture.

## Design

- **Zero-cost capability tokens**: Native tokens (`NativeX86V4C`, `NativeX86V3C`, `NativeX86V3`, `NativeNeon`, `NativeNeonSha3`, `NativeArmV9`) have private fields and can only be constructed after runtime (or compile-time under `no_std`) CPU feature detection verifies the full instruction bundle. On x86-64, default `dispatch` selects `NativeX86V3C` -> `NativeX86V3` -> `EmulatedScalar` (avoiding AVX-512 frequency downclocking); enable the opt-in `avx512` Cargo feature to include `NativeX86V4C`.
- **Native-width registers**: Every backend implements [`Simd`] with its native register width (`64` bits for `EmulatedScalar`, `128` for `Neon`/`ArmV9`, `256` for `X86V3`/`X86V3C`, `512` for `X86V4C`) plus 128-bit `U128` carry-less lane vectors and fixed 128-bit `U32x4` registers.
- **Composable specialization via `Operation`**: Profile subtraits (`X86V3C`, `X86V4C`, `Neon`, `ArmV9`) add hardware-specific instructions over the exact same register types. Algorithms drop into specialized leaves via `simd.execute(op)` with `#[inline(always)]`, keeping registers live across leaf boundaries with zero `unsafe` and zero `#[cfg(target_arch)]` in consumer crates.
- **Cross-platform emulated testing**: Every profile has a pure-Rust emulated counterpart (`EmulatedScalar`, `EmulatedX86V3`, `EmulatedX86V3C`, `EmulatedX86V4C`, `EmulatedNeon`, `EmulatedArmV9`). `check_consistent` and `check_dispatch` test every lane width and specialized path on any host machine.
- **Strict `unsafe` isolation**: All `unsafe` code is confined to `src/native/`. Traits, dispatch, emulated backends, and consumers contain zero `unsafe`.
