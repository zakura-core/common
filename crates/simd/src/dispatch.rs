//! Runtime dispatch to the fastest SIMD backend supported by the current CPU.

#[cfg(all(target_arch = "x86_64", target_feature = "sse2", feature = "avx512"))]
use crate::native::NativeX86V4C;
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
use crate::native::{NativeArmV9, NativeNeon, NativeNeonSha3};
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
use crate::native::{NativeX86V3, NativeX86V3C};
use crate::{Operation, Simd, emulated::EmulatedScalar};

/// Executes `operation` unconditionally on [`EmulatedScalar`].
///
/// Useful in tests to compare an operation's portable path against an
/// independent reference implementation without platform-specific dispatch.
#[inline]
pub fn test_dispatch<O>(operation: O) -> O::Output
where
    O: Operation<EmulatedScalar>,
{
    EmulatedScalar.execute(operation)
}

macro_rules! define_dispatch {
    ($($native:ident),* $(,)?) => {
        /// Detects the best SIMD backend supported by the current CPU and
        /// executes `operation` on it.
        ///
        /// Feature detection runs once per `dispatch` call, so call `dispatch`
        /// around a whole kernel rather than inside a hot loop.
        ///
        /// Backend selection order:
        /// - On `x86_64` (default): `NativeX86V3C` -> `NativeX86V3` -> `EmulatedScalar`.
        /// - On `x86_64` (`feature = "avx512"`): `NativeX86V4C` -> `NativeX86V3C` -> `NativeX86V3` -> `EmulatedScalar`.
        /// - On `aarch64`: `NativeArmV9` -> `NativeNeonSha3` -> `NativeNeon` -> `EmulatedScalar`.
        /// - On all other targets: `EmulatedScalar`.
        #[inline]
        pub fn dispatch<O, R>(operation: O) -> R
        where
            O: Operation<EmulatedScalar, Output = R> $(+ Operation<$native, Output = R>)*,
        {
            $(
                if let Some(token) = $native::new() {
                    return token.execute(operation);
                }
            )*
            EmulatedScalar.execute(operation)
        }
    };
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2", feature = "avx512"))]
define_dispatch!(NativeX86V4C, NativeX86V3C, NativeX86V3);

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sse2",
    not(feature = "avx512")
))]
define_dispatch!(NativeX86V3C, NativeX86V3);

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
define_dispatch!(NativeArmV9, NativeNeonSha3, NativeNeon);

#[cfg(not(any(
    all(target_arch = "x86_64", target_feature = "sse2"),
    all(target_arch = "aarch64", target_feature = "neon")
)))]
define_dispatch!();
