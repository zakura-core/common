//! Cross-platform consistency checks across all emulated and native backends.

use core::fmt::Debug;

#[cfg(all(target_arch = "x86_64", target_feature = "sse2", feature = "avx512"))]
use crate::native::NativeX86V4C;
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
use crate::native::{NativeArmV9, NativeNeon, NativeNeonSha3};
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
use crate::native::{NativeX86V3, NativeX86V3C};
use crate::{
    Operation, Simd,
    emulated::{
        EmulatedArmV9, EmulatedNeon, EmulatedScalar, EmulatedX86V3, EmulatedX86V3C, EmulatedX86V4C,
    },
};

/// Executes a single backend in its own stack frame so `check_consistent`
/// does not accumulate all six backends' debug-mode temporaries in one frame.
#[inline(never)]
fn run_backend<S: Simd, O: Operation<S>>(simd: S, op: O) -> O::Output {
    simd.execute(op)
}

/// Verifies that an operation produces identical outputs across every emulated
/// backend (`Scalar`, `X86V3`, `X86V3C`, `X86V4C`, `Neon`, and `ArmV9`).
///
/// This lets a test suite running on any host architecture (for example, an
/// Apple Silicon laptop) exercise 2-lane, 4-lane, 8-lane, and 16-lane loops
/// along with every `x86_v3c`, `x86_v4c`, `neon`, and `arm_v9` override.
///
/// Agreement across backends proves internal consistency, not absolute
/// correctness; pair this with [`crate::test_dispatch`] against an independent
/// reference implementation.
///
/// # Panics
///
/// Panics if any emulated backend disagrees with [`EmulatedScalar`].
pub fn check_consistent<O, R>(mut make_op: impl FnMut() -> O)
where
    O: Operation<EmulatedScalar, Output = R>
        + Operation<EmulatedX86V3, Output = R>
        + Operation<EmulatedX86V3C, Output = R>
        + Operation<EmulatedX86V4C, Output = R>
        + Operation<EmulatedNeon, Output = R>
        + Operation<EmulatedArmV9, Output = R>,
    R: PartialEq + Debug,
{
    let expected = run_backend(EmulatedScalar, make_op());
    assert_eq!(
        run_backend(EmulatedX86V3, make_op()),
        expected,
        "EmulatedX86V3 output differs from EmulatedScalar"
    );
    assert_eq!(
        run_backend(EmulatedX86V3C, make_op()),
        expected,
        "EmulatedX86V3C output differs from EmulatedScalar"
    );
    assert_eq!(
        run_backend(EmulatedX86V4C, make_op()),
        expected,
        "EmulatedX86V4C output differs from EmulatedScalar"
    );
    assert_eq!(
        run_backend(EmulatedNeon, make_op()),
        expected,
        "EmulatedNeon output differs from EmulatedScalar"
    );
    assert_eq!(
        run_backend(EmulatedArmV9, make_op()),
        expected,
        "EmulatedArmV9 output differs from EmulatedScalar"
    );
}

macro_rules! define_check_dispatch {
    ($($native:ident),* $(,)?) => {
        /// Runs `operation` on every emulated backend and on the host's
        /// [`dispatch`](crate::dispatch) backend, asserting all outputs match,
        /// and returns the result.
        ///
        /// # Panics
        ///
        /// Panics if any emulated backend or the dispatched native backend
        /// disagrees with [`EmulatedScalar`].
        pub fn check_dispatch<O, R>(operation: O) -> R
        where
            O: Copy
                + Operation<EmulatedScalar, Output = R>
                + Operation<EmulatedX86V3, Output = R>
                + Operation<EmulatedX86V3C, Output = R>
                + Operation<EmulatedX86V4C, Output = R>
                + Operation<EmulatedNeon, Output = R>
                + Operation<EmulatedArmV9, Output = R>
                $(+ Operation<$native, Output = R>)*,
            R: PartialEq + Debug,
        {
            check_consistent(|| operation);
            let dispatched = crate::dispatch(operation);
            assert_eq!(
                dispatched,
                crate::test_dispatch(operation),
                "dispatched backend output differs from EmulatedScalar"
            );
            dispatched
        }
    };
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2", feature = "avx512"))]
define_check_dispatch!(NativeX86V4C, NativeX86V3C, NativeX86V3);

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sse2",
    not(feature = "avx512")
))]
define_check_dispatch!(NativeX86V3C, NativeX86V3);

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
define_check_dispatch!(NativeArmV9, NativeNeonSha3, NativeNeon);

#[cfg(not(any(
    all(target_arch = "x86_64", target_feature = "sse2"),
    all(target_arch = "aarch64", target_feature = "neon")
)))]
define_check_dispatch!();
