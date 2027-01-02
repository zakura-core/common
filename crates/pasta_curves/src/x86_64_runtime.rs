//! Cached field backend selection for generic x86-64 builds.

use core::sync::atomic::{AtomicU8, Ordering};

const UNKNOWN: u8 = 0;
const PORTABLE: u8 = 1;
const ASSEMBLY: u8 = 2;
static BACKEND: AtomicU8 = AtomicU8::new(UNKNOWN);

#[inline(always)]
pub(super) fn available() -> bool {
    match BACKEND.load(Ordering::Relaxed) {
        ASSEMBLY => true,
        PORTABLE => false,
        _ => detect_and_cache(),
    }
}

#[cold]
#[inline(never)]
fn detect_and_cache() -> bool {
    use core::arch::x86_64::{__cpuid, __cpuid_count};

    // CPUID cannot run inside an SGX enclave. Older CPUs may not have leaf 7.
    let supported = !cfg!(target_env = "sgx")
        && __cpuid(0).eax >= 7
        && supports_assembly(__cpuid_count(7, 0).ebx);
    // Concurrent first calls may repeat detection. The flag publishes no other data.
    BACKEND.store(
        if supported { ASSEMBLY } else { PORTABLE },
        Ordering::Relaxed,
    );
    supported
}

fn supports_assembly(ebx: u32) -> bool {
    const BMI2: u32 = 1 << 8;
    const ADX: u32 = 1 << 19;
    ebx & (BMI2 | ADX) == BMI2 | ADX
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_integer_extensions_are_required() {
        assert!(!supports_assembly(0));
        assert!(!supports_assembly(1 << 8));
        assert!(!supports_assembly(1 << 19));
        assert!(supports_assembly((1 << 8) | (1 << 19)));
    }

    #[test]
    fn cached_backend_matches_the_running_cpu() {
        let expected =
            std::is_x86_feature_detected!("bmi2") && std::is_x86_feature_detected!("adx");
        assert_eq!(crate::x86_64_asm_enabled(), expected);
        assert_eq!(
            BACKEND.load(Ordering::Relaxed),
            if expected { ASSEMBLY } else { PORTABLE }
        );
    }
}
