#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    zakura_address_fuzz::fuzz_unified_containers(data);
});
