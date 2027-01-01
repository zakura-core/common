//! Opt-in recorder for the serial synthetic fixture tool only.
use std::{cell::RefCell, collections::BTreeMap};
mod assembled;
pub(crate) use assembled::assembled;

/// The recorder is thread-local. Check Hinoki's own feature set because
/// Cargo can enable parallelism via another workspace member.
pub const MULTICORE: bool = cfg!(feature = "multicore");

/// Build mode of the library that synthesized the advice.
pub const DEBUG_ASSERTIONS: bool = cfg!(debug_assertions);

#[derive(Default)]
struct Session {
    files: BTreeMap<String, Vec<u8>>,
    tape: u64,
    index: u64,
    enabled: bool,
}
thread_local! {static SESSION: RefCell<Option<Session>> = const {RefCell::new(None)};}

/// Run a synthetic recipe with a scoped deterministic entropy source. Never
/// use with real secrets. Outside this scope even trace builds use SysRng.
pub fn capture<T>(
    tape: u64,
    enabled: bool,
    run: impl FnOnce() -> T,
) -> (T, BTreeMap<String, Vec<u8>>) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            SESSION.take();
        }
    }
    assert!(SESSION.with_borrow(Option::is_none));
    SESSION.set(Some(Session {
        tape,
        enabled,
        ..Default::default()
    }));
    let _reset = Reset;
    let value = run();
    (value, SESSION.take().unwrap().files)
}

pub(crate) fn record(path: &str, bytes: &[u8]) {
    SESSION.with_borrow_mut(|s| {
        if let Some(s) = s.as_mut().filter(|s| s.enabled) {
            s.files
                .entry(path.into())
                .or_default()
                .extend_from_slice(bytes)
        }
    })
}
pub(crate) fn numbers(path: &str, values: &[usize]) {
    for &x in values {
        record(path, &(x as u64).to_le_bytes());
    }
}
pub(crate) fn fields(path: &str, values: &[crate::binary_field::F128]) {
    let bytes: Vec<_> = values.iter().flat_map(|x| x.to_bytes()).collect();
    record(path, &bytes);
}
pub(crate) fn seed() -> Option<[u8; 32]> {
    let seed = SESSION.with_borrow_mut(|s| {
        let s = s.as_mut()?;
        let mut h = blake2s_simd::State::new();
        h.update(b"hinoki-trace/v1")
            .update(&s.tape.to_le_bytes())
            .update(&s.index.to_le_bytes());
        s.index += 1;
        Some(*h.finalize().as_array())
    })?;
    record("run/seeds", &seed);
    Some(seed)
}
pub(crate) fn enabled() -> bool {
    SESSION.with_borrow(|s| s.as_ref().is_some_and(|s| s.enabled))
}
