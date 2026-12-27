//! Child of the copied `transcript` module (round 4, `mode=x4-*`): record the
//! byte strings that `Blake2sTranscript::fill_sampling_bytes` hands out, and
//! hand the same strings out again in a later run of the real prover.
//!
//! The hook is compiled into `fill_sampling_bytes` only when the harness is
//! built with `HINOKI_X4_REPLAY=1` (see build.rs). Without it this module is
//! dead code and the copied transcript is verbatim.
use std::sync::Mutex;

pub(crate) enum Mode {
    Off,
    Record(Vec<Vec<u8>>),
    Replay(Vec<Vec<u8>>, usize),
}

pub(crate) static STATE: Mutex<Mode> = Mutex::new(Mode::Off);

/// True when the build carries the hook.
pub(crate) const HOOKED: bool = option_env!("HINOKI_X4_REPLAY").is_some();

/// Replay: fill `bytes` with the next recorded string and return true.
pub(crate) fn take(bytes: &mut [u8]) -> bool {
    match &mut *STATE.lock().unwrap() {
        Mode::Replay(queue, next) => {
            let item = queue.get(*next).expect("replay queue exhausted");
            assert_eq!(item.len(), bytes.len(), "replayed sample has another length");
            bytes.copy_from_slice(item);
            *next += 1;
            true
        }
        _ => false,
    }
}

/// Record: remember the string that was just sampled.
pub(crate) fn give(bytes: &[u8]) {
    if let Mode::Record(queue) = &mut *STATE.lock().unwrap() {
        queue.push(bytes.to_vec());
    }
}

pub(crate) fn record() {
    *STATE.lock().unwrap() = Mode::Record(Vec::new());
}

pub(crate) fn replay(queue: &[Vec<u8>]) {
    *STATE.lock().unwrap() = Mode::Replay(queue.to_vec(), 0);
}

/// Stop; returns the recorded strings, or the number of replayed strings.
pub(crate) fn stop() -> (Vec<Vec<u8>>, usize) {
    match std::mem::replace(&mut *STATE.lock().unwrap(), Mode::Off) {
        Mode::Off => (Vec::new(), 0),
        Mode::Record(queue) => (queue, 0),
        Mode::Replay(queue, next) => {
            assert_eq!(next, queue.len(), "replay queue not consumed");
            (Vec::new(), next)
        }
    }
}
