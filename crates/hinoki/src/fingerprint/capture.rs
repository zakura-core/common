//! The recording session behind [`HinokiKey::capture_verifier`], and the hooks that the
//! verifier calls into it.
//!
//! A session lives in a thread-local for the duration of one verifier run. Every hook returns
//! at once when no session is recording, and a hook whose record costs a hash or an allocation
//! takes it as a closure that only a session calls. So proving and ordinary verification do no
//! work for a capture even with the feature enabled. The verifier drives its transcripts and
//! Merkle checks on the calling thread, so a thread-local sees all of them.
//!
//! It must also see nothing else. A worker of a thread pool takes other tasks of the pool
//! while it waits for its own, and a task that verifies on the recording thread would be
//! recorded with the run. So [`HinokiKey::capture_verifier`] gives a run a pool of its own,
//! whose workers have no other tasks to take.
//!
//! [`HinokiKey::capture_verifier`]: crate::HinokiKey::capture_verifier

use std::cell::RefCell;

use super::{
    Claims, ExpansionCapture, NodeHash, OpeningCapture, Stage, TranscriptCapture, TranscriptEvent,
    VerifierCapture,
};

#[derive(Default)]
struct Session {
    capture: VerifierCapture,
    /// Interface events are not recorded while this is positive. The bytes still are.
    quiet: usize,
    /// The node hashes of the Merkle check in progress.
    nodes: Option<Vec<NodeHash>>,
    /// Whether an evaluation of the binding weights has read their stream, so that a later
    /// one is not recorded again.
    weights_read: bool,
}

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

/// Run `record` on the session, if one is recording.
///
/// Making a record can run code of the verifier, which calls hooks while the session is in use:
/// the evaluation of a sum claim reads the binding weights again. Those calls belong to the
/// record and not to the run, so they find no session and record nothing.
fn with<R>(record: impl FnOnce(&mut Session) -> R) -> Option<R> {
    SESSION.with(|session| session.try_borrow_mut().ok()?.as_mut().map(record))
}

/// Ends the session on drop, so a panic in the verifier cannot leave one recording.
struct Recording;

impl Drop for Recording {
    fn drop(&mut self) {
        SESSION.with(|session| session.borrow_mut().take());
    }
}

/// Run the verifier under a new session and return what it recorded.
///
/// Sessions do not nest: a capture started while another is recording on this thread panics.
pub(crate) fn record(verify: impl FnOnce() -> bool) -> VerifierCapture {
    SESSION.with(|session| {
        let mut session = session.borrow_mut();
        assert!(session.is_none(), "a Hinoki capture is already recording");
        *session = Some(Session::default());
    });
    let recording = Recording;
    let accepted = verify();
    let mut capture = SESSION
        .with(|session| session.borrow_mut().take())
        .expect("the session outlives the verifier run")
        .capture;
    drop(recording);
    capture.accepted = accepted;
    capture
}

/// The verifier enters a stage.
pub(crate) fn stage(stage: Stage) {
    with(|session| session.capture.stages.push(stage));
}

/// Register a transcript, and return the handle that its later hooks pass back.
pub(crate) fn transcript(domain: &str) -> Option<usize> {
    with(|session| {
        session.capture.transcripts.push(TranscriptCapture {
            domain: domain.into(),
            stream: Vec::new(),
            events: Vec::new(),
        });
        session.capture.transcripts.len() - 1
    })
}

/// Bytes that a transcript feeds to its hasher.
pub(crate) fn feed(transcript: Option<usize>, bytes: &[u8]) {
    let Some(id) = transcript else { return };
    with(|session| {
        session.capture.transcripts[id]
            .stream
            .extend_from_slice(bytes)
    });
}

/// Record an event of a transcript, unless a compound operation is keeping its events out.
fn event(transcript: Option<usize>, event: impl FnOnce() -> TranscriptEvent) {
    let Some(id) = transcript else { return };
    with(|session| {
        if session.quiet == 0 {
            session.capture.transcripts[id].events.push(event());
        }
    });
}

/// A message of `len` bytes is about to be absorbed.
pub(crate) fn absorb(transcript: Option<usize>, len: usize) {
    event(transcript, || TranscriptEvent::Absorb { len });
}

/// `len` bytes are about to be sampled.
pub(crate) fn sample(transcript: Option<usize>, len: usize) {
    event(transcript, || TranscriptEvent::Sample { len });
}

/// Keeps the interface events of a compound operation out of the record while it is alive.
/// The operation records one event of its own instead.
pub(crate) struct Quiet(());

impl Drop for Quiet {
    fn drop(&mut self) {
        with(|session| session.quiet -= 1);
    }
}

fn quiet() -> Quiet {
    with(|session| session.quiet += 1);
    Quiet(())
}

/// A proof-of-work check of the reduction, the ring switch or the opening. The nonce that an
/// accepted check absorbs is part of this event. `hash` gives the work hash, which the check
/// itself does not keep.
pub(crate) fn work(
    transcript: Option<usize>,
    bits: u32,
    nonce: u64,
    digest: &[u8; 32],
    hash: impl FnOnce() -> [u8; 32],
    accepted: bool,
) -> Quiet {
    event(transcript, || TranscriptEvent::Work {
        bits,
        nonce,
        input: [&digest[..], &bits.to_le_bytes(), &nonce.to_le_bytes()].concat(),
        hash: hash(),
        accepted,
    });
    quiet()
}

/// The start of a proof-of-work check of the circuit proof. Its sample and the nonce that an
/// accepted check absorbs are part of the event that [`circuit_work`] records.
pub(crate) fn circuit_work_begin() -> Quiet {
    quiet()
}

/// The outcome of the proof-of-work check that [`circuit_work_begin`] opened. `hash` gives the
/// work hash, which the check itself does not keep.
pub(crate) fn circuit_work(
    transcript: Option<usize>,
    seed: &[u8; 32],
    nonce: u64,
    hash: impl FnOnce() -> [u8; 32],
    accepted: bool,
) {
    let Some(id) = transcript else { return };
    with(|session| {
        session.capture.transcripts[id]
            .events
            .push(TranscriptEvent::CircuitWork {
                nonce,
                input: [&seed[..], &nonce.to_le_bytes()].concat(),
                hash: hash(),
                accepted,
            });
    });
}

/// The start of a Merkle check. Node hashes are recorded until [`opening`] closes it.
pub(crate) fn opening_begin() {
    with(|session| session.nodes = Some(Vec::new()));
}

/// One hash of two children during a Merkle check.
pub(crate) fn node_hash(left: &[u8; 32], right: &[u8; 32], parent: &[u8; 32]) {
    with(|session| {
        if let Some(nodes) = &mut session.nodes {
            nodes.push(NodeHash {
                left: *left,
                right: *right,
                parent: *parent,
            });
        }
    });
}

/// The Merkle check that [`opening_begin`] opened. `read` gives everything that the check
/// read, and the node hashes recorded since then complete it.
pub(crate) fn opening(read: impl FnOnce() -> OpeningCapture) {
    with(|session| {
        let mut opening = read();
        opening.node_hashes = session.nodes.take().unwrap_or_default();
        session.capture.openings.push(opening);
    });
}

/// The seed of the keyed stream that gives the binding weights.
pub(crate) fn binding_seed(seed: &[u8; 32]) {
    with(|session| {
        session.capture.binding_weights = Some(ExpansionCapture {
            seed: *seed,
            output: Vec::new(),
        });
    });
}

/// The bytes that an evaluation of the binding weights reads from their keyed stream, from its
/// start. The verifier reads the stream twice. For the target of the binary claim it reads the
/// weights of the constant bindings alone, each at its offset, and that pass is not recorded.
/// Where the ring switch's sumcheck ends it reads every weight in order, and that pass is the
/// one recorded: [`binding_weights_end`] closes it. A run that stops between the two has the
/// seed and no bytes.
pub(crate) fn binding_weight(bytes: &[u8]) {
    with(|session| {
        if session.weights_read {
            return;
        }
        if let Some(weights) = &mut session.capture.binding_weights {
            weights.output.extend_from_slice(bytes);
        }
    });
}

/// The end of one expansion of the binding weights.
pub(crate) fn binding_weights_end() {
    with(|session| session.weights_read = true);
}

/// Every check of the opening has passed, with `unread` bytes of the proof left.
pub(crate) fn unread(unread: usize) {
    with(|session| session.capture.unread = Some(unread));
}

/// The opening ended before a value that BEEP went to read.
pub(crate) fn truncated() {
    with(|session| session.capture.truncated = true);
}

/// Record a claim that one stage hands to the next.
pub(crate) fn claim(record: impl FnOnce(&mut Claims)) {
    with(|session| record(&mut session.capture.claims));
}
