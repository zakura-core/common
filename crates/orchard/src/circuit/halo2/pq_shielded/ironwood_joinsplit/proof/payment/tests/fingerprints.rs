//! Hinoki verifier fixtures for both payment sizes.

use super::{
    BonsaiJoinSplitKey, FIVE_NOTE_CASE, HinokiKey, HinokiProof, TWO_NOTE_CASE, instance_refs,
    keygen_test_guard, pinned_digest, stored,
};
use crate::pq_shielded::fingerprints::{Exports, failed_work};

/// The verifier's run on the stored case of each key, as a Lean fixture, and the key
/// file. `pq_shielded::fingerprints` says where they go.
#[test]
fn recovery_fingerprint_payment() {
    fn export<const N: usize>(name: &'static str, stem: &'static str, file: &[u8]) {
        // The key of this size, by the same rule as the shared keys of the other tests.
        let key = {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::<N>::new().unwrap()
        };
        let exports = Exports {
            name,
            stem,
            pinned: pinned_digest(N),
        };
        let Some(case) = stored::Case::read(file) else {
            return;
        };
        let fixture = exports.accepted(&key.key, &case.columns, &case.proof);
        // Only the payment of five notes has its folds raise the agreement.
        let raise = if N == 5 { 64 } else { 0 };
        assert!(fixture.contains(&format!(", foldRaise := {raise} }}\n")));
        exports.key_file(&key.key);
        if N == 2 {
            rejected_product_layer(&exports, &key.key, &case);
        }
    }
    export::<2>("Payment", "payment", TWO_NOTE_CASE);
    export::<5>("Payment5", "payment_5", FIVE_NOTE_CASE);
}

/// A run that stops in the layer of temporary products, which the Recovery keys do not
/// have.
///
/// The binary circuit of a payment has temporary products, and the ring switch reduces
/// them in a layer of their own after the gates. Each of the two reductions ends with a
/// product check, and the ring switch then batches the masks of both: eight checks, where
/// a circuit without the layer has four. The layer's product check sends two field
/// elements and then samples behind a proof of work of two bits, which a changed bit of
/// the second passes one time in four. This takes the first bit that it stops.
fn rejected_product_layer(exports: &Exports, key: &HinokiKey, case: &stored::Case) {
    use hinoki::fingerprint::{Stage, TranscriptEvent};

    let columns = instance_refs(&case.columns);
    let proof = HinokiProof::from_bytes(key, &case.proof).expect("the proof decodes");
    let honest = key.capture_verifier(&columns, &proof);
    let parameters = key.capture_key();
    assert!(parameters.compact_work);
    // In the honest run the binary circuit ends with the proof of work that batches its
    // masks, the challenges of that batch, and the label of the cell bindings.
    let events = &honest.transcripts[2].events;
    let batch = (0..events.len())
        .rev()
        .find(|&at| {
            matches!(events[at], TranscriptEvent::Work { .. }) && {
                let after = &events[at + 1..];
                let challenges = after
                    .iter()
                    .take_while(|event| matches!(event, TranscriptEvent::Sample { len: 16 }))
                    .count();
                let label = b"Halo2 BitZ binary cell bindings v1".len();
                challenges == 8
                    && matches!(after[challenges], TranscriptEvent::Absorb { len } if len == label)
            }
        })
        .expect("the batch of the masks of two product checks");
    // The proof has the ring switch's own part last in the stage: two coefficients and
    // a nonce for each round, then the trace packing. Before it come the nonce of the
    // batch, the nonce of the layer's last challenge, and the layer's last element.
    let field = size_of::<u128>();
    let nonce = size_of::<u16>();
    let own =
        parameters.log_bits * (2 * field + nonce) + (u128::BITS as usize + 1) * field + 2 * nonce;
    let opening = proof
        .stage_offset(key, Stage::Opening)
        .expect("the opening");
    let element = opening - own - 2 * nonce - field;
    let stopped = |bit: usize| {
        let mut bytes = case.proof.clone();
        bytes[element + bit / 8] ^= 1 << (bit % 8);
        let proof = HinokiProof::from_bytes(key, &bytes).expect("the proof decodes");
        let capture = key.capture_verifier(&columns, &proof);
        // The proof of work of the layer's last challenge is two events before that of
        // the batch.
        let events = &capture.transcripts.last().expect("the ring switch").events;
        let at_layer = capture.rejected_in() == Some(Stage::RingSwitch)
            && events.len() == batch - 1
            && events.last().is_some_and(failed_work);
        at_layer.then_some((bytes, capture))
    };
    let (bytes, capture) = (0..u128::BITS as usize)
        .find_map(stopped)
        .expect("a change that the layer's last proof of work stops");
    // The run stopped before the binary claim, and handed on what the honest run did.
    assert!(capture.claims.binary.is_none() && capture.binding_weights.is_none());
    assert!(capture.claims.arithmetic == honest.claims.arithmetic);
    exports.rejected(
        key,
        &case.columns,
        &bytes,
        "RejectedProductLayer",
        Stage::RingSwitch,
    );
}
