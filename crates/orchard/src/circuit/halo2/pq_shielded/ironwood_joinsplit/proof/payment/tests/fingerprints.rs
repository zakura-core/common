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
/// Change the final field element sent by that layer and check that the
/// verifier stops at the layer's last proof of work.
fn rejected_product_layer(exports: &Exports, key: &HinokiKey, case: &stored::Case) {
    use hinoki::fingerprint::{Stage, TranscriptEvent::*};

    /// Encoded width of a binary field element.
    const FIELD_BYTES: usize = size_of::<u128>();
    /// Width of a compact proof-of-work nonce.
    const NONCE_BYTES: usize = size_of::<u16>();
    /// Absorb at the start of the cell bindings after the product checks.
    const CELL_BINDINGS_LABEL_BYTES: usize = b"Halo2 BitZ binary cell bindings v1".len();

    let columns = instance_refs(&case.columns);
    let proof = HinokiProof::from_bytes(key, &case.proof).expect("the proof decodes");
    let honest = key.capture_verifier(&columns, &proof);
    let parameters = key.capture_key();
    assert!(parameters.compact_work);
    let events = &honest.transcripts[2].events;
    // After the layer's last challenge, the mask batch samples its challenge
    // and reads two field elements. The final batch samples its weights before
    // the transcript moves on to the cell bindings.
    let layer = (0..events.len())
        .rev()
        .find(|&at| {
            matches!(
                &events[at..],
                [
                    Work { .. },
                    Sample { len: FIELD_BYTES },
                    Work { .. },
                    Sample { len: FIELD_BYTES },
                    Absorb { len: FIELD_BYTES },
                    Absorb { len: FIELD_BYTES },
                    Work { .. },
                    weights_and_bindings @ ..,
                ] if matches!(
                    weights_and_bindings
                        .iter()
                        .find(|event| !matches!(event, Sample { len: FIELD_BYTES })),
                    Some(Absorb { len: CELL_BINDINGS_LABEL_BYTES }),
                )
            )
        })
        .expect("the last product-layer challenge before the mask batches");
    // Work backwards from the opening past the ring switch and trace packing,
    // the two mask batches, and the layer's last nonce.
    let own = parameters.log_bits * (2 * FIELD_BYTES + NONCE_BYTES)
        + (u128::BITS as usize + 1) * FIELD_BYTES
        + 2 * NONCE_BYTES;
    let mask_batches = 2 * NONCE_BYTES + 2 * FIELD_BYTES;
    let opening = proof
        .stage_offset(key, Stage::Opening)
        .expect("the opening");
    let element = opening - own - mask_batches - NONCE_BYTES - FIELD_BYTES;
    let stopped = |bit: usize| {
        let mut bytes = case.proof.clone();
        bytes[element + bit / 8] ^= 1 << (bit % 8);
        let proof = HinokiProof::from_bytes(key, &bytes).expect("the proof decodes");
        let capture = key.capture_verifier(&columns, &proof);
        let events = &capture.transcripts.last().expect("the ring switch").events;
        let at_layer = capture.rejected_in() == Some(Stage::RingSwitch)
            && events.len() == layer + 1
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
