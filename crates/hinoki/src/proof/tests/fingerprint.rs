//! Verifier capture, replay, and export checks.

use super::binary_circuit::{Words, valid_words, word_circuit};
use super::*;
use crate::fingerprint::{
    Claims, KEY_FILE_MAGIC, Stage, TranscriptCapture, TranscriptEvent, VerifierCapture, capture,
};

const PROFILE: OpeningProfile<'static> = OpeningProfile {
    ladder: "beep-mask-pallas-compact:6-8",
    row_log: Some(16),
    recursive_k: 3,
    query_grinding: 4,
    final_log: 0,
    fold_raise: 0,
};

const COLUMN: [Fp; 3] = [Fp::ZERO, Fp::ZERO, Fp::from_raw([3, 0, 0, 0])];

fn static_key() -> HinokiKey {
    keygen(
        &StaticCircuit,
        b"test circuit",
        InstanceShape::unbounded([COLUMN.len()]),
        PROFILE,
    )
    .unwrap()
}

fn proved() -> (HinokiKey, HinokiProof) {
    let key = static_key();
    let proof = key
        .prove_circuit_with_binary(&StaticCircuit, &[&COLUMN], &[])
        .unwrap();
    (key, proof)
}

/// The key of a circuit with binary gates whose cells are bound to the arithmetic witness.
/// [`StaticCircuit`] has neither.
fn words_key() -> HinokiKey {
    HinokiKey::from_circuit_with_separated_binary(
        4,
        &Words::default(),
        b"test separated words",
        InstanceShape::unbounded([1]),
        word_circuit(),
        PROFILE,
    )
    .unwrap()
}

fn proved_words() -> (HinokiKey, [Fp; 1], HinokiProof) {
    let key = words_key();
    let (cells, public, inputs) = valid_words();
    let proof = key
        .prove_circuit_with_binary(&cells, &[&public], &inputs)
        .unwrap();
    (key, public, proof)
}

/// Whether the replay refuses this capture once it is changed.
fn refuses(honest: &VerifierCapture, change: &dyn Fn(&mut VerifierCapture)) -> bool {
    let mut capture = honest.clone();
    change(&mut capture);
    std::panic::catch_unwind(|| capture.assert_recomputes()).is_err()
}

/// The five sections of a key file: the inputs of the key digest and of the circuit digest,
/// then the encodings of the Pallas relation, of the binary circuit and of its placement.
/// After them, for each of the last three, the parts that it hashes in chunks of its own.
fn key_file_sections(file: &[u8]) -> ([&[u8]; 5], [Vec<&[u8]>; 3]) {
    fn bytes<'a>(rest: &mut &'a [u8], len: usize) -> &'a [u8] {
        let (head, tail) = rest.split_at(len);
        *rest = tail;
        head
    }
    // A number of eight bytes, and then as many bytes as it says.
    fn number(rest: &mut &[u8]) -> usize {
        u64::from_le_bytes(bytes(rest, 8).try_into().unwrap()) as usize
    }
    fn counted<'a>(rest: &mut &'a [u8]) -> &'a [u8] {
        let len = number(rest);
        bytes(rest, len)
    }
    let mut rest = file.strip_prefix(KEY_FILE_MAGIC).expect("the magic");
    let sections = core::array::from_fn(|_| counted(&mut rest));
    let parts = core::array::from_fn(|_| {
        let count = number(&mut rest);
        (0..count).map(|_| counted(&mut rest)).collect()
    });
    assert!(rest.is_empty());
    (sections, parts)
}

/// What a digest takes for bytes that it hashes in chunks: a 1 and the digest of each chunk
/// of 64 KiB, then a 0 and the length.
fn chunk_digests(bytes: &[u8]) -> Vec<u8> {
    let mut held = Vec::new();
    for chunk in bytes.chunks(1 << 16) {
        held.push(1);
        let digest = blake2s_simd::Params::new()
            .personal(b"HinokiKC")
            .hash(chunk);
        held.extend_from_slice(digest.as_bytes());
    }
    held.push(0);
    held.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    held
}

/// A BLAKE2s digest under one of Hinoki's labels.
fn labeled_digest(label: &str, input: &[u8]) -> [u8; 32] {
    *blake2s_simd::Params::new()
        .personal(b"HinokiS1")
        .to_state()
        .update(&(label.len() as u64).to_le_bytes())
        .update(label.as_bytes())
        .update(input)
        .finalize()
        .as_array()
}

/// The proof with one byte changed so that the verifier rejects it in `stage`. A changed nonce
/// still passes a proof of work now and then, and the run then stops later, so this tries each
/// bit of the byte in turn.
fn rejected(key: &HinokiKey, proof: &HinokiProof, position: usize, stage: Stage) -> HinokiProof {
    (0..8)
        .find_map(|bit| {
            let mut bytes = proof.to_bytes();
            bytes[position] ^= 1 << bit;
            let proof = HinokiProof::from_bytes(key, &bytes)?;
            let capture = key.capture_verifier(&[&COLUMN], &proof);
            (capture.rejected_in() == Some(stage)).then_some(proof)
        })
        .expect("a change that the verifier rejects in this stage")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[test]
fn capture_records_every_hash_of_an_accepting_run() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    assert!(key.verify(instance, &proof));
    let capture = key.capture_verifier(instance, &proof);
    assert!(capture.accepted);
    capture.assert_recomputes();
    assert_eq!(capture.stages, Stage::ALL);
    assert_eq!(capture.rejected_in(), None);
    // The run read the whole proof.
    assert_eq!((capture.unread, capture.truncated), (Some(0), false));

    // A capture is a function of the key, the public inputs and the proof, and it leaves
    // verification as it was.
    assert!(capture == key.capture_verifier(instance, &proof));
    assert!(key.verify(instance, &proof));

    let domains: Vec<_> = capture
        .transcripts
        .iter()
        .map(|transcript| transcript.domain.as_str())
        .collect();
    assert_eq!(
        domains,
        [
            "Halo2 BitZ circuit proof v1",
            "Halo2 BitZ reduction v2",
            "Halo2 BitZ ring switch v2",
            "Halo2 BEEP opening v2",
            "Halo2 BEEP witness binding v2",
        ]
    );
    // The opening checks its proofs of work, and the circuit proof its own.
    let works = |transcript: &TranscriptCapture| {
        transcript
            .events
            .iter()
            .filter(|event| matches!(event, TranscriptEvent::Work { accepted: true, .. }))
            .count()
    };
    assert!(works(&capture.transcripts[3]) > 0);
    assert!(matches!(
        capture.transcripts[0].events[..],
        [.., TranscriptEvent::Sample { len: 32 }]
    ));
    assert!(
        capture.transcripts[0]
            .events
            .iter()
            .any(|event| matches!(event, TranscriptEvent::CircuitWork { accepted: true, .. }))
    );

    // Every stage handed its claim on. This circuit has no binary gates and no separated
    // bindings.
    let claims = &capture.claims;
    assert!(claims.pallas.is_some() && claims.bits.is_some());
    assert!(claims.arithmetic.is_some() && claims.batched.is_some());
    // Without a binary claim, batching leaves the arithmetic claim as it is.
    assert!(claims.batched == claims.arithmetic);
    assert!(claims.binary.is_none() && capture.binding_weights.is_none());
    let packed = claims.packed.as_ref().unwrap();
    let key = key.capture_key();
    // Each term of a sum claim has a weight for each row and for each column of the grid.
    for claim in [&claims.arithmetic, &claims.batched].into_iter().flatten() {
        assert!(!claim.terms.is_empty());
        for term in &claim.terms {
            assert_eq!(term.rows.len(), 1 << key.log_rows);
            assert_eq!(term.columns.len(), 1 << (key.log_bits - key.log_rows));
        }
    }
    assert_eq!(packed.root[..], proof.to_bytes()[..32]);
    assert_eq!(packed.weights.len(), key.data_words);
    assert!(key.data_words <= key.packed_words && key.packed_words.is_power_of_two());
    // The two reductions absorb the tag of compact proofs of work exactly if the key has them.
    let tag = b"compact opening work v1";
    for reduction in &capture.transcripts[1..3] {
        let tagged = reduction
            .stream
            .windows(tag.len())
            .any(|bytes| bytes == tag);
        assert_eq!(tagged, key.compact_work);
    }
    assert_eq!(claims.levels[0].root, packed.root);
    // BEEP starts with the context that the ring switch sampled last.
    let ring_switch = &capture.transcripts[2];
    assert!(matches!(
        ring_switch.events[..],
        [.., TranscriptEvent::Sample { len: 32 }]
    ));
    assert_eq!(
        ring_switch.stream[ring_switch.stream.len() - 32..],
        packed.context
    );
}

#[test]
fn capture_of_a_rejected_run_ends_at_the_failed_check() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let honest = key.capture_verifier(instance, &proof);

    let tampered = rejected(
        &key,
        &proof,
        proof.stage_offset(&key, Stage::CircuitWork).unwrap(),
        Stage::CircuitWork,
    );
    let capture = key.capture_verifier(instance, &tampered);
    assert!(!capture.accepted);
    capture.assert_recomputes();
    assert_eq!(capture.rejected_in(), Some(Stage::CircuitWork));
    assert_eq!(capture.transcripts.len(), 1);
    assert!(matches!(
        capture.transcripts[0].events[..],
        [
            ..,
            TranscriptEvent::CircuitWork {
                accepted: false,
                ..
            }
        ]
    ));
    assert!(capture.openings.is_empty());
    assert_eq!(capture.claims, Claims::default());

    // The proof ends with the salts of the rows opened at the last level.
    let last = proof.to_bytes().len() - 1;
    let tampered = rejected(&key, &proof, last, Stage::Opening);
    let capture = key.capture_verifier(instance, &tampered);
    assert!(!capture.accepted);
    capture.assert_recomputes();
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert_eq!(capture.openings.len(), honest.openings.len());
    assert!(!capture.openings.last().unwrap().accepted);
    // The terminal tree's salts are read by the Merkle check after the last transcript event.
    assert_eq!(capture.transcripts, honest.transcripts);
    assert_eq!(capture.claims, honest.claims);
    assert_ne!(
        capture.openings.last().unwrap().salts,
        honest.openings.last().unwrap().salts
    );

    // Public inputs of a shape that the key does not take are refused before any hashing.
    assert!(!key.accepts_instance(&[]));
    let refused = key.capture_verifier(&[], &proof);
    refused.assert_recomputes();
    assert_eq!(refused.rejected_in(), Some(Stage::Instance));
    assert!(refused.transcripts.is_empty() && refused.claims == Claims::default());
}

/// Each stage starts reading its part of the proof at its offset, so a change there stops the
/// run in that stage: the stages before it see the bytes that they accepted, and the stage
/// that reads the change rejects it, at once or at a later check of its own.
#[test]
fn a_change_at_the_offset_of_a_stage_stops_the_run_there() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let honest = key.capture_verifier(instance, &proof);
    assert_eq!(proof.stage_offset(&key, Stage::Instance), None);
    assert_eq!(
        proof.stage_offset(&key, Stage::CircuitWork),
        Some(proof.root.0.len() + proof.binding.values.len())
    );
    let offsets: Vec<_> = Stage::ALL[1..]
        .iter()
        .map(|&stage| proof.stage_offset(&key, stage).unwrap())
        .collect();
    assert!(offsets.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(
        offsets
            .iter()
            .all(|&offset| offset < proof.to_bytes().len())
    );
    for (&stage, offset) in Stage::ALL[1..].iter().zip(offsets) {
        let capture = key.capture_verifier(instance, &rejected(&key, &proof, offset, stage));
        capture.assert_recomputes();
        // The run is the honest one before the stage: the claims that the stages before it
        // handed on are the honest ones, and the stage itself hands none on.
        let entered = capture.stages.len();
        assert_eq!(capture.stages, Stage::ALL[..entered]);
        let (claims, expected) = (&capture.claims, &honest.claims);
        assert!(
            claims.pallas
                == expected
                    .pallas
                    .clone()
                    .filter(|_| stage > Stage::PallasReduction)
        );
        assert!(claims.bits == expected.bits.clone().filter(|_| stage > Stage::BitSumcheck));
        assert!(
            claims.arithmetic
                == expected
                    .arithmetic
                    .clone()
                    .filter(|_| stage > Stage::Fp64Reduction)
        );
        assert!(
            claims.packed
                == expected
                    .packed
                    .clone()
                    .filter(|_| stage > Stage::RingSwitch)
        );
    }
}

/// The offset just past BEEP's final message in a proof whose run reached it. After the final
/// message, the proof holds the last level's query nonce, its opened rows without the lane that
/// the final message determines, their siblings and their salts.
fn final_message_end(capture: &VerifierCapture, proof: &[u8]) -> usize {
    let last = capture.openings.last().expect("a Merkle check");
    let rows = last.positions.len();
    proof.len()
        - 8
        - rows * (last.width - 1) * 16
        - last.siblings.len() * 32
        - last.salts.len() * 32
}

/// A run can also fail at an equation. At its last level BEEP checks that the inner product of
/// its weights with the final message is its running claim, before any later hash check, so a
/// changed final message fails that equation.
#[test]
fn capture_of_a_run_rejected_by_an_equation() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let honest = key.capture_verifier(instance, &proof);
    let mut bytes = proof.to_bytes();
    let end = final_message_end(&honest, &bytes);
    bytes[end - 16] ^= 1;
    let tampered = HinokiProof::from_bytes(&key, &bytes).unwrap();
    let capture = key.capture_verifier(instance, &tampered);
    capture.assert_recomputes();
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    // Every hash check passed: every proof of work, and the Merkle checks of the levels
    // before the last.
    assert!(capture.transcripts.iter().all(|transcript| !matches!(
        transcript.events.last(),
        Some(TranscriptEvent::Work {
            accepted: false,
            ..
        }) | Some(TranscriptEvent::CircuitWork {
            accepted: false,
            ..
        })
    )));
    assert!(capture.openings.iter().all(|opening| opening.accepted));
    assert_eq!(capture.openings.len() + 1, honest.openings.len());
    assert!(capture.claims.levels.len() + 1 == honest.claims.levels.len());
}

/// A proof can also hold more than the verifier reads. The decoder allows an opening the
/// longest Merkle paths, and only the run knows the paths that its queries take. So an opening
/// with one more digest decodes, and the verifier rejects it for the bytes left over, after
/// every check has passed. The capture is then the accepted one but for its verdict.
#[test]
fn capture_of_a_run_rejected_for_bytes_left_over() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let honest = key.capture_verifier(instance, &proof);
    assert!(honest.accepted);
    let mut padded = proof;
    padded.opening.opening.extend_from_slice(&[0; 32]);
    let padded = HinokiProof::from_bytes(&key, &padded.to_bytes())
        .expect("the decoder allows one more digest");
    assert!(!key.verify(instance, &padded));
    let capture = key.capture_verifier(instance, &padded);
    capture.assert_recomputes();
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert!(capture.openings.iter().all(|opening| opening.accepted));
    // The capture counts the digest that no check read, and nothing else tells the two
    // runs apart.
    assert_eq!((capture.unread, honest.unread), (Some(32), Some(0)));
    assert!(
        VerifierCapture {
            accepted: true,
            unread: Some(0),
            ..capture
        } == honest
    );
}

/// A proof can also hold less than the verifier reads: the decoder allows an opening the
/// shortest Merkle paths too. The run then stops where the proof ends, with every check
/// before that passed, and the capture says so.
#[test]
fn capture_of_a_run_that_the_end_of_the_proof_stops() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let honest = key.capture_verifier(instance, &proof);
    let mut short = proof;
    let len = short.opening.opening.len();
    short.opening.opening.truncate(len - 32);
    let short = HinokiProof::from_bytes(&key, &short.to_bytes())
        .expect("the decoder allows one digest fewer");
    assert!(!key.verify(instance, &short));
    let capture = key.capture_verifier(instance, &short);
    capture.assert_recomputes();
    assert_eq!(capture.rejected_in(), Some(Stage::Opening));
    assert_eq!((capture.unread, capture.truncated), (None, true));
    // The run is the accepted one up to the read that the proof no longer has.
    assert!(capture.transcripts == honest.transcripts && capture.claims == honest.claims);
    assert_eq!(
        capture.openings,
        honest.openings[..honest.openings.len() - 1]
    );
}

/// A capture records its own run alone, also on a worker of a thread pool, which takes the
/// pool's other tasks while it waits for its own. Here those are other captures and plain
/// verifications of the same proof.
#[cfg(feature = "multicore")]
#[test]
fn captures_on_a_thread_pool_record_their_own_run() {
    use maybe_rayon::prelude::*;

    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let alone = key.capture_verifier(instance, &proof);
    let pool = maybe_rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .unwrap();
    let captures: Vec<_> = pool.install(|| {
        (0..48)
            .into_par_iter()
            .map(|task| {
                if task % 2 == 0 {
                    Some(key.capture_verifier(instance, &proof))
                } else {
                    assert!(key.verify(instance, &proof));
                    None
                }
            })
            .collect()
    });
    assert_eq!(captures.iter().flatten().count(), 24);
    assert!(captures.iter().flatten().all(|capture| *capture == alone));
}

/// Replay checks the recorded hash inputs, outputs, and decisions.
#[test]
fn recomputation_notices_a_changed_capture() {
    let (key, proof) = proved();
    let honest = key.capture_verifier(&[&COLUMN], &proof);
    honest.assert_recomputes();
    let refuses = |change: &dyn Fn(&mut VerifierCapture)| refuses(&honest, change);
    // An absorbed byte, a sampled byte, and a byte of a frame.
    assert!(refuses(&|capture| capture.transcripts[0].stream[9] ^= 1));
    assert!(refuses(&|capture| *capture.transcripts[0]
        .stream
        .last_mut()
        .unwrap() ^= 1));
    assert!(refuses(&|capture| capture.transcripts[0].stream[0] ^= 1));
    // A missing event, and a missing tail of the stream.
    assert!(refuses(&|capture| capture.transcripts[1]
        .events
        .truncate(3)));
    assert!(refuses(&|capture| capture.transcripts[1]
        .stream
        .truncate(100)));
    // The hash, the input and the decision of a proof of work.
    let work = |capture: &mut VerifierCapture, change: &dyn Fn(&mut TranscriptEvent)| {
        let events = capture.transcripts.iter_mut().flat_map(|t| &mut t.events);
        let mut works = events.filter(|event| matches!(event, TranscriptEvent::Work { .. }));
        change(works.next().expect("a proof of work"));
    };
    assert!(refuses(&|capture| work(capture, &|event| {
        if let TranscriptEvent::Work { hash, .. } = event {
            hash[31] ^= 1;
        }
    })));
    assert!(refuses(&|capture| work(capture, &|event| {
        if let TranscriptEvent::Work { nonce, .. } = event {
            *nonce ^= 1;
        }
    })));
    assert!(refuses(&|capture| work(capture, &|event| {
        if let TranscriptEvent::Work { accepted, .. } = event {
            *accepted = false;
        }
    })));
    // The same of a proof of work of the circuit proof.
    let circuit_work = |capture: &mut VerifierCapture, change: &dyn Fn(&mut TranscriptEvent)| {
        let events = capture.transcripts[0].events.iter_mut();
        let mut works = events.filter(|event| matches!(event, TranscriptEvent::CircuitWork { .. }));
        change(works.next().expect("a proof of work of the circuit proof"));
    };
    assert!(refuses(&|capture| circuit_work(capture, &|event| {
        if let TranscriptEvent::CircuitWork { hash, .. } = event {
            hash[31] ^= 1;
        }
    })));
    assert!(refuses(&|capture| circuit_work(capture, &|event| {
        if let TranscriptEvent::CircuitWork { nonce, .. } = event {
            *nonce ^= 1;
        }
    })));
    assert!(refuses(&|capture| circuit_work(capture, &|event| {
        if let TranscriptEvent::CircuitWork { accepted, .. } = event {
            *accepted = false;
        }
    })));
    // A row, a salt, a node and the decision of a Merkle check.
    assert!(refuses(&|capture| capture.openings[0].rows[0][0] ^= 1));
    assert!(refuses(&|capture| capture
        .openings
        .last_mut()
        .unwrap()
        .salts[0][0] ^= 1));
    assert!(refuses(
        &|capture| capture.openings[0].node_hashes[0].left[0] ^= 1
    ));
    assert!(refuses(&|capture| capture.openings[0].accepted = false));
    // A Merkle check whose hashes each recompute, but which is not the walk from the rows at
    // their positions: two rows exchanged, two nodes out of order, a digest of the proof
    // missing, and a position moved.
    assert!(refuses(&|capture| {
        let opening = &mut capture.openings[0];
        for i in 0..opening.width {
            opening.rows.swap(i, opening.width + i);
        }
        opening.leaf_hashes.swap(0, 1);
    }));
    assert!(refuses(&|capture| capture.openings[0]
        .node_hashes
        .swap(0, 1)));
    assert!(refuses(&|capture| {
        capture.openings[0].siblings.pop();
    }));
    assert!(refuses(&|capture| {
        let opening = &mut capture.openings[0];
        let last = opening.positions.len() - 1;
        opening.positions[last] ^= 1;
        capture.claims.levels[0].positions[last] ^= 1;
    }));
    // A level that does not match its Merkle check.
    assert!(refuses(&|capture| capture.claims.levels[0].root[0] ^= 1));
    assert!(refuses(
        &|capture| capture.claims.levels[0].positions[0] ^= 1
    ));
    // Stages out of order, a stage missing from an accepted run, and a claim of a stage that
    // the run went on from.
    assert!(refuses(&|capture| capture.stages.swap(1, 2)));
    assert!(refuses(&|capture| {
        capture.stages.pop();
    }));
    assert!(refuses(&|capture| capture.claims.pallas = None));
    // An evaluation of the arithmetic claim that is not the evaluation of its tables.
    assert!(refuses(&|capture| {
        capture.claims.arithmetic.as_mut().unwrap().evaluation[0] ^= 1
    }));
    // A batched claim that is not the arithmetic one, in a run without a binary claim.
    assert!(refuses(&|capture| {
        capture.claims.batched.as_mut().unwrap().target[0] ^= 1
    }));
    // A packed claim that is not the one in the transcripts: its root, its context, its
    // target and one of its weights.
    let packed = |capture: &mut VerifierCapture| capture.claims.packed.take().unwrap();
    assert!(refuses(&|capture| {
        let mut packed = packed(capture);
        packed.root[0] ^= 1;
        capture.claims.packed = Some(packed);
    }));
    assert!(refuses(&|capture| {
        let mut packed = packed(capture);
        packed.context[0] ^= 1;
        capture.claims.packed = Some(packed);
    }));
    assert!(refuses(&|capture| {
        let mut packed = packed(capture);
        packed.target[0] ^= 1;
        capture.claims.packed = Some(packed);
    }));
    assert!(refuses(&|capture| {
        let mut packed = packed(capture);
        packed.weights.last_mut().unwrap()[0] ^= 1;
        capture.claims.packed = Some(packed);
    }));
    assert!(refuses(&|capture| {
        let mut packed = packed(capture);
        packed.weights.pop();
        capture.claims.packed = Some(packed);
    }));
    // A challenge of a fold that the opening transcript did not sample, at the first level
    // and at the last.
    assert!(refuses(
        &|capture| capture.claims.levels[0].fold_point[0][0] ^= 1
    ));
    assert!(refuses(&|capture| {
        let level = capture.claims.levels.last_mut().unwrap();
        level.fold_point.last_mut().unwrap()[0] ^= 1;
    }));
    // An accepted run that left a byte unread, one that did not count them, and one that
    // the end of the proof stopped.
    assert!(refuses(&|capture| capture.unread = Some(1)));
    assert!(refuses(&|capture| capture.unread = None));
    assert!(refuses(&|capture| capture.truncated = true));
    // A stream of binding weights in a run whose ring switch sampled no seed for one.
    assert!(refuses(&|capture| {
        capture.binding_weights = Some(crate::fingerprint::ExpansionCapture {
            seed: [0; 32],
            output: Vec::new(),
        })
    }));
    // A transcript that the verifier already has, and one that it does not have.
    assert!(refuses(&|capture| {
        let again = capture.transcripts[1].clone();
        capture.transcripts.push(again);
    }));
    assert!(refuses(&|capture| capture.transcripts.push(
        TranscriptCapture {
            domain: "Halo2 BitZ some other transcript v1".into(),
            stream: Vec::new(),
            events: Vec::new(),
        }
    )));
}

/// The key file holds what the key's two digests hash, so a model can check a key that it loads
/// against the digests in a fixture.
#[test]
fn key_file_holds_the_inputs_of_both_digests() {
    let (key, _) = proved();
    let file = key.export_key();
    assert!(file == key.export_key());
    let ([key_input, circuit_input, fields, binary, placement], parts) = key_file_sections(&file);
    assert!(!fields.is_empty(), "the field section is present");
    assert!(binary.is_empty() && placement.is_empty());
    // This circuit has no binary gates, and the Pallas relation hashes no part of itself in
    // chunks of its own.
    assert!(parts.iter().all(Vec::is_empty));
    assert_eq!(
        labeled_digest("zcash/halo2-hinoki/key/v3", key_input),
        key.key_digest()
    );
    assert_eq!(
        labeled_digest("zcash/halo2-bitz/native-pallas-key/v1", circuit_input),
        key.circuit_digest()
    );
}

/// The circuit digest takes each long section of a relation as the digests of its chunks. So
/// the last three sections of a key file are checked against the second, which holds for
/// each of them a 1 and the digest of each chunk of 64 KiB, then a 0 and the section's
/// length. The binary circuit and its placement hash parts of themselves the same way, and
/// the file ends with those parts, which are checked against their sections. This key has
/// all of it: its circuit has binary gates and a placement for them.
#[test]
fn key_file_sections_are_those_that_the_circuit_input_holds() {
    let key = words_key();
    let file = key.export_key();
    assert!(file == key.export_key());
    let ([key_input, circuit_input, fields, binary, placement], parts) = key_file_sections(&file);
    assert_eq!(
        labeled_digest("zcash/halo2-hinoki/key/v3", key_input),
        key.key_digest()
    );
    assert_eq!(
        labeled_digest("zcash/halo2-bitz/native-pallas-key/v1", circuit_input),
        key.circuit_digest()
    );
    // The key digest takes the circuit digest, so the file is the key's from its head down.
    let circuit_digest = key.circuit_digest();
    assert!(
        key_input
            .windows(circuit_digest.len())
            .any(|bytes| bytes == circuit_digest)
    );
    // Where `held` is in `bytes`, from `from` on.
    let place = |bytes: &[u8], held: &[u8], from: usize| {
        let places = bytes[from..].windows(held.len());
        places
            .clone()
            .position(|window| window == held)
            .map(|at| from + at + held.len())
    };
    for section in [fields, binary, placement] {
        assert!(!section.is_empty());
        assert!(
            place(circuit_input, &chunk_digests(section), 0).is_some(),
            "the circuit input holds the digests of a section's chunks"
        );
    }
    // The gates of the binary circuit and the addresses of its slots are parts, and each
    // section holds the digests of its parts in their order.
    let [of_fields, of_binary, of_placement] = &parts;
    assert!(of_fields.is_empty() && !of_binary.is_empty() && !of_placement.is_empty());
    for (section, parts) in [(binary, of_binary), (placement, of_placement)] {
        let mut from = 0;
        for part in parts {
            assert!(!part.is_empty());
            from = place(section, &chunk_digests(part), from)
                .expect("a section holds the digests of a part's chunks");
        }
    }
    // A part with another byte is not the one that its section holds the digests of.
    let mut changed = of_binary[0].to_vec();
    changed[0] ^= 1;
    assert!(place(binary, &chunk_digests(&changed), 0).is_none());
}

/// The captures above are of a circuit without binary gates. This one has them, with cells
/// bound to the arithmetic witness. The run then has a binary claim, which batching adds to
/// the arithmetic one, and the stream of the binding weights.
#[test]
fn capture_of_a_circuit_with_binary_gates() {
    let (key, public, proof) = proved_words();
    let instance: &[&[Fp]] = &[&public];
    assert!(key.verify(instance, &proof));
    let honest = key.capture_verifier(instance, &proof);
    assert!(honest.accepted);
    honest.assert_recomputes();
    assert!(honest == key.capture_verifier(instance, &proof));
    let claims = &honest.claims;
    let (arithmetic, batched) = (claims.arithmetic.as_ref(), claims.batched.as_ref());
    assert!(claims.binary.is_some());
    assert!(batched != arithmetic && batched.unwrap().target != arithmetic.unwrap().target);
    let weights = honest
        .binding_weights
        .as_ref()
        .expect("the binding weights");
    assert!(!weights.output.is_empty());

    // The fixture carries the seed of the stream, its length and its start.
    let bytes = proof.to_bytes();
    let namespace = "PQZcash.Hinoki.Fixtures.Test";
    let fixture = key.dump_hinoki_lean_fixture_honest(namespace, "words", instance, &bytes);
    assert!(fixture.contains(&format!(
        "  bindingWeights := some {{ seed := \"{}\", length := {}, start := \"{}",
        hex(&weights.seed),
        weights.output.len(),
        hex(&weights.output[..16])
    )));

    let refuses = |change: &dyn Fn(&mut VerifierCapture)| refuses(&honest, change);
    let weights = |capture: &mut VerifierCapture| capture.binding_weights.take().unwrap();
    // A byte of the stream, its seed, a weight cut short, and a run without the stream.
    assert!(refuses(&|capture| {
        let mut weights = weights(capture);
        weights.output[0] ^= 1;
        capture.binding_weights = Some(weights);
    }));
    assert!(refuses(&|capture| {
        let mut weights = weights(capture);
        weights.seed[0] ^= 1;
        capture.binding_weights = Some(weights);
    }));
    assert!(refuses(&|capture| {
        let mut weights = weights(capture);
        weights.output.pop();
        capture.binding_weights = Some(weights);
    }));
    assert!(refuses(&|capture| capture.binding_weights = None));
    // A batched claim that is not the arithmetic one plus the binary one times the
    // challenge: in its target, its evaluation and a weight of a mask. Then a binary claim
    // with another target, and a run without one.
    assert!(refuses(&|capture| {
        capture.claims.batched.as_mut().unwrap().target[0] ^= 1
    }));
    assert!(refuses(&|capture| {
        capture.claims.batched.as_mut().unwrap().evaluation[0] ^= 1
    }));
    assert!(refuses(&|capture| {
        let batched = capture.claims.batched.as_mut().unwrap();
        batched.mask_weights.last_mut().unwrap()[0] ^= 1;
    }));
    assert!(refuses(&|capture| {
        capture.claims.binary.as_mut().unwrap().target[0] ^= 1
    }));
    assert!(refuses(&|capture| {
        capture.claims.binary.as_mut().unwrap().evaluation[0] ^= 1
    }));
    assert!(refuses(&|capture| capture.claims.binary = None));
}

/// A verifier holds the key with its witness program released. Verification reads nothing
/// of what that releases, so the two keys record the same run, of a proof that they accept
/// and of one that they reject.
#[test]
fn the_verification_only_key_records_the_same_run() {
    let (key, proof) = proved();
    let verifier = static_key().into_verifier();
    assert_eq!(verifier.key_digest(), key.key_digest());
    let instance: &[&[Fp]] = &[&COLUMN];
    let last = proof.to_bytes().len() - 1;
    let tampered = rejected(&key, &proof, last, Stage::Opening);
    for proof in [&proof, &tampered] {
        let capture = verifier.capture_verifier(instance, proof);
        assert_eq!(capture.accepted, verifier.verify(instance, proof));
        assert!(capture == key.capture_verifier(instance, proof));
    }

    let (key, public, proof) = proved_words();
    let verifier = words_key().into_verifier();
    let capture = verifier.capture_verifier(&[&public], &proof);
    assert!(capture.accepted && capture == key.capture_verifier(&[&public], &proof));
}

#[test]
fn a_panic_in_the_verifier_ends_the_session() {
    let panicked = std::panic::catch_unwind(|| capture::record(|| panic!("in the verifier")));
    assert!(panicked.is_err());
    // A new session starts, so the one that panicked is gone.
    assert!(capture::record(|| true).accepted);
}

#[test]
#[should_panic(expected = "already recording")]
fn captures_do_not_nest() {
    capture::record(|| capture::record(|| true).accepted);
}

#[test]
fn lean_fixture_is_deterministic_and_proves_its_mode() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let bytes = proof.to_bytes();
    let namespace = "PQZcash.Hinoki.Fixtures.Test";
    let fixture = key.dump_hinoki_lean_fixture_honest(namespace, "static", instance, &bytes);
    assert!(fixture == key.dump_hinoki_lean_fixture_honest(namespace, "static", instance, &bytes));
    assert!(fixture.starts_with(
        "-- Auto-generated by halo2 `dump_hinoki_lean_fixture_honest`. Do not edit by hand.\n\
         -- Hinoki S1 uses BLAKE2s and BLAKE2Xs.\n\
         import PQZcash.Hinoki.Capture\n\nnamespace PQZcash.Hinoki.Fixtures.Test\n"
    ));
    assert!(fixture.ends_with(
        "theorem capture_accepted : capture.accepted = true := rfl\n\n\
         end PQZcash.Hinoki.Fixtures.Test\n"
    ));
    // The fixture names the stages, and the point at which it evaluates the claims' tables.
    assert!(fixture.contains(
        "  stages := [.publicInputs, .circuitWork, .pallasReduction, .bitSumcheck, \
         .fp64Reduction, .ringSwitch, .opening]\n"
    ));
    // The point has a coordinate for each bit of an address in the witness grid, and each sum
    // claim carries the evaluation of its weights there.
    let coordinates = key.capture_key().log_bits;
    let point: Vec<u8> = crate::fingerprint::fixture_point(coordinates)
        .iter()
        .flat_map(|x| x.to_bytes())
        .collect();
    assert!(fixture.contains(&format!("  tablePoint := \"{}\"\n", hex(&point))));
    let arithmetic = key.capture_verifier(instance, &proof).claims.arithmetic;
    assert!(fixture.contains(&format!(
        "      evaluation := \"{}\"\n",
        hex(&arithmetic.unwrap().evaluation)
    )));
    assert!(fixture.contains(&format!(
        ", compactWork := {}, foldRaise := 0 }}\n",
        key.capture_key().compact_work
    )));
    // The run read the whole proof, and the fixture says so after the claims.
    assert!(fixture.contains("\n  unread := some 0\n  truncated := false\n\n"));
    // The fixture carries the proof, the public inputs and every byte that was hashed.
    assert!(fixture.contains(&format!("  proof := \"{}\"\n", hex(&bytes))));
    let column: Vec<u8> = COLUMN.iter().flat_map(|value| value.to_repr()).collect();
    assert!(fixture.contains(&format!("  publicInputs := [\"{}\"]\n", hex(&column))));
    let capture = key.capture_verifier(instance, &proof);
    for transcript in &capture.transcripts {
        assert!(fixture.contains(&format!("stream := \"{}\"", hex(&transcript.stream))));
    }
    assert!(fixture.is_ascii());

    let tampered = rejected(
        &key,
        &proof,
        proof.stage_offset(&key, Stage::CircuitWork).unwrap(),
        Stage::CircuitWork,
    )
    .to_bytes();
    let fixture = key.dump_hinoki_lean_fixture_rejected(namespace, "static", instance, &tampered);
    assert!(fixture.starts_with(
        "-- Auto-generated by halo2 `dump_hinoki_lean_fixture_rejected`. Do not edit by hand.\n"
    ));
    assert!(fixture.contains("theorem capture_rejected : capture.accepted = false := rfl\n"));
    assert!(fixture.contains("  accepted := false\n"));
}

/// Run an export that must fail fast, and return its panic message.
fn refusal(export: impl FnOnce() -> String) -> String {
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(export))
        .expect_err("the export must be refused");
    match panic.downcast::<String>() {
        Ok(message) => *message,
        Err(panic) => panic.downcast::<&str>().unwrap().to_string(),
    }
}

#[test]
fn lean_exporters_fail_fast() {
    let (key, proof) = proved();
    let instance: &[&[Fp]] = &[&COLUMN];
    let bytes = proof.to_bytes();
    let tampered = rejected(
        &key,
        &proof,
        proof.stage_offset(&key, Stage::CircuitWork).unwrap(),
        Stage::CircuitWork,
    )
    .to_bytes();
    let namespace = "PQZcash.Hinoki.Fixtures.Test";

    // Each exporter refuses a run of the other kind, so a fixture cannot claim the wrong mode.
    let message =
        refusal(|| key.dump_hinoki_lean_fixture_honest(namespace, "static", instance, &tampered));
    assert!(message.contains("needs a proof that the verifier accepts"));
    let message =
        refusal(|| key.dump_hinoki_lean_fixture_rejected(namespace, "static", instance, &bytes));
    assert!(message.contains("needs a proof that the verifier rejects"));

    // A proof that does not decode never reaches the verifier.
    let message = refusal(|| {
        key.dump_hinoki_lean_fixture_rejected(namespace, "static", instance, &bytes[1..])
    });
    assert!(message.contains("must decode"));

    // Names that would not give a Lean file that compiles.
    for bad in ["", "PQZcash..Test", "PQZcash.1", "A\nend A"] {
        let message =
            refusal(|| key.dump_hinoki_lean_fixture_honest(bad, "static", instance, &bytes));
        assert!(message.contains("lean_namespace"), "{bad:?}");
    }
    for bad in ["", "a b", "a\"b"] {
        let message =
            refusal(|| key.dump_hinoki_lean_fixture_honest(namespace, bad, instance, &bytes));
        assert!(message.contains("circuit_id"), "{bad:?}");
    }

    // A refused export leaves no session behind.
    assert!(key.capture_verifier(instance, &proof).accepted);
}
