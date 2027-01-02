//! Replay the recorded BLAKE2s and BLAKE2Xs operations with `blake2s_simd`.

use blake2s_simd::{Params, State};

use super::{
    OpeningCapture, Stage, SumClaim, SumTerm, TranscriptCapture, TranscriptEvent, VerifierCapture,
    fixture_point,
};
use crate::binary_field::{F128, dot, equality_table};

/// The domain of the ring switch's transcript.
const RING_SWITCH_DOMAIN: &str = "Halo2 BitZ ring switch v2";
/// The domain of the transcript of BEEP's opening.
const OPENING_DOMAIN: &str = "Halo2 BEEP opening v2";
/// What the ring switch absorbs before it samples the seed of the binding weights.
const BINDINGS_LABEL: &[u8] = b"Halo2 BitZ binary cell bindings v1";

/// Start a labeled digest using the Common fixture's S1 framing.
pub(super) fn domain(label: &str) -> State {
    let mut state = Params::new().personal(b"HinokiS1").to_state();
    state.update(&(label.len() as u64).to_le_bytes());
    state.update(label.as_bytes());
    state
}

/// Expand the unknown-length BLAKE2Xs output one block at a time.
fn expand(key: &[u8], message: &[u8], len: usize) -> Vec<u8> {
    const UNKNOWN_LENGTH_OFFSET: u64 = (u16::MAX as u64) << 32;
    const BLOCK: usize = blake2s_simd::OUTBYTES;
    let root = Params::new()
        .key(key)
        .node_offset(UNKNOWN_LENGTH_OFFSET)
        .hash(message);
    let mut output = vec![0; len];
    for (index, chunk) in output.chunks_mut(BLOCK).enumerate() {
        let block = Params::new()
            .fanout(0)
            .max_depth(0)
            .max_leaf_length(BLOCK as u32)
            .node_offset(UNKNOWN_LENGTH_OFFSET | index as u64)
            .inner_hash_length(BLOCK)
            .hash(root.as_bytes());
        chunk.copy_from_slice(&block.as_bytes()[..chunk.len()]);
    }
    output
}

fn take<'a>(rest: &mut &'a [u8], len: usize) -> &'a [u8] {
    let (head, tail) = rest
        .split_at_checked(len)
        .expect("the events account for the whole stream");
    *rest = tail;
    head
}

/// Hash the frame of a message of `len` bytes or of a sample of `len` bytes: a tag, and the
/// length in 8 bytes.
fn frame(hasher: &mut State, rest: &mut &[u8], tag: u8, len: usize) {
    let frame = take(rest, 9);
    assert_eq!(frame[0], tag, "the tag of a frame");
    assert_eq!(
        frame[1..],
        (len as u64).to_le_bytes(),
        "the length of a frame"
    );
    hasher.update(frame);
}

/// Sample `len` bytes: the hasher gives the next bytes of the stream, and takes them back.
fn sample<'a>(hasher: &mut State, rest: &mut &'a [u8], len: usize) -> &'a [u8] {
    frame(hasher, rest, 1, len);
    let expected = expand(&[], hasher.finalize().as_bytes(), len);
    let sampled = take(rest, len);
    assert_eq!(sampled, expected, "sampled bytes");
    hasher.update(sampled);
    sampled
}

/// Absorb a message of `len` bytes, and return it.
fn absorb<'a>(hasher: &mut State, rest: &mut &'a [u8], len: usize) -> &'a [u8] {
    frame(hasher, rest, 0, len);
    let message = take(rest, len);
    hasher.update(message);
    message
}

impl TranscriptCapture {
    /// Recompute the transcript from its stream and its events: every sample, every
    /// proof-of-work hash and every decision.
    fn assert_recomputes(&self) {
        let mut hasher = domain(&self.domain);
        let mut rest = &self.stream[..];
        let mut events = self.events.iter().peekable();
        while let Some(event) = events.next() {
            let (accepted, nonce) = match event {
                &TranscriptEvent::Absorb { len } => {
                    absorb(&mut hasher, &mut rest, len);
                    continue;
                }
                &TranscriptEvent::Sample { len } => {
                    sample(&mut hasher, &mut rest, len);
                    continue;
                }
                TranscriptEvent::Work {
                    bits,
                    nonce,
                    input,
                    hash,
                    accepted,
                } => {
                    let digest = hasher.finalize();
                    let expected =
                        [digest.as_bytes(), &bits.to_le_bytes(), &nonce.to_le_bytes()].concat();
                    assert_eq!(input, &expected, "the input of a proof of work");
                    let work = domain("Halo2 BitZ opening proof of work v1")
                        .update(input)
                        .finalize();
                    assert_eq!(hash, work.as_array(), "the hash of a proof of work");
                    let zeros = u64::from_le_bytes(hash[..8].try_into().unwrap()).leading_zeros();
                    assert_eq!(*accepted, zeros >= *bits, "the decision of a proof of work");
                    (*accepted, *nonce)
                }
                TranscriptEvent::CircuitWork {
                    nonce,
                    input,
                    hash,
                    accepted,
                } => {
                    let seed = sample(&mut hasher, &mut rest, 32);
                    let expected = [seed, &nonce.to_le_bytes()].concat();
                    assert_eq!(input, &expected, "the input of a proof of work");
                    let work = domain("zcash/halo2-blake2s-bitz/work/v1")
                        .update(input)
                        .finalize();
                    assert_eq!(hash, work.as_array(), "the hash of a proof of work");
                    let zeros = u32::from_le_bytes(hash[..4].try_into().unwrap()).leading_zeros();
                    assert_eq!(*accepted, zeros >= 10, "the decision of a proof of work");
                    (*accepted, *nonce)
                }
            };
            if accepted {
                // An accepted check absorbs its nonce. Nothing after it in the transcript need
                // depend on those bytes, so they are compared here.
                assert_eq!(
                    absorb(&mut hasher, &mut rest, 8),
                    nonce.to_le_bytes(),
                    "the nonce that a proof of work absorbs"
                );
            } else {
                assert!(
                    events.peek().is_none(),
                    "a rejected proof of work ends its transcript"
                );
            }
        }
        assert!(rest.is_empty(), "the events account for the whole stream");
    }
}

/// One call on a transcript, with the bytes of a message or of a sample.
#[derive(Clone, Copy)]
enum Part<'a> {
    Absorb(&'a [u8]),
    Sample(&'a [u8]),
    /// A proof-of-work check. What it fed to the transcript is no part of a claim.
    Work,
}

impl TranscriptCapture {
    /// The calls of a transcript that [`Self::assert_recomputes`] accepts, in order.
    fn parts(&self) -> Vec<Part<'_>> {
        let mut rest = &self.stream[..];
        // A message or a sample follows its frame of nine bytes.
        let mut framed = |len: usize| {
            take(&mut rest, 9);
            take(&mut rest, len)
        };
        let parts = self.events.iter().map(|event| match *event {
            TranscriptEvent::Absorb { len } => Part::Absorb(framed(len)),
            TranscriptEvent::Sample { len } => Part::Sample(framed(len)),
            TranscriptEvent::Work { accepted, .. } => {
                if accepted {
                    framed(8);
                }
                Part::Work
            }
            TranscriptEvent::CircuitWork { accepted, .. } => {
                framed(32);
                if accepted {
                    framed(8);
                }
                Part::Work
            }
        });
        parts.collect()
    }
}

/// The claim that batching makes of the arithmetic claim and the binary one: the first plus
/// `beta` times the second, in the target, in the weights and in the weights of the masks.
fn batch(arithmetic: &SumClaim, binary: &SumClaim, beta: F128) -> SumClaim {
    let field = F128::from_bytes;
    let sum = |a: [u8; 16], b: [u8; 16]| (field(a) + beta * field(b)).to_bytes();
    let zero = F128::ZERO.to_bytes();
    let mask = |weights: &[[u8; 16]], i: usize| weights.get(i).copied().unwrap_or(zero);
    let masks = arithmetic.mask_weights.len().max(binary.mask_weights.len());
    let scaled = binary.terms.iter().map(|term| SumTerm {
        rows: term.rows.clone(),
        columns: (term.columns.iter())
            .map(|&column| (beta * field(column)).to_bytes())
            .collect(),
    });
    SumClaim {
        target: sum(arithmetic.target, binary.target),
        terms: arithmetic.terms.iter().cloned().chain(scaled).collect(),
        evaluation: sum(arithmetic.evaluation, binary.evaluation),
        mask_weights: (0..masks)
            .map(|i| {
                sum(
                    mask(&arithmetic.mask_weights, i),
                    mask(&binary.mask_weights, i),
                )
            })
            .collect(),
    }
}

impl OpeningCapture {
    /// Recompute the Merkle check from the rows, the salts and the digests that the proof adds:
    /// the hash of each leaf, and then the walk from the leaves at `positions` up to the root.
    /// The recorded node hashes must be the walk's, in its order.
    fn assert_recomputes(&self) {
        assert!(self.leaves.is_power_of_two(), "the leaves of a tree");
        assert!(
            self.positions.windows(2).all(|pair| pair[0] < pair[1])
                && self
                    .positions
                    .last()
                    .is_some_and(|&last| last < self.leaves),
            "the positions of a Merkle check: {:?}",
            self.positions
        );
        assert_eq!(self.rows.len(), self.width * self.positions.len());
        assert!(self.salts.is_empty() || self.salts.len() == self.positions.len());
        assert_eq!(self.leaf_hashes.len(), self.positions.len());
        let rows = self.rows.chunks_exact(self.width);
        for (i, (row, leaf)) in rows.zip(&self.leaf_hashes).enumerate() {
            let salt = self.salts.get(i);
            let tag = if salt.is_some() {
                b"HinokiA1"
            } else {
                b"HinokiL1"
            };
            let mut hasher = Params::new().personal(tag).to_state();
            if let Some(salt) = salt {
                hasher.update(salt);
            }
            hasher.update(row.as_flattened());
            assert_eq!(hasher.finalize().as_array(), leaf, "the hash of a leaf");
        }
        // Walk up one level at a time. A node whose sibling is on the walk too is hashed with
        // it, and any other with the next digest that the proof adds.
        let leaves = self.positions.iter().copied();
        let mut level: Vec<_> = leaves.zip(self.leaf_hashes.iter().copied()).collect();
        let mut siblings = self.siblings.iter().copied();
        let mut nodes = self.node_hashes.iter();
        for _ in 0..self.leaves.ilog2() {
            let mut parents = Vec::with_capacity(level.len());
            let mut children = level.iter().copied().peekable();
            while let Some((position, hash)) = children.next() {
                let paired = position % 2 == 0
                    && children
                        .peek()
                        .is_some_and(|&(next, _)| next == position + 1);
                let sibling = if paired {
                    children.next().map(|(_, sibling)| sibling)
                } else {
                    siblings.next()
                }
                .expect("a digest from the proof for each node without its sibling");
                let (left, right) = if position % 2 == 0 {
                    (hash, sibling)
                } else {
                    (sibling, hash)
                };
                let node = nodes.next().expect("a recorded hash for each node");
                assert_eq!(
                    (node.left, node.right),
                    (left, right),
                    "the children of a node"
                );
                let parent = *Params::new()
                    .personal(b"HinokiN1")
                    .to_state()
                    .update(&left)
                    .update(&right)
                    .finalize()
                    .as_array();
                assert_eq!(node.parent, parent, "the hash of a node");
                parents.push((position / 2, parent));
            }
            level = parents;
        }
        assert!(
            siblings.next().is_none(),
            "the walk uses every digest that the proof adds"
        );
        assert!(
            nodes.next().is_none(),
            "the walk computes every recorded hash"
        );
        // The walk ends with one hash, which the check compares with the root.
        let [(_, top)] = level[..] else {
            panic!("the walk ends at the root")
        };
        assert_eq!(
            self.accepted,
            top == self.root,
            "the decision of a Merkle check"
        );
    }
}

/// The evaluation of the terms of a sum claim at the fixture point: each term's row table at
/// the first coordinates of the point, times its column table at the rest.
fn terms_evaluation(claim: &SumClaim) -> [u8; 16] {
    let field =
        |table: &[[u8; 16]]| -> Vec<_> { table.iter().map(|&x| F128::from_bytes(x)).collect() };
    let Some(first) = claim.terms.first() else {
        return F128::ZERO.to_bytes();
    };
    let rows = first.rows.len().ilog2() as usize;
    let point = fixture_point(rows + first.columns.len().ilog2() as usize);
    let (row_point, column_point) = point.split_at(rows);
    let (row_weights, column_weights) = (equality_table(row_point), equality_table(column_point));
    claim
        .terms
        .iter()
        .fold(F128::ZERO, |sum, term| {
            sum + dot(&field(&term.rows), &row_weights)
                * dot(&field(&term.columns), &column_weights)
        })
        .to_bytes()
}

impl VerifierCapture {
    /// Replay the BLAKE2s and BLAKE2Xs operations using the inputs
    /// that the capture records for it, and check that the parts of the capture agree with each
    /// other: the Merkle checks with the levels, the stages with the transcripts and the
    /// claims, and the claims with what the transcripts hold of them. Panics at the first
    /// difference.
    ///
    /// The exporters call this before they render a capture, so a fixture exists only for a
    /// capture that passes.
    pub fn assert_recomputes(&self) {
        for transcript in &self.transcripts {
            transcript.assert_recomputes();
        }
        for opening in &self.openings {
            opening.assert_recomputes();
        }
        if let Some(weights) = &self.binding_weights {
            let expected = expand(
                &weights.seed,
                b"Hinoki/S1/binary-weights",
                weights.output.len(),
            );
            assert_eq!(
                weights.output, expected,
                "the stream of the binding weights"
            );
        }
        // A level's claim comes before its Merkle check, which is against the level's root and
        // at its positions. Only the last check of a run can have failed.
        let levels = &self.claims.levels;
        assert!(self.openings.len() <= levels.len());
        for (level, opening) in levels.iter().zip(&self.openings) {
            assert_eq!(level.root, opening.root);
            assert_eq!(level.positions, opening.positions);
        }
        let failed = self.openings.iter().position(|opening| !opening.accepted);
        assert!(failed.is_none_or(|failed| failed + 1 == self.openings.len()));
        if self.accepted {
            assert!(failed.is_none() && self.openings.len() == levels.len());
        }
        // Every term of every sum claim weighs the same grid of witness bits. The verifier
        // keeps the weights of the binary circuit in another form, so only the arithmetic
        // claim is sure to have a term.
        let sums = [
            &self.claims.arithmetic,
            &self.claims.binary,
            &self.claims.batched,
        ];
        assert!(
            self.claims
                .arithmetic
                .iter()
                .all(|claim| !claim.terms.is_empty()),
            "the arithmetic claim has a term"
        );
        let mut grids = sums.into_iter().flatten().flat_map(|claim| {
            claim
                .terms
                .iter()
                .map(|term| (term.rows.len(), term.columns.len()))
        });
        if let Some(grid) = grids.next() {
            assert!(grid.0.is_power_of_two() && grid.1.is_power_of_two());
            assert!(grids.all(|other| other == grid), "the terms weigh one grid");
        }
        // The arithmetic claim holds all its weights in tables, so its evaluation is that of its
        // terms. Batching leaves it as it is unless there is a binary claim to add.
        if let Some(arithmetic) = &self.claims.arithmetic {
            assert_eq!(
                arithmetic.evaluation,
                terms_evaluation(arithmetic),
                "the evaluation of the arithmetic claim"
            );
            if let (None, Some(batched)) = (&self.claims.binary, &self.claims.batched) {
                assert!(
                    batched == arithmetic,
                    "the batched claim without a binary claim"
                );
            }
        }
        self.assert_stages_agree();
        self.assert_claims_agree();
    }

    /// Check the claims against the transcripts, wherever a transcript holds what a claim
    /// records: the seed of the binding weights, the batching of the binary claim, the
    /// packed claim with its weights, the roots of the levels and the challenges of their
    /// folds.
    ///
    /// The claim of the Pallas reduction, the terminal claim of the bit sumcheck and the
    /// running claim of a level are in no transcript. A capture carries them as the verifier
    /// had them, and only a model that derives them can compare them.
    fn assert_claims_agree(&self) {
        let parts = |domain: &str| {
            let transcript = self.transcripts.iter().find(|t| t.domain == domain);
            transcript.map(TranscriptCapture::parts).unwrap_or_default()
        };
        let (ring_switch, opening) = (parts(RING_SWITCH_DOMAIN), parts(OPENING_DOMAIN));
        let claims = &self.claims;

        // The ring switch samples the seed of the binding weights after a label of its own,
        // so a run has the stream exactly if its ring switch got that far.
        let seed = ring_switch.windows(2).find_map(|pair| match pair {
            [Part::Absorb(label), Part::Sample(seed)] if *label == BINDINGS_LABEL => Some(*seed),
            _ => None,
        });
        let weights = self.binding_weights.as_ref();
        assert_eq!(
            seed,
            weights.map(|weights| &weights.seed[..]),
            "the seed of the binding weights is the one that the ring switch sampled for them"
        );
        assert!(
            weights.is_none_or(|weights| weights.output.len().is_multiple_of(16)),
            "the stream of the binding weights is read a weight at a time"
        );

        // Batching absorbs the two targets and then samples its challenge.
        if let Some(binary) = &claims.binary {
            let (Some(arithmetic), Some(batched)) = (&claims.arithmetic, &claims.batched) else {
                panic!("a binary claim is batched with the arithmetic claim")
            };
            let challenge = ring_switch.windows(3).find_map(|triple| match triple {
                [
                    Part::Absorb(first),
                    Part::Absorb(second),
                    Part::Sample(challenge),
                ] if *first == arithmetic.target && *second == binary.target => {
                    (*challenge).try_into().ok().map(F128::from_bytes)
                }
                _ => None,
            });
            let beta = challenge.expect("the ring switch absorbs the two targets that it batches");
            assert!(
                *batched == batch(arithmetic, binary, beta),
                "the batched claim is the arithmetic claim plus the binary one, scaled by the \
                 challenge"
            );
        }

        let Some(packed) = &claims.packed else { return };
        assert!(
            matches!(ring_switch.last(), Some(Part::Sample(context)) if *context == packed.context),
            "the packed context is the last sample of the ring switch"
        );
        // The opening transcript starts with its header, which ends with the context. Then
        // come the packed weights, as what determines them, and the target. Nothing but
        // messages comes before the first proof of work or sample.
        let messages = opening.iter().map_while(|part| match part {
            Part::Absorb(message) => Some(*message),
            _ => None,
        });
        let messages: Vec<&[u8]> = messages.collect();
        let [
            root,
            ..,
            context,
            occupied,
            point_len,
            point,
            map_len,
            map,
            masks_len,
            masks,
            target,
        ] = messages[..]
        else {
            panic!("the opening transcript absorbs its header, the packed weights and the target")
        };
        assert_eq!(
            root, packed.root,
            "the opening transcript starts with the root"
        );
        assert_eq!(
            context, packed.context,
            "the opening transcript absorbs the context"
        );
        assert_eq!(
            target, packed.target,
            "the opening transcript absorbs the target"
        );
        let number = |bytes: &[u8]| {
            let number = bytes.try_into().map(u64::from_le_bytes);
            number.expect("a number in eight bytes") as usize
        };
        let fields = |count: &[u8], bytes: &[u8]| -> Vec<F128> {
            let (fields, rest) = bytes.as_chunks::<16>();
            assert!(
                rest.is_empty() && fields.len() == number(count),
                "field elements behind their number"
            );
            fields
                .iter()
                .map(|&field| F128::from_bytes(field))
                .collect()
        };
        let weights = crate::pcs::packed_weights(
            number(occupied),
            &fields(point_len, point),
            fields(map_len, map),
            fields(masks_len, masks),
        )
        .expect("what the opening transcript absorbs for the packed weights determines them");
        assert!(
            (weights.iter().map(|weight| weight.to_bytes())).eq(packed.weights.iter().copied()),
            "the packed weights are those that the opening transcript absorbed"
        );

        // The first level opens the commitment, and the transcript absorbs the root of each
        // level after it. A fold samples its challenge right after its proof of work.
        let mut levels = claims.levels.iter();
        if let Some(first) = levels.next() {
            assert_eq!(
                first.root, packed.root,
                "the first level opens the packed root"
            );
        }
        for level in levels {
            assert!(
                (opening.iter())
                    .any(|part| matches!(part, Part::Absorb(root) if *root == level.root)),
                "the opening transcript absorbs the root of a later level"
            );
        }
        let mut sampled = opening.windows(2).filter_map(|pair| match pair {
            [Part::Work, Part::Sample(challenge)] => Some(*challenge),
            _ => None,
        });
        for challenge in claims.levels.iter().flat_map(|level| &level.fold_point) {
            assert!(
                sampled.any(|sample| sample == challenge),
                "the challenges of the folds are samples that follow proofs of work, in order"
            );
        }
    }

    /// Check that the stages are the verifier's, in its order, and that the transcripts, the
    /// claims and the Merkle checks are those of the stages that the run entered.
    fn assert_stages_agree(&self) {
        assert!(
            !self.stages.is_empty() && Stage::ALL.starts_with(&self.stages),
            "the stages are a prefix of the verifier's: {:?}",
            self.stages
        );
        if self.accepted {
            assert_eq!(
                self.stages,
                Stage::ALL,
                "an accepted run enters every stage"
            );
        }
        let entered = |stage| self.stages.contains(&stage);
        // The transcripts are the verifier's, each of them once and in the order in which it
        // creates them. Each belongs to a stage, and a stage that the run entered starts its
        // transcript first. The transcript of the witness binding comes later in the opening.
        let domains: Vec<_> = self.transcripts.iter().map(|t| &t.domain[..]).collect();
        assert!(
            [
                "Halo2 BitZ circuit proof v1",
                "Halo2 BitZ reduction v2",
                "Halo2 BitZ ring switch v2",
                "Halo2 BEEP opening v2",
                "Halo2 BEEP witness binding v2",
            ]
            .starts_with(&domains),
            "the transcripts are a prefix of the verifier's: {domains:?}"
        );
        for (domain, stage) in [
            ("Halo2 BitZ circuit proof v1", Stage::CircuitWork),
            ("Halo2 BitZ reduction v2", Stage::Fp64Reduction),
            ("Halo2 BitZ ring switch v2", Stage::RingSwitch),
            ("Halo2 BEEP opening v2", Stage::Opening),
        ] {
            assert_eq!(
                domains.contains(&domain),
                entered(stage),
                "the transcript {domain:?}"
            );
        }
        // A stage hands its claim on as it ends, so the claim is there exactly if the run went
        // on to the next stage.
        let claims = &self.claims;
        for (present, next) in [
            (claims.pallas.is_some(), Stage::BitSumcheck),
            (claims.bits.is_some(), Stage::Fp64Reduction),
            (claims.arithmetic.is_some(), Stage::RingSwitch),
            (claims.packed.is_some(), Stage::Opening),
        ] {
            assert_eq!(present, entered(next), "the claim handed on to {next:?}");
        }
        if !entered(Stage::RingSwitch) {
            assert!(claims.binary.is_none() && claims.batched.is_none());
            assert!(self.binding_weights.is_none());
        }
        if entered(Stage::Opening) {
            assert!(
                claims.batched.is_some(),
                "the batched claim goes into the ring switch"
            );
        } else {
            assert!(claims.levels.is_empty() && self.openings.is_empty());
        }
        // How the run ended. Its last check is that no byte of the proof is left, which it
        // gets to only if every check before it passed: then every level has its Merkle
        // check. A run that the end of the proof stopped failed no check before that.
        let failed_work = |transcript: &TranscriptCapture| {
            matches!(
                transcript.events.last(),
                Some(
                    TranscriptEvent::Work {
                        accepted: false,
                        ..
                    } | TranscriptEvent::CircuitWork {
                        accepted: false,
                        ..
                    }
                )
            )
        };
        let failed = self.transcripts.iter().any(failed_work)
            || self.openings.iter().any(|opening| !opening.accepted);
        match self.unread {
            Some(unread) => {
                assert!(
                    entered(Stage::Opening) && !failed && !self.truncated,
                    "a run counts its unread bytes once its checks have passed"
                );
                assert!(!claims.levels.is_empty() && self.openings.len() == claims.levels.len());
                assert_eq!(
                    self.accepted,
                    unread == 0,
                    "the verifier accepts a run that leaves no byte unread"
                );
            }
            None => assert!(!self.accepted, "an accepted run counts its unread bytes"),
        }
        assert!(
            !self.truncated || entered(Stage::Opening) && !failed,
            "the end of the proof stops a run in the opening, with no check failed"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A transcript can end with an accepted proof of work. Then no later sample depends on
    /// the nonce that it absorbed, and only the comparison with the event's nonce checks it.
    #[test]
    fn an_accepted_proof_of_work_absorbs_its_own_nonce() {
        let nonce = 7u64;
        // No bits of work are asked for, so every nonce is accepted.
        let digest = domain("test").finalize();
        let input = [digest.as_bytes(), &0u32.to_le_bytes(), &nonce.to_le_bytes()].concat();
        let hash = *domain("Halo2 BitZ opening proof of work v1")
            .update(&input)
            .finalize()
            .as_array();
        let absorbing = |absorbed: u64| TranscriptCapture {
            domain: "test".into(),
            stream: [&[0][..], &8u64.to_le_bytes(), &absorbed.to_le_bytes()].concat(),
            events: vec![TranscriptEvent::Work {
                bits: 0,
                nonce,
                input: input.clone(),
                hash,
                accepted: true,
            }],
        };
        absorbing(nonce).assert_recomputes();
        let other = absorbing(nonce + 1);
        let refused = std::panic::catch_unwind(|| other.assert_recomputes());
        assert!(refused.is_err());
    }
}
