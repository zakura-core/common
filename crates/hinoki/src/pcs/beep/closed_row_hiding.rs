//! Evidence that the opening does not determine the closed rows of the first
//! tree whose hashes it publishes.
//!
//! The first tree's leaves carry no salt, so a multiproof publishes the plain
//! hash of each closed row next to an opened one. Whoever can work such a row
//! out from the rest of the proof can confirm a guess of the witness by
//! hashing it. The policy only counts: it keeps the number of disclosed values
//! a row below the number of pads. This test checks the property the count
//! stands for, on real proofs.
//!
//! For a fixed witness and fixed challenges every word of the masked message
//! is the witness's word plus a public multiple of one pad, so every value the
//! prover discloses is a known constant plus a linear function of the 3,072
//! pads. The test runs the real prover on each shipped opening profile,
//! records the challenges it drew and the values it disclosed, and rebuilds
//! each value as such a function. It checks that the rebuilt functions number
//! exactly [`Policy::view_count`] and that each one, applied to the real
//! message, gives the value the prover disclosed. Then it finds changes of the
//! pads that leave every disclosed value as it is, and checks that each
//! published closed row changes under them in all of its lanes. A row that an
//! opened row's values stand in for must not change under any of them, which
//! shows that the check can fail.
//!
//! What this shows, for the sampled challenges and the shipped profiles: no
//! closed row with a published hash is a function of the disclosed values, and
//! for the rows hashed directly none of their sixteen words is a function of
//! the disclosed values and the row's other words. It treats the hash as a
//! random oracle and gives the attacker the whole witness.
//!
//! What it does not show: that the transcript as a whole hides the witness.
//! It covers the challenges of a few openings, and it holds them fixed while
//! the pads change, though in a real proof they depend on the commitment. It
//! says nothing about how much several published hashes disclose together or
//! about the second tree. `docs/piop.md` still lists joint hiding as open.

use core::cell::RefCell;
use std::time::Instant;

use super::{
    F, PackedClaim, Policy, batch_interleaved, batch_weights, bind_low,
    commitment::{self, NovelBasis, Oracle},
    compact_mask::PAD_WORDS,
    interleaved_evaluation_weights, prove, salted, verify,
};
use crate::binary_field::{
    ProductSum, dot, equality_table, mul_add_scalar_into, mul_scalar_in_place,
};

/// One step of the prover's side of the opening transcript.
pub(super) enum Event {
    /// Challenge points: DEEP samples, batching scalars or pin points.
    Points(Vec<F>),
    /// A fold challenge.
    Fold(F),
    /// The query positions of one tree.
    Positions(Vec<usize>),
    /// Field elements written to the proof.
    Fields(Vec<F>),
    /// The opened rows of the last tree, of which the proof omits one lane.
    FinalRows { values: Vec<F>, omitted: usize },
}

thread_local! {
    /// The steps of the opening running on this thread, while a test records.
    static RECORDING: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

/// Keeps a transcript step if a test on this thread is recording.
pub(super) fn record(event: impl FnOnce() -> Event) {
    RECORDING.with(|recording| {
        if let Some(events) = recording.borrow_mut().as_mut() {
            events.push(event());
        }
    });
}

/// Runs `open` and returns the transcript steps it took on this thread.
fn recorded<T>(open: impl FnOnce() -> T) -> (T, Vec<Event>) {
    RECORDING.with(|recording| *recording.borrow_mut() = Some(Vec::new()));
    let result = open();
    let events = RECORDING.with(|recording| recording.borrow_mut().take());
    (result, events.expect("recording was on"))
}

/// The recorded steps, read back in the order the prover took them.
struct Replay(std::vec::IntoIter<Event>);

impl Replay {
    fn points(&mut self, count: usize) -> Vec<F> {
        match self.0.next() {
            Some(Event::Points(points)) if points.len() == count => points,
            _ => panic!("the prover did not draw {count} points here"),
        }
    }

    fn fields(&mut self, count: usize) -> Vec<F> {
        match self.0.next() {
            Some(Event::Fields(fields)) if fields.len() == count => fields,
            _ => panic!("the prover did not disclose {count} fields here"),
        }
    }

    fn fold(&mut self) -> F {
        match self.0.next() {
            Some(Event::Fold(x)) => x,
            _ => panic!("the prover did not draw a fold challenge here"),
        }
    }

    fn positions(&mut self, count: usize) -> Vec<usize> {
        match self.0.next() {
            Some(Event::Positions(positions)) if positions.len() == count => positions,
            _ => panic!("the prover did not draw {count} query positions here"),
        }
    }

    fn final_rows(&mut self) -> (Vec<F>, usize) {
        match self.0.next() {
            Some(Event::FinalRows { values, omitted }) => (values, omitted),
            _ => panic!("the prover did not open the last tree's rows here"),
        }
    }
}

/// A deterministic stream of field elements.
struct Stream(u64);

impl Stream {
    fn word(&mut self) -> u64 {
        // SplitMix64.
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn field(&mut self) -> F {
        F::from_bits(u128::from(self.word()) << 64 | u128::from(self.word()))
    }
}

/// A linear function of the masked message, as its coefficient at each pad,
/// together with its value on the message that was really committed.
struct Functional {
    pads: Vec<F>,
    value: F,
}

/// How each word of the committed message depends on the pads.
struct Mask<'a> {
    message: &'a [F],
    /// The first word of the zero suffix.
    end: usize,
    /// The pad and its scale in word `PAD_WORDS + i`.
    mixed: Vec<(usize, F)>,
}

impl<'a> Mask<'a> {
    /// Reads the mixer's schedule and checks that `message` is `data` masked
    /// by it: the pads, then each mixed word as its data word plus the scaled
    /// pad, then zeros.
    fn new(policy: &Policy, opening: &'a Opening) -> Self {
        let layout = policy.mask_layout();
        let message = &opening.message[..];
        let end = layout.message_end();
        let start = end - opening.data.len();
        let mut mixed = vec![None; end - PAD_WORDS];
        for (pos, pad, scale) in layout.schedule(&opening.binding.mixer_seed).unwrap() {
            let data = pos.checked_sub(start).map_or(F::ZERO, |i| opening.data[i]);
            assert_eq!(message[pos], data + scale * message[pad], "word {pos}");
            assert!(mixed[pos - PAD_WORDS].replace((pad, scale)).is_none());
        }
        assert!(message[end..].iter().all(|&word| word == F::ZERO));
        Self {
            message,
            end,
            mixed: mixed
                .into_iter()
                .map(|entry| entry.expect("the mixer covers every occupied word"))
                .collect(),
        }
    }

    /// Pull a linear function of a folded message back to the pads.
    ///
    /// `entries` are the function's weights by word of the message after the
    /// folds of `fold_table`, which is the equality table of their
    /// challenges. Folding is linear: word i of the folded message is the sum
    /// over b of `fold_table[b]` times word `(i << folds) + b` of the
    /// committed message. A pad word carries its weight itself, a mixed word
    /// passes its weight times its scale to its pad, and the zero suffix does
    /// not depend on the pads.
    fn pull_back(&self, fold_table: &[F], entries: impl Iterator<Item = (usize, F)>) -> Functional {
        let mut pads = vec![F::ZERO; PAD_WORDS];
        let mut value = ProductSum::default();
        for (index, weight) in entries {
            let first = index * fold_table.len();
            for (pos, &fold) in (first..self.end).zip(fold_table) {
                let weight = weight * fold;
                value.add(weight, self.message[pos]);
                match pos.checked_sub(PAD_WORDS) {
                    None => pads[pos] += weight,
                    Some(i) => {
                        let (pad, scale) = self.mixed[i];
                        pads[pad] += weight * scale;
                    }
                }
            }
        }
        Functional {
            pads,
            value: value.sum(),
        }
    }

    /// The functions that give each lane of one row of a tree.
    ///
    /// The tree commits to the message after the folds of `fold_table`, in
    /// rows of `lanes` words. Lane l of the row at `position` is the
    /// evaluation there of the polynomial whose coefficients are every
    /// `lanes`-th word from word l on.
    fn row(
        &self,
        fold_table: &[F],
        basis: &NovelBasis,
        row_log: usize,
        lanes: usize,
        position: usize,
    ) -> Vec<Functional> {
        let point = basis.at(row_log, F::from_bits(position as u128));
        (0..lanes)
            .map(|lane| {
                let entries = point.iter().enumerate();
                self.pull_back(fold_table, entries.map(|(i, &w)| (i * lanes + lane, w)))
            })
            .collect()
    }
}

/// A function with the weights of `row` on a message of the same length.
fn dense(row: &[F]) -> impl Iterator<Item = (usize, F)> + '_ {
    row.iter().copied().enumerate()
}

/// One real opening: what was committed, the proof and the prover's steps.
struct Opening {
    data: Vec<F>,
    message: Vec<F>,
    oracle: Oracle,
    binding: super::Binding,
    weights: Vec<F>,
    proof: Vec<u8>,
}

impl Opening {
    /// Commit to random data under fresh pads, as the prover does, open a
    /// random claim about it and check the proof with the real verifier.
    /// Also returns the steps the prover took.
    fn new(policy: &Policy, stream: &mut Stream) -> (Self, Replay) {
        let data: Vec<_> = (0..policy.data_words).map(|_| stream.field()).collect();
        let weights: Vec<_> = (0..policy.data_words).map(|_| stream.field()).collect();
        let (message, mixer_seed) = policy.prepare_message(&data).unwrap();
        let oracle = policy.initial_params().commit(&message, None);
        let root = oracle.root();
        let binding = policy.bind(root, &message, mixer_seed);
        let extended = policy
            .mask_layout()
            .extend_weights(&weights, &mixer_seed)
            .unwrap();
        let target = dot(&extended, &message);
        let claim = || PackedClaim {
            root,
            binding: &binding,
            context: [7; 32],
            weights: weights.clone(),
            target,
        };
        let (proof, events) = recorded(|| prove(policy, claim(), &message, &oracle));
        let proof = proof.expect("the prover opens a true claim");
        assert!(policy.accepts_proof_len(proof.len()));
        assert!(verify(policy, claim(), &proof));
        let opening = Self {
            data,
            message,
            oracle,
            binding,
            weights,
            proof,
        };
        (opening, Replay(events.into_iter()))
    }
}

/// Everything one opening discloses about the pads.
struct Disclosed<'a> {
    mask: Mask<'a>,
    /// The pad coefficients of each disclosed value.
    views: Vec<Vec<F>>,
    /// The opened rows of the first tree and the lanes of each row.
    first_queries: Vec<usize>,
    first_lanes: usize,
    /// The logarithm of the number of coefficients in a lane of that tree.
    first_row_log: usize,
    first_positions: usize,
}

impl<'a> Disclosed<'a> {
    /// Check that the function with `entries` gives the value the prover
    /// disclosed, and keep its pad coefficients.
    fn view(
        &mut self,
        what: &str,
        fold_table: &[F],
        entries: impl Iterator<Item = (usize, F)>,
        disclosed: F,
    ) {
        let functional = self.mask.pull_back(fold_table, entries);
        assert_eq!(
            functional.value,
            disclosed,
            "the model of view {}, a {what}, differs from the prover's value",
            self.views.len()
        );
        self.views.push(functional.pads);
    }

    /// Follow the prover through its recorded steps, in the order of
    /// `prove_or_verify`, and rebuild each value it disclosed as a function
    /// of the committed message. The statement's weights go through the same
    /// batching and folding as the prover's, with the crate's own functions.
    fn model(
        policy: &Policy,
        opening: &'a Opening,
        basis: &NovelBasis,
        mut events: Replay,
    ) -> Self {
        let seed = opening.binding.mixer_seed;
        let root = opening.oracle.root();
        let mut disclosed = Self {
            mask: Mask::new(policy, opening),
            views: Vec::new(),
            first_queries: Vec::new(),
            first_lanes: 0,
            first_row_log: 0,
            first_positions: 0,
        };
        let mut weights = policy
            .mask_layout()
            .extend_weights(&opening.weights, &seed)
            .unwrap();
        let mut log = policy.packed_log;
        let mut params = policy.params(0, log);
        let unfolded = [F::ONE];

        // The two binding samples are in the proof's header.
        let pins = policy.binding_points(root, &seed);
        let (claims, _) = opening.binding.values.as_chunks();
        let pin_rows = policy.binding_weights(root, basis, &seed);
        for (row, &claim) in pin_rows.iter().zip(claims) {
            disclosed.view(
                "binding sample",
                &unfolded,
                dense(row),
                F::from_bytes(claim),
            );
        }
        let gamma = events.points(pins.len() + 1);
        let first_lanes_log = policy.levels[0].lanes_log;
        batch_interleaved(&mut weights, &gamma, &pins, basis, log, first_lanes_log);

        let mut folds = Vec::new();
        for (level, geometry) in policy.levels.iter().enumerate() {
            let security = policy.security(&params, level);
            // The tree of this level commits to the message as it is now.
            let tree_table = equality_table(&folds);
            for fold in 0..geometry.lanes_log {
                log -= 1;
                let table = equality_table(&folds);
                let points = events.points(security.fold_samples(log));
                // A DEEP sample evaluates the even and the odd words apart.
                let rows: Vec<_> = points
                    .iter()
                    .map(|&z| {
                        if level == 0 && fold == 0 {
                            interleaved_evaluation_weights(basis, log, geometry.lanes_log - 1, z)
                        } else {
                            basis.at(log, z)
                        }
                    })
                    .collect();
                let evaluations = events.fields(2 * points.len());
                for (row, pair) in rows.iter().zip(evaluations.as_chunks::<2>().0) {
                    for (parity, &value) in pair.iter().enumerate() {
                        let entries = dense(row).map(|(i, w)| (2 * i + parity, w));
                        disclosed.view("DEEP evaluation", &table, entries, value);
                    }
                }
                // The round polynomial's constant term pairs the even words
                // with their weights. Its quadratic coefficient pairs the sum
                // of each two words with the sum of their weights.
                let polynomial = events.fields(2);
                let (pairs, _) = weights.as_chunks::<2>();
                let even = pairs.iter().enumerate().map(|(i, w)| (2 * i, w[0]));
                disclosed.view("sumcheck constant term", &table, even, polynomial[0]);
                let sums = pairs.iter().enumerate().flat_map(|(i, w)| {
                    let weight = w[0] + w[1];
                    [(2 * i, weight), (2 * i + 1, weight)]
                });
                disclosed.view("sumcheck quadratic term", &table, sums, polynomial[1]);

                let x = events.fold();
                folds.push(x);
                bind_low(&mut weights, x);
                let gamma = events.points(points.len() + 1);
                batch_weights(&mut weights, &gamma, &rows);
            }

            let table = equality_table(&folds);
            let lanes = params.lanes();
            let final_level = level + 1 == policy.levels.len();
            let next = if final_level {
                let words = events.fields(policy.final_message_words());
                for (i, &word) in words.iter().enumerate() {
                    let entries = core::iter::once((i, F::ONE));
                    disclosed.view("final message word", &table, entries, word);
                }
                None
            } else {
                let next = policy.params(level + 1, log);
                let samples = policy.security(&next, level + 1).binding_samples(log);
                let points = events.points(samples);
                let rows: Vec<_> = points.iter().map(|&z| basis.at(log, z)).collect();
                let claims = events.fields(points.len());
                for (row, &claim) in rows.iter().zip(&claims) {
                    disclosed.view("pin of the next tree", &table, dense(row), claim);
                }
                Some((next, rows))
            };

            let queries = events.positions(security.queries);
            let (opened, omitted) = if final_level {
                let (opened, omitted) = events.final_rows();
                (opened, Some(omitted))
            } else {
                (events.fields(security.queries * lanes), None)
            };
            assert_eq!(opened.len(), queries.len() * lanes);
            for (&position, row) in queries.iter().zip(opened.chunks_exact(lanes)) {
                let functionals = disclosed.mask.row(&tree_table, basis, log, lanes, position);
                for (lane, (functional, &value)) in functionals.into_iter().zip(row).enumerate() {
                    assert_eq!(
                        functional.value, value,
                        "the model of lane {lane} of row {position} of tree {level} differs \
                         from the prover's value"
                    );
                    // The proof leaves one lane of each row of the last tree
                    // out. The verifier works it out from the others.
                    if Some(lane) != omitted {
                        disclosed.views.push(functional.pads);
                    }
                }
            }
            if level == 0 {
                assert!(!salted(level));
                disclosed.first_queries = queries.clone();
                disclosed.first_lanes = lanes;
                disclosed.first_row_log = log;
                disclosed.first_positions = security.positions;
            }

            if let Some((next, rows)) = next {
                let gamma = events.points(1 + rows.len() + queries.len());
                let (pin_gamma, query_gamma) = gamma.split_at(1 + rows.len());
                batch_weights(&mut weights, pin_gamma, &rows);
                for (&coefficient, &position) in query_gamma.iter().zip(&queries) {
                    let point = F::from_bits(position as u128);
                    let row = basis.scaled_at(log, point, coefficient);
                    for (weight, value) in weights.iter_mut().zip(row) {
                        *weight += value;
                    }
                }
                params = next;
            }
        }
        assert!(events.0.next().is_none(), "the prover took more steps");
        disclosed
    }

    /// The functions of the lanes of one row of the first tree.
    fn first_tree_row(&self, basis: &NovelBasis, position: usize) -> Vec<Functional> {
        self.mask.row(
            &[F::ONE],
            basis,
            self.first_row_log,
            self.first_lanes,
            position,
        )
    }
}

/// The most pads a row may depend on for a recount to move all of them.
const FEW_PADS: usize = 256;

/// The pads the lanes of `row` depend on, in order, if they are few. A row
/// that depends on many is as well served by a random choice of pads.
fn few_pads(row: &[Functional]) -> Vec<usize> {
    let mut pads: Vec<_> = (0..PAD_WORDS)
        .filter(|&pad| row.iter().any(|lane| lane.pads[pad] != F::ZERO))
        .collect();
    if pads.len() > FEW_PADS {
        pads.clear();
    }
    pads
}

/// The pads beyond the number of views that the search for hidden changes
/// may move. It needs at least as many as it returns changes.
const SPARE_PADS: usize = 64;

/// The number of hidden changes to find: as many as a first-tree row has
/// lanes, so that they can tell all of a row's lanes apart.
const HIDDEN_CHANGES: usize = 16;

/// Changes of the pads that leave every disclosed value as it is.
struct HiddenChanges {
    /// Each change, as an amount to add to each pad.
    changes: Vec<Vec<F>>,
    /// The number of independent views among the pads the search could move.
    /// The views have at least this rank.
    rank: usize,
}

impl HiddenChanges {
    /// Find `HIDDEN_CHANGES` random pad changes that every view maps to zero.
    ///
    /// A change may move only the pads in `include`, which is sorted, and a
    /// random subset of the others, a few more than there are views. That
    /// keeps the elimination small. It can only make the changes harder to
    /// find, and each one is checked against every view over all the pads.
    ///
    /// A row that depends on few pads moves only under changes of those pads,
    /// so a count for such a row has to `include` them.
    fn find(views: &[Vec<F>], stream: &mut Stream, include: &[usize]) -> Self {
        let others = (0..PAD_WORDS).filter(|pad| include.binary_search(pad).is_err());
        let mut columns: Vec<_> = include.iter().copied().chain(others).collect();
        let width = PAD_WORDS.min(views.len() + SPARE_PADS + include.len());
        for i in include.len()..width {
            let remaining = u64::try_from(PAD_WORDS - i).expect("a pad count fits in 64 bits");
            let offset = usize::try_from(stream.word() % remaining).expect("below the pad count");
            columns.swap(i, i + offset);
        }
        columns.truncate(width);
        columns.sort_unstable();

        // Bring the views over those pads to echelon form, with a one at
        // each pivot. Below the pivot rows every row is zero to the left of
        // the current column, so each step only touches what is right of it.
        let mut rows: Vec<Vec<F>> = views
            .iter()
            .map(|view| columns.iter().map(|&column| view[column]).collect())
            .collect();
        let mut scratch = vec![F::ZERO; width];
        let mut pivots = Vec::new();
        for column in 0..width {
            let rank = pivots.len();
            let Some(found) = (rank..rows.len()).find(|&i| rows[i][column] != F::ZERO) else {
                continue;
            };
            rows.swap(rank, found);
            let (reduced, rest) = rows.split_at_mut(rank + 1);
            let pivot = &mut reduced[rank][column..];
            let inverse = pivot[0].inverse();
            mul_scalar_in_place(pivot, inverse);
            for row in rest {
                let row = &mut row[column..];
                if row[0] != F::ZERO {
                    let scratch = &mut scratch[column..];
                    mul_add_scalar_into(row, pivot, scratch, row[0]);
                    row.copy_from_slice(scratch);
                }
            }
            pivots.push(column);
        }
        let rank = pivots.len();
        assert!(rank < width, "the views fix every pad the search may move");

        // Choose the pads without a pivot at random. Each pivot row then
        // fixes its own pad, from the last pivot back to the first.
        let changes: Vec<_> = (0..HIDDEN_CHANGES)
            .map(|_| {
                let mut reduced = vec![F::ZERO; width];
                for (column, value) in reduced.iter_mut().enumerate() {
                    if pivots.binary_search(&column).is_err() {
                        *value = stream.field();
                    }
                }
                for (row, &column) in rows.iter().zip(&pivots).rev() {
                    reduced[column] = dot(&row[column + 1..], &reduced[column + 1..]);
                }
                let mut change = vec![F::ZERO; PAD_WORDS];
                for (&column, &value) in columns.iter().zip(&reduced) {
                    change[column] = value;
                }
                change
            })
            .collect();
        for (i, view) in views.iter().enumerate() {
            for change in &changes {
                assert_eq!(dot(view, change), F::ZERO, "a change moves view {i}");
            }
        }
        Self { changes, rank }
    }

    /// The number of `lanes` that the first `changes` hidden changes show to
    /// be independent of the disclosed values and of each other.
    ///
    /// Each change keeps every disclosed value. So a combination of the lanes
    /// that the disclosed values determine does not move under any of them,
    /// and the rank of the lanes' movements counts lanes of which no
    /// combination is determined.
    fn independent_lanes(&self, lanes: &[Functional], changes: usize) -> usize {
        let mut moves: Vec<Vec<F>> = lanes
            .iter()
            .map(|lane| {
                self.changes[..changes]
                    .iter()
                    .map(|change| dot(&lane.pads, change))
                    .collect()
            })
            .collect();
        let mut rank = 0;
        for column in 0..changes {
            let Some(found) = (rank..moves.len()).find(|&i| moves[i][column] != F::ZERO) else {
                continue;
            };
            moves.swap(rank, found);
            let (reduced, rest) = moves.split_at_mut(rank + 1);
            let pivot = &reduced[rank];
            let inverse = pivot[column].inverse();
            for row in rest {
                let factor = row[column] * inverse;
                for (value, &above) in row.iter_mut().zip(pivot) {
                    *value += factor * above;
                }
            }
            rank += 1;
        }
        rank
    }
}

/// The tree nodes whose hashes a multiproof for sorted `queries` publishes,
/// as their height above the leaves and their index at that height, in the
/// order [`Oracle::open`] returns the hashes.
fn published_nodes(queries: &[usize], leaves: usize) -> Vec<(usize, usize)> {
    let mut nodes = Vec::new();
    let mut active = queries.to_vec();
    for height in 0..leaves.ilog2() as usize {
        for &position in &active {
            if active.binary_search(&(position ^ 1)).is_err() {
                nodes.push((height, position ^ 1));
            }
        }
        active = active.iter().map(|position| position / 2).collect();
        active.dedup();
    }
    nodes
}

/// What one opening showed about its closed rows.
struct Outcome {
    views: usize,
    rank: usize,
    closed_leaves: usize,
    least_independent_lanes: usize,
    upper_nodes: usize,
}

/// Run one opening of `policy` and check that the rows behind every hash its
/// first multiproof publishes are independent of what it discloses.
fn check_opening(policy: &Policy, stream: &mut Stream) -> Outcome {
    let (opening, events) = Opening::new(policy, stream);
    let basis = NovelBasis::new(policy.packed_log);
    let disclosed = Disclosed::model(policy, &opening, &basis, events);
    assert_eq!(
        disclosed.views.len(),
        policy.view_count(),
        "the model and the policy count different numbers of disclosed values"
    );
    let hidden = HiddenChanges::find(&disclosed.views, stream, &[]);
    let queries = &disclosed.first_queries;
    let lanes = disclosed.first_lanes;

    // A row the proof opened is disclosed outright. Treated as a closed row
    // it has to come out as fully determined: no hidden change moves it.
    let opened = disclosed.first_tree_row(&basis, queries[0]);
    assert_eq!(
        hidden.independent_lanes(&opened, HIDDEN_CHANGES),
        0,
        "the check finds an opened row undetermined"
    );

    let nodes = published_nodes(queries, disclosed.first_positions);
    let hashes = opening.oracle.open(queries);
    assert_eq!(
        nodes.len(),
        commitment::sibling_count(queries, disclosed.first_positions)
    );
    assert_eq!(nodes.len(), hashes.len());
    let mut outcome = Outcome {
        views: disclosed.views.len(),
        rank: hidden.rank,
        closed_leaves: 0,
        least_independent_lanes: lanes,
        upper_nodes: 0,
    };
    for (&(height, index), hash) in nodes.iter().zip(&hashes) {
        assert!(
            opening.proof.windows(hash.len()).any(|bytes| bytes == hash),
            "the proof lacks the hash of node {index} at height {height}"
        );
        if height == 0 {
            // The hash is the plain hash of this closed row.
            let row = disclosed.first_tree_row(&basis, index);
            let values: Vec<_> = row.iter().map(|lane| lane.value).collect();
            assert_eq!(&commitment::hash_leaf(&values, None), hash, "row {index}");
            let mut independent = hidden.independent_lanes(&row, HIDDEN_CHANGES);
            if independent < lanes {
                // The count is a lower bound, because the hidden changes move
                // only some of the pads, and the lowest rows depend on very
                // few. Count again with changes that move the pads this row
                // depends on, and name the row so that a failure can be traced.
                let again = HiddenChanges::find(&disclosed.views, stream, &few_pads(&row))
                    .independent_lanes(&row, HIDDEN_CHANGES);
                eprintln!(
                    "closed row {index}: {independent} of {lanes} lanes independent, and \
                     {again} under other hidden changes"
                );
                independent = independent.max(again);
            }
            assert!(
                independent > 0,
                "the disclosed values determine the closed row {index}, whose hash is published"
            );
            outcome.closed_leaves += 1;
            outcome.least_independent_lanes = outcome.least_independent_lanes.min(independent);
        } else {
            // The hash covers a subtree. Its first and last rows are closed
            // too, and two hidden changes are enough to see each one move.
            for leaf in [index << height, ((index + 1) << height) - 1] {
                let row = disclosed.first_tree_row(&basis, leaf);
                assert!(
                    hidden.independent_lanes(&row, 2) > 0,
                    "the disclosed values determine row {leaf}, under the published node \
                     {index} at height {height}"
                );
            }
            outcome.upper_nodes += 1;
        }
    }
    assert!(
        outcome.closed_leaves > 0,
        "no closed row has its hash published"
    );
    outcome
}

/// The opening geometries that ship, with the occupied words their unit tests
/// pin: the hardware wallet's authorization, Recovery on its usual domain and
/// on its tightest one, and the payment proof's two sizes with the wide
/// second fold.
fn shipped_profiles() -> [(&'static str, Policy); 5] {
    let policy = |packed_log, rates, work, second_fold, words, slacks| {
        Policy::new(packed_log, rates, work, second_fold, words, Some(slacks)).unwrap()
    };
    [
        ("authorization", policy(13, [4, 7], 13, 3, 3_700, [12, 10])),
        ("recovery 2^15", policy(15, [6, 8], 18, 3, 29_076, [14, 10])),
        (
            "recovery 2^17",
            policy(17, [6, 8], 18, 3, 125_201, [14, 10]),
        ),
        ("payment 2^16", policy(16, [6, 8], 18, 4, 60_599, [14, 10])),
        ("payment 2^17", policy(17, [6, 8], 18, 4, 98_975, [14, 10])),
    ]
}

/// Check `samples` openings of every shipped profile, each with its own data,
/// pads and challenges.
fn check_profiles(samples: usize, seed: u64) {
    let mut stream = Stream(seed);
    for (name, policy) in shipped_profiles() {
        for sample in 0..samples {
            let start = Instant::now();
            let outcome = check_opening(&policy, &mut stream);
            eprintln!(
                "{name} sample {sample}: {} views of rank at least {}, {} closed rows with \
                 published hashes, at least {} independent lanes in each, {} published upper \
                 nodes, {:.1} s",
                outcome.views,
                outcome.rank,
                outcome.closed_leaves,
                outcome.least_independent_lanes,
                outcome.upper_nodes,
                start.elapsed().as_secs_f64(),
            );
            // Every word of every such row is independent of the disclosed
            // values and of the row's other words.
            assert_eq!(
                outcome.least_independent_lanes,
                1 << policy.levels[0].lanes_log,
                "{name} sample {sample}"
            );
        }
    }
}

/// One opening of each shipped profile.
///
/// The elimination takes a few billion field multiplications. Without a
/// carry-less multiply instruction that is minutes, so the test only runs
/// where the field arithmetic uses one.
#[test]
#[cfg_attr(
    not(any(
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "x86_64", target_feature = "pclmulqdq")
    )),
    ignore = "minutes without a carry-less multiply instruction"
)]
fn published_closed_rows_are_independent_of_the_disclosed_values() {
    check_profiles(1, 1);
}

/// Four more openings of each shipped profile. Run it with
/// `cargo test --release -p zakura-hinoki --lib closed_row_hiding -- --ignored`.
#[test]
#[ignore = "most of a minute, and only with a carry-less multiply instruction"]
fn published_closed_rows_stay_independent_over_more_openings() {
    check_profiles(4, 2);
}
