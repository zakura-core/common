//! Tests that the prover computes the maps that the Lean files model.
//!
//! The Lean development for the raised agreement of a first-level fold
//! (`crates/hinoki/docs/research/lean/` on the research branches, issue 1433)
//! argues about a model of one fold. It takes as given that the Rust
//! implements the model's maps. Nothing here proves that. These tests run
//! the prover on small openings, record what it holds before and after each
//! fold, and compare every recorded value with a slow restatement of the
//! model, written with plain loops and none of the prover's kernels. They
//! are evidence for the openings they run, at the sizes they run.
//!
//! # The correspondence
//!
//! Names on the left are the Lean definitions (`Fold15.lean`,
//! `Fold15Rounds.lean`), on the right what the prover does.
//!
//! - **`novel cs j z`** is entry `j` of `NovelBasis::at(log, z)`, with `cs`
//!   the basis's normalizers `normalizers[..log]`. Both read the bits of `j`
//!   from the lowest: bit `i` set multiplies by `S_i(z) = v_i / c_i`, where
//!   `v_0 = z` and `v_(i+1) = v_i (v_i + c_i)`. The Lean takes any nonzero
//!   `c_i`. The Rust fixes `c_i = v_i` at `z = X^i` (`F::from_bits(1 << i)`),
//!   and [`Reference::new`] recomputes them.
//! - **`powers n z`** is `z^n`. **`rowBasis cs lanes z i`** is
//!   `z^(i % lanes) * novel cs (i / lanes) (z^lanes)`. With `lanes = 8` it is
//!   entry `i` of `interleaved_evaluation_weights(basis, log, 3, z)`, the
//!   DEEP row of the first fold of the first level. With `lanes = 1` it is
//!   `novel cs i z`, the DEEP row `basis.at(log, z)` of every other fold.
//! - **`laneVec N W v l`** and **`encoded N W cs v r`**: a message of `W`
//!   lanes holds coefficient `i` of lane `l` at index `i * W + l`, and the
//!   row at the point `r` is, lane by lane, the sum of the lane's
//!   coefficients times `novel cs i r`. This is `Code::evaluate_rows`
//!   (`coefficients.chunks_exact(lanes).zip(weights)`), and what the
//!   butterflies of `Code::commit` hash. The Lean's lane has `d` active
//!   coefficients and zeros after them: `d` is `Policy::code_dimension`.
//! - **Row points.** The Lean takes a list of distinct points. Row `p` of a
//!   tree, the leaf at position `p`, is at the point `F::from_bits(p)`.
//! - **A fold, `lin u v x = u + x v`.** `bind_low` sends the pair at indices
//!   `2 p` and `2 p + 1` to `lo + x (hi - lo)`. The field has characteristic
//!   two, so this is `lin lo (lo + hi) x`: the Lean's `u` is the even half
//!   and its `v` the sum of the halves, and its endpoints `f 0` and `f 1`
//!   are the even and the odd half. The same form holds for the weights
//!   (`w` and `d`), a row (`recv` and `delta`) and a DEEP response
//!   (`responses` and `diff`). The difference from the Lean is one of form.
//! - **The pairing.** Index `2 p` pairs with `2 p + 1`. With `W` lanes that
//!   is lane `2 l` with lane `2 l + 1` of one coefficient, as `foldLink` and
//!   `nextDoomed` assume, and not lane `l` with lane `l + W / 2`. The first
//!   fold's challenge is the first coordinate of the point that
//!   `equality_table` takes, which is the lowest bit of a lane's index.
//! - **`roundClaim a t c x = a + x (t + (x + 1) c)`** is the claim after a
//!   round, with `a` and `c` the two coefficients the prover sends
//!   (`sum f0 w0` and `sum (f0 + f1) (w0 + w1)`) and `t` the claim before.
//! - **`equations` and `combine`.** After the challenge the prover draws
//!   `gamma` and replaces the weights by `gamma[0]` times the folded weights
//!   plus `gamma[1 + i]` times DEEP row `i`, and the claim by `gamma[0]`
//!   times the round's claim plus `gamma[1 + i]` times the DEEP response
//!   `i` folded at `x`. The Lean batches seven equations. The count here is
//!   one more than the DEEP points of the fold, which is seven for the
//!   payment keys and differs for the small openings below.
//!
//! The items below are those of `Fold15Init.lean`, `Fold15Chain.lean`,
//! `Fold15Switch.lean` and `Fold15List2.lean`.
//!
//! - **The binding row, `scalar N bind 16 z`** is `rowBasis` over all
//!   sixteen lanes of the committed message: entry `i` is
//!   `z^(i % 16) * novel cs (i / 16) (z^16)`. This is entry `i` of
//!   `interleaved_evaluation_weights(basis, packed_log, 4, z)`, a row of
//!   `Policy::binding_weights`, and a binding value of `Policy::bind` is its
//!   inner product with the message. The Lean takes any thirteen nonzero
//!   constants for `bind`. The Rust's are the basis's own normalizers.
//! - **The binding points** are `Policy::binding_points(root, seed)`: two
//!   field elements of a transcript that has absorbed the root, the
//!   policy's frame, the occupied words and the masking seed, and nothing
//!   of the statement.
//! - **The first batch, `combine es gs` of three equations.** The opening
//!   draws `gamma` of three weights and replaces the statement's weights by
//!   `gamma[0]` times them plus `gamma[1 + i]` times binding row `i`, and
//!   the target by the same combination of the target and the binding
//!   values (`batch_interleaved`). `initHist` reads fold 0's `w` and `d`
//!   from the even and the odd places of these batched weights, and its
//!   `recv` and `delta` from the even and the odd lanes of a row.
//! - **The second code, `encodedD N D W cs v r`** is `encoded` with the
//!   second level's lanes and lane degree: the row at the point `r` of the
//!   message that the first level's folds leave, coefficient `i` of lane `l`
//!   at index `i * W + l`. It is a row of the second tree, at the leaf
//!   `position` for `r = F::from_bits(position)`. Its constants are the
//!   first `message_log - lanes_log` normalizers of the one basis. A leaf
//!   of the second tree hashes the row after its salt (`hash_leaf`), and
//!   the Lean has no salt: it changes the leaf's hash and not the row.
//! - **The switch's pin row, `scalar N code 1 z`** is `novel cs i z`, entry
//!   `i` of `basis.at(log, z)` for the one-lane message after the folds,
//!   and a pin's value is its inner product with that message.
//! - **A queried row's equation.** The verifier folds an opened first-tree
//!   row with `equality_table` of the level's challenges. The value is the
//!   folded message's inner product with the pin-shaped row at the row's
//!   point, `basis.at(log, F::from_bits(index))`, which is `Fold15Switch`'s
//!   `fv r` and its equation for the row.
//! - **The switch's batch, `combine`** of one equation for the claim, one a
//!   pin and one a queried row: `gamma[0]` times the weights and claim,
//!   plus `gamma[1 + i]` times pin row `i` and its value, plus the rest of
//!   `gamma` times each queried row's row and folded value. The payment
//!   keys have 1 + 2 + 35 equations. The small openings here have other
//!   counts of pins and rows.
//!
//! # What is not covered
//!
//! - Anything the verifier does. A proof the verifier accepts is checked to
//!   exist, and no more.
//! - The butterflies of `Code::commit` at every row: rows are sampled.
//! - The payment keys' sizes, and x86's batched kernels unless the tests
//!   run there.
//! - The second level's own argument, which the Lean does not model. Its
//!   folds are compared with the same reference all the same, since the
//!   prover runs them in the same loop.
//! - That the binding points are fresh draws, and that the prover could not
//!   choose the root after seeing them: only what they are computed from.
//! - That the field is a field of `2^128` elements, that the row points are
//!   those of the code's evaluation domain, and the transcript.

use alloc::{vec, vec::Vec};
use core::cell::RefCell;

use super::{F, Hash, PackedClaim, PackedWeights, Policy, Seed, commitment, equality_table, prove};

/// The message, the weights and the claim that the prover holds.
pub(super) struct State {
    pub(super) message: Vec<F>,
    pub(super) weights: Vec<F>,
    pub(super) claim: F,
}

/// One fold: what the prover held before it, what it sent and drew, and
/// what it held after its batch.
pub(super) struct Fold {
    pub(super) level: usize,
    pub(super) fold: usize,
    pub(super) points: Vec<F>,
    pub(super) deep_evaluations: Vec<F>,
    pub(super) polynomial: [F; 2],
    pub(super) x: F,
    pub(super) gamma: Vec<F>,
    pub(super) before: State,
    pub(super) after: State,
}

/// The rows a level opens, their folds, and the message after its folds.
pub(super) struct Queries {
    pub(super) level: usize,
    pub(super) indices: Vec<usize>,
    pub(super) opened: Vec<F>,
    pub(super) challenges: Vec<F>,
    pub(super) folded: Vec<F>,
    pub(super) message: Vec<F>,
}

/// The batch before the first fold: the statement's weights and target,
/// the binding points and values, and what the prover held after it.
pub(super) struct Initial {
    pub(super) root: Hash,
    pub(super) seed: Seed,
    pub(super) points: Vec<F>,
    pub(super) values: Vec<F>,
    pub(super) gamma: Vec<F>,
    pub(super) target: F,
    pub(super) weights: Vec<F>,
    pub(super) after: State,
}

/// The switch to the next tree: a sample of its rows with their salts and
/// their opening, the pins, and the batch that ends the level.
pub(super) struct Switch {
    pub(super) level: usize,
    pub(super) root: Hash,
    pub(super) sample: Vec<usize>,
    pub(super) rows: Vec<F>,
    pub(super) siblings: Vec<Hash>,
    pub(super) salts: Vec<Seed>,
    pub(super) points: Vec<F>,
    pub(super) pins: Vec<Vec<F>>,
    pub(super) values: Vec<F>,
    pub(super) gamma: Vec<F>,
    /// What the prover held after the level's folds, and after the batch.
    pub(super) before: State,
    pub(super) after: State,
}

/// The rows of the next tree that a recorded switch reads.
pub(super) const SWITCH_ROWS: usize = 48;

pub(super) enum Event {
    Initial(Initial),
    Fold(Fold),
    Queries(Queries),
    Switch(Switch),
}

thread_local! {
    /// The events of the opening that this thread is proving, while a test
    /// records them.
    static TRACE: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

/// Whether the prover on this thread is being recorded.
pub(super) fn tracing(prover: bool) -> bool {
    prover && TRACE.with(|trace| trace.borrow().is_some())
}

pub(super) fn record(event: Event) {
    TRACE.with(|trace| {
        if let Some(events) = trace.borrow_mut().as_mut() {
            events.push(event);
        }
    });
}

/// Run `prove` and return what it recorded.
fn traced<T>(prove: impl FnOnce() -> T) -> (T, Vec<Event>) {
    TRACE.with(|trace| *trace.borrow_mut() = Some(Vec::new()));
    let result = prove();
    let events = TRACE.with(|trace| trace.borrow_mut().take()).unwrap();
    (result, events)
}

/// The model's maps, as the Lean states them.
struct Reference {
    /// The Lean's `cs`: nonzero constants, one for each bit of an index.
    normalizers: Vec<F>,
    inverses: Vec<F>,
}

fn powers(n: usize, z: F) -> F {
    (0..n).fold(F::ONE, |power, _| z * power)
}

fn lin(u: F, v: F, x: F) -> F {
    u + x * v
}

fn round_claim(a: F, t: F, c: F, x: F) -> F {
    a + x * (t + (x + F::ONE) * c)
}

fn dot(left: &[F], right: &[F]) -> F {
    assert_eq!(left.len(), right.len());
    let mut sum = F::ZERO;
    for (&a, &b) in left.iter().zip(right) {
        sum += a * b;
    }
    sum
}

/// The even and the odd half of a table: the Lean's `f 0` and `f 1`.
fn halves(table: &[F]) -> (Vec<F>, Vec<F>) {
    assert_eq!(table.len() % 2, 0);
    (
        table.iter().copied().step_by(2).collect(),
        table.iter().copied().skip(1).step_by(2).collect(),
    )
}

/// `lin lo (lo + hi) x`, entry by entry.
fn fold(table: &[F], x: F) -> Vec<F> {
    let (lo, hi) = halves(table);
    lo.iter()
        .zip(&hi)
        .map(|(&u, &v)| lin(u, u + v, x))
        .collect()
}

impl Reference {
    /// The constants of the Rust's basis: `c_i` is the unnormalized
    /// subspace polynomial of the span of `1, X, ..., X^(i-1)` at `X^i`.
    fn new(log: usize) -> Self {
        let mut normalizers: Vec<F> = Vec::new();
        for i in 0..log {
            let mut value = F::from_bits(1 << i);
            for &c in &normalizers {
                value = value * (value + c);
            }
            assert_ne!(value, F::ZERO);
            normalizers.push(value);
        }
        let inverses = normalizers.iter().map(|c| c.inverse()).collect();
        Self {
            normalizers,
            inverses,
        }
    }

    /// The Lean's `novel cs j z` with `cs` the first `depth` constants.
    fn novel(&self, depth: usize, mut j: usize, mut z: F) -> F {
        assert!(j < 1 << depth);
        let mut product = F::ONE;
        for (&c, &inverse) in self.normalizers[..depth].iter().zip(&self.inverses) {
            if j % 2 == 1 {
                product = (z * inverse) * product;
            }
            j /= 2;
            z = z * (z + c);
        }
        product
    }

    /// The Lean's `rowBasis cs lanes z i`.
    fn row_basis(&self, depth: usize, lanes: usize, z: F, i: usize) -> F {
        powers(i % lanes, z) * self.novel(depth, i / lanes, powers(lanes, z))
    }

    /// The DEEP row at `z` for a message of `len` entries.
    fn deep_row(&self, len: usize, lanes: usize, z: F) -> Vec<F> {
        let depth = (len / lanes).ilog2() as usize;
        (0..len)
            .map(|i| self.row_basis(depth, lanes, z, i))
            .collect()
    }

    /// The Lean's `encoded`: the row at the point `r` of a message of
    /// `lanes` lanes with `degree` active coefficients each.
    fn encoded(&self, message: &[F], lanes: usize, degree: usize, r: F) -> Vec<F> {
        let depth = (message.len() / lanes).ilog2() as usize;
        assert!(degree <= 1 << depth);
        (0..lanes)
            .map(|l| {
                let mut sum = F::ZERO;
                for i in 0..degree {
                    sum += message[i * lanes + l] * self.novel(depth, i, r);
                }
                sum
            })
            .collect()
    }
}

/// The Lean's `combine`: the sum of the equations' rows and of their
/// values, each times its weight.
fn combine(equations: &[(&[F], F)], gamma: &[F]) -> (Vec<F>, F) {
    assert_eq!(equations.len(), gamma.len());
    let mut row = vec![F::ZERO; equations[0].0.len()];
    let mut value = F::ZERO;
    for (&(weights, claim), &g) in equations.iter().zip(gamma) {
        assert_eq!(weights.len(), row.len());
        for (entry, &weight) in row.iter_mut().zip(weights) {
            *entry = lin(*entry, weight, g);
        }
        value += g * claim;
    }
    (row, value)
}

/// SplitMix64, for the words and weights of an opening.
struct Stream(u64);

impl Stream {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn random(&mut self) -> F {
        F::from_bits(u128::from(self.word()) << 64 | u128::from(self.word()))
    }
}

/// A sample of `count` positions below `positions`: both ends and a stride.
pub(super) fn sample(positions: usize, count: usize) -> Vec<usize> {
    let mut sample: Vec<_> = (0..count)
        .map(|i| i * (positions - 1) / (count - 1))
        .collect();
    sample.dedup();
    sample
}

/// Prove an opening with `policy`, and compare what the prover held and
/// sent at each step with the reference.
fn check(policy: Policy, seed: u64) {
    const ROWS: usize = 12;
    let mut stream = Stream(seed);
    let words: Vec<_> = (0..policy.data_words).map(|_| stream.random()).collect();
    let weights = PackedWeights::for_test(policy.data_words, || stream.random());
    let (message, masking_seed) = policy.prepare_message(&words).unwrap();
    let params = policy.initial_params();
    let oracle = params.commit(&message, None);
    let root: Hash = oracle.root();
    let binding = policy.bind(root, &message, masking_seed);
    let extended = policy
        .mask_layout()
        .extend_weights(&weights.clone().into_dense(), &masking_seed)
        .unwrap();
    let claim = || PackedClaim {
        root,
        binding: &binding,
        context: [7; 32],
        weights: weights.clone(),
        target: dot(&extended, &message),
    };
    // The binding points are read from the root and the masking seed
    // before there is a statement, and another root or seed gives others.
    let binding_points = policy.binding_points(root, &masking_seed);
    assert_eq!(binding_points.len(), super::BINDING_SAMPLES);
    let mut other = root;
    other[0] ^= 1;
    assert!(policy.binding_points(other, &masking_seed) != binding_points);
    let mut other = masking_seed;
    other[31] ^= 1;
    assert!(policy.binding_points(root, &other) != binding_points);
    let (proof, events) = traced(|| prove(&policy, claim(), &message, &oracle).unwrap());
    assert!(super::verify(&policy, claim(), &proof));

    let reference = Reference::new(policy.packed_log);
    // The codes of the two levels, and the lanes and active coefficients
    // of a row of each.
    let second = policy.params(1, policy.packed_log - params.lanes_log);
    let levels = [params, second];
    let degree = |level: usize| policy.code_dimension(&levels[level]);
    let point = |position: usize| F::from_bits(position as u128);

    // The first tree commits to the rows of the model, in leaf order: the
    // rows of the reference open under its root.
    let lanes = params.lanes();
    let positions = sample(params.positions(), 4 * ROWS);
    let rows: Vec<_> = positions
        .iter()
        .map(|&p| reference.encoded(&message, lanes, degree(0), point(p)))
        .collect();
    assert!(oracle.rows(&positions) == rows.concat());
    let leaves = |rows: &[Vec<F>]| -> Vec<Hash> {
        rows.iter()
            .map(|row| commitment::hash_leaf(row, None))
            .collect()
    };
    let siblings = oracle.open(&positions);
    let opens = |rows: &[Vec<F>]| {
        commitment::verify(
            root,
            params.positions(),
            &positions,
            &leaves(rows),
            &siblings,
        )
    };
    assert!(opens(&rows));
    let mut changed = rows.clone();
    changed[ROWS][lanes - 1] += F::ONE;
    assert!(!opens(&changed));
    // The message is zero past the active coefficients of its lanes.
    assert!(message[degree(0) * lanes..].iter().all(|&w| w == F::ZERO));
    assert!(message[..degree(0) * lanes].iter().any(|&w| w != F::ZERO));

    let mut folds = [0; 2];
    let mut queried = [false; 2];
    let mut switched = false;
    let mut held: Option<&State> = None;
    let mut opened: Option<&Queries> = None;
    // The message the second tree commits to, once the switch has passed.
    let mut second: Option<&Vec<F>> = None;
    for (step, event) in events.iter().enumerate() {
        match event {
            Event::Initial(initial) => {
                assert_eq!(step, 0);
                assert!(initial.root == root && initial.seed == masking_seed);
                assert!(initial.points == binding_points);
                assert!(initial.weights == extended);
                assert!(initial.after.message == message);
                check_initial(&reference, lanes, &binding, initial);
                held = Some(&initial.after);
            }
            Event::Fold(fold) => {
                check_fold(&reference, &levels, &degree, fold, ROWS);
                assert_eq!(fold.fold, folds[fold.level]);
                folds[fold.level] += 1;
                // A fold starts from what the step before it left: the fold
                // before it, the first batch, or the switch's batch.
                let held = held.unwrap();
                assert!(held.message == fold.before.message);
                assert!(held.weights == fold.before.weights);
                assert!(held.claim == fold.before.claim);
            }
            Event::Queries(queries) => {
                check_queries(&reference, &levels, &degree, queries);
                queried[queries.level] = true;
                opened = Some(queries);
                if let Some(message) = second.filter(|_| queries.level == 1) {
                    // Every row the prover opens of the second tree is the
                    // row of the model for the message the switch left.
                    let width = levels[1].lanes();
                    let rows = queries.opened.chunks_exact(width);
                    assert_eq!(rows.len(), queries.indices.len());
                    for (&position, row) in queries.indices.iter().zip(rows) {
                        let expected =
                            reference.encoded(message, width, degree(1), point(position));
                        assert!(row == expected);
                    }
                }
            }
            Event::Switch(switch) => {
                assert_eq!(switch.level, 0);
                assert!(!switched);
                switched = true;
                let held = held.unwrap();
                assert!(held.message == switch.before.message);
                assert!(held.weights == switch.before.weights);
                assert!(held.claim == switch.before.claim);
                let queries = opened.filter(|queries| queries.level == 0).unwrap();
                check_switch(&reference, &policy, &levels, &degree, queries, switch);
                second = Some(&switch.after.message);
            }
        }
        // What the next step starts from.
        held = match event {
            Event::Initial(initial) => Some(&initial.after),
            Event::Fold(fold) => Some(&fold.after),
            Event::Queries(_) => held,
            Event::Switch(switch) => Some(&switch.after),
        };
    }
    assert_eq!(folds, levels.map(|code| code.lanes_log));
    assert_eq!(queried, [true; 2]);
    assert!(switched && second.is_some());
}

/// The batch before the first fold against the model: the binding values
/// are the sixteen-lane rows at the binding points, and the batch is
/// `combine` of the statement's equation and the two binding equations.
fn check_initial(reference: &Reference, lanes: usize, binding: &super::Binding, initial: &Initial) {
    let message = &initial.after.message;
    assert_eq!(lanes, 16);
    let (encoded, _) = binding.values.as_chunks();
    let values: Vec<_> = encoded.iter().copied().map(F::from_bytes).collect();
    assert!(initial.values == values);
    assert_eq!(initial.points.len(), values.len());
    let rows: Vec<_> = initial
        .points
        .iter()
        .map(|&z| reference.deep_row(message.len(), lanes, z))
        .collect();
    for ((row, &value), &z) in rows.iter().zip(&values).zip(&initial.points) {
        assert!(dot(message, row) == value);
        // The row over the lanes is not the row of one long lane.
        assert!(dot(message, &reference.deep_row(message.len(), 1, z)) != value);
    }
    assert!(dot(message, &initial.weights) == initial.target);

    assert_eq!(initial.gamma.len(), 1 + rows.len());
    let mut equations = vec![(initial.weights.as_slice(), initial.target)];
    equations.extend(
        rows.iter()
            .zip(&values)
            .map(|(row, &value)| (row.as_slice(), value)),
    );
    let (weights, claim) = combine(&equations, &initial.gamma);
    assert!(initial.after.weights == weights);
    assert!(initial.after.claim == claim);
    assert!(dot(message, &weights) == claim);

    // Fold 0 reads the batched weights at their even and their odd places,
    // which is each binding row at the even and the odd lanes.
    let (w0, w1) = halves(&weights);
    let (f0, f1) = halves(message);
    assert!(dot(&f0, &w0) + dot(&f1, &w1) == claim);
    for (row, &z) in rows.iter().zip(&initial.points) {
        // The even lanes of a row are the row over half the lanes at the
        // square of the point, and the odd lanes are `z` times them.
        let (even, odd) = halves(row);
        assert!(even == reference.deep_row(message.len() / 2, lanes / 2, z * z));
        assert!(odd.iter().zip(&even).all(|(&b, &a)| b == z * a));
    }
}

/// The switch to the second tree against the model: its rows, its pins and
/// the batch of the claim with the pins and the queried rows.
fn check_switch(
    reference: &Reference,
    policy: &Policy,
    levels: &[super::Code; 2],
    degree: &dyn Fn(usize) -> usize,
    queries: &Queries,
    switch: &Switch,
) {
    let code = levels[1];
    let lanes = code.lanes();
    let message = &switch.before.message;
    assert!(switch.after.message == *message);
    assert!(queries.message == *message);
    assert_eq!(message.len(), 1 << code.message_log);
    let point = |position: usize| F::from_bits(position as u128);

    // The second tree commits to the rows of the model in the second code,
    // in leaf order, each hashed after its salt.
    let active = degree(1);
    assert!(message[active * lanes..].iter().all(|&w| w == F::ZERO));
    assert!(message[..active * lanes].iter().any(|&w| w != F::ZERO));
    assert_eq!(switch.sample, sample(code.positions(), SWITCH_ROWS));
    let rows: Vec<_> = switch
        .sample
        .iter()
        .map(|&p| reference.encoded(message, lanes, active, point(p)))
        .collect();
    assert!(switch.rows == rows.concat());
    assert_eq!(switch.salts.len(), rows.len());
    let opens = |rows: &[Vec<F>], salted: bool| {
        let leaves: Vec<Hash> = rows
            .iter()
            .zip(&switch.salts)
            .map(|(row, salt)| commitment::hash_leaf(row, salted.then_some(salt)))
            .collect();
        commitment::verify(
            switch.root,
            code.positions(),
            &switch.sample,
            &leaves,
            &switch.siblings,
        )
    };
    assert!(opens(&rows, true));
    assert!(!opens(&rows, false));
    let mut changed = rows.clone();
    changed[rows.len() / 2][lanes - 1] += F::ONE;
    assert!(!opens(&changed, true));
    // A row is at its own leaf: the rows of the next positions do not open.
    let shifted: Vec<_> = switch
        .sample
        .iter()
        .map(|&p| reference.encoded(message, lanes, active, point(p ^ 1)))
        .collect();
    assert!(!opens(&shifted, true));

    // The pins: ordinary rows of the one message, as many as the policy's
    // second level asks for.
    let security = policy.security(&code, 1);
    assert_eq!(
        switch.points.len(),
        security.binding_samples(code.message_log)
    );
    assert_eq!(switch.pins.len(), switch.points.len());
    assert_eq!(switch.values.len(), switch.points.len());
    let pins: Vec<_> = switch
        .points
        .iter()
        .map(|&z| reference.deep_row(message.len(), 1, z))
        .collect();
    assert!(switch.pins == pins);
    for (row, &value) in pins.iter().zip(&switch.values) {
        assert!(dot(message, row) == value);
    }

    // A queried row of the first tree, folded, is the message at the row's
    // point: the equation of a row has the shape of a pin's.
    let first = levels[0];
    let table = equality_table(&queries.challenges);
    let opened = queries.opened.chunks_exact(first.lanes());
    let query_rows: Vec<_> = queries
        .indices
        .iter()
        .map(|&p| reference.deep_row(message.len(), 1, point(p)))
        .collect();
    assert_eq!(queries.folded.len(), query_rows.len());
    for ((row, opened), &folded) in query_rows.iter().zip(opened).zip(&queries.folded) {
        assert!(dot(opened, &table) == folded);
        assert!(dot(message, row) == folded);
    }

    // The batch: `combine` of the claim's equation, the pins' and the rows'.
    assert_eq!(switch.gamma.len(), 1 + pins.len() + query_rows.len());
    let mut equations = vec![(switch.before.weights.as_slice(), switch.before.claim)];
    equations.extend(
        pins.iter()
            .zip(&switch.values)
            .map(|(row, &v)| (row.as_slice(), v)),
    );
    equations.extend((query_rows.iter().zip(&queries.folded)).map(|(row, &v)| (row.as_slice(), v)));
    let (weights, claim) = combine(&equations, &switch.gamma);
    assert!(switch.after.weights == weights);
    assert!(switch.after.claim == claim);
    assert!(dot(message, &weights) == claim);
}

/// One fold against the model.
fn check_fold(
    reference: &Reference,
    levels: &[super::Code; 2],
    degree: &dyn Fn(usize) -> usize,
    fold: &Fold,
    rows: usize,
) {
    let Fold {
        level,
        points,
        x,
        before,
        after,
        ..
    } = fold;
    let (level, x) = (*level, *x);
    let code = levels[level];
    // The lanes of the message before the fold and after it.
    let lanes = code.lanes() >> fold.fold;
    assert_eq!(
        before.message.len(),
        lanes << (code.message_log - code.lanes_log)
    );
    assert_eq!(after.message.len(), before.message.len() / 2);
    assert_eq!(before.weights.len(), before.message.len());
    assert_eq!(after.weights.len(), after.message.len());

    // The claim the fold inherits is the inner product at its two ends.
    let (f0, f1) = halves(&before.message);
    let (w0, w1) = halves(&before.weights);
    assert!(dot(&f0, &w0) + dot(&f1, &w1) == before.claim);
    assert!(dot(&before.message, &before.weights) == before.claim);

    // The DEEP rows: interleaved over the lanes that remain for the first
    // fold of the first level, ordinary for the others.
    let deep_lanes = if level == 0 && fold.fold == 0 {
        lanes / 2
    } else {
        1
    };
    let deep: Vec<_> = points
        .iter()
        .map(|&z| reference.deep_row(after.message.len(), deep_lanes, z))
        .collect();
    // The responses are the DEEP rows at the two ends.
    assert_eq!(fold.deep_evaluations.len(), 2 * points.len());
    for (row, pair) in deep.iter().zip(fold.deep_evaluations.chunks_exact(2)) {
        assert!(dot(&f0, row) == pair[0]);
        assert!(dot(&f1, row) == pair[1]);
    }

    // The round's coefficients and its claim.
    let sum = |a: &[F], b: &[F]| -> Vec<F> { a.iter().zip(b).map(|(&a, &b)| a + b).collect() };
    let [constant, square] = fold.polynomial;
    assert!(constant == dot(&f0, &w0));
    assert!(square == dot(&sum(&f0, &f1), &sum(&w0, &w1)));
    let round = round_claim(constant, before.claim, square, x);

    // The message after the fold is `lin` of its ends, and so are the
    // weights, with which it has the round's claim.
    let message = self::fold(&before.message, x);
    let weights = self::fold(&before.weights, x);
    assert!(after.message == message);
    assert!(dot(&message, &weights) == round);
    for (row, pair) in deep.iter().zip(fold.deep_evaluations.chunks_exact(2)) {
        assert!(dot(&message, row) == lin(pair[0], pair[0] + pair[1], x));
    }

    // The batch: `combine` of the round's equation and the DEEP equations.
    assert_eq!(fold.gamma.len(), points.len() + 1);
    let mut batched = vec![F::ZERO; weights.len()];
    let mut claim = F::ZERO;
    let equations = core::iter::once((&weights, round)).chain(
        deep.iter()
            .zip(fold.deep_evaluations.chunks_exact(2))
            .map(|(row, pair)| (row, lin(pair[0], pair[0] + pair[1], x))),
    );
    for ((row, value), &g) in equations.zip(&fold.gamma) {
        for (entry, &weight) in batched.iter_mut().zip(row) {
            *entry = lin(*entry, weight, g);
        }
        claim += g * value;
    }
    assert!(after.weights == batched);
    assert!(after.claim == claim);
    assert!(dot(&after.message, &after.weights) == after.claim);

    // The fold of a row is the row of the fold: lane `2 l` with `2 l + 1`.
    let active = degree(level);
    assert!(
        after.message[active * lanes / 2..]
            .iter()
            .all(|&w| w == F::ZERO)
    );
    for position in sample(code.positions(), rows) {
        let r = F::from_bits(position as u128);
        let row = reference.encoded(&before.message, lanes, active, r);
        let folded = reference.encoded(&after.message, lanes / 2, active, r);
        assert!(self::fold(&row, x) == folded);
        if lanes >= 4 {
            // Lane `l` with `l + lanes / 2` is another map.
            let (low, high) = row.split_at(lanes / 2);
            let split: Vec<_> = (low.iter().zip(high))
                .map(|(&u, &v)| lin(u, u + v, x))
                .collect();
            assert!(split != folded);
        }
    }
}

/// The rows a level opens against the model.
fn check_queries(
    reference: &Reference,
    levels: &[super::Code; 2],
    degree: &dyn Fn(usize) -> usize,
    queries: &Queries,
) {
    let code = levels[queries.level];
    let lanes = code.lanes();
    assert_eq!(queries.challenges.len(), code.lanes_log);
    assert_eq!(queries.opened.len(), queries.indices.len() * lanes);
    assert_eq!(
        queries.message.len(),
        1 << (code.message_log - code.lanes_log)
    );
    // The verifier folds a row with the equality table of the challenges.
    let table = equality_table(&queries.challenges);
    let rows = queries.opened.chunks_exact(lanes);
    for ((&position, row), &folded) in queries.indices.iter().zip(rows).zip(&queries.folded) {
        let r = F::from_bits(position as u128);
        // One fold after another, each of adjacent lanes.
        let mut lane = row.to_vec();
        for &x in &queries.challenges {
            lane = fold(&lane, x);
        }
        assert!(lane == [folded]);
        assert!(dot(row, &table) == folded);
        // The row that remains is the row of the folded message.
        let active = degree(queries.level);
        assert!(reference.encoded(&queries.message, 1, active, r) == [folded]);
    }
}

/// The reference's `novel` has the two properties that make a lane's row a
/// codeword's: factor `i` is zero on the points below `X^i` and one on the
/// points from `X^i` to below `X^(i+1)`, and entry `j` is the product of
/// the factors at the bits of `j`. It agrees with the prover's basis.
#[test]
fn the_reference_basis_is_the_tensor_of_its_factors() {
    const LOG: usize = 6;
    let reference = Reference::new(LOG);
    let basis = super::NovelBasis::new(LOG);
    for i in 0..LOG {
        for point in 0..2usize << i {
            let value = reference.novel(LOG, 1 << i, F::from_bits(point as u128));
            let expected = if point < 1 << i { F::ZERO } else { F::ONE };
            assert!(value == expected, "factor {i} at {point}");
        }
    }
    let mut stream = Stream(3);
    for z in (0..1 << LOG)
        .map(F::from_bits)
        .chain((0..8).map(|_| stream.random()))
    {
        let at = basis.at(LOG, z);
        assert_eq!(at.len(), 1 << LOG);
        for (j, &entry) in at.iter().enumerate() {
            let mut product = F::ONE;
            for i in (0..LOG).filter(|i| j >> i & 1 == 1) {
                product *= reference.novel(LOG, 1 << i, z);
            }
            assert!(reference.novel(LOG, j, z) == product);
            assert!(entry == product);
            // A shorter list of constants reads the same low bits.
            if j < 8 {
                assert!(reference.novel(3, j, z) == product);
            }
        }
    }

    assert!(powers(0, F::from_bits(5)) == F::ONE);
    assert!(powers(3, F::from_bits(2)) == F::from_bits(8));
    let z = stream.random();
    assert!(reference.row_basis(3, 8, z, 13) == powers(5, z) * reference.novel(3, 1, powers(8, z)));
    assert!(reference.row_basis(3, 1, z, 5) == reference.novel(3, 5, z));
    let [a, t, c] = [3, 5, 9].map(F::from_bits);
    assert!(round_claim(a, t, c, F::ZERO) == a);
    assert!(round_claim(a, t, c, F::ONE) == a + t);
    assert!(lin(a, t, c) == a + c * t);
}

/// Eight lanes in the second level's rows, and a first level of sixteen.
#[test]
fn the_prover_computes_the_maps_of_the_model() {
    check(
        Policy::new(13, [4, 7], 13, 3, 3_700, Some([12, 10])).unwrap(),
        11,
    );
}

/// Sixteen lanes at both levels, as the payment keys have, without a raise
/// and with one. A raise changes the work of a fold and none of its maps.
#[test]
fn the_prover_computes_the_maps_of_the_model_with_wide_second_rows() {
    let policy = Policy::new(15, [6, 8], 18, 4, 28_000, Some([14, 10])).unwrap();
    check(policy, 12);
    let raised = policy.with_fold_raise(16).unwrap();
    assert_eq!(raised.fold_raise(), 16);
    check(raised, 13);
}
