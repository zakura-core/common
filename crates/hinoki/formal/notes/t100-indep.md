# t100-indep: the independence hypotheses derived, and the two-tier form of the main theorem

Scope: (1) derive D_int, H-ind and H-pos (hypotheses of `row-condition.md`, `k0.md`, `level1.md`) for the
HONEST prover from the random-oracle model, for the Fiat-Shamir transcript as implemented; (2) restate
Theorem 1 of `docs/zk-unsalted.md` (section 3, proof in section 4) in two-tier form with the per-row
guarantee d_x >= 2, and check the Lean side. Profile: Recovery stand-in
`Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, single proof.

Code read for this note (read, not run): `src/transcript/mod.rs` (all), `src/suite.rs` l.1-110,
`src/pcs/beep/mod.rs` (all; line numbers below refer to it), `src/pcs/beep/compact_mask.rs` (all),
`src/pcs/mod.rs` l.242-432, `src/proof/mod.rs` l.204-219, `src/proof/prover.rs` l.75-125,
`src/binary_field.rs` l.14-28, `src/pcs/commitment.rs` l.84-90, 585-622, `src/transcript/blake2s_avx2.rs`
l.269-331. NOT read: the pre-BEEP reductions (`proof/reductions/*`, `pcs/bitz/*`, `ring_switch`), the lowmem
and device prover paths. No Rust, Lean or doc file was changed; nothing was committed.

Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/t100/indep/`
(`transcript_model.py` + `.log`, `indep_numbers.py` + `.log`, `Scratch.lean` + `lean_scratch.log`).

Status words: PROVED (complete argument here), PROVED-MOD (complete except for named hypotheses),
READ (code fact), CHECKED (exact computation, named log), INHERITED (taken from another note or the
document, not re-audited), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**Not proved / limits, first.**

1. Everything in part 1 is in an IDEAL-HASH model (section 2): BLAKE2s under personalisation `HinokiS1` is
   a random function on byte strings, BLAKE2Xs is an independent random function from 32-byte digests to
   streams, the keyed BLAKE2Xs streams are independent random functions of their key. This is hypothesis
   A1 of the document made concrete. It is an idealisation, not a theorem about BLAKE2s.
2. The derivation is for the honest prover of ONE proof with fresh independent seeds (A2). It says
   nothing for a prover that chooses its seed or grinds (irrelevant for zero knowledge, relevant if anyone
   reuses these bounds for soundness), nothing for several proofs under one oracle, and nothing for the
   lowmem / device paths.
3. Independence of the packed opening weights q from the mixer rests on one INHERITED code fact that I
   did not re-read: every pre-BEEP prover message, and every pre-BEEP abort, is a function of the data D
   and of transcript answers only (document section 2.1, "Only `beep::commit`, `Policy::bind` and
   `beep::prove` read m").
4. Part 2 is a restatement. The two-tier theorem is still conditional on A4 (clear-view zero knowledge,
   OPEN, also needed with salts) and on a bound eps_bad for the bad event E_2 that NO note proves yet:
   the existing notes bound "class B" (d >= 1), not "d <= 1". For a position-free leaf hash the pair
   clause is in addition needed at pair rank >= 2 and has no bound at all (not even at pair rank >= 1).
5. Nothing new is machine-checked in the repository. A scratch Lean file outside the repository was
   compiled against the existing library (section 9).

**Proved here.**

| statement | status | number |
|---|---|---|
| Proposition IND: in the ideal-hash model the honest prover's (pad selection pi, scales s, pads r, 135 field challenges, Q0, Q1) are mutually independent with the stated marginals, up to statistical distance eps_coll | PROVED (sections 3-5); code facts READ; hash-input schedule CHECKED | eps_coll <= 2^-240.7 for the BEEP layer alone, <= 2^-217 with 2^20 pre-BEEP squeezes; exactly 0 if the transcript hash is one monolithic oracle |
| D_int, H-ind, H-pos are consequences of A1 + A2 + the READ facts, not extra hypotheses | PROVED-MOD item 3 above for the part of D_int that concerns q | no change to any number of `k0.md` / `level1.md` |
| "Genuinely not independent": nothing, within one honest proof. Header binding points, positions-after-challenges, grinding, x_0 != 0, distinct positions, scale rejection are all exact; the only quantitative deviations are eps_coll and the mixer's modulo bias | PROVED | bias factor 1 + 2^-38.21 (2,048 pads), 2^-37.88 (2,560), 2^-37.62 (3,072), 2^-37.24 (4,096) |
| Lemma K: the Fiat-Shamir leaf term has 2^-k0 <= 2^-256 (1 + 2^-760) for every pad selection, with no rank hypothesis | PROVED (section 7.2) | k_0 >= 255.99 |
| Theorem 2T (two-tier): Pr[E_2] <= eps_bad + eps_coll; for every D, joint-with-not-E_2 advantage <= eps_int + (Q_L + n_S + 65) gamma_2 + delta_2 + eps_fs + eps_prg | PROVED-MOD A1-A4 (section 7); it is Theorem 1 with Good replaced by not-E_2 | gamma_2 = 2^-238.42 per query (position-free), 2^-256 (position-bound, delta_2 = 0); delta_2 = 2^-222.68 if pair rank >= 2 (unproved) |
| Proposition FL: Pr[E_2] >= 2^-65.70 (rows 0 and 1 of the level-1 tree with 6 opened positions in their octet); d_x <= 7 - k_pos(x) for all public data | upper bound on d PROVED from Theorem A (i) of `level1.md`; "not class S" PROVED-MOD inherited Theorem P, 5.2', R, matching tail (section 6.1) | 2^-65.70 <= Pr[E_2]; compare Pr[n_max >= 6] = 2^-65.39 |
| Lean: all four leaf-hiding theorems of `Main.lean` are parametric in d and cover d = 2 as they stand; `Numbers.lean` has no d = 2 numerals; five one-line additions suffice | CHECKED (scratch compile, 0 errors) | section 9 |

**The main negative finding (section 6.1).** The bad event as specified, "some unopened row is neither
class S nor has excess >= 2", has probability AT LEAST 2^-65.70 for the present protocol, whatever the
pad count: d_x <= 7 - k_pos(x) holds for every public datum (pads cannot raise it), and with exactly 6
opened level-0 positions in octet 0 (or octet 1) the unopened level-1 row 0 (row 1) has d = 1 and is not
class S. So tier 1 at 2^-100 cannot be met for E_2 by better proofs or more pads; it needs a change of
protocol (for instance never querying the 128 lowest level-0 positions) or of the criterion (a middle
tier in which at most a few named rows have d = 1). PROVED-MOD the inherited results listed there.

**Findings that the orchestrator should not lose** (sections 6, 7.4, 8): (a) with the stand-in data size 30,100 a
pad region of 3,072 or 4,096 words does not fit in 2^15 words and `Policy::new` silently moves to 2^16
words; 2,560 fits but removes the zero region [2048,2560) on which the level-1 analysis is built;
(b) Theorem R's Schwartz-Zippel term uses the column count 2,048 where the row count (<= 1,166) is enough,
which moves it from 2^-99.4 to 2^-100.2 and makes it independent of the pad count; (c) with d >= 1 only,
the position-free pair term is 2^-94.7 per proof, above 2^-100, so the two-tier target forces either a
position-bound leaf hash or a pair-rank >= 2 statement.

---------------------------------------------------------------------------------------------------
## 1. The transcript as implemented (READ; model CHECKED against the crate's pinned vectors)

**State.** `Blake2sTranscript` is one BLAKE2s state with personalisation `HinokiS1`
(`suite::domain`), initialised with `len(label) as u64 LE || label`. Write P for the byte string absorbed
so far.

* `absorb_slice(m)`: P <- P || 0x00 || len(m) as u64 LE || m. `absorb_fields` is the same per 16-byte field.
* `fill_sampling_bytes(n)` (a *squeeze*): P <- P || 0x01 || n as u64 LE; d := BLAKE2s_HinokiS1(P);
  out := first n bytes of BLAKE2Xs(d) (`suite::expand`: root = BLAKE2s(node_offset = 0xFFFF << 32)(d),
  block i = BLAKE2s(fanout 0, depth 0, leaf 32, node_offset (0xFFFF << 32) | i, inner 32)(root));
  P <- P || out. `field()` is a squeeze of 16 bytes mapped by `F128::from_bytes` = `u128::from_le_bytes`,
  a bijection onto F (no rejection, no modulo).
* `grind(bits)`: d := BLAKE2s_HinokiS1(P) (no marker byte); the nonce is the least n with
  BLAKE2s_HinokiS1(len || "Halo2 BitZ opening proof of work v1" || d || bits as u32 LE || n as u64 LE)
  having >= `bits` leading zero bits in its first 8 bytes read little-endian; then `absorb_slice(n)`.
  (The AVX2 and parallel searches return the smallest valid nonce, `blake2s_avx2.rs` l.316-317. Nothing
  below depends on "smallest": any rule that is a function of work-hash values gives the same result.)

CHECKED: `transcript_model.py` re-implements exactly this (with its own BLAKE2s compression function,
tested against `hashlib` where `hashlib` accepts the parameters) and reproduces the two vectors pinned in
the crate's tests: nonce 908 for "abc" at 12 bits, and the four challenges after 513 absorbed fields
(`transcript/mod.rs` tests `opening_work_binds_the_nonce_and_difficulty`,
`batched_fields_match_pinned_challenges`). So the description above is the implemented construction, not
only a reading of it.

**Other hash uses of the prover.** Mixer stream (`compact_mask.rs` l.53-57): BLAKE2Xs of
BLAKE2s_HinokiS1(len || "Halo2 BEEP compact mixer v1" || mixer_seed). Pads and binary masks
(`random_fields`, l.478-491): keyed BLAKE2Xs with a fresh 32-byte key each and the message
"Hinoki/S1/field-masks" (no personalisation). Leaf and node hashes use other personalisations
(`commitment.rs`).

**Order of the honest prover** (`proof/prover.rs` l.75-82, `pcs/mod.rs` l.250-283, 349-399, and
`prove_or_verify` l.769-1005):

1. mixer seed (fresh), mixer stream -> (pi, s); pad seed (fresh) -> r; message m; tree, root R_0.
2. *Binding transcript* (label "Halo2 BEEP witness binding v1"; l.259-263): absorb R_0, frame,
   data_words, mixer seed; squeeze the 2 header binding points z_1, z_2. Binding values <m, w(z_i)>.
3. *Pre-BEEP transcripts* (labels "Halo2 BitZ circuit proof v1", the fp64 reduction label,
   "Halo2 BitZ ring switch v1"): each absorbs R_0 and the binding (mixer seed and values) before its
   first squeeze (`proof/mod.rs` l.204-219, `pcs/mod.rs` l.330-347). Output: the packed weights q, the
   target, and `context` (a 32-byte squeeze).
4. *Opening transcript* (label "Halo2 BEEP opening v1"): absorb R_0, frame, data_words, mixer seed,
   binding values, context, the 2^15 extended weights ext_s(q), target (l.792-796). Then, in this order
   (W = a grind; counts for the stand-in):
   W(13); 3 batching scalars (l.801);
   fold 0: 6 DEEP points, [absorb 12 + 2 values], W(17), x_0 (abort if 0, l.867), W(13), 7 batching scalars;
   fold 1: 6, W(17), x_1, W(13), 7; fold 2: 5, W(17), x_2, W(13), 6; fold 3: 5, W(17), x_3, W(13), 6;
   [absorb the level-1 root]; 2 level-1 pin points (l.915-919); [absorb 2 pin claims]; W(18);
   level-0 position draws until 37 distinct (l.715-721, 938); [absorb 592 opened values, siblings];
   W(9); 40 batching scalars (l.983: 1 + 2 + 37);
   folds 4, 5, 6: each 5 DEEP points, W(16), x_f, W(9), 6 batching scalars;
   [absorb the 256 final words]; W(18); level-1 position draws until 28 distinct.

Inventory (CHECKED, `transcript_model.log`; it agrees with `k0.md` section 2): 2 header binding points +
37 DEEP points + 2 pin points + 7 fold challenges + 87 batching scalars = **135 field challenges**; 65
position draws plus duplicates; 18 grinds; 198 squeezes in the opening transcript when no position draw
repeats, 2 in the binding transcript; 219 hash finalisations in all (198 + 18 + 2 + mixer).

In the unsalted variant the 65 salts are simply not absorbed; nothing else in this list changes.

---------------------------------------------------------------------------------------------------
## 2. The model

**(M) Ideal hash model.** Independent uniformly random functions:

* H : {0,1}* -> {0,1}^256 (BLAKE2s with personalisation `HinokiS1`): transcript finalisations, the mixer
  digest, the work hash.
* X : {0,1}^256 -> byte streams (unkeyed BLAKE2Xs, `suite::expand`).
* X_k : for each 256-bit key k an independent uniform stream (keyed BLAKE2Xs; pads, binary masks).
* H_L, H_N: leaf and node hash (not used in part 1 beyond "independent of the above").

A squeeze returns X(H(P)). The *monolithic* variant of the document (A1, section 2.2: "H_T: all transcript
hashing") treats P -> X(H(P)) as one random function H_T; then eps_coll below is 0.

**(A2)** mixer seed, pad seed, binary-mask seed: uniform on {0,1}^256, mutually independent, independent
of the witness and of the oracles.

**(A3-read)** the code facts of section 1, plus the INHERITED fact of item 3 of the verdict.

The object of study is the honest prover's *public datum* omega = (pi, s, all challenges, Q0, Q1, q) and
its pads r, as random variables on the probability space (seeds, oracles). No distinguisher appears: the
law of omega in the real experiment does not depend on what anybody else queries.

---------------------------------------------------------------------------------------------------
## 3. Two lemmas

**Lemma LS (lazy sampling for non-repeating adaptive queries; PROVED, standard).** Let f : X -> Y be a
uniformly random function, Y finite, and rho a random variable independent of f. Let a procedure make
queries x_1, x_2, ... to f, where x_i is a deterministic function of (rho, y_1, .., y_{i-1}), y_j = f(x_j),
and suppose that for every value of rho and every sequence of answers the queries are pairwise distinct.
Then for every i, conditionally on (rho, y_1, .., y_{i-1}) and on the i-th query being made, y_i is uniform
on Y. Equivalently there are i.i.d. uniform u_1, u_2, ... independent of rho with y_i = u_i for every query
made. The number of queries may be random and unbounded.

Proof. Fix rho and y_1..y_{i-1} with positive probability. Then x_1, .., x_i are determined and distinct,
and for a uniform random function the values at distinct points are independent and uniform:
Pr[f(x_i) = y | f(x_j) = y_j, j < i] = 1/|Y|. QED

**Lemma U (distinct draws give a uniform subset; PROVED; small cases CHECKED).** Let v_1, v_2, ... be
i.i.d. uniform on [n], n >= c, and let S be the set of the first c distinct values. Then S is a uniform
c-subset of [n], the loop stops almost surely, and S is independent of anything independent of (v_i).

Proof. Each draw is new with probability >= 1 - (c-1)/n > 0, so the loop stops a.s. The law of (v_i) is
invariant under every permutation of [n], and S is an equivariant function of (v_i), so the law of S is a
permutation-invariant distribution on c-subsets, i.e. uniform. QED
CHECKED exactly by an absorbing-chain computation in rationals for (n, c) = (8, 3) and (16, 4)
(`indep_numbers.log` section 3).

---------------------------------------------------------------------------------------------------
## 4. The hash inputs of one honest proof are distinct strings

**Lemma DI (PROVED; schedule CHECKED).** For every value of the seeds, the witness and the oracles, the
inputs on which the honest prover evaluates H during one proof are pairwise distinct byte strings, except
for literal recomputations of the same value by the same code (the binding points are computed in
`Policy::bind` and again at l.797 from the same input).

Proof. (i) Within one transcript object every finalisation is on the current string P, and P is strictly
longer at every later finalisation: a squeeze appends 9 marker bytes before finalising and its output
after; a grind is followed by the absorption of its nonce (17 bytes) before anything else happens. So
the inputs within one transcript are nested proper prefixes, of pairwise different lengths.
(ii) Different transcript objects, the mixer and the work hash use different labels (binding, opening,
the pre-BEEP labels, "... compact mixer v1", "... proof of work v1"). An input starts with
`len(label) || label`; two different labels give strings that differ within the first 8 + min(len) bytes
(if the lengths differ, in the first 8 bytes; otherwise in the label). (iii) Work-hash inputs for one
grind differ in the nonce; for different grinds they contain different digests or collide on a digest,
which is the event Coll below, not a string coincidence. Each pre-BEEP transcript label is used for one
transcript object per proof (`pcs/mod.rs` l.357, 370; `proof/mod.rs` l.205); that the pre-BEEP code does
not build a second object with the same label and the same absorbed prefix was read only at these call
sites. QED

CHECKED (`transcript_model.py`, 5 runs of the full opening schedule with random prover messages and real
grinding): 219 finalisations, lengths strictly increasing within each transcript, no label a prefix of
another, all digests distinct.

**Event Coll.** Two of the 256-bit H-digests computed during the proof coincide, or two of the three
seeds coincide. By Lemma LS applied to H (inputs distinct by Lemma DI), the digests are i.i.d. uniform, so

    eps_coll := Pr[Coll] <= (E[C(n_fin, 2)] + 3) / 2^256,

n_fin = number of finalisations in the whole proof. For the BEEP layer n_fin = 219 + (duplicate position
draws); Pr[more than 64 duplicates] < 2^-514; so eps_coll <= 2^-240.7 without the pre-BEEP layers,
<= 2^-236.3 with 2^10 pre-BEEP squeezes, <= 2^-217.0 with 2^20 (`indep_numbers.log` section 2). In the
monolithic variant eps_coll <= 3/2^256 (seeds only).

---------------------------------------------------------------------------------------------------
## 5. Proposition IND and the three hypotheses

**Proposition IND (PROVED in model (M) under (A2), (A3-read)).** Consider the honest prover on a fixed
(statement, witness). There is an experiment I ("ideal") at statistical distance at most eps_coll from
the real one, in which the following random variables are MUTUALLY INDEPENDENT, with these laws:

1. r: uniform on F^2048 (the pad words).
2. the mixer's index draws: i.i.d. uniform 64-bit integers, one per mixed word; pi is the function of
   them computed by `Layout::visit` (per final lane a partial Fisher-Yates over the pads with
   `pad % 128 != lane`, index = draw mod remaining).
3. the scales s: i.i.d. uniform on F \ {0}, one per mixed word.
4. each of the 135 field challenges: uniform on F (2 header binding points, 37 DEEP points, 2 level-1 pin
   points, x_0..x_6, 87 batching scalars).
5. Q0: a uniform 37-subset of [2^17]. 6. Q1: a uniform 28-subset of [2^16].
7. the 18 grinding nonces (each geometric with parameter 2^-bits, truncated at 2^64) and the multiset of
   duplicate position draws.
8. the block of all pre-BEEP answers (whatever its internal law) together with the data D and its masks.

The real prover aborts iff x_0 = 0 (probability 2^-128), or in a pre-BEEP step. Conditionally on no
abort, the same statement holds with x_0 uniform on F \ {0} and block 8 conditioned on its own
no-abort event; all other laws are unchanged.

Proof. Run the real experiment with H and X sampled lazily. By Lemma DI and Lemma LS (for H) every
finalisation digest is a fresh uniform 256-bit string. Define experiment I by answering every X-call with
a fresh uniform stream regardless of the digest, and the two keyed streams by independent uniform streams.
The two experiments are identical unless a digest repeats or two seeds are equal, i.e. unless Coll, so
their distance is at most eps_coll.

In I, list the oracle answers in the order of section 1: the mixer stream, the pad stream, the mask
stream, then every squeeze output and every work-hash value. By construction each answer is uniform and
independent of everything that precedes it (seeds, witness, all earlier answers, hence all prover
messages, which are functions of those). Now parse the answers into the variables of the list:

* The mixer stream is consumed left to right: 8 bytes for an index draw, then 16-byte scale candidates
  until one is nonzero (`compact_mask.rs` l.63-77). Each chunk is fresh uniform bytes given all earlier
  chunks, so the index draws are i.i.d. uniform u64, the accepted scales are i.i.d. uniform on F \ {0}
  (rejection of 0 from a uniform candidate), and the two families are independent of each other. The
  number of rejected candidates shifts byte offsets and nothing else.
* Each field challenge is one squeeze of 16 bytes through a bijection: uniform on F given the past.
* The level-0 position draws are consecutive squeezes, each uniform given the past; the position is the
  low 17 bits (`bits() as usize & (positions - 1)`, a power-of-two mask), uniform on [2^17]. By Lemma U,
  Q0 is a uniform 37-subset given the past. The same for Q1 with 16 bits and 28.
* A nonce is a function of work-hash values at inputs that contain the grind digest; these are answers
  distinct from every squeeze answer. The squeeze after a grind is at a new input (it contains the
  absorbed nonce) and is uniform given the past, which includes the nonce.

So every variable of items 1-7 has, conditionally on all variables that precede it in the order of the
run, its fixed marginal law. A family in which each member is independent of its predecessors is
mutually independent, for any order of drawing. Item 8: by (A3-read) the pre-BEEP answers, the data and
the pre-BEEP abort event are functions of oracle answers and seeds disjoint from those of items 1-7.

Abort. {x_0 = 0} is an event of the single variable x_0. Conditioning a product measure on an event of
one coordinate changes that coordinate's law only. QED

**Corollary 5.1 (the hypotheses of the notes).** In experiment I, conditionally on no abort:

* **H-ind** (`k0.md` section 2) holds exactly: conditionally on (Q0, Q1), the 2 header binding points, the
  37 DEEP points, the 2 pin points, x_1..x_6 (x_0 uniform on F \ {0}) and all 87 batching scalars are
  independent and uniform.
* **H-pos** (`level1.md` section 1) holds exactly: Q0 a uniform 37-subset of [2^17], Q1 a uniform 28-subset
  of [2^16], independent of each other, of the challenges and of pi. In particular Q1 is uniform given Q0
  and given every challenge, which is what Lemma 7.2 of `level1.md` needs.
* **D_int** (`row-condition.md` section 2) holds: pi, s and (positions, challenges, q) are mutually
  independent; r is uniform and independent of (omega, D) (the statement of document section 2.5); pi has
  the law of `Layout::visit` with ideal draws. Relative to an unbiased partial Fisher-Yates the density of
  pi is at most prod (1 + n_i / 2^64) over all draws (Pr[u mod n = j] <= (1/n)(1 + n/2^64)):
  1 + 2^-38.21 for 2,048 pads (236 blocks, 2,032 pads per lane), which is the "1 + 2^-38" of the notes
  (CHECKED, `indep_numbers.log` section 4). q is in block 8, so q is independent of (pi, s, r) and of the
  BEEP challenges and positions; its own law is unconstrained, and every bound of the notes is uniform
  in q.

So for the real honest prover every probability computed in the notes under "D_int, H-ind, H-pos" is
correct up to an additive eps_coll: Pr_real[A] <= Pr_I[A] + eps_coll for every event A on (omega, r).
The numbers 2^-98.6 and 2^-58.1 do not change.

**What the hypotheses were worried about, item by item.**

| concern | finding |
|---|---|
| header binding points are a function of (root, seed), not transcript challenges | They are two squeezes of a separate transcript whose input is (R_0, frame, data_words, seed). In one proof this input is new, so z_1, z_2 are independent uniform and independent of pi (a different oracle input, although both contain the seed), of r (the answer is fresh whatever R_0 is) and of every later challenge. They are the same for every opening of one commitment; the implementation opens a commitment once per proof (`prover.rs` l.75-78, `pcs/mod.rs` l.394). |
| positions are drawn after challenges (Q0 after x_0..x_3, the level-0 DEEP points and the pin points; Q1 after everything) | No dependence: each position draw is a fresh answer given the past, and the challenges drawn after Q0 are fresh given Q0. The notes bound challenge events "for a fixed position set, then average"; this is legitimate because the joint law is a product, whatever the order of drawing. The same remark covers the scales and pi, which are fixed BEFORE all challenges while Theorem R randomises them LAST. |
| grinding | The proof-of-work predicate is on the work hash, not on the challenge. The next challenge is a squeeze at an input containing the nonce: fresh. Nonces are independent of everything in items 1-6. |
| x_0 != 0 | The only rejection on a challenge. Exactly the conditioning already written into H-ind; cost 2^-128 of abort probability. |
| modulo bias | None for challenges (16 bytes -> F bijectively) and none for positions (power-of-two mask). Only in the mixer's `u64 % remaining`: factor 1 + 2^-38.21. |
| distinct positions | Lemma U: exact uniform subsets. A raw draw repeats with probability 2^-7.62 (level 0) and 2^-7.44 (level 1); this changes the transcript strings, not any law. |
| scale rejection (s != 0) | Exact: i.i.d. uniform on F \ {0}, independent of pi. |
| two-stage hashing (digest, then XOF) | eps_coll <= 2^-217 (section 4). |

**What is genuinely not independent** (none of it affects a single honest proof):

1. Across several openings of one commitment the header points, pi, s and r would be shared. Not
   reachable in the implementation (one opening per commitment); it would matter for any future
   multi-opening use, where also the view matrix V changes.
2. Several proofs under one oracle are independent only up to seed collisions (2^-256 per pair); the
   document's Theorem 1 is single-proof and so is everything here.
3. A prover who chooses its mixer seed can choose pi (for example one with dead words): pi is uniform
   only because the honest seed is. Zero knowledge is a statement about the honest prover, so this is not
   a gap, but none of the "probability over pi" bounds may be read as holding for adversarial seeds.
4. With the real PRG instead of X_k, r is not independent of anything in the information-theoretic sense
   (256 bits of seed); this is the document's eps_prg hop and is unchanged.

---------------------------------------------------------------------------------------------------
## 6. Tier 1: the bad event

For a public datum omega and an unopened leaf x, d_x is the pad-rank excess of document section 2.6. Each
unopened leaf is S (view-computable; then d_x = 0), B (d_x = 0, not S) or H (d_x >= 1).

    E_2(omega)     := some unopened leaf of either tree is not class S and has d_x <= 1
                    = {some leaf is class B} u {some class-H leaf has d_x = 1}.
    E_2^pf(omega)  := E_2 u {two distinct class-H leaves of the same tree have pair rank <= 1}.

Both are functions of omega alone and are computable from a proof in polynomial time (the verifier's
transcript replay gives omega; the classification is linear algebra; this is what procedure Pi of the
document already does).

    eps_bad := sup over (statement, witness) of Pr_{D_int}[E_2],   eps_bad^pf likewise for E_2^pf.

**Proposition T1 (PROVED in (M), (A2), (A3-read)).** For the real honest unsalted prover, whatever the
distinguisher does, Pr[E_2(omega)] <= eps_bad + eps_coll, and D_int may be replaced by the product
experiment I of Proposition IND when eps_bad is computed.

Proof. omega is a function of the seeds and the oracles only; apply Proposition IND. D_int of the
document (fresh private random function for every challenge-derivation answer, conditioned on x_0 != 0)
is experiment I. QED

Remarks for whoever bounds eps_bad.

* The step from generic ranks to the actual scales is already in the right form for d >= 2. Outside
  the Schwartz-Zippel event of Theorem R the excess at the actual scales is at least the generic excess
  for every row (Lean `card_excess_lt_le`, document section 5.2), so "every row is gen-S or has
  d^gen >= 2" gives not-E_2 outside that same event. Theorems RC0 / 5.2' give d^gen >= 15 - kappa_0 - t
  and d^gen >= d_x^U - kappa_0 - t', so tier 1 needs "t <= 13" (level 0) and "d_x^U - t' >= 2 or d_x^U = 0"
  (level 1) in place of "t <= 14" and "d_x^U - t' >= 1". INHERITED statements; I did not re-derive them.
* Observation on Theorem R (PROVED as arithmetic, the theorem itself INHERITED). Its proof bounds the
  degree of a minor by 2,048 (the number of pad columns). A k x k minor of [V G; R_x G] has k at most the
  number of rows, 1,136 + 16 = 1,152 in the wire form (the rank is the same in the 8-lane form), and with
  gamma_0 as a variable 14 rows have degree 2: degree <= 1,166. Then the term is
  1,166 (1 + 196,543) / (2^128 - 1) = 2^-100.23 instead of 2^-99.4, and it does not grow when pads are
  added. It is still a union over all rows and still sits at the 2^-100 line by itself.

### 6.1 A floor for Pr[E_2]: the alias rows (pad-independent)

**Lemma UB (PROVED, given Theorem A (i) of `level1.md`).** For every public datum (every pad selection,
all scales, all challenges including gamma_0, all positions) and every unopened level-1 row x,

    d_x  <=  rank_U(V + lanes x) - rank_U(V)  <=  rank_U(nc + lanes x) - rank_U(nc)  <=  7 - k_pos(x).

Proof. First inequality: rank(W G) = dim(W|U) - dim(W|U n PF) with PF the functionals on F^U that vanish
on the image of G; V|U is contained in (V + lanes)|U, so the pad-free part can only grow. Second:
V = nc + coefficient rows, and dim(Y + L) - dim Y <= dim(X + L) - dim X for subspaces X in Y. Third:
Theorem A (i) of `level1.md` (all positions, all challenges; nc is free of scales and gamma_0). QED

So the excess of a level-1 row is capped by a purely positional quantity. No choice of pad count, pad
selection or matching argument can lift it.

**Proposition FL (PROVED-MOD: Proposition IND; INHERITED Theorem P, Lemma 7.2, Theorem 5.2', the matching
tail p'_1 <= 2.7597e-5, Pr[not G] <= 2^-90.5 and Theorem R of `level1.md` / the document; 2,048 pads).**

    Pr[E_2]  >=  2^-65.70 .

Proof. For P in {0, 1} let A_P be the event: exactly 6 of the 37 level-0 positions lie in octet P
(positions [8P, 8P + 8)); the other 31 lie in 31 distinct octets, all >= 32; level-1 row P is unopened;
r_1 = 0 (notation of `level1.md` section 7). A_0 and A_1 are disjoint.
On A_P, outside E_e1: c(P) = b(P) on all coordinates (the aliases, `level1.md` (F4)), so
vbar = sum_p t_p abar(p) over the 6 opened positions of the octet solves the defining equation of k_pos
with wbar = 0, and these abar(p) are independent: k_pos(P) >= 6. By Lemma UB, d_P <= 1.
On A_P the position set is outside E_GP' (r_0 = 0 because no occupied octet lies in [16, 32); r = 0;
N_2 = 7 and N'_2 = 2, both < 8) and, up to 2^-114, outside E_L1. So on the challenge-good event G of
`level1.md` section 9, Theorem P gives d_P^U = 7 - k_pos(P) with k_pos(P) <= n(P) = 6: d_P^U = 1. (The
other alternative of Theorem P, c(P) in C_1, does not occur outside E_L1: remark in the final audit of
`level1.md`, section 15, from Theorem C and EXH-N; INHERITED.) If in
addition no pad word is dead (t'_max = 0, an event of pi alone, independent of the positions, of
probability >= 1 - p'_1), Theorem 5.2' gives d_P^gen >= 1, and outside Theorem R's event d_P >= 1. Then
d_P = 1: the row is class H with excess exactly 1, so omega is in E_2.
Probabilities under H-pos (exact rationals, `e2_lower.log`): Pr[exactly 6 in a fixed octet] = 2^-66.553;
the other 31 positions fall in distinct octets >= 32 with conditional probability 0.91978; row unopened
and r_1 = 0 with conditional probability >= 1 - 28/2^16 - 28 * 41/(2^16 - 27) = 0.98205 for every Q0
(Lemma 7.2). So Pr[A_P] >= 2^-66.699 and
Pr[E_2] >= 2 Pr[A_P] (1 - p'_1) - 2^-90 - 2^-99 - 2^-114 >= 2^-65.70. QED

Remarks.
* The floor is tight for this mechanism: `level1.md` section 9 has Pr[n_max >= 6] = 2^-65.39.
* It is specific to the d >= 2 criterion. With 7 opened positions in the octet the row is class S
  (harmless), with 6 it has one free field element. Under the old criterion (class B) this configuration
  needed a dead word in addition, which is where the 2^-80.4 line of `level1.md` came from.
* For other pad counts Lemma UB holds unchanged (its proof uses only b(P) = c(P) and the lane structure).
  That the row is not class S was derived from results proved for 2,048 pads only; for 2,560 / 3,072 /
  4,096 it is expected (class S would need a coefficient row to supply the missing dimension) but not
  proved here.
* Ways out, none analysed here: (i) do not query the low region of the level-0 domain. n(x) > 0 needs
  an opened level-0 position p with p >> 3 in shell(x) and x < 16, i.e. p < 128; drawing the 37
  positions from [128, 2^17) makes n(x) = 0 for every row, at a soundness cost that has to be accounted
  (128 of 2^17 positions are never tested). (ii) Evaluate on a coset on which no basis polynomial
  vanishes, so that the aliases c(0) = b(0), c(1) = b(1) do not exist; this changes every positional
  statement of `level1.md`. (iii) Keep the protocol and grade tier 2: outside an event of probability
  2^-100 at most a bounded number of rows have d = 1 (those rows cost 2^-128 per query each, or 2^-128
  per query in total with a position-bound hash), and with probability 1 - 2^-65.4 none does. This would
  need "n_max >= 6 is the only source of d = 1", which outside E_GP' u E_L1 is Theorem P and on E_GP'
  (2^-42.97) is not known.

---------------------------------------------------------------------------------------------------
## 7. Tier 2: the theorem

### 7.1 Statement

Hypotheses A1-A4 of document section 3 (A1 in the form (M); A4 OPEN). No A5. Simulator S_u and procedure
Pi exactly as in the document. For the position-bound variant the leaf digest is
H_L(level, row index, row) (optionally also a per-proof tag), an encoding jointly injective in
(leaf, row).

**Theorem 2T (two-tier form of Theorem 1; PROVED-MOD A1-A4).** Fix (statement, witness) and a
distinguisher D that knows the witness and makes Q_L, Q_N, Q_T, Q_X oracle queries. Write "real" and "sim"
for the two experiments and omega for the public datum of the proof D receives.

(Tier 1) Pr_real[E_2] <= eps_bad + eps_coll (and <= eps_bad^pf + eps_coll for E_2^pf).

(Tier 2, position-bound leaf hash)

    | Pr_real[D = 1 and not E_2] - Pr_sim[D = 1 and not E_2] |
        <=  eps_int + (Q_L + n_S + 65) |F|^-2 + eps_fs + eps_prg  =: Delta_2 .

(Tier 2, position-free leaf hash H_L(row))

    | Pr_real[D = 1 and not E_2^pf] - Pr_sim[D = 1 and not E_2^pf] |
        <=  eps_int + (Q_L + n_S + 65) gamma_2 + delta_2 + eps_fs + eps_prg  =: Delta_2^pf ,
    gamma_2 := sup_{omega not in E_2} sum_{x class H} |F|^-d_x  <=  196,543 * 2^-256  <  2^-238.4 ,
    delta_2 := sup_{omega not in E_2^pf} sum_{same-tree class-H pairs} |F|^-pr  <=  2^33.33 * 2^-256  <  2^-222.6 .

In both cases

    eps_fs  <= Q_L 2^-k0 + (2 N Q_N + 4 (Q_T + n_fin)) / 2^256,   2^-k0 <= 2^-256 (1 + 2^-760)   (Lemma K),
    eps_prg <= (#seeds) Q_X / 2^256,     n_S <= 2,237 (Lemma L9 of the document), N < 2^18.6,

and eps_int is the error of A4 against distinguishers that additionally evaluate E_2 (a polynomial-time
function of the clear view, no extra hash queries).

(Consequences.) Unconditional form: |Pr_real[D = 1] - Pr_sim[D = 1]| <= eps_bad + eps_coll + Delta_2
(this is Theorem 1 with beta := eps_bad + eps_coll, gamma := gamma_2, delta := delta_2). Conditional form:

    | Pr_real[D = 1 | not E_2] - Pr_sim[D = 1 | not E_2] |  <=  2 Delta_2 / (1 - eps_bad - eps_coll - Delta_2).

### 7.2 Lemma K (the pre-query leaf term needs no rank hypothesis)

**Lemma K (PROVED).** For every level-0 row j_0, every pad selection pi and every data vector,
Pr_s[rank(R_{j_0} G) <= 1] <= (2 / (2^128 - 1))^8 over the scales. Hence
E[max_sigma Pr[X_{0,j_0} = sigma | mixer stream]] = E[|F|^-rank(R_{j_0} G)] <= 2^-256 + 2^-1016.

Proof. Lane l of row j_0 is m -> sum_a m[16a + l] X_a(alpha), alpha = from_bits(j_0), X_0 = 1
(`commitment.rs` l.204-219, 266-304). With m[p] = r_p on pads and m[pos] = D[pos] + s(pos) r_{pi(pos)} on
mixed words, the coefficient of lane l at pad p is

    c_{l,p}(s) = [p mod 16 = l] X_{p >> 4}(alpha) + sum over mixed pos with pos mod 16 = l, pi(pos) = p of s(pos) X_{pos >> 4}(alpha).

For j = 0..7 let M_j be the 2 x 2 minor on lanes {2j, 2j+1} and pads {2j, 2j+1} (word 0). At s = 0 it is
the identity determinant 1, so M_j is a nonzero polynomial of total degree <= 2 in the scales of the
mixed words with pos mod 16 in {2j, 2j+1}. These variable sets are disjoint for different j and the
scales are independent and uniform on F \ {0}, so the events {M_j = 0} are independent, each of
probability <= 2/(2^128 - 1) (Schwartz-Zippel on (F \ {0})^n). Rank <= 1 forces all eight. For a fixed
mixer the row is uniform on a coset of dimension rank(R_{j_0} G) (Lemma L1), so the maximal point
probability is |F|^-rank <= |F|^-2 off that event. QED

The document's table (section 7) had k_0 as "2,048 bits if rank 16, COMPUTED on samples". Lemma K
replaces this by a proved 2^-256, which is all the tier-2 bar needs: the term Q_L 2^-k0 is then equal to
the salted protocol's chance of guessing a 256-bit salt. The lemma holds for every pad count >= 16.

### 7.3 Proof of Theorem 2T

Tier 1 is Proposition T1.

Tier 2. Let D' be the distinguisher that replays the verifier's transcript on the proof it receives
(at most n_fin further H_T queries), computes omega, outputs 0 if omega is in E_2 (resp. E_2^pf) and
otherwise runs D. Then Pr[D' = 1] = Pr[D = 1 and not E_2] in both experiments. Run the hybrids
G_0..G_4 of document section 4.3 for D'.

* G_0 -> G_1 (PRG), G_1 -> G_2 (Fiat-Shamir resampling, Lemma L7), step (d), G_3 -> G_4 (A4): unchanged,
  with Q_T + n_fin in place of Q_T and with A4 applied to a distinguisher that also evaluates E_2. In L7
  the leaf term is Q_L 2^-k0 with k_0 from Lemma K.
* G_2 -> G_3, step (a)-(c). Condition on (omega, D). If omega is in E_2, D' outputs 0 in both games: no
  contribution. (This is where Theorem 1 pays beta; here nothing is paid, the event is excluded on both
  sides.) If omega is not in E_2, no leaf is class B and every class-H leaf has excess >= 2, which is
  `Main.RowCondition G Vu Au 2`.
  - Position-free: `Main.unsalted_leaf_hiding_weighted` with dx = 2 (or the true d_x) gives
    (Q_L + n_S + |I|) sum_{x in H} |F|^-d_x plus the collision count; the collision count is at most
    delta(omega) by L1' applied to R_x - R_y (document step (b)), and delta(omega) <= (pairs) |F|^-2 when
    omega is not in E_2^pf.
  - Position-bound: `Main.unsalted_leaf_hiding_position_bound` with d = 2 gives q |F|^-2 with
    q = Q_L + n_S + |I| (the hashes of opened and class-S rows are queries of the reduction), no sum over
    leaves and no collision term. The Lean statement has one row space; for the two trees take F^16 and
    pad level-1 rows with zeros, the excess is unchanged and the encoding stays injective because it
    contains the leaf index. This composition is on paper, like recommendation 1 of the document.
  Averaging over (omega, D) gives the stated bound.

Unconditional form: this is literally the proof of Theorem 1 with Good(omega) replaced by
"omega not in E_2" (resp. E_2^pf): step (c) charges Pr_{D_int}[E_2] <= eps_bad once.
Conditional form: with a = Pr_real[D = 1, G], b = Pr_sim[D = 1, G], p = Pr_real[G], s = Pr_sim[G],
G = not E_2: |a - b| <= Delta_2 and |p - s| <= Delta_2 (take D constant 1), so
|a/p - b/s| = |a(s - p) + p(a - b)| / (p s) <= 2 Delta_2 / s and s >= 1 - eps_bad - eps_coll - Delta_2. QED

Status of the parts: the leaf-hiding hop on one public datum is LEAN (existing theorems, d := 2);
Lemma K, Proposition IND, the D' reduction, the averaging and the other hops are PAPER; A4 is OPEN;
eps_bad is OPEN (no note bounds E_2 yet).

### 7.4 Numbers (CHECKED, `indep_numbers.log` section 5)

| quantity | d_x >= 1 (old criterion) | d_x >= 2 (tier 2) | 32-byte salts, for comparison |
|---|---|---|---|
| per-query term, position-free | 196,543 * 2^-128 = 2^-110.42 | 196,543 * 2^-256 = **2^-238.42** | n / 2^256 = 2^-238.42 (n = 196,608 leaves) |
| per-query term, position-bound | 2^-128 | **2^-256** | |
| pair / collision constant, position-free | 2^-94.68 (pair rank >= 1) | 2^-222.68 (pair rank >= 2) | n (n - 1) / 2^256 = 2^-220.83 |
| pair constant, position-bound | 0 | 0 | |
| constant (n_S + 65) * per-query | | <= 2,302 * gamma_2 = 2^-227.2; 2^-244.8 position-bound | |
| pre-query leaf term Q_L 2^-k0 | | Q_L * 2^-256 (Lemma K) | Q_L * 2^-256 |
| Q = 2^64 / 2^100 / 2^128 hash queries | 2^-46.4 / 2^-10.4 / vacuous | 2^-174.4 / 2^-138.4 / 2^-110.4 (position-free); 2^-192 / 2^-156 / 2^-128 (position-bound) | same as position-free |

So with d_x >= 2 for every non-S row the position-free hash terms EQUAL those of 32-byte salts
(196,543 2^-256 against 196,608 2^-256 per query), and a position-bound leaf hash is 2^17.6 better per
query. With d_x >= 1 only, 2^-110.4 per query is exhausted by 2^110 hash evaluations.

**The pair clause decides the hash design.** With a position-free leaf hash, tier 2 needs every same-tree
pair of hidden rows to have pair rank >= 2, an event that is part of E_2^pf and for which no bound of any
kind exists (the pair clause is OPEN even at pair rank >= 1). d_x >= 2 for both rows does not imply
anything about the pair rank of R_x - R_y. If only pair rank >= 1 were known, the collision term would be
a per-proof constant 2^-94.68: it is not query-dependent, it cannot be moved into tier 2 at the salt
level, and it is above 2^-100, so it cannot be charged to tier 1 either unless at most 2^28 of the
2^33.3 pairs have pair rank 1. With a position-bound leaf hash the clause disappears and
E_2 is the whole bad event. Recommendation 1 of the document (bind level and index into the leaf hash)
is therefore not optional under the two-tier criterion.

---------------------------------------------------------------------------------------------------
## 8. What the pad count changes in this note (2,048 / 2,560 / 3,072 / 4,096)

For parts 1 and 2 almost nothing depends on the pad count: Proposition IND, Lemma K, gamma_2, delta_2 and
the theorem are unchanged; n_S <= 2,237 comes from the lane degree 2^11, not from the pad count. What
changes (CHECKED, `indep_numbers.log` section 4):

| pads | first mixed block | mixed blocks | pads per lane | mixer bias factor - 1 | largest data_words at 2^15 words | stand-in 30,100 |
|---|---|---|---|---|---|---|
| 2,048 | 2,560 | 236 | 2,032 | 2^-38.21 | 30,720 | fits |
| 2,560 | 2,560 | 236 | 2,540 | 2^-37.88 | 30,208 | fits, zero region empty |
| 3,072 | 3,072 | 232 | 3,048 | 2^-37.62 | 29,696 | does NOT fit |
| 4,096 | 4,096 | 224 | 4,064 | 2^-37.24 | 28,672 | does NOT fit |

**Code facts that bear on "raise the mask region to about 3,000" (READ, l.89-90 and `compact_mask.rs`
l.47-52).** `Policy::new` sets `packed_log = max(packed_log, ceil_log2(data_words + PAD_WORDS))`, and
`Layout::visit` refuses `first_block < PAD_WORDS`.

1. With `data_words` = 30,100, PAD_WORDS = 3,072 gives 33,172 > 2^15, so the policy silently becomes a
   2^16-word policy: both trees double (2^18 and 2^17 rows), the final message has 512 words, every count
   of `k0.md` / `level1.md` changes and gamma_2 becomes about 2^-237.4. To stay at 2^15 words the data must
   be at most 29,696 words for 3,072 pads (28,672 for 4,096). The document says the real Recovery
   `data_words` is not in the repository and is "at most 30,720", which is exactly 2^15 - 2,048: if the
   real value is near that, NO pad increase fits at 2^15 words.
2. PAD_WORDS = 2,560 fits the stand-in (32,660 <= 32,768) and is block-aligned (20 blocks), but then the
   first mixed block starts at 2,560 = PAD_WORDS and the zero region [2048, 2560) is gone: U is all of
   [0, 2^15), K_U is all 256 blocks, the pad blocks are k < 20, which is not a power-of-two prefix. The
   level-1 analysis uses the zero final words 16..19 (the 4-dimensional relation space N, the merging of
   shells, "D1 has rank 16 on the pad blocks, k < 16"), so its statements have to be re-derived, not
   re-evaluated, for 2,560.
3. The two mask checks of `Policy::new` (l.128-135) hold for all four sizes (view_count 1,136).

---------------------------------------------------------------------------------------------------
## 9. Lean

Read: `formal/HinokiZK/Main.lean` (l.196-771), `Numbers.lean` (all).

**Already covered, no change needed.** All leaf-hiding statements take the excess bound as a parameter:

* `Main.RowCondition G Vu Au d` with d = 2 is literally "no class-B leaf and every class-H leaf has excess
  >= 2", i.e. not-E_2 at one public datum; it is built by the anonymous constructor from the two facts.
  (`RowCondition.of_no_bad` is the d = 1 special case and is not what tier 2 uses.)
* `Main.unsalted_leaf_hiding` (common d), `unsalted_leaf_hiding_weighted` (per-leaf dx, here dx = 2 with
  Dmax = 16), `unsalted_leaf_hiding_explicit` (d and pair rank p, one row space, ordered pairs),
  `unsalted_leaf_hiding_position_bound` (d): with d = 2 (and p = 2) they give
  (q + n_S) n_H |F|^-2 + collisions, (q + n_S) n_H |F|^-2 + n_H^2 |F|^-2, and q |F|^-2.
* `card_excess_lt_le` (GenericRank) is the generic-to-actual step for any excess, so also for 2.

**Missing: numerals only.** `Numbers.lean` evaluates gamma and delta at d = 16 / 7 and at d = 1 / pair rank
1 (`gamma_worst_case`, `delta_pair_rank_one`, `delta_ordered_pairs`). The d = 2 values are one-line
`norm_num` facts. These five compile against the current library (CHECKED: `Scratch.lean`, compiled with
`lake env lean` from `formal/`, 0 errors, 0 `sorry`; the file is outside the repository and `git status`
of `formal/` is unchanged):

    theorem gamma_excess_two : 196543 ^ 5 ≤ 2 ^ 88 ∧ (196543 : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 := by norm_num
    theorem gamma_excess_two_weighted :
        196543 * (2 ^ 128) ^ (16 - 2) < (2 ^ 128) ^ 16 / 2 ^ 238 := by norm_num
    theorem delta_pair_rank_two :
        ((Nat.choose 131035 2 + Nat.choose 65508 2 : ℕ) : ℚ) / 2 ^ 256 < 1 / 2 ^ 222 := by
      rw [Nat.choose_two_right, Nat.choose_two_right]; norm_num
    theorem delta_ordered_pairs_two : ((196543 : ℚ) ^ 2) / 2 ^ 256 < 1 / 2 ^ 220 := by norm_num
    theorem salted_per_query : ((2 ^ 17 + 2 ^ 16 : ℕ) : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 := by norm_num

(the first conjunct of `gamma_excess_two` is the existing `gamma_worst_case`: 196,543 <= 2^17.6, so
gamma_2 <= 2^-238.4). They need `set_option exponentiation.threshold 4096`, already set in `Numbers.lean`.

**Not in Lean and not one-liners.** eps_bad and the averaging over public data (beta never occurs in a
Lean statement); Proposition IND and Lemmas LS, U, DI; Lemma K; the D' reduction; the use of the
position-bound theorem for two trees with different lane counts (the Lean statement has one row space);
the union over unordered pairs. All PAPER.

---------------------------------------------------------------------------------------------------
## 10. Gaps and cautions, in order of weight

1. **eps_bad for E_2 cannot be below 2^-65.70 for the present protocol** (Proposition FL), and no note
   bounds it from above: the notes bound class B. An upper bound needs one more unit of slack everywhere
   (t <= 13 at level 0; d_x^U - t' >= 2 or d_x^U = 0 at level 1) and the positional term Pr[n_max >= 6] =
   2^-65.39 enters with coefficient 1 instead of p'_1. The two-tier criterion as stated is therefore not
   reachable without one of the changes listed in section 6.1.
2. **A4** is open and is needed by both tiers of the theorem as stated (it is needed with salts too).
3. **The pair clause** (section 7.4): no bound; a position-bound leaf hash removes it.
4. **Model.** (M) idealises BLAKE2s and BLAKE2Xs; the nested-prefix structure of the transcript makes the
   monolithic-oracle reading reasonable but it is an assumption. Single proof, honest prover, stock path.
5. **Inherited code fact** about the pre-BEEP layers (verdict item 3); used only for the independence of
   q from (pi, s, r) and for pre-BEEP aborts.
6. **Theorem R's degree** (section 6): my 1,166 follows from the proof sketch in document section 5.2;
   I did not re-read the full proof in `beta-research.md`.
7. `transcript_model.py` is a model written from the source. It reproduces the crate's two pinned
   vectors, which tests the squeeze and grind constructions, not the order of calls in `prove_or_verify`;
   that order was read (section 1) and its counts agree with `k0.md` and with the crate's test
   `smaller_compact_profile_counts_distinct_queries_and_mask_views` (18 nonces, 1,134 fields).

---------------------------------------------------------------------------------------------------
## 11. Files

`/tmp/claude-0/s/819529963963/scratchpad/t100/indep/`

| file | content |
|---|---|
| `transcript_model.py`, `transcript_model.log` | own BLAKE2s / BLAKE2Xs / transcript model; pinned vectors; full opening schedule of the stand-in with real grinding, 5 runs; distinctness and counts |
| `indep_numbers.py`, `indep_numbers.log` | exact rationals: eps_coll, duplicate-draw probabilities, Lemma U small cases, mixer bias for four pad sizes and the data-size limits, gamma_2, delta_2, salted reference, n_S, Lemma K, Q-tables |
| `e2_lower.py`, `e2_lower.log` | exact probabilities for Proposition FL |
| `Scratch.lean`, `lean_scratch.log` | the five numerals, `RowCondition` at d = 2, `#check` of the two hop theorems; compiled, not added to the repository |
