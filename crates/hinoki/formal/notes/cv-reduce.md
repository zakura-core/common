# cv-reduce: clear-view zero knowledge (A4) of the salted protocol — statement, reduction, simulator

Scope. One proof, honest prover, stock prover path (no lowmem, no device prover), pinned Recovery
profile `beep-mask-pallas-compact:6-8~14-10`, recursive_k 3, query_grinding 18, with
`PAD_WORDS = 3072` (the crate constant is 2,048; every run below used the existing scratch build with
3,072; nothing under `crates/*/src` was touched). The reduction itself (sections 4-7) does not depend
on the pad count or on the geometry; the pad count enters only through the two hypotheses it reduces
to.

Status words. READ = read in the source by me in this round (file and function named). PAPER = proved
here. LEAN = machine-checked (`lake build` passes; axioms propext, Classical.choice, Quot.sound).
RUN = executed, log named. INHERITED = taken from an earlier note, not re-derived. HYPOTHESIS = not
proved here, named, and needed.

## 0. Result in one paragraph

**(A4) is NOT proved by this note. It is reduced, with an exact error term, to two named statements
that other lines of this round must supply**, and nothing else:

* **(PRE)** the layers before the opening are zero knowledge when the opening is an ideal oracle
  (error eps_pre);
* **(CV)** a rank condition on the opening's linear view, V iota(ker q) ⊆ V G(F^3072), outside an
  event of probability eps_CV over the mixer seed and the BEEP coins, for every claim vector q.

**Theorem RED (PAPER; linear core LEAN).** In the ideal-transcript game G_int (section 3), under (A2),
(COMPL), (PRE) and (CV): the simulator S_int of section 6 satisfies
SD(clear view of an honest proof, S_int(statement)) <= eps_pre + eps_CV, for every statement and every
witness, against unbounded distinguishers that know the witness. In the ideal-hash model the same holds
with the additional INHERITED term eps_coll of Proposition IND.

No leak was found in the part I read; no proof of (PRE) or of a bound on eps_CV is given here. What
is new and solid: (a) the exact list of what (CV) has to contain and what it must not contain
(section 8): all 1,438 linear values of the opening including the two header binding values; the
target t is NOT a row, it is the one allowed public direction; no pre-opening message is a row;
(b) (CV) is not only sufficient but EQUIVALENT to perfect independence of the opening view from the
committed data given the claim, when the data ranges over the whole space (LEAN,
`cv_iff_card_fibre_eq`); (c) on the failure event the proof is still accepted and the view reveals
exactly dim(Lambda mod q) further F-linear functionals of the committed data (witness words and inner
masks): a real leak in general, not a failed proof (section 7); (d) the pre-opening layers never
reveal an unmasked evaluation of the witness: the terminal evaluation of the binary sumcheck is not
sent, it is carried into the opening as a linear claim on committed words, so the ENTIRE zero
knowledge of the last step rests on the 3,072 compact pads through (CV) (section 2.4, section 8).

Per-sample evidence for (CV) on fresh transcripts of the real BEEP prover at the pinned geometry is in
section 9 (RUN): it is evidence at fixed coins, not a proof.

---------------------------------------------------------------------------------------------------
## 1. Objects and notation (all READ)

F = GF(2^128). N = 2^packed_log message words, P = PAD_WORDS = 3072, A = data_words
(`Policy.data_words` = `BinaryMasks::committed_words`), start = N - A, lam = final_lanes = 128,
first_block = start - (start mod 128). Pinned JoinSplit<2>: N = 65,536, A = 30,916, start = 34,620,
first_block = 34,560 (RUN, `harness_js2_3072.log` line 2-3; other pinned circuits: A = 34,525 /
51,931 / 62,280 at N = 2^16; 69,332 / 100,656 / 114,581 at N = 2^17; INHERITED from r3k-circuits.md).

**The committed data D in F^A** (`pcs/mod.rs::CommittedWitness::new`, READ): the first
`witness_words = bitz::Layout::end_word()` 128-bit words of the PADDED packed witness, followed by
`binary_masks`. In order:

| part of D | content | drawn by | seed |
|---|---|---|---|
| W | witness bits, `[0, first_bit)` (packed 128 per word; the bits up to the word boundary are free) | - | - |
| U1 | BitZ bit pads: `folds = 2 x active_columns` words (only `fold_bits = 64 + rows_log` bits of each are read by any check); 25 column pads of 64 bits (`column_bits <= 63` read); `2 x log_bits` round pads, each a canonical F_{q^2} element (q = 2^64 - 59), by rejection; 6 quotient pads of 64 bits (24 read) | `bitz::Layout::pad`, `random_fields(tail.len()/2)` plus one `random_fields(1)` per rejected round pad | s1 (+ one per retry) |
| U2 | Pallas masks: `pallas.words()` elements of F_p as 256-bit canonical integers, each `Fp::from_uniform_bytes` of 512 stream bits; then `masked_pallas::Layout::prepare` overwrites the third word of every triple by the product | `bitz::Layout::pad`, `random_fields(4 x pallas.words())` | s2 |
| U3 | binary masks: GKR round words and 6-word triples (`gkr::transcript_masks::Layout::prepare`: c = a b, c' = a' b'), binary-circuit masks (same layout), `2 x log_bits` masks of the binary opening sumcheck, 128 trace seeds s_0..s_127, blind b, and b^2 | `BinaryMasks::sample`, `random_fields(committed_words - witness_words - 1)` | s3 |

D = D(W, U), U = (U1, U2, U3). The law mu_U of U is NOT uniform on a vector space (products, b^2,
rejection, canonical representatives); the reduction never needs it to be.

**The compact mask** (`compact_mask.rs::Layout::mask`, READ): sigma = mixer seed (uniform 32 bytes,
`random_seed`, public, sent in the proof header); r in F^P = `random_fields(PAD_WORDS)` (seed s4,
secret). The mixer stream of sigma gives, for every position pos in [first_block, N), a pad index
pi(pos) in [0, P) with pi(pos) mod 128 != pos mod 128, distinct within each residue class of pos mod
128, and a scale c_pos != 0. The committed message is

    m = iota(D) + G_sigma r,       iota(D)[start + i] = D_i (zero elsewhere),
    (G_sigma r)[p] = r_p (p < P),  (G_sigma r)[pos] = c_pos r_{pi(pos)} (pos >= first_block), zero on [P, first_block).

`extend_weights` (READ): ext(q)[start + i] = q_i, ext(q)[p] = sum over pos >= start with pi(pos) = p of
c_pos q_{pos - start}, zero elsewhere. Identity (characteristic 2; RUN in the crate's own test
`reweights_the_opening...` and in the harness line "check: build(pads, data) equals Layout::mask"):

    <ext(q), iota(D) + G_sigma r> = <q, D>   for all D, r.                                  (1.1)

**Salts**: s5 (level-0 leaves), s6 (level-1 leaves), `beep::commit` -> `commit_salted(message,
random_seed())`. Seven `random_seed()` calls per proof = 6 secret + sigma (agrees with the count RUN in
r3k-tier2.md section 1).

---------------------------------------------------------------------------------------------------
## 2. The clear view of one proof, in transcript order

Entry points: `proof/prover.rs::prove_with_advice`, `proof/verifier.rs::verify_inner`,
`pcs/mod.rs::Opening::{prove, verify_reduction, verify_opening}`, `pcs/beep/mod.rs::prove_or_verify`.
Wire layout: `proof/proof_encoding.rs::to_bytes`. The **clear view** z of a proof is: the statement,
every item below marked M (prover message) or C (verifier coin: raw bytes squeezed from a transcript,
or a work nonce), and nothing marked H (digest) or S (salt). Every prover message is emitted at one of
the call sites listed in section 2.6 (a complete grep).

"Depends on" lists the SECRETS the value is a function of (besides earlier coins). "Mask" names the
secret that is supposed to hide it.

### 2.1 Header and commitment

| # | item | type | computed as | depends on | mask |
|---|---|---|---|---|---|
| 1 | R_0 | H | Merkle root of the level-0 tree: rows of Enc_0(m) (2^18 x 16 at N = 2^16), leaf = `HinokiA1`(salt, row) | W, U, r, s5 | s5 (not in the clear view) |
| 2 | sigma | C (prover-chosen public coin) | `random_seed()` | - | - |
| 3 | z_1, z_2 | C | binding points: squeeze of the transcript "Halo2 BEEP witness binding v1" over (R_0, frame, A, sigma) | - | - |
| 4 | b_1, b_2 | M, 2 x F | b_i = <B(z_i), m>, B(z) = `interleaved_evaluation_weights(basis, packed_log, 4, z)` | W, U, r | r |
| 5 | nonce_0 | C | first valid 10-bit work nonce of the circuit transcript | - | - |

The circuit transcript ("Halo2 BitZ circuit proof v1") absorbs domain, relation digest, rows_log, the
instance, R_0, the frame, sigma, (b_1, b_2), a tag; then the nonce.

### 2.2 Pallas gate and lookup reduction (`masked_pallas.rs`, `pallas_gate_sumcheck/mod.rs`)

All messages are canonical F_p elements, emitted only through `Exchange::read`:

| item | count | computed as | depends on | mask |
|---|---|---|---|---|
| batching coins | arity(#equations) F_p coins (64 bytes each, reduced) | - | - | - |
| linear term | 1 | sum_i w_i x_i + pad[0] | W, U2 | own pad |
| gate sumcheck round coefficients | degree x rounds | coefficient + pad[index] | W, U2 | own pad each (`private`, index increments) |
| round challenges | rounds, each after a 10-bit grind | C | - | - |
| terminal factor values | terminals | value + pad[index] | W, U2 | own pad each |
| per product: x = left + a, y = right + b | 2 x products | `masked_product` | W, U2 | triple words a, b |
| products < 4: per product tau (C, abort if 0), d = a - tau a', e = b - b' | 2 x products | `sacrifice` | U2 | sacrificial triple a', b' |
| products >= 4: mix coins; per batch round 2 masked coefficients; one masked product; one sacrifice | 2 arity(products) + 4 | `check_batched_products` | U2 | own pads / triple |
| projection challenge eta, final eta | 2 grinds | C | - | - |

Output: `Claim { announced, weights }`: a linear claim "announced + <weights, U2> = (weighted slot sum)"
that is NOT checked here; it goes to BitZ as `pallas_target`, `pallas_weights`.

### 2.3 fp64 bit sumcheck (`fp64_bit_sumcheck.rs`, `bit_sumcheck.rs`)

| item | count | computed as | depends on | mask |
|---|---|---|---|---|
| bridge column sums | 25 x u64 | S_k XOR (column_pad_k AND (2^column_bits - 1)), S_k < 2^column_bits | W, U1 | column pads (XOR, one-time) |
| mixes | 25 coins in F_{q^2} (rejection sampling on 16 bytes) | C | - | - |
| round i (i < log_bits) | 2 x F_{q^2} + nonce | [constant + a_i, quadratic + b_i] (`BitChunks::prove`, closure `message`) | W, U1 | round pads (a_i, b_i), additive |
| round challenge | F_{q^2} coin after a 10-bit grind | C | - | - |
| context_1 | 32 coin bytes | C | - | - |

Output: `Terminal { value, point, weight, round_weights, bridge_weights }`; `value` is a function of
the sent messages and coins. Nothing is checked here.

### 2.4 BitZ reduction stream (`pcs/bitz/mod.rs::reduce`, `gkr/`), transcript "Halo2 BitZ Akita reduction v1"

| item | count | computed as | depends on | mask |
|---|---|---|---|---|
| masked row folds | folds x ceil(fold_bits/8) bytes | fold XOR pad bits (`exchange.integer`, l.523) | W, U1 | fold pads (XOR, one-time) |
| masked Pallas quotient | 3 bytes | quotient XOR 24 pad bits (l.270) | W, U1, U2 | quotient pad 0 |
| 3 primes | C (8-byte candidates, top and bottom bit set, rejection on primality and distinctness) | - | - | - |
| masked quotients of the 3 fingerprint congruences and the 2 fp64 coordinate congruences | 5 x 3 bytes | quotient XOR 24 pad bits | W, U1, U2 | quotient pads 1..5 |
| root point | columns_log + 2 coins, one grind | C | - | - |
| GKR, per sumcheck round | 2 x F | coefficient + mask word (`State::round_field`) | W, U1, U2, U3 | own U3 word |
| GKR, per layer | 2 x F children + tau (C, abort if 0) + d, e + join scalar | left + a, right + b; d = a + tau a', e = b + b' | W, U1..U3 | triple a, b; sacrificial a', b' |
| final batch | 4 x layers coins, one grind | C | - | - |

Output: an arithmetic claim `SumClaimGf { terms, target, mask_weights }` on (padded witness bits, U3
words). The product-tree roots are public by construction (g^{announced}); every lower layer value is
sent masked.

### 2.5 Opening stream prefix, transcript "Halo2 BitZ ring switch v1" (absorbs the whole reduction stream)

| item | count | computed as | depends on | mask |
|---|---|---|---|---|
| binary gate sumcheck (`binary_sumcheck.rs::masked_circuit`, `reduce_layer`): gate point; linear term; 2 masked coefficients per round; 2 masked children, tau, d, e; scalar; (per temporary layer the same); final batch | fields as in `CircuitMasks::circuit_proof_len` | value + U3 word | W, U3 | own U3 word / triple |
| binding-weights key | 32 coin bytes (separated layouts) | C | - | - |
| beta | 1 coin, no grind (`batch`); absorbs both targets first | C | - | - |
| binary opening sumcheck (`ring_switch::message_round`) | log_bits x (2 x F), one scalar coin each | c0 + a_i, c2 + b_i | W, U1, U2, U3 | the 2 log_bits sumcheck masks |
| trace values U_0..U_127 | 128 x F, each of trace 0 | U_i = s_i^2 + s_i + dual_i <mask_weights, masks> + bit_i(target) rho + (tensor-slice terms) | W, U1, U2, U3 | seed s_i (s -> s^2 + s is 2-to-1 onto the trace-zero hyperplane) |
| delta | 128 coins, one grind | C | - | - |
| A | 1 x F | b + sum_i delta_i s_i | U3 | blind b |
| eta | 1 coin, one grind | C | - | - |
| context_2 | 32 coin bytes | C | - | - |

**No unmasked evaluation is sent.** The terminal value of the binary opening sumcheck is
`terminal.target` = weight x Wbits(z) + (mask corrections): a function of the sent (masked) round
messages and coins; the witness evaluation Wbits(z) itself is never sent (`reduce_terminal`,
`trace_packing::reduce`, READ). The output of the whole pre-opening phase is the packed claim

    <q, D> = t,   (q, t) = Claim(x, coins, messages),   q in F^A,   q_A = 1 (weight of b^2),            (2.1)

with t = sum_i delta_i^2 U_i + rho L(target bits) + A^2 + eta A (`trace_packing.rs` l.135) and q =
(packed_map(word weights), mask_weights x multiplier, delta_i^2 + eta delta_i, eta, 1). **q depends on
prover messages** (through the announced masked integers that select branch images in the BitZ
factors, `Factor::power`), not only on coins; t is a function of messages and coins. Both are public.
q_A = 1 always (`weights.extend([eta, F::ONE])`), so q != 0.

### 2.6 BEEP opening (`beep/mod.rs::prove_or_verify`), transcript "Halo2 BEEP opening v1"

The transcript absorbs (R_0, frame, A, sigma), (b_1, b_2), context_2, ext(q) (all N words), t. Then,
for N = 2^16 (levels: 4 folds on 16 lanes at rate 2^-6, 38 queries; 3 folds on 8 lanes at rate 2^-8, 28
queries; DEEP samples f = 6,6,6,5 | 5,5,5; RUN: the harness reproduces all 1,438 values as linear
functionals of m, `harness_js2_3072.log` line 9):

| # | item | type and count | computed as | depends on | mask |
|---|---|---|---|---|---|
| 1 | batch nonce, gamma^(0) | C: nonce + 3 F | - | - | - |
| 2 | per fold k = 0..3: DEEP points | C: f_k F | - | - | - |
| 3 | DEEP evaluations | M: 2 f_k F | even and odd half of the current message m_k against the point's weights | W, U, r | r |
| 4 | fold coefficients | M: 2 F | h(0) = sum f_0 w_0 and the X^2 coefficient sum (f_0 + f_1)(w_0 + w_1), w = current weights (gamma-combination of ext(q), B(z_1), B(z_2), DEEP rows, ...) | W, U, r | r |
| 5 | fold nonce, x_k (abort if k = 0 and x_0 = 0), batch nonce, gamma | C: 2 nonces, 1 + f_k + 1 F | - | - | - |
| 6 | R_1 | H | root of the level-1 tree of Enc_1(m_4) (2^17 x 8), salted | W, U, r, s6 | s6 |
| 7 | level-1 pin points; pin claims | C: 2 F; M: 2 F | <basis(z), m_4> | W, U, r | r |
| 8 | query nonce; level-0 positions I_0 | C: nonce; 38 distinct positions of 2^18 (rejection on repeats) | - | - | - |
| 9 | opened level-0 rows | M: 38 x 16 F | rows I_0 of Enc_0(m) | W, U, r | r |
| 10 | siblings, salts of level 0 | H, S | - | - | - |
| 11 | batch nonce, gamma | C: nonce, 1 + 2 + 38 F | - | - | - |
| 12 | folds k = 4..6: as items 2-5 on m_4, m_5, m_6 | M: 2 f_k + 2 F each | | W, U, r | r |
| 13 | final message | M: 512 F | m_7 (fold of m by 128: final word j = sum_l eq(x; l) m[128 j + l]) | W, U, r | r |
| 14 | query nonce; level-1 positions I_1 | C: nonce; 28 distinct of 2^17 | - | - | - |
| 15 | opened level-1 rows | M: 28 x 7 F on the wire (one lane per row is reconstructed from item 13) | rows I_1 of Enc_1(m_4) | W, U, r | r |
| 16 | siblings, salts of level 1 | H, S | - | - | - |

Field coins of the opening: 2 + 3 + sum_k (2 f_k + 2) + 2 + 41 = 140 including z_1, z_2 (my count from
the code; r3k-tier2.md says 138; the difference is immaterial here and I did not chase it). Grinds: 18.

**The linear view.** Collect the field-valued M items of 2.1 item 4 and 2.6 items 3, 4, 7, 9, 12, 13,
15 (with the 28 reconstructed lanes): 2 + 46 + 14 + 2 + 608 + 30 + 512 + 224 = **1,438** values (1,410
on the wire = `Policy::view_count`). Each is an F-linear functional of m whose coefficients are a
function of the opening datum omega_B (below) and, for the 14 fold-coefficient rows only, of q:

    Y = V m,   V = V(omega_B, q) in F^{1438 x N}.                                                (2.2)

(READ: every producing closure in `prove_or_verify` is a `dot`/`ProductSum` of `witness.message` or of
codeword rows of it against public weights; `bind_low` is linear. This is fact (A3-read) of the earlier
notes; RUN: reproduced element for element by the harness.)

omega_B := (sigma; z_1, z_2; gamma^(0); for each fold the DEEP points, x_k, gamma; the level-1 pin
points; I_0; the 41 gamma; I_1).

### 2.7 Where prover messages are emitted (complete list, READ by grep)

`grep` for every wire-writing call (`exchange.field|integer|message`, `round_field`, `children`,
`product`, `private`, `mul`, `mask_at`, `self.read`, `transcript.fields|fixed|framed_bytes|final_rows`)
over `crates/hinoki/src` outside tests and `lowmem/`: `bitz/mod.rs` 270, 523 (XOR-masked integers);
`gkr/transcript_masks.rs` 149, 198, 202 (the only writers used by `gkr/mod.rs` 1038-1039, 1138-1139 and
`binary_sumcheck.rs` 66, 73-74, 94-95, 292, 298-299, 318-319); `ring_switch/mod.rs` 609-610;
`ring_switch/trace_packing.rs` 119, 127; `masked_pallas.rs` 214, 259-260, 282-283 (reached through
`private`, `mul`, `mask_at`; `pallas_gate_sumcheck/mod.rs` 204, 225, 229, 231); `fp64_bit_sumcheck.rs`
`prove` (columns; rounds via `BitChunks::prove`); `beep/mod.rs` 837, 851, 901, 914, 920, 943, 947, 950,
953; and the header (`Policy::bind`). **Every pre-opening call site adds a committed mask word (or XORs
committed pad bits) to the clear value before writing.** I read the writers and the callers named
here; I did NOT read all of `gkr/mod.rs` (1,550 lines), `binary_sumcheck.rs` (2,440 lines),
`pallas_gate_sumcheck/` in full, so "each mask word is used as an additive mask exactly once" is
READ for `masked_pallas.rs`, `transcript_masks.rs`, `ring_switch/`, `fp64_bit_sumcheck.rs`,
`bitz/mod.rs`, and is a HYPOTHESIS (part of (PRE)) for index bookkeeping inside the three large files.

### 2.8 Sources of prover randomness and what each hides

| source | hides | how |
|---|---|---|
| U1 (seed s1 and retries) | bridge column sums, masked row folds, 6 quotients (XOR one-time pads on bounded integers); fp64 round messages (additive F_{q^2} pads) | each pad is used once as a mask; its bits also occur as leaves of the BitZ product trees and in the two fp64 congruences, i.e. inside claims that are only ever revealed masked |
| U2 (seed s2) | all Pallas messages (additive F_p pads; Beaver triples with sacrifice for products) | additive / triple |
| U3 (seed s3) | all GKR and binary-circuit messages (additive words; triples with sacrifice), the binary opening sumcheck (2 log_bits words), the 128 trace values (seeds), A (blind) | additive / triple / s^2 + s |
| r (seed s4), 3,072 words | EVERY linear value of the opening (the 1,438 rows of V): binding values, DEEP evaluations, fold coefficients, pins, opened rows of both trees, final words | compact mask: each data word carries one scaled pad; about 10 pads-uses per pad at A = 30,916 (A / P), up to 37 at A = 114,581 |
| s5, s6 | unopened leaves of both trees (digests only) | salted leaf hash |
| sigma | nothing (public) | - |

There is NO separate masking polynomial for the BEEP sumcheck (the 14 fold coefficients), for the DEEP
evaluations, or for the opened rows: r is their only protection. That is the content of (CV).

---------------------------------------------------------------------------------------------------
## 3. The ideal-transcript game and the public-coin lemma

**Game G_int(x, W).** Sample U ~ mu_U, r uniform in F^P, sigma uniform; run the honest prover of
section 2 with every hash-derived value replaced by fresh randomness: every squeeze
(`fill_sampling_bytes`) returns fresh uniform bytes; every work-hash evaluation (digest or seed, nonce)
returns a fresh uniform value, the prover takes the first valid nonce; the mixer stream of sigma is a
fresh uniform stream (a function of sigma). The proof is produced unless an abort occurs. Output the
clear view z. D_int(x, W) denotes its law conditioned on no abort.

**(A2)** [HYPOTHESIS, as in hybrid.md] the seeds are uniform, independent, fresh; idealised streams:
U ~ mu_U (the law the code induces from uniform stream bytes), r uniform on F^P, all independent of
each other, of W and of the coins.

**(COMPL)** [HYPOTHESIS; READ for the checks listed] for a valid (x, W) the honest prover aborts only
on events that are functions of the coins alone. READ: the aborts are tau = 0 in a sacrifice
(`masked_pallas::sacrifice`, `transcript_masks::State::product`), x_0 = 0 (`beep/mod.rs` l.867), a
compact work nonce >= 2^16 (`Exchange::challenge`), all coin events; the value-dependent `?` exits
(`exchange.integer` width, `masked_quotient` range, `sum.quotient`, column bound, trace test, `u64`
conversions) cannot fire for a valid witness by the layout bounds (`bitz::Layout::new`: max_leaves <
QUOTIENT_LIMIT; keygen: column_bits <= 63); I checked the ones named, not every `?` in the three large
files. If some abort depended on (W, U) the EXISTENCE of the proof would leak; that is outside what
this note proves.

**Lemma PC (public coin; PAPER, READ).** In G_int the sequence of all coins (raw squeezed bytes, work
nonces, sigma and its stream) has a law Omega_x that depends only on the statement/key, is independent
of (W, U, r), and the no-abort event is a function of the coins. Hence under D_int: coins ~ Omega_x
conditioned on no abort, independent of (W, U, r).
*Proof.* The number and order of squeezes and work-hash evaluations is determined by the key and by
earlier coins only: the loops whose length is data-dependent are `Fq2::sample` (reject 16 bytes that are
not canonical), `prime_fingerprints::sample` (reject non-primes and repeats), `Transcript::positions`
(reject repeated positions), the nonzero-scale loop of `Layout::visit`, and the nonce searches; their
exit conditions read coins only (READ). Prover messages never influence how many coins are drawn or how
they are post-processed. In G_int every coin is fresh, so the coin sequence is generated by a fixed
stochastic process; the prover's secrets enter only what is absorbed, which G_int ignores. The aborts
are coin events by (COMPL). The prover's private rejection loop (`pad`, round pads) only shapes mu_U. ∎

**Relation to the ideal-hash model (INHERITED).** In the model (M_h') of r3k-tier2.md the clear view of
the honest prover differs from D_int by at most eps_coll <= (E[C(n_fin, 2)] + 3)/2^256 (Lemma DI',
Proposition IND: the hash inputs of one proof are pairwise distinct strings because every transcript
absorbs R_0 first; READ here: `HinokiKey::transcript`, `Opening::exchange`, `Policy::bind_policy`,
`binding_points` all absorb the root before the first squeeze). Not re-derived here. Passing from the
clear view to the full proof (uniform digests for unopened leaves, tree building, programming the
oracle at the transcript inputs, first-valid-nonce programming) is the procedure Pi and the hash hops
of zk-unsalted.md section 4 / hybrid.md section 5, also INHERITED; with both trees salted its leaf
term is the salted one. (A4) is exactly the statement about D_int, so everything below is about G_int.

---------------------------------------------------------------------------------------------------
## 4. Clear-view zero knowledge, precisely

**Definition (A4, clear-view ZK with error eps).** There is a probabilistic polynomial-time S_int
taking the statement (and key), with oracle access to the mixer stream only, such that for every valid
(x, W): SD(D_int(x, W), S_int(x)) <= eps. (Statistical distance; so it holds against any distinguisher
that knows W, sees raw coin bytes and nonces, and post-processes the view in any way, in particular by
the procedure Pi.)

Honest-verifier, one proof. Consequences that are standard and NOT re-proved here: several proofs with
fresh randomness (the simulator is stateless, the proofs are independent given W: error n eps in
G_int); non-interactive zero knowledge in the programmable random-oracle model via Pi (INHERITED hash
terms). Not covered: a stuck or repeated RNG (pads shared between two proofs make the difference of
two views pad-free: a break; outside (A2)), the lowmem/device paths, side channels.

Split of the clear view: z = (x, c_pre, a, c_B, Y) with
* c_pre: coins of the circuit, reduction and ring-switch transcripts (incl. nonce_0, contexts);
* a: all pre-opening prover messages (sections 2.2-2.5);
* c_B: omega_B and the 18 BEEP nonces;
* Y in F^1438 (the wire carries 1,410 of them; the other 28 are public linear functions of those).

---------------------------------------------------------------------------------------------------
## 5. The two conditions the reduction needs

### 5.1 (PRE): the pre-opening layers with an ideal opening

Ideal opening: the prover hands (q, t) and D to a trusted party that tells the verifier only whether
<q, D> = t. For the honest prover the answer is always "yes" (completeness of the reductions: (2.1)
holds identically), so the verifier's view of that hybrid protocol is exactly (x, c_pre, a).

**(PRE) with error eps_pre** [HYPOTHESIS; the "layers" line of this round]: there is an efficient
S_pre(x) with SD( (c_pre, a) under D_int(x, W), S_pre(x) ) <= eps_pre for every valid (x, W).

In G_int, a = f_x(W, U, c_pre) for a deterministic f_x (READ: no pre-opening layer receives the masked
message, the pads, or sigma-dependent data: `Opening::prove` passes `witness`, `padded`,
`committed.binary_masks`; `committed.message` and `committed.oracle` are read only by `root()`,
`binding()` and `beep::prove`). So (PRE) is a statement about mu_U only.

What I can say about (PRE) from sections 2.2-2.5 (structure READ, counting NOT done per circuit): every
message is "clear value + a committed mask that is used as a mask exactly once" (XOR pad on a bounded
integer whose range is the pad's range; additive field pad; Beaver triple with a sacrificed second
triple, where (left + a, right + b, a + tau a', b + b') is a bijective image of (a, b, a', b') for
tau != 0; s^2 + s for the trace values; b for A). If the index bookkeeping in the three large files is as
in the writers, S_pre simply samples every message uniformly from its range (trace-zero hyperplane for
the U_i; canonical encodings), and eps_pre is the sum of the F_p pad biases (each
`Fp::from_uniform_bytes` of 512 bits: <= 2^-257) — no "more evaluations than mask coefficients" count
arises because NO terminal evaluation is opened in the clear (section 2.5). This paragraph is an
expectation for the layers line to confirm or refute, not a result of this note.

### 5.2 (CV): the opening

Fix q in F^A and an opening datum omega_B. Write G = G_sigma, V = V(omega_B, q), ker q = {delta in F^A :
<q, delta> = 0}.

**(CV)(omega_B, q):**   V iota(ker q) ⊆ V G(F^P).

In words: every change of the committed data that preserves the claim is compensated, on the whole
view, by a change of the pads.

**Lemma 5.1 (equivalent forms; PAPER; (a)=>(b) and (a)<=>(d) LEAN).** The following are equivalent.
(a) (CV)(omega_B, q).
(b) Row form: for every c in F^1438 with c V G = 0 there is lam in F with c V iota = lam q^T.
    ("Every pad-free combination of view rows sees the data only through the claim.")
(c) Rank form: rank [V G | V iota B_q] = rank (V G), B_q any basis matrix of ker q. Equivalently
    rank(V Gamma restricted to F^P x ker q) = rank(V G), Gamma = [G | iota]. If moreover t is a function
    of the view (i.e. ker(V Gamma) ⊆ F^P x ker q; true when no batching coin gamma_0 on the claim chain
    is zero) this reads **rank(V G) = rank(V [G | iota]) - 1**.
(d) Distribution form: for all D_1, D_2 in F^A with <q, D_1> = <q, D_2>, the laws of V(iota D_1 + G r)
    and V(iota D_2 + G r), r uniform on F^P, are identical.
*Proof.* (a)=>(b): c V iota vanishes on ker q (c V iota delta = c V G rho = 0), and a functional
vanishing on ker q is a multiple of q (LEAN `CV.row_form`, `exists_smul_of_ker_le`). (b)=>(a): if
V iota delta is not in the subspace V G(F^P) for some delta in ker q, a functional c vanishes on the
subspace and not on V iota delta; then c V G = 0 and c V iota delta != 0 = lam <q, delta>, contradiction
(finite-dimensional duality; paper). (a)<=>(c): column spaces. (a)<=>(d): LEAN
`cv_iff_card_fibre_eq`: (=>) r -> r + rho with V iota(D_1 - D_2) = V G rho is a bijection of pads that
maps the fibre of y under D_1 onto the fibre under D_2; (<=) with D_2 = 0, D_1 = delta the view
V iota delta has positive probability under D_1, hence under 0, so V iota delta = V G r for some r.
Rank form with "-1": V Gamma(F^P x ker q) has codimension 0 or 1 in V Gamma(F^{P+A}), and it is 1 iff the
functional (r, D) -> <q, D> factors through V Gamma. ∎
Exhaustive check of (a)=(b)=(d)=(simulator correct) on 11,000 random small instances over GF(2) and
GF(4): RUN, `cv_exhaustive.py`, `cv_exhaustive.log` (all four forms agree on every instance; on every
failing instance some D has SD(real, simulated) = 1).

**Quantifiers and the failure event.** Good(q) := {omega_B : (CV)(omega_B, q)},

    eps_CV := sup over q in F^A with q_A = 1 of  Pr_{omega_B ~ Omega_B}[ omega_B not in Good(q) ],

Omega_B = the law of omega_B under Lemma PC: sigma uniform (so (pi, scales) with the law of
`Layout::visit`), the 140 field coins uniform and independent conditioned on x_0 != 0, I_0 a uniform
38-subset of 2^18, I_1 a uniform 28-subset of 2^17, all independent. **The supremum over q is
needed**: q is a function of (W, U, c_pre), and is independent of omega_B (Lemma PC), but it is not
uniform and the witness-knowing distinguisher's view fixes it; a rank theorem that holds "for random q"
would not suffice, one "for every q" (or for every q in an explicitly described set that provably
contains all reachable q, e.g. q_A = 1) does. Sufficient stronger forms: for every q and every
(I_0, I_1), Pr over (sigma, field coins) of failure <= eps_1 (then eps_CV <= eps_1); or an explicit bad
set of position pairs of probability eps_pos plus a conditional bound.

**(CV) with error eps_CV** [HYPOTHESIS; the "rank" line of this round]: a proved bound on eps_CV.

**Lemma 5.3 (where q enters; a sufficient decomposition; PAPER).** Split V = [V'; C]: C the 14
fold-coefficient rows (the only rows that depend on q), V' the other 1,424 rows (a function of omega_B
alone). Let K_0 := {rho in F^P : V' G rho = 0} and let c* = (c*_{V'}, c*_C) be the claim combination of
section 8 (c* V = kappa ext(q)^T on F^N). Suppose
  (CV')  V' iota(F^A) ⊆ V' G(F^P)        (q-free: the pads compensate EVERY data direction on V');
  (K0)   dim C G(K_0) >= 13              (the coefficient rows have rank 13 on the pad kernel of V');
  (NZ)   c*_C != 0                       (true unless a batching coin is 0: probability <= 2^-128 each).
Then (CV)(omega_B, q) holds.
*Proof.* Let delta in ker q. By (CV') there is rho_1 with V'(iota delta + G rho_1) = 0. Put
y := C(iota delta + G rho_1) in F^14. Applying c* V = kappa ext(q)^T to m = iota delta + G rho_1 and
using (1.1): c*_C . y = kappa <q, delta> = 0. The same identity on m = G rho, rho in K_0, gives
c*_C . C G rho = 0. So C G(K_0) ⊆ H := {y : c*_C . y = 0}, which has dimension 13 by (NZ); by (K0)
C G(K_0) = H, so y = C G rho_2 for some rho_2 in K_0, and rho := rho_1 + rho_2 satisfies
V iota delta = V G rho. ∎
Remarks. (CV') does not involve q at all, so "for every q" is free there; q enters only (K0), through
the folded parts of ext(q) inside the weights w_k, and (K0) must be proved for every q with q_A = 1
(the statement called (K0) in r3k-rederive.md is of this type; I did not check whether its proof is
uniform in q). Conversely, if (CV) holds for two non-proportional claim vectors with the same omega_B
then (CV') holds; so (CV') is the natural q-free core of the rank theorem.

---------------------------------------------------------------------------------------------------
## 6. The simulator and the reduction

**Simulator S_int(x).**
1. (c_pre, a) <- S_pre(x). Compute (q, t) := Claim(x, c_pre, a) with the verifier's code (2.1).
2. Sample sigma uniform; query the mixer stream, build G_sigma. Sample c_B ~ Omega_B given sigma as
   the honest verifier would: fresh field coins (resample x_0 if 0), positions by rejection of repeats,
   each nonce as the index of the first success in independent Bernoulli(2^-bits) trials.
3. r' uniform in F^P;  m' := iota(t e_A) + G_sigma r'  (e_A = last unit vector of F^A; by (1.1),
   <ext(q), m'> = t q_A = t).
4. Run the honest BEEP prover's field computations on m' with the coins c_B and the claim (q, t): this
   yields Y' = V(omega_B, q) m' (including b'_1, b'_2). Output z' = (x, c_pre, a, c_B, Y').
S_int is efficient (one honest opening), uses only the mixer oracle, and its output is an accepting
transcript (the final check `dot(weights, final) == claim` holds because the claim chain is the one of
an honest opening of m' with <ext(q), m'> = t).

**Theorem RED (PAPER).** Assume (A2), (COMPL), (PRE) with eps_pre, (CV) with eps_CV. Then for every valid
(x, W):  SD(D_int(x, W), S_int(x)) <= eps_pre + eps_CV.

*Proof.* Three games.
* H_0 = D_int(x, W): (U, r, coins) as in G_int; a = f_x(W, U, c_pre); D = D(W, U); Y = V(iota D + G r).
* H_1: as H_0 but Y is replaced by Y' = V(iota(t e_A) + G r'), r' fresh uniform, (q, t) = Claim(x,
  c_pre, a).
* H_2 = S_int(x): as H_1 with (c_pre, a) drawn from S_pre(x).

H_0 vs H_1. Condition on (U, c_pre) (W is fixed). This fixes a, D, q, t, and <q, D> = t = <q, t e_A>
by (2.1) and q_A = 1. By Lemma PC, c_B (hence omega_B) is independent of (U, c_pre) and has law
Omega_B, and r, r' are uniform and independent of everything else by (A2). On the event omega_B in
Good(q), Lemma 5.1(d) with D_1 = D, D_2 = t e_A gives Law(Y | U, c_pre, c_B) = Law(Y' | U, c_pre, c_B)
(both uniform on the same coset of V G(F^P)). So the conditional laws of the full views agree except
on an event of probability <= sup_q Pr[omega_B not in Good(q)] = eps_CV, whence SD(H_0, H_1) <=
eps_CV. (V depends on q, which is fixed by the conditioning; the coins of the opening are drawn after
and independently of q in G_int.)

H_1 vs H_2. In H_1 the view is a randomised function of (c_pre, a) alone: (q, t) are computed from
(x, c_pre, a); sigma, c_B, r' are fresh. The same function applied to S_pre(x) is H_2. By data
processing SD(H_1, H_2) <= SD((c_pre, a)_real, S_pre(x)) <= eps_pre. ∎

Remarks.
1. The header values b_1, b_2 are part of Y although they are sent before the pre-opening layers; in
   G_int this ordering is irrelevant (coins are independent of messages); in the hash model the
   pre-opening coins are hash values of inputs that contain (R_0, sigma, b), still fresh (INHERITED).
2. The theorem does not use any property of mu_U, of the witness encoding, or of the geometry.
3. Dependence on PAD_WORDS: only through eps_CV (and the layout). One free remark on 2,048: the
   reduction is identical; I make no statement about eps_CV there.
4. Lean (`formal/HinokiZK/ClearView.lean`, new, registered in `HinokiZK.lean`): `CV`,
   `CV.card_fibre_eq` (the H_0 -> H_1 step on one public datum: equal fibre counts, i.e. identical view
   distributions, for two data vectors with the same claim), `cv_of_card_fibre_eq`,
   `cv_iff_card_fibre_eq`, `exists_smul_of_ker_le`, `CV.row_form`. Not in Lean: the probabilistic
   wrapper (conditioning, eps_CV, data processing), Lemma PC, the converse of the row form.

---------------------------------------------------------------------------------------------------
## 7. What happens when (CV) fails: a leak, not a failed proof

Fix (omega_B, q) not in Good(q). Let L := {c : c V G = 0} and Lambda := {c V iota : c in L}, a subspace
of functionals on F^A; k := dim(Lambda + F q) - 1 >= 1 (the excess).

**Proposition 7.1 (PAPER).** For fixed (omega_B, q) and any D, Y = V(iota D + G r) is uniform on the
coset V iota D + V G(F^P); the coset, hence the law of Y, is determined by D exactly through the values
(l(D))_{l in Lambda}, and two data vectors give the same law iff they agree on Lambda. So the opening
view reveals precisely the F-linear functionals Lambda of D = (witness words, inner masks): the
public one (q, value t) and k further ones when (CV) fails.
*Proof.* Cosets of a subspace S are separated exactly by the functionals vanishing on S. ∎

Consequences, stated exactly.
* **Nothing aborts.** The prover does not test the rank; the proof is produced, is valid, and the
  verifier accepts. A failure of (CV) is not a failed proof.
* **It is a leak of k field elements of linear information about D on that proof.** Whether a
  distinguisher that knows W can exploit it depends on the law of Lambda(D(W, U)) given the pre-opening
  view: the exact criterion for the composed protocol is
  (CV-res): for all valid W, W' and all (c_pre, a), the law of (l(D(W, U)))_{l in Lambda}, U ~ mu_U
  conditioned on f_x(W, U, c_pre) = a, equals the law for W'.
  (CV) is the special case Lambda ⊆ F q, where the value is the public t. If some l in Lambda \ F q is
  supported on witness words only, l(D) is a deterministic function of the witness: the view then
  determines a linear relation on witness words (advantage about 1 for a W-knowing distinguisher on
  that proof, and 128 k bits of linear information about the witness for anybody). If l has weight on
  inner-mask words with unconsumed entropy (for instance the 48 unused bits of each fold-pad word, the
  seed parities), l(D) may still be uniform; I did NOT analyse the residual law and make no claim. The
  reduction therefore charges the whole event: the composed error contains eps_CV, and a failure must
  be treated as a real leak.
* **(CV) is not an artefact of the proof technique** for the opening taken alone: by Lemma 5.1(d)
  (LEAN) it is equivalent to perfect independence of the opening view from D given the claim. A
  smaller sufficient condition exists only by using the residual randomness of U ((CV-res)).
* **Who controls the failure event.** omega_B is a hash output of an honest prover's transcript; the
  only party that could bias it is the prover (grinding nonces: it takes the first valid one), who is
  honest in zero knowledge. A verifier or third party cannot choose positions or challenges of a
  non-interactive proof. So eps_CV is a per-proof probability, not an adversarial success probability
  per query.
* Counting obstruction (necessary, far from sufficient): (CV) forces
  dim V Gamma(F^P x ker q) = rank(V G) <= P, i.e. the rank of the view on the message space, minus the
  claim direction, cannot exceed the number of pads. The code enforces only `view_count() <= PAD_WORDS` (1,410 <= 3,072) and `ceil(A/128) <= P - ceil(P/128)`
  (`Policy::new`, READ): a counting check, not a rank check.

---------------------------------------------------------------------------------------------------
## 8. Composition: what is handed to the opening, and the exact row list of (CV)

**Points.** The opening's own points (z_1, z_2, DEEP points, pins, folds, positions) are coins of the
binding and BEEP transcripts: independent of the pads and of D in G_int (Lemma PC); in the hash model
they are hash values at inputs containing R_0 (INHERITED independence, Proposition IND). The claim
vector q is NOT a coin: it is a function of (x, c_pre, a), hence of (W, U); it is independent of
(sigma, r, c_B). (CV) must therefore hold for every reachable q (section 5.2).

**Values.** The only value handed from the earlier layers to the opening is the target t of (2.1). It
is a deterministic function of prover messages that are already in the view (U_i, A, the sumcheck
messages through `terminal.target`) and of coins. It is neither an evaluation of the witness nor
masked by a pad of r; it is "masked" only in the sense that the messages it is computed from are
masked by U3 (seeds, blind, sumcheck masks). In the simulation it is recomputed from the simulated a.
No other evaluation of the committed data is revealed before the opening: READ, no pre-opening layer
reads m; all their outputs are claims carried forward ("GKR has no check of its own", piop.md).

**Rows that (CV) must contain: all 1,438 rows of V** (N = 2^16; 1,954 at 2^17; 1,344 at 2^13):

| rows | count (2^16) | functional of m |
|---|---|---|
| header binding values b_1, b_2 | 2 | B(z_i): interleaved evaluation at z_i (16 lanes) |
| DEEP evaluations, level-0 folds | 2 (6+6+6+5) = 46 | halves of m_k against the DEEP weights (first fold: interleaved, 8 lanes) |
| fold coefficients | 2 x 7 = 14 | <w_k even-part, m_k even-part>, <w_k^0 + w_k^1, m_k^0 + m_k^1>; w_k depends on q and on all earlier gamma, DEEP points, pins, positions |
| level-1 pin claims | 2 | basis(z) on m_4 |
| opened level-0 rows | 38 x 16 = 608 | rows I_0 of Enc_0(m) |
| DEEP evaluations, level-1 folds | 2 (5+5+5) = 30 | on m_4, m_5, m_6 |
| final message | 512 | m_7 |
| opened level-1 rows | 28 x 8 = 224 (196 on the wire) | rows I_1 of Enc_1(m_4) |

Dropping the 28 reconstructed lanes changes nothing ((CV) for V implies (CV) for any row-subset, and
those lanes are linear functions of the other rows on all of F^N).

**What (CV) must NOT contain, and why.**
* t is not a row. It is the public direction: the right-hand side "lam q^T". One combination c* of
  the 1,438 rows equals kappa ext(q)^T as a functional on ALL of F^N (PAPER: put t := <ext(q), m> for an
  arbitrary m in F^N; then claim_0 = <w_0, m> and every step of the claim chain in `prove_or_verify`
  — h(x) from (h(0), X^2 coefficient, claim), the DEEP batching, the pin and folded-query batching — is
  an identity in m, ending in <w_7, m_7> = claim_7 = kappa <ext(q), m> + (a public linear combination
  of the other view values); kappa = the product of the nine batching coins gamma_0 on the chain). c*
  is pad-free by (1.1) and its data part is kappa q. This is the single non-identity element that (CV)
  allows in the left kernel of V G (if kappa = 0 it is one more identity).
* Pre-opening messages are not rows: they do not involve r. They are handled by conditioning on D:
  (CV) quantifies over ALL data directions in ker q, i.e. it gives independence of Y from D given t
  whatever else about D is known. That is exactly why the composition H_0 -> H_1 -> H_2 is sound, and
  it is the conservative choice: (CV) asks the pads to hide the inner masks U as well as the witness.
* Digests and salts are outside the clear view (hash hops).

**Expected structure of the left kernel of V G** (to be proved by the rank line; RUN evidence in
section 9): pad-free row combinations are (i) identities on the whole message space image
iota(F^A) + G(F^P): the 28 reconstructed lanes, fold/DEEP/final-word consistency relations, and the
final words of the all-zero blocks [P, first_block) (246 blocks = 246 identically-zero final words at
A = 30,916); these have c V iota = 0; and (ii) c*, with c* V iota = kappa q. (CV) says there is
nothing else: **rank(V G) = rank(V [G | iota]) - 1**.

Accounting at A = 30,916 (PAPER for the listed relations being pad-free; that there are no others is
the measured rank of section 9, not a proof): 246 zero-block final words + 28 reconstructed lanes + 5
relations "(1 + x_6) DEEP_even(z) + x_6 DEEP_odd(z) = <basis(z), m_7>" for the 5 DEEP points of the last
fold (identities on F^N: the final message determines the folded DEEP value) + c* = **280** pad-free
combinations, and 1,438 - 280 = **1,158**, which is exactly the pad-rank measured on every transcript
of section 11. So on those transcripts the left kernel of V G is spanned by 279 identities of the
message space and the public claim.

---------------------------------------------------------------------------------------------------
## 9. Per-sample evidence at the pinned geometry (RUN; evidence, not a proof)

**Lemma RT (random-direction test; PAPER).** If (CV)(omega_B, q) fails and delta is uniform in ker q,
then Pr[V iota delta in V G(F^P)] <= 2^-128. (The good deltas form a proper F-subspace of ker q.) So one
uniform claim-preserving data direction that is compensated by pads certifies (CV) for that
(omega_B, q), with one-sided error 2^-128 over the test's own randomness.

The existing rank harness (formal/experiments/rank, the real `Policy`, `Layout::visit`, `prove`,
`verify`, verbatim copies of the crate's BEEP sources; build with 3,072 pads from the previous round,
`/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment`) performs
exactly this test: it adjoins to V G the column V iota d' for a random d' with <q, d'> = 0 and reports
whether that column is a pivot ("data-column-pivot(clear-view leak)"). I ran it on fresh transcripts
of the pinned JoinSplit<2> geometry (packed_log 16, A = 30,916, rates 6,8, slacks 14,10, query_work 18,
second_fold_log 3), with D and q random field vectors, and with the harness's structured claim
vectors `q=unit`, `q=eq`. Logs: `/tmp/claude-0/s/819529963963/scratchpad/cv/reduce/harness_js2_3072*.log`.
RESULTS: see the table appended at the end of this file (section 11).

Caveats. (1) D and q in the harness are not the real witness and ring-switch weights; by Theorem RED
that is irrelevant for D (the condition does not involve D) but q matters through 14 rows: the real q
has a specific structure (section 2.5) that the harness does not reproduce. (2) Lemma RT's randomness
is the harness's RNG, not a proof-grade source. (3) A handful of transcripts says nothing about an
event of probability 2^-100.

---------------------------------------------------------------------------------------------------
## 10. Gaps, in order of leverage

1. **eps_CV is not bounded here.** The whole of (A4) at the opening rests on a rank theorem for all
   1,438 rows, for every q with q_A = 1, with an explicit event over (sigma, 140 field coins, I_0,
   I_1). The earlier rounds proved a related statement for the 14 fold-coefficient rows and for single
   unopened leaves, not this.
2. **(PRE) is not proved here.** Structure read (every message is masked once; no terminal evaluation
   in the clear); the index bookkeeping in `gkr/mod.rs`, `binary_sumcheck.rs`,
   `pallas_gate_sumcheck/` and the per-circuit counts were not checked by me.
3. (COMPL): witness-independent aborts, READ for the named checks only.
4. Hash-model wrapper (eps_coll, Pi, salted leaf hop, PRG idealisation of the seven streams): INHERITED.
5. The residual analysis (CV-res) of section 7 is open; it could only weaken what is needed.
6. Count of field coins 140 (mine) vs 138 (r3k-tier2.md): not reconciled; immaterial for this note.
7. The summary numbers quoted in the task context ("view rank 1,158 / 1,462 / 1,816 for N = 2^13 /
   2^16 / 2^17") do not match what I measure: 1,158 is the pad-rank at N = 2^16 with A = 30,916 (1,438
   rows minus 280 pad-free combinations). I did not re-measure the other geometries.

---------------------------------------------------------------------------------------------------
## 11. Results of the runs of section 9 (RUN; 3,072 pads; N = 2^16, A = 30,916; real BEEP prover code)

Binary: the previous round's scratch build of the rank harness with `PAD_WORDS = 3072`. Each line is
one fresh honest opening (real `Policy::new`, `Layout::mask`, `prove`, `verify`; proof verified; all
1,438 disclosed values reproduced as linear functionals of m), then exact Gaussian elimination over
GF(2^128) of [V G | V iota d'], d' random with <q, d'> = 0 (Lemma RT).

| log | claim vector q | transcripts | rows | pad-rank of V G | left-kernel dim (rows - rank) | data column a pivot ("leak") |
|---|---|---|---|---|---|---|
| `harness_js2_3072.log` | random | 2 (the second cut short by me after 3 extras) | 1,438 | 1,158 | 280 | false, false |
| `harness_js2_3072_q.log` | unit (one nonzero weight) | 3 | 1,438 | 1,158 | 280 | false x 3 |
| `harness_js2_3072_q.log` | eq (equality table of a random point) | 3 | 1,438 | 1,158 | 280 | false x 3 |
| `harness_js2_3072_q.log` | random | 3 | 1,438 | 1,158 | 280 | false x 3 |
| `harness_js2_3072_margin.log` | random | 1 | 1,438 | 1,158 | 280 | false |

So on 12 transcripts (CV)(omega_B, q) holds (each with one-sided error 2^-128 of the test), with the
kernel dimension 280 predicted in section 8 (246 + 28 + 5 + 1).

Margin, synthetic extra opened rows added to the view (hypothetical: the code opens 38 and 28):

| extra level-0 rows | extra level-1 rows | rows | pad-rank | pads left (3,072 - rank) | leak |
|---|---|---|---|---|---|
| 10 | 0 | 1,598 | 1,318 | 1,754 | false (2 transcripts) |
| 40 | 0 | 2,078 | 1,798 | 1,274 | false (2) |
| 90 | 0 | 2,878 | 2,598 | 474 | false |
| 100 | 0 | 3,038 | 2,758 | 314 | false |
| 110 | 0 | 3,198 | 2,918 | 154 | false |
| 119 | 0 | 3,342 | 3,062 | 10 | false |
| **120** | 0 | 3,358 | **3,072** | **0** | **true** |
| 0 | 40 | 1,758 | 1,438 | 1,634 | false |

Reading. Each extra level-0 row costs 16 pads of rank, each extra level-1 row 7 (the eighth lane is
determined by the final message). On this transcript (CV) holds up to the counting limit and fails at
the first row count for which 1,158 + 16 e > 3,072 (e = 120): the pads are used without loss, and the
test does detect a failure (positive control). The real view uses 1,158 of 3,072 pad dimensions; the
slack is 1,914 dimensions = 119 level-0 rows. Note that the number of functionals may exceed 3,072
without a leak (3,342 rows at e = 119), because 280 of them are identities or the claim: the code's
check `view_count() <= PAD_WORDS` is a counting check on 1,410, neither necessary in that form nor
sufficient. All of this is per-transcript evidence at fixed coins with stand-in D and q; it is not a
bound on eps_CV.

## 12. Files

* Notes: `/tmp/claude-0/s/819529963963/scratchpad/notes/cv-reduce.md` (this file).
* Lean (new, in the repository, not committed): `/home/user/common/crates/hinoki/formal/HinokiZK/ClearView.lean`,
  one import line added to `/home/user/common/crates/hinoki/formal/HinokiZK.lean`. `lake build`:
  "Build completed successfully (6707 jobs)"; `#print axioms` of `CV.card_fibre_eq`,
  `cv_iff_card_fibre_eq`, `CV.row_form`: propext, Classical.choice, Quot.sound. No sorry / admit /
  native_decide / axiom. Scratch copy and the axiom check:
  `/tmp/claude-0/s/819529963963/scratchpad/cv/reduce/lean/ClearView.lean`, `.../lean/Ax.lean`.
* Exhaustive small-field check of Lemma 5.1 and of the simulator step:
  `/tmp/claude-0/s/819529963963/scratchpad/cv/reduce/cv_exhaustive.py`, `cv_exhaustive.log`.
* Harness logs: `/tmp/claude-0/s/819529963963/scratchpad/cv/reduce/harness_js2_3072.log` (contains
  "Terminated" lines: I stopped its later iterations), `harness_js2_3072_q.log`,
  `harness_js2_3072_margin.log`.
