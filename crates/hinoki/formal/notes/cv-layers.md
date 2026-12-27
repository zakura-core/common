# cv-layers: clear-view zero knowledge of the layers before the BEEP opening (salted protocol, PAD_WORDS = 3072)

Task: attack assumption (A4) on the part of the proof produced BEFORE the BEEP opening: masked Pallas
gate / lookup sumcheck, masked fp64 bit sumcheck, BitZ integer folds and fingerprints, masked GKR,
masked binary gate sumcheck, batching, masked ring-switch sumcheck, trace packing.

Status words. READ = read in the source (repository at HEAD, `crates/hinoki/src`, line numbers of the
unmodified files). RUN = executed, log named. PAPER = proved in this note. NOT DONE = stated as open.
Nothing under `/home/user/common/crates/*/src`, no Lean file and no doc was modified. All runs used the
scratch copy `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/ws` (the 3,072-pad workspace copy of
`r3k/run/ws` plus the instrumentation of section 7).

PAD_WORDS: the layers treated here never read the compact pads (section 6, hypothesis (H-noread)), so
nothing in sections 2 to 5 depends on the pad count. All runs were made at 3,072 pads. One free remark
on 2,048: the statements of sections 2 to 5 are literally the same there.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**No leak found in any layer before the opening, and for these layers the simulatability is PROVED,
with error at most 2^-253 for the pinned circuits, for the public-coin interactive protocol with an
honest verifier (Theorem L, section 5).** The mechanism is not a Libra-style polynomial mask and there
is no degree-of-freedom counting to get wrong: every field element or integer the prover sends before
the opening is the "clear" value plus a one-time pad coordinate that is committed inside the same
message and is used as a pad for that one message only (Longfellow / Ligero style "pad the transcript,
defer every check to a linear claim on committed pads"; products by a committed Beaver triple plus a
sacrificed triple). The messages are therefore jointly uniform on a fixed product set, for every
witness, every statement and EVERY value of the challenges (there is no exceptional challenge set in
these layers).

What this does and does not give for (A4):

* It reduces (A4) exactly to one linear-algebra condition on the opening, (OPEN-LIN) of section 6:
  "every combination of the opening's linear view rows that is free of the 3,072 compact pads is, on
  the data coordinates, a multiple of the public claim vector q". Theorem C (PAPER): (A4) holds with
  statistical distance at most Pr[not OPEN-LIN] + 2^-253, the probability being over the mixer seed,
  the verifier coins and uniformly random pre-opening messages; it does not depend on the witness.
  (OPEN-LIN) is the condition the earlier rounds measured per sample ("every pad-free combination of
  view rows was an identity on the message space or the public claim"). It is NOT proved here and is
  the entire remaining content of (A4). The compact-mask reuse of 3,072 pads lives only there.
* Model. Theorems L and C are for the interactive public-coin protocol (challenges = fresh verifier
  coins, honest verifier, one proof). The transfer to the Fiat-Shamir proof in the (programmable)
  random-oracle model needs the header (root R_0) to be unpredictable and is NOT re-proved here; it is
  the job of Proposition IND / the leaf hops of the earlier notes.
* Randomness. All mask randomness is the output of a keyed BLAKE2Xs stream under a fresh 256-bit seed
  (7 seeds per proof, RUN). So "perfect" above means perfect for truly uniform masks; for the real
  prover add the ideal-hash term n_seed * Q_X / 2^256 or a PRG assumption on keyed BLAKE2Xs
  (section 4.8). The earlier notes already carry this term (eps_prg).
* Covered: the stock prover path (`HinokiKey::prove_circuit_with_binary`, not the low-memory and not
  the device prover).

Numeric confirmation on the real prover at the real geometries (section 7): for key-switch
authorization (N = 2^13), IronwoodJoinSplit<2> (N = 2^16) and key-switch validity (N = 2^17) every
byte of the four pre-opening streams is accounted for as one of the instrumented masked messages or a
grinding nonce; no mask coordinate is used for two messages; and for two different statements with
different witnesses I solved for mask values under which the UNMODIFIED prover logic emits the same
uniformly random target bytes for all pre-opening messages (850 / 1,110 messages), and the resulting
complete proofs verify.

---------------------------------------------------------------------------------------------------
## 1. Objects and notation

F = GF(2^128); F_p = Pallas base field (255 bits); F_{q^2} with q = 2^64 - 59; H = {u in F : Tr(u) = 0}
(index 2 in F).

Shape: rows_log r, columns_log c, lb = r + c bit-address coordinates (`Shape`, `pcs/mod.rs` 38-82).

**Data vector D** (what the compact mask is added to; `CommittedWitness::new`, `pcs/mod.rs` 250-274):
D = (W | B) in F^A, A = `BinaryMasks::committed_words()` = "data words" of the earlier notes.

* W = the first `witness_words = bitz::Layout::end_word()` 128-bit words of the padded bit witness
  (`bitz::Layout::pad`, `bitz/mod.rs` 156-208): witness bits [0, relation.bits), zero bits up to
  `first_bit`, then five pad regions filled with random bits:
  fold pads (2a words of 128 bits, a = active columns; `fold_bits` = 64 + r bits of each are read),
  bridge column pads (25 words of 64 bits; `column_bits` <= 63 bits of each are read),
  fp64 round pads (2 lb slots of 128 bits, each a uniform element of F_{q^2}, by rejection),
  Pallas pads (`pallas.words()` slots of 256 bits, canonical F_p elements),
  quotient pads (6 words of 64 bits; 24 bits of each are read).
* B = `BinaryMasks::sample()` (`pcs/mod.rs` 230-240): GKR round words and triples, binary-circuit round
  words and triples, 2 lb ring-switch round masks, 128 trace seeds s_0..s_127, blind r, and r^2.

Committed message m = iota(D) + G_sigma rho in F^N (rho = the 3,072 compact pads, sigma = mixer seed;
`compact_mask::Layout::mask`). Sections 2 to 5 never look at m.

Real parameters (RUN, `info:` lines of the logs of section 7; profiles from the callers' code as in
`r3k-circuits.md`):

| circuit (profile) | N | r | c | a | fold_bits | column_bits | Pallas pads | witness_words | GKR words | circuit words | A |
|---|---|---|---|---|---|---|---|---|---|---|---|
| key-switch authorization (`4-7~12-11`, k 3, grind 13) | 2^13 | 14 | 6 | 16 | 78 | 55 | 31 | 2,941 | 540 | 41 | 3,692 |
| IronwoodJoinSplit<2> recovery (`6-8~14-10`, k 3, grind 18) | 2^16 | 16 | 6 | 37 | 80 | 58 | 143 | 30,047 | 646 | 49 | 30,916 |
| key-switch validity (`6-8~14-10`, k 3, grind 18) | 2^17 | 16 | 8 | 125 | 80 | 60 | 153 | 113,636 | 714 | 53 | 114,581 |

---------------------------------------------------------------------------------------------------
## 2. Where the bytes of the pre-opening proof come from (READ, and RUN byte-exact)

Prover entry: `proof/prover.rs::prove_with_advice` (57-150). Order: `opening.pad` (BitZ pads) ->
`CommittedWitness::new` (binary masks, compact mask, commit) -> header (root, mixer seed, 2 binding
values, nonce) -> `masked_pallas::prove` -> `fp64_bit_sumcheck::Layout::prove` -> `Opening::prove`
(`pcs/mod.rs` 349-399): `bitz::reduce` (folds, quotients, GKR) -> `masked_binary_claim` ->
`batch` -> `ring_switch::reduce_masked` (bit sumcheck, trace packing) -> `beep::prove`.

Proof parts before the BEEP proof and the ONLY code that writes them:

| stream | written by | sites |
|---|---|---|
| Pallas stream | `masked_pallas::Exchange::read` (190-201) and `::grind` (223-234) | `read` is called from `mask_at` (212), `masked_product` (259, 260), `sacrifice` (282, 283) |
| fp64 part: 25 columns + lb rounds | `fp64_bit_sumcheck::Layout::prove` (171-199): `columns` (182); rounds through the closure `message` of `bit_sumcheck::BitChunks::prove` (277-280) and `sumcheck::prove_round` | |
| BitZ reduction stream and opening prefix | `pcs::Exchange::message` via `field` / `integer`, and `challenge` (nonce) (`pcs/mod.rs` 500-575) | `field`: `transcript_masks::State::read` (149), `::product` (198, 202), `ring_switch::message_round` (609, 610), `trace_packing::reduce` (119, 127); `integer`: `bitz::masked_quotient` (270), `bitz::reduce` (523) |

(grep over the crate for `.field(`, `.integer(`, `.message(`, `extend_from_slice`: no other writer.)
RUN: with a hook at each of these sites, (sum of hooked message bytes) + (nonce bytes) equals the
length of each stream exactly:

| | Pallas | fp64 | reduction + opening prefix |
|---|---|---|---|
| KS-auth | 29 x 32 + 104 = 1,032 | 200 + 640 + 160 = 1,000 | 338 + 11,488 + 2,400 = 14,226 = 10,554 + 3,672 |
| JS<2> | 129 x 32 + 136 = 4,264 | 200 + 704 + 176 = 1,080 | 758 + 13,312 + 714 = 14,784 = 11,166 + 3,618 |
| KS-validity | 139 x 32 + 152 = 4,600 | 200 + 768 + 192 = 1,160 | 2,518 + 14,528 + 790 = 17,836 = 14,082 + 3,754 |

So there is no prover message before the opening other than those of section 3 and nonces. The
nonces are the least integers passing a work predicate on a hash of the transcript so far
(`sumcheck::grind`, `Blake2sTranscript::grind`): public deterministic functions of the transcript.

---------------------------------------------------------------------------------------------------
## 3. The messages, layer by layer

Notation: "pad[j]" is a coordinate of D. "OTP" = the message is clear + (bijective image of) a pad
coordinate that is uniform and is used as a pad nowhere else. "data use" = a pad coordinate that
later enters the CLEAR part of other messages or a deferred linear claim (never sent).

### 3.1 Masked Pallas gate / lookup sumcheck (`masked_pallas.rs`, `pallas_gate_sumcheck/`)

Proves: the batched Pallas equations (zero-check with eq weights from `sample_eq`; products of affine
forms, lowered lookups / selections) reduce to one linear claim
sum_slots weight_s * value_s = announced + sum_j w_j * pallasPad[j] over F_p (`Claim`, 139-142), which
the bridge (3.2, 3.3) checks against the committed bits.

Messages (all in F_p, 32 bytes, each followed by its absorption):
1. `private(clear)` = clear + pad[index], index = running message counter (203-217): the linear term,
   `degree` coefficients per gate round (`reduce_masked`, 199-205), the terminal factor values (225,
   229). In batch mode also 2 per round of the product batch sumcheck (`mask_at`, 332-334).
2. `masked_product(left, right, start)` (253-272): x = value(left) + pad[a], y = value(right) + pad[b],
   (a, b, c) = (start, start+1, start+2), c = a*b by `prepare` (85-99). The product is carried as the
   affine form x*y - y*pad[a] - x*pad[b] + pad[c] (identity checked, section 7.4).
3. `sacrifice(start)` (274-299): tau sampled after the triples are committed; prover aborts if tau = 0;
   d = pad[a] - tau*pad[a'], e = pad[b] - pad[b'] with a second triple (a', b', c'). Check
   d*e - c + tau*c' + tau*e*a' + d*b' = 0 (identity checked).
   With fewer than 4 products each product has its own sacrificed triple (stride 6); with 4 or more
   (`batch_products`) the products are checked by one sumcheck over the PAD tables
   (a_i, w_i b_i) -> sum_i w_i c_i, whose round messages are type 1 and whose terminal is one
   `masked_product` + one `sacrifice`.

Standard argument instantiated: one-time-pad of the sumcheck transcript with committed pads, checks
deferred to a linear opening (Longfellow section 4-6 / Ligero pad rows); committed multiplication
triple and sacrifice (cut-and-choose-free sacrifice as in MPC-in-the-head). NOT Libra / CFS masking:
no mask polynomial exists, nothing is "evaluated".

Counting (RUN): KS-auth: 25 type-1 + 2 operands + 2 sacrifice = 29 messages, 29 distinct pad
coordinates out of 31 (the other 2 are c, c', derived). JS<2>: 93 + 8 type-1, 26 operands, 2 sacrifice
= 129 messages, 129 distinct coordinates out of 143 (14 derived: 12 c_i, c'', c'). KS-validity: 103 + 8,
26, 2 = 139 messages, 139 distinct coordinates out of 153.

Unmasked functions of the witness: none. In particular the final evaluations of the gate factors at
the sumcheck point are type-1 messages. Pad distribution: `Fp::from_uniform_bytes` of 64 stream bytes
(`bitz/mod.rs` 188-198; READ `pasta_curves` `from_u512` = the 512-bit integer mod p): statistical
distance from uniform 2^-260.99 per pad (exact computation, `algebra_checks.log`).

### 3.2 Masked fp64 bit sumcheck (`fp64_bit_sumcheck.rs`, `bit_sumcheck.rs`)

Proves: the Pallas linear claim, written in 20-bit digits, as 25 bounded integer column sums S_k; then
sum_k mix_k S_k (mix_k in F_{q^2} sampled after the columns) is reduced by a sumcheck over the lb bit
coordinates to weight(z) * W(z), W = multilinear extension of the witness bits over F_{q^2}.

Messages: 25 integers `columns[k] = S_k XOR (colPad[k] & (2^column_bits - 1))` (182); S_k <
2^column_bits by construction of `column_bits` (114-119), so this is a bijection of [0, 2^column_bits)
for every S_k and the verifier's range check (159-163) never depends on the witness. Per round two
elements (c0 + roundPad[round][0], c2 + roundPad[round][1]) of F_{q^2} (`bit_sumcheck.rs` 277-280) and
a nonce. The round pads are uniform on F_{q^2}: `Layout::pad` 171-187 resamples a 128-bit slot until
both coordinates are below q (`Fq2::from_bytes` READ).

W(z) is NEVER sent. `Terminal.value` is computed by the verifier from the masked messages; the true
relation value + (public linear form in round pads and column-pad bits) = weight * W(z) is handed to
3.3. Clear values here depend on the unpadded witness only (`prover.rs` 106-120).

Counting: 25 + 2 lb messages, 25 + 2 lb distinct pad coordinates (RUN: 65 / 69 / 73).

### 3.3 BitZ integer folds, Pallas bridge, prime fingerprints (`bitz/mod.rs`)

Proves: W(z) = sum_j col_j sum_i a_i b_{ij} through two integer row folds per active column, the
Pallas bridge as an integer identity with a quotient, its image modulo three transcript-sampled
64-bit primes, and the two F_q coordinate congruences; all as product trees whose roots are public.

Messages: 2a integers `fold XOR foldPad` on `fold_bits` = 64 + r bits (523-526; fold < 2^(64+r) because
it is a sum of at most 2^r weights below 2^64); 1 Pallas quotient, 3 prime quotients, 2 coordinate
quotients, each `q XOR quotPad` on 24 bits (265-277), six distinct pads at `quotient_start + 64 i`
(378, 429, 564). Each quotient is below the number of summands < 2^24 (`Layout::new` 87-97,
`max_leaves < QUOTIENT_LIMIT`; coefficients are reduced below the modulus), so XOR with 24 pad bits is
a bijection of [0, 2^24). Nothing else is sent: the primes are challenges, `root` (604-612) is a public
function of the announced values.

Data uses: fold-pad bits, column-pad bits, round-pad bits, Pallas-pad bits and quotient-pad bits are
leaves of the auxiliary product trees and terms of the congruences. They are never sent; their only
trace is in the clear part of later GKR / ring-switch messages (each with its own fresh pad) and in
the final linear claim.

Counting: 2a + 6 messages and coordinates (RUN: 38 / 80 / 256).

### 3.4 Masked GKR (`gkr/mod.rs` 775-1150, `gkr/transcript_masks.rs`)

Proves: the public root claim of the batched product forest reduces, layer by layer (one layer that
joins the two lane blocks, then r row layers), to a weighted sum of witness and pad bits.

Messages, all through `MaskState`: per sumcheck round two fields `clear + mask[next_word++]`
(`reduce_round` 1131-1150, `round_field` 153-161); per layer two children `clear + mask[a]`,
`clear + mask[b]` (`children` 163-173), then tau (prover aborts if tau = 0), d = mask[a] +
tau*mask[a'], e = mask[b] + mask[b'] (`product` 175-215), triple words (a, b, c = ab, a', b', c' =
a'b') at `layout.product(depth)`, depth = 0 for the joining layer and 1 + depth for row layers
(`finish_layer` call sites 843, 1024): each depth once. `finish` (217-235) refuses unless exactly
`round_words` round masks and 4 checks per layer were used.

Standard argument: as 3.1 (masked sumcheck transcript; committed triple + sacrifice per product layer).
The leaf evaluation (the "final evaluation of the witness polynomial") is not sent: the terminal is an
affine form announced + <coefficients, masks>, and only `announced` (a function of the masked
messages) is public.

Counting (RUN; the closed form is my fit to the three runs, not read off the code): round words =
sum_{d<r} 2 (c + 2 + d) + 2 (c + 2 + r): 450 (KS-auth), 544 (JS<2>), 612 (KS-validity); children
2 (r + 1); sacrifice 2 (r + 1). Committed words 540 / 646 / 714 = round words + 6 (r + 1); 2 (r + 1)
of them (c, c') are derived.

### 3.5 Masked binary gate sumcheck (`binary_sumcheck.rs` 29-330)

Proves: the batched binary (hash) gates reduce to a weighted sum of witness bits. Same `MaskState`
machinery on the slice `binary_masks[gkr_words .. affine_words]`: one masked linear term, two masked
coefficients per round, two masked children, one sacrifice (depth 0); with temporary products one
more layer through `reduce_layer` (depth 1, or one depth per level in the dense path, each used
once). RUN: KS-auth 35 round fields + 2 children + 2 sacrifice (41 words, 2 derived); JS<2> 43 + 2 + 2
(49 words); KS-validity 47 + 2 + 2 (53 words).

### 3.6 Batching (`pcs/mod.rs::batch`, 437-470)

No prover message: both targets are absorbed (they are public functions of the transcript) and one
scalar is sampled.

### 3.7 Masked ring-switch bit sumcheck (`ring_switch/mod.rs`)

Proves: the batched bit-weighted claim reduces to weight(z) * W_F(z) + (linear form in masks) = target
at a point z in F^lb. Messages: per round c0 + mask[2 round], c2 + mask[2 round + 1]
(`message_round` 601-615), masks = `binary_masks[affine_words .. affine_words + 2 lb]`. W_F(z) is not
sent. Counting: 2 lb messages, 2 lb coordinates.

### 3.8 Trace packing (`ring_switch/trace_packing.rs`)

This replaces the 128 tensor slices of plain ring switching, which would be an unmasked function of
the witness: "the prover computes the slices locally and does not send them" (READ 100-113: `slices`
enter only `values`). Messages:
* U_i = s_i^2 + s_i + Z_i, i < 128 (92-98, 119), Z_i = an F-linear function of the 128 slices, of
  <masks, weights> and of the public target. For a true claim Tr(Z_i) = 0, and u -> u^2 + u is
  2-to-1 from F onto H (exhaustive check on GF(2^8), GF(2^16); standard), so for s_i uniform on F,
  U_i is uniform on H whatever Z_i is.
* A = r + sum_i delta_i s_i (127-130), delta sampled after the U_i: uniform on F because r is.
Then eta is sampled and the packed claim <q, D> = t is formed; q and t are public functions of the
transcript (132-159). b = r^2 is committed (not sent).
Counting: 129 messages for 129 uniform coordinates (s_0..s_127, r); the fibre of the map has size
2^128 (s_i -> s_i + eps_i, r -> r + sum delta_i eps_i).

### 3.9 Summary of the questions asked

(3) Unmasked functions of the witness revealed before the opening: NONE. Checked candidates: gate
factor evaluations (3.1, masked), W(z) over F_{q^2} (3.2, not sent), row folds and quotients (3.3,
XOR-padded), GKR children and leaf evaluation (3.4, masked / not sent), binary product operands (3.5,
masked), W_F(z) (3.7, not sent), tensor slices (3.8, not sent, masked images only), the two batch
targets (public). The first unmasked functionals of the committed message are the two header binding
values and the BEEP messages, which belong to the opening.

(4) Reuse of mask randomness: no coordinate is used as a pad for two messages (READ; RUN: "distinct
mask slots = messages, duplicate slot uses = 0" for all circuits run). Multi-use exists only as data
use: column pads (Pallas bridge and fp64 congruences), Pallas quotient pad (three prime congruences),
triple words a, b (children pad, then sacrifice, where the fresh coordinates are a', b'), all pads
(leaves of the GKR trees, bits of the ring-switch sumcheck). Lemma 1 below is exactly the statement
that data use is harmless as long as each later message has a fresh pad of its own.

(5) PRG: every pad family is a keyed BLAKE2Xs stream (`beep::random_fields`, `suite::masks`) under a
fresh system seed per call (section 4.8).

---------------------------------------------------------------------------------------------------
## 4. Mask inventory and the order of use

"Live" = used as the pad of exactly one message; "derived" = function of live ones; "dead" = sampled,
committed, never read by a message's pad (it may still be read as data, e.g. by the ring-switch
sumcheck, whose weights cover whole words).

| family | sampled at | distribution | live | derived / dead |
|---|---|---|---|---|
| Pallas pads | `bitz/mod.rs` 188-198 | F_p, SD 2^-260.99 from uniform | one per Pallas message (3.1) | c = ab words |
| column pads | 166-171 | uniform bits | low `column_bits` bits x 25 | high bits dead |
| round pads | 172-187 | uniform F_{q^2} | 2 lb | - |
| fold pads | 166-171 | uniform bits | low 64 + r bits x 2a | high bits dead |
| quotient pads | 166-171 | uniform bits | low 24 bits x 6 | high bits dead |
| GKR / circuit masks | `pcs/mod.rs` 230-240 | uniform F | round words; a, b, a', b' per layer | c, c' |
| ring-switch round masks | same | uniform F | 2 lb | - |
| trace seeds, r | same | uniform F | 129 | r^2 |

4.8 Seeds. RUN ("seeds drawn" line): 7 calls of `random_seed` per proof on the stock path: BitZ tail,
Pallas pads, binary masks, mixer seed, compact pads, level-0 salts, level-1 salts (plus one per
round-pad retry, probability about 2^-57 per slot). Each stream is `BLAKE2Xs(key = seed, message =
label)`. Consequence: the view is thousands of field elements determined by at most 5 x 256 bits of
mask-seed entropy, so no statement of this note can be statistical for the real prover. In the
ideal-hash model of `r3k-tier2.md` (X_k a random function per key) the streams are uniform and
independent unless the distinguisher queries X at one of the seeds: additive term <= n_seed Q_X /
2^256. Without ideal hashes: PRG security of keyed BLAKE2Xs. This is a hypothesis of every (A4)
statement, not a leak.

**Order (triangularity; READ, and RUN by the convergence of the solver of section 7).** List the live
coordinates x_1, ..., x_n in the order in which their messages are sent. The clear part of message j
depends on: the statement, the witness, the challenges, dead and derived coordinates, and live
coordinates x_i with i < j only:
Pallas clear values: witness values; in batch mode pad tables a_i, b_i already used as operand pads.
Column sums, fp64 round coefficients, row folds: unpadded witness only (`prover.rs` 106-120,
`bitz/mod.rs` 498-512 `p.data`). Pallas quotient: column and Pallas pads (earlier). Prime quotients:
also the Pallas quotient pad (earlier). Coordinate quotients: fold, round, column pads (earlier).
GKR: witness and all BitZ pads (earlier); d, e: a, b (earlier). Binary circuit: operands only.
Ring-switch rounds: padded witness (earlier). Z_i: slices of the padded witness and <all earlier
binary masks, weights>. A: the seeds (earlier).

---------------------------------------------------------------------------------------------------
## 5. Theorem L: the pre-opening messages are uniform (PAPER)

**Interactive model.** The public-coin protocol whose Fiat-Shamir transform is the proof: the prover
sends the header, then alternately the verifier sends fresh uniform coins and the prover sends the
next message(s). Every "challenge" of the code (rejection-sampled F_{q^2} elements, primes, eq points)
is a deterministic function of the coins of its round; every nonce is a deterministic function of
coins and transcript. kappa = all verifier coins.

**Lemma 1 (chain of one-time pads).** Let x_1, ..., x_n, y be independent random variables, x_j
uniform on a finite set X_j, y arbitrary (witness, statement, coins kappa, dead coordinates, compact
pads, mixer seed, salts). Let msg_j = phi_j(x_j ; x_1, ..., x_{j-1}, y), where for every value of the
context (x_{<j}, y) the map phi_j( . ; ctx): X_j -> Y_j is onto a FIXED set Y_j with all fibres of the
same size. Then (msg_1, ..., msg_n) is uniform on Y_1 x ... x Y_n and independent of y.

Proof. Fix y and x_{<j}. Then x_j is still uniform (independence), so msg_j is uniform on Y_j by the
fibre condition. Hence msg_j is uniform on Y_j conditionally on (y, x_{<j}), and (msg_1..msg_{j-1}) is
a function of (y, x_{<j}); so msg_j is uniform and independent of (y, msg_{<j}). Induction on j. []

**Lemma 1' (the same, without trusting the sending order).** Let x = (x_1..x_n) be uniform on
X = prod X_j and independent of y. Suppose msg_j = phi_j(x_j ; x_{P(j)}, y, c(y, msg)) where c (the
challenges) is a function of y and of the messages, P(j) is a set of indices, the relation
"i in P(j)" is acyclic, and for every value of the other arguments phi_j( . ; ...) maps X_j onto the
fixed set Y_j with all fibres of size f_j. Then msg is uniform on prod Y_j and independent of y.

Proof. Fix y and a target t in prod Y_j. The challenges c(y, t) are then fixed. The solutions x of
msg(x, y) = t are exactly the solutions of t_j = phi_j(x_j ; x_{P(j)}, y, c(y, t)) for all j (a
solution of this system reproduces t as its message tuple, hence the same challenges). Solving in a
topological order of P gives exactly prod f_j solutions, for every t. So x -> msg is prod f_j to one
onto prod Y_j for every y. []
(The fibre condition is needed only for contexts in which the equations of the predecessors hold.
This matters for the trace values of 3.8: Tr(Z_i) = 0 holds when the earlier messages are consistent
with the masks, not for arbitrary mask values. RUN: in the solver, the 128 conditions Tr(Z_i) = 0
fail for about half of the i while earlier masks are still inconsistent, and hold for all i at the
fixed point, in every run.)

Lemma 1' is what the solver of section 7 executes: it fixes a target t (so the challenges are fixed),
and iterates x_j := phi_j^{-1}(t_j ; current x) until nothing changes; if the dependency relation is acyclic it
terminates after at most (chain depth + 1) passes, and it then exhibits a solution (termination on
three circuits is evidence for acyclicity, not a proof of it). Theorem L below is proved from Lemma 1 with the sending order; Lemma 1' shows that the
conclusion needs only acyclicity for fixed challenges, so that an error in my reading of WHICH earlier
coordinates a clear value depends on does not affect the theorem as long as no cycle exists.

**Theorem L.** Fix a pinned circuit (any key of the crate on the stock path), a statement x and a
valid witness w. In the interactive model with uniform masks, the tuple Msg of all prover messages
between the header and the BEEP proof, nonces excluded, is uniform on

  M = F_p^{n_P} x [0, 2^cb)^25 x F_{q^2}^{2 lb} x [0, 2^fb)^{2a} x [0, 2^24)^6 x F^{n_F} x H^128 x F

(n_P = number of Pallas messages, cb = column_bits, fb = 64 + r, n_F = number of masked F messages of
GKR, binary gate sumcheck and ring-switch rounds) and is independent of (w, kappa, rho, sigma, salts,
dead coordinates), except on the event that the prover aborts, which is determined by kappa and Msg
alone (a sacrifice challenge equal to 0; a compact work nonce above 2^16). With the crate's sampler
the statistical distance from this is at most n_P x 2^-260.99 (< 2^-253 for n_P <= 2^7.9; n_P = 29,
129 for the circuits run), plus the seed term of 4.8.

Proof. Apply Lemma 1 with the live coordinates in sending order (section 4), y = everything else.
Fibre condition, for every context and EVERY challenge value:
* Pallas type 1 and operands: u -> clear + u on F_p, bijection. Sacrifice: u = pad[a'] -> pad[a] -
  tau u (tau != 0, else abort), u = pad[b'] -> pad[b] - u: bijections.
* columns, folds, quotients: u -> clear XOR u on k-bit strings, clear < 2^k (3.2, 3.3): bijection.
* fp64 rounds: translation in F_{q^2}. GKR / circuit / ring-switch fields: translation in F; d, e:
  u -> mask[a] + tau u (tau != 0), u -> mask[b] + u.
* U_i: u -> u^2 + u + Z_i, onto Z_i + H = H (Tr Z_i = 0 because the claim is true and the protocol is
  complete), fibres of size 2. A: translation by r.
The clear parts depend only on earlier live coordinates and y (triangularity, section 4). The
contexts include the challenges, which in the interactive model are functions of kappa (part of y)
and earlier messages. Independence of the x_j: they are distinct coordinates of independent uniform
samples (section 4; derived words c, c', r^2 are functions of live ones and are not x_j's). The Pallas
pads are within 2^-260.99 of uniform each. The abort events are as stated (READ: `sacrifice` 279-281,
`product` 194-197, `Exchange::challenge` 557). []

Remarks.
1. No exceptional challenges: unlike the opening, nothing here needs a rank or genericity condition.
2. Nonces, the context strings and all challenges are functions of (kappa, header, Msg): the
   simulator computes them as the verifier does.
3. The claim (q, t) handed to BEEP is a public function of (x, kappa, Msg) (it is what the verifier
   computes), and <q, D> = t holds for the honest prover (completeness; RUN: every honest and every
   solved-mask proof verified).
4. Given (w, kappa, Msg), the live coordinates are determined up to the 2^128 fibre of 3.8. So the
   data vector D is NOT hidden by the masks "inside D": D = D(w, kappa, Msg, dead) is essentially a
   function of the witness and the transcript. Hiding of D in the opening rests on rho alone. This is
   why (A4) cannot be had from the layers; see Theorem C.

---------------------------------------------------------------------------------------------------
## 6. Composition: what (A4) reduces to (PAPER, conditional on the named hypotheses)

Hypotheses.
* (H-noread) No prover message before the BEEP proof is a function of rho, sigma, the salts or m.
  READ (`prover.rs` 66-150: the commitment is passed only to `Opening::prove`; there
  `committed.message` and `committed.oracle` are read only by `beep::prove`, `pcs/mod.rs` 394; the
  layers receive `witness`, `padded`, `committed.binary_masks`); same finding as `r3k-tier2.md`
  section 2.
* (H-lin) For fixed (kappa, sigma, positions) every field element of the clear opening view (2 binding
  values, DEEP evaluations, fold coefficients, level-1 binding values, opened rows of both trees,
  final words) is an F-linear function of m: view_open = L m, L = L(kappa, sigma, q). INHERITED from
  the rank harness (asserted element for element there); not re-derived here.
* Interactive honest-verifier model, uniform masks.

Write G = G_sigma (N x 3072), iota: F^A -> F^N the data embedding, so m = G rho + iota D.

**(OPEN-LIN)(kappa, sigma, q):** for every Delta in F^A with <q, Delta> = 0: L iota Delta is in
L G F^3072. Equivalently (duality): every lambda with lambda^T L G = 0 satisfies lambda^T L iota in
F q.

**Theorem C.** Let Sim(x): sample sigma, kappa uniformly and Msg uniformly on M; compute nonces,
challenges and (q, t) as the verifier; pick any D* with <q, D*> = t (if q = 0 then t = 0 and D* = 0);
sample rho uniformly; output (sigma, kappa, Msg, nonces, L (G rho + iota D*)). Then for every
statement x and valid witness w,

  SD( clear view of the honest prover on (x, w) , Sim(x) ) <= Pr_{sigma, kappa, Msg}[not OPEN-LIN]
      + n_P 2^-260.99,

and the probability is the same number for every witness.

Proof. By Theorem L and (H-noread), in the real experiment (sigma, kappa, Msg, rho) are independent
with the same marginals as in Sim (up to the F_p term), and D = D(w, kappa, Msg, dead) satisfies
<q, D> = t. On OPEN-LIN, L iota (D - D*) = L G rho_0 for some rho_0 depending on (w, kappa, Msg,
sigma, dead) but not on rho, so L(G rho + iota D) = L(G (rho + rho_0) + iota D*), which has the
distribution of L(G rho + iota D*) since rho is uniform and independent. []

So (A4) for one proof, interactive, honest verifier <= [Theorem L: proved] + [OPEN-LIN: open].
Notes on OPEN-LIN: it is sufficient, not necessary (D - D* does not range over all of ker q); it is a
statement about the opening only (the matrix L G against L iota), with D arbitrary, i.e. the compact
mask must hide a worst-case data vector, as it must, by Remark 4; its failure probability is over
(sigma, kappa, positions) and is where the 3,072-pad reuse, recursive_k = 3, the 38 / 28 queries and
the 512 final words enter. I did not analyse it (other tasks).

From the interactive statement to the proof string: in the Fiat-Shamir proof the coins are hash
values of transcripts that start with R_0, sigma and the binding values, and R_0 depends on all masks.
The standard programming argument needs R_0 to be unpredictable given the rest (salted leaves) and
adds the digests to the view; that is the content of Proposition IND / hops of `hybrid.md`,
`r3k-tier2.md`. NOT re-proved here.

---------------------------------------------------------------------------------------------------
## 7. Runs on the real prover (RUN)

Instrumentation (scratch copy only; `instrumentation_hinoki.diff`, `instrumentation_orchard_tests.diff`):
a module `cv.rs` with (i) a hook at each of the emit sites of section 2 that records (family, pad
coordinate, wire bytes); (ii) "force" mode: the hook draws a uniformly random target for the message
from a fixed stream (uniform F_p, k-bit integer, F_{q^2}, F, or trace-zero F), emits the target, and
records the value the pad coordinate must have: pad + (target - computed)/coef, XOR for integers, an
Artin-Schreier solution for the seeds; (iii) injection of recorded pad values right after the two
samplers (`bitz::Layout::pad`, `BinaryMasks::sample`), BEFORE the crate's own `prepare` recomputes
the triple products and r^2; (iv) "pin": the three transcripts absorb fixed constants in place of
(root, mixer seed, binding values), on the prover and on the verifier side, so that the challenges
are a fixed function of the messages (the interactive model with a fixed coin function), and every
seed is a fixed function of a counter so that dead coordinates repeat; (v) in force mode only, two
honest-prover self-checks in `bitz` (congruence residue, Pallas quotient search) are skipped and the
pass stops before BEEP. The solver iterates force passes, feeding the recorded pad values back, until
no required value changes and no self-check was skipped (the dependency order of section 4 makes
this terminate); then the PLAIN prover (record mode, no forcing, no skipped check) runs with the
solved pads and the proof is verified by the crate's verifier (with the same pin).

What a pass of the final step shows: there exist mask values, in the support of the sampler, for
which the unmodified prover logic sends exactly the random target as its pre-opening messages, all
honest-prover checks pass, and the complete proof, including the real BEEP opening of the real
commitment of the solved data vector, verifies. Because the target stream does not depend on the
statement or the witness, two different (statement, witness) pairs are driven to the SAME message
bytes.

### 7.1 Key-switch authorization, N = 2^13 (`logs/ks_auth_run2.log`)

Two test vectors (different keys, commitments, messages). Each: honest proof verifies; 850 messages,
850 distinct pad coordinates, 0 duplicates; a second honest proof shares 0 / 850 messages with the
first; solver converged after 10 passes; plain prover with solved masks: verify = true, all 850
messages equal the targets, 850 / 850 differ from the honest run; target digest
`1c12426ca6df21236fbbb7cb3b21f020` for BOTH vectors.

### 7.2 IronwoodJoinSplit<2>, Recovery profile, N = 2^16 (`logs/js2_run1.log`)

Witness A = `join_split_fixture()`; witness B = the fixture of
`rejects_a_valid_raw_proof_with_a_repeated_nullifier` (other amounts, one note spent twice; a
different statement of the same relation; proved through `key.key.prove_circuit_with_binary` as that
test does). Each: 1,110 messages, 1,110 distinct coordinates, 0 duplicates; solver converged after 14
passes; plain prover with solved masks: verify = true, all 1,110 messages equal the targets; target
digest `76deba10c3ee1fa844586137bd495db4` for BOTH witnesses.

### 7.3 Key-switch validity, N = 2^17

`logs/ks_validity_run1.log`. Fixture of the crate's own validity tests (`Wallet`, 5 inputs, spend),
proved through `key.key.prove_circuit_with_binary`. Honest proof verifies; 1,376 messages
(Pallas 111 + 26 + 2, columns 25, fp64 rounds 48, folds 250, quotients 6, masked F 695, sacrifice 36,
ring-switch rounds 48, trace 128 + 1), 1,376 distinct pad coordinates, 0 duplicates; second honest
proof shares 0 / 1,376 messages; solver converged after 14 passes; plain prover with solved masks:
verify = true, all 1,376 messages equal the targets. One witness only (no second statement run).

### 7.3b Which coordinates move in which pass (`logs/ks_auth_run3.log`)

The solver needs 10 passes (KS-auth) or 14 (the two circuits with a batched product check, 4 more
rounds), which is the depth of the dependency chain, not a sign of a cycle. Per pass, KS-auth vector
0, coordinates whose required value changed: pass 0 all 850; pass 1: Pallas 25..28 (operand and
sacrifice pads, which depend on earlier Pallas pads), 5 quotient pads, 616 binary masks; pass 2:
Pallas 28, 3 quotient pads, 599 binary; pass 3: 3 quotient pads, 591 binary; pass 4: 1 quotient pad,
556 binary; pass 5: 511 binary (GKR and circuit masks, now on the final pad bits); pass 6: 92 binary
from word 453 on (sacrifice partners a', b' and later words); pass 7: 129 (words 621..749: the 128
seeds and r); pass 8: 1 (r); pass 9: none. This is the order of section 4: Pallas pads -> Pallas
quotient pad -> prime and coordinate quotient pads -> GKR / circuit masks -> sacrifice partners ->
trace seeds -> r. I did not attribute each of the 92 changes of pass 6 to a named message (30 + 2
are sacrifice partners; the rest lie between word 453 and word 620, i.e. triple words, circuit masks
and ring-switch round masks, all sent after the masks they follow). No coordinate of an earlier
family moves after a later family has settled.

### 7.4 Algebra (`logs/algebra_checks.log`, `scripts/algebra_checks.py`, `algebra_checks2.py`)

Pallas masked-product and sacrifice identities on 2,000 random points of F_p (degree <= 3); GKR
sacrifice and product identities exhaustively on GF(16)^5 / GF(16)^4 (degree <= 2 per variable, so
identities); XOR linearisation s = m + sum_j p_j (1 - 2 m_j) 2^j exhaustively on 8-bit pairs; image
of u^2 + u = trace-zero hyperplane with fibres of size 2, exhaustively on GF(2^8), GF(2^16);
SD((uniform 512-bit) mod p, uniform) = 2^-260.993 exactly.

Limits of the runs: three circuits, one target stream; they confirm the structure the proof uses
(sites, pads, order, fibres) on the executing code and do not replace the proof. The verification in
the last step is under pinned transcripts; it is not a verification of a Fiat-Shamir proof under the
unmodified verifier.

---------------------------------------------------------------------------------------------------
## 8. Attacks tried on these layers (all failed)

1. A message without a pad: none (section 2, byte-exact).
2. A pad used for two messages (two-time pad): none (READ index arithmetic; RUN duplicates = 0).
3. A clear value larger than its XOR pad (leak of high bits or a witness-dependent abort): column sums
   < 2^column_bits, folds < 2^(64+r), quotients < 2^24 by the key-generation bounds (3.2, 3.3).
4. Non-uniform pads: F_{q^2} by rejection (uniform), F_p by 512-bit reduction (2^-261), bits uniform.
5. Degenerate challenges that make a pad coefficient vanish: only tau in the sacrifices, and tau = 0
   makes the honest prover abort (and the verifier reject).
6. The classical leaks of the unmasked versions: final evaluations of witness polynomials (3.1, 3.2,
   3.4, 3.7) and the ring-switch tensor slices (3.8): never sent in the clear.
7. Witness-dependent control flow visible in the proof (message count, stream length, tree shapes):
   lengths are fixed by the key (`proof_len`, `proof_lengths`); tree splitting in `bitz::reduce`
   (578-590) depends on the number of nonzero PUBLIC weights only.
8. Recovering D from the messages: possible in the sense of Remark 4 of section 5 (given the witness,
   Msg fixes the masks), which is not a leak (it needs the witness) but shows that the opening must
   hide a worst-case D.

---------------------------------------------------------------------------------------------------
## 9. Gaps and hypotheses

1. (OPEN-LIN) is not proved; it is the whole of (A4) that remains (section 6).
2. Fiat-Shamir / random-oracle lift not re-proved (section 6, last paragraph).
3. Mask randomness is PRG output (4.8): ideal-hash model or PRG assumption.
4. (H-lin) inherited.
5. Low-memory and device prover paths not analysed (same emit functions are used by
   `bit_sumcheck_lowmem`, but the fold / GKR / commitment code differs).
6. Statements are READ + PAPER for all keys of the crate on the stock path; RUN for three of the eight
   pinned circuits. The per-circuit message counts of the other five follow the formulas of section 3
   and were not measured.
7. Side channels (timing of grinding, of rejection sampling, constant-time selects) are outside (A4)
   and were not looked at.

---------------------------------------------------------------------------------------------------
## 10. Files

* Notes: `/tmp/claude-0/s/819529963963/scratchpad/notes/cv-layers.md` (this file).
* `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/instrumentation_hinoki.diff`: all changes to the scratch
  copy of `crates/hinoki/src` relative to the 3,072-pad copy `r3k/run/ws` (new file `cv.rs` and the hooks).
* `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/instrumentation_orchard_tests.diff`: the three added tests.
* `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/scripts/patch.py`: the hook patch as applied.
* `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/scripts/algebra_checks.py`, `algebra_checks2.py`.
* `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/logs/ks_auth_run2.log`, `js2_run1.log`,
  `ks_validity_run1.log`, `ks_auth_run3.log` (per-family changes per pass), `algebra_checks.log`, `build*.log`; `ks_auth_run1.log` is the first, non-converging
  run (dead pad bits were resampled in every pass; fixed by (iv)).
* Scratch workspace: `/tmp/claude-0/s/819529963963/scratchpad/cv/layers/ws`; build directory `.../cv/layers/tgt`.
  Run: `cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib cv_layers_force -- --test-threads=1 --nocapture`.
