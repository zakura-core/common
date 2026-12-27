# r3k-tier2: the hybrid (level-0 salts removed, level-1 salts kept) at PAD_WORDS = 3072, tier 2, for the real pinned circuits

Scope of this note. Tier 2 only: the bound OUTSIDE the bad event E_0 ("some unopened level-0 row has
d_x <= 1"). Tier 1 (Pr[E_0] at 3,072 pads) is not treated here and no number for it is claimed.
Everything below is for ONE proof, honest prover, stock prover path (no lowmem, no device prover),
in the ideal-hash model (M_h'), under the named hypotheses. A4 (clear-view simulator) stays OPEN; the
absolute form is conditional on it, the relative form does not use it.

Status words: READ = read in the source; RUN = executed, log named; PAPER = proved here on paper;
LEAN = machine-checked (`lake build` passes, axioms propext / Classical.choice / Quot.sound only);
INHERITED = taken from `formal/notes/hybrid.md` and its sources, hypotheses re-checked for the new
geometry where stated.

Nothing under `/home/user/common/crates/*/src` was modified. The only repository changes are one new Lean
file and one import line (section 9). PAD_WORDS = 3072 was applied only to scratch copies.

---------------------------------------------------------------------------------------------------
## 1. Real parameters at 3,072 pads (all from the code)

Profiles (READ, callers):
* Recovery ladder, `crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs` `PROFILE`:
  ladder `beep-mask-pallas-compact:6-8~14-10` (rates 6, 8; Johnson slacks 14, 10), recursive_k 3,
  query_grinding 18, row_log Some(16), final_log 0. Used by JoinSplit<2>, JoinSplit<5>, OrchardRecovery,
  SaplingRecovery, payment (two keys), key-switch validity.
* key-switch authorization (`key_switch/authorization.rs` `PROFILE`): `4-7~12-11`, recursive_k 3,
  query_grinding 13, row_log Some(14).

Data words per circuit: RUN, existing log `/tmp/claude-0/s/819529963963/scratchpad/hyb/scope/logs/orchard_attrib.log`.
`Policy::new` at PAD_WORDS = 3072: RUN on the real code (scratch build with the pad constant changed),
log `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/policy3072.log`; all eight circuits are ACCEPTED
(data + 3072 <= N, first_block >= 3072, view_count <= 3072). Independent Python port written from the
source text, `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/policy.py`, log `policy_py.log`: agrees on
every field printed by the real code.

| quantity | N = 2^16 | N = 2^17 | N = 2^13 |
|---|---|---|---|
| circuits (data words) | JS<2> 30,916; OrchardRecovery 34,525; SaplingRecovery 51,931; payment first key 62,280 | JS<5> 69,332; payment second key 100,656; key-switch validity 114,581 | key-switch authorization 3,692 |
| level-0 tree: rows n0, lanes, opened q0 | 2^18 = 262,144; 16; 38 | 2^19 = 524,288; 16; 38 | 2^13 = 8,192; 16; 58 |
| level-1 tree: rows n1, lanes, opened q1 | 2^17 = 131,072; 8; 28 | 2^18 = 262,144; 8; 28 | 2^13 = 8,192; 8; 33 |
| hidden leaves J0 = n0 - q0, J1 = n1 - q1 | 262,106; 131,044 | 524,250; 262,116 | 8,134; 8,159 |
| Merkle depth of level 0 (d0) | 18 | 19 | 13 |
| final lanes, final words | 128; 512 | 128; 1,024 | 128; 64 |
| fold samples f_0..f_6 | 6,6,6,5,5,5,5 | 6,6,6,6,6,5,5 | 5,5,5,5,5,5,5 |
| header pins, level-1 pins | 2, 2 | 2, 2 | 2, 2 |
| view_count (Policy) / rows of V | 1,410 / 1,438 | 1,926 / 1,954 | 1,311 / 1,344 |
| rows of V, inventory | 2+46+14+2+608+30+512+224 | 2+48+14+2+608+32+1024+224 | 2+40+14+2+928+30+64+264 |
| field challenges incl. 2 binding points | 138 | 142 | 152 |
| grinds in the BEEP opening | 18 (bits 13,18,13,18,13,18,13,18,13,18,9,17,9,17,9,17,9,18) | 18 (fold bits 19 / 18) | 18 (10/13, 9/13; query 13) |
| list sizes (level 0, level 1) | 5,736; 456 | 6,373; 469 | 769; 355 |
| mixed 128-word blocks | 242 / 270 / 406 / 487 | 542 / 787 / 896 | 29 |
| level-0 salt bytes removed by the hybrid | 38 x 32 = 1,216 | 1,216 | 58 x 32 = 1,856 |
| level-1 salt bytes kept | 28 x 32 = 896 | 896 | 33 x 32 = 1,056 |

Inventory of V (the clear field values of the opening): header binding 2; DEEP rows of the four
level-0 folds 2(f_0+..+f_3); fold coefficients 2 x 7; level-1 pins 2; opened level-0 rows 16 q0; DEEP
rows of the three level-1 folds 2(f_4+f_5+f_6); final words; opened level-1 rows 8 q1. Sum = view_count
+ q1 in all three geometries (LEAN arithmetic: `HybridReal.Numbers.view_rows`).

Counts measured on the real circuits (RUN; instrumented scratch copy of the workspace,
`/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/ws`, counters in the scratch copies of
`transcript/mod.rs`, `sumcheck.rs`, `beep/mod.rs`, `prover.rs`, `verifier.rs`; logs `meas1.log`, `meas2.log`;
the copy has PAD_WORDS = 2048, which gives the same N and the same transcript schedule for all eight
circuits, because the schedule depends on the pad count only through N):

| circuit | N | finalisations per proof (verifier count; whole proof, all transcripts) | grinds (whole proof) | `random_seed()` calls |
|---|---|---|---|---|
| JoinSplit<2> (stored fixture) | 2^16 | 1,328 | 415 | (verify only) |
| OrchardRecovery | 2^16 | 1,425 | 428 | 7 |
| SaplingRecovery | 2^16 | 1,366 .. 1,443 | 431 | 7 |
| payment, 2 notes | 2^16 | 1,410 .. 1,500 | 460 | 7 |
| JoinSplit<5> | 2^17 | 1,517 | 456 | 7 |
| payment, 5 notes | 2^17 | 1,524 | 481 | 7 |
| key-switch validity | 2^17 | 1,397 .. 1,565 | 457 | 7 |
| key-switch authorization | 2^13 | 1,204 .. 1,265 | 352 | 7 |

n_fin is a RANDOM variable (rejection loops: prime sampling in `bitz/prime_fingerprints.rs`, field
sampling); the grind count was constant per circuit in every run. The prover-side count is 2 higher
(the two binding points are recomputed), and the mixer digest is one more hash evaluation. Seven seeds
= 6 secret (two BitZ pad seeds, binary masks, compact pads, level-0 salts, level-1 salts) + the public
mixer seed. One line of `meas1.log` shows n_seed = 97: the seed counter is reset only when a proof is
reported, and that test runs proving attempts that fail before the report; every proof that completes
shows 7. Measured, not proved: I did not derive an upper bound for E[n_fin] from the code.

Envelope used below: n_fin <= 2^11, n_g <= 2^9 ("measured envelope"; the bound needs E[n_fin] and the
grind count) and, as a fallback that does not rest on the measurement, hybrid.md's n_fin <= 2^20,
n_g <= 2^12 ("stated"; still an assumption for circuits, not a theorem).

---------------------------------------------------------------------------------------------------
## 2. The code-fact gap of (A3-read): does any pre-BEEP prover message depend on the pads?

**Result (READ, bodies, with a grep over all of `crates/hinoki/src`): NO.** No prover message before the
BEEP opening is a function of the compact pads or of the masked message, other than through
transcript challenges, i.e. through hash values of inputs that contain R_0, the mixer seed and the two
binding values. Proof by data flow from the prover entry point `proof/prover.rs::prove_with_advice`:

1. The pad vector is created in exactly one place, `pcs/beep/compact_mask.rs::Layout::mask`
   (`random_fields(PAD_WORDS)`), called from `Policy::prepare_message`. It returns the masked message
   m = (pads, zero block, mixed data) which is stored in the private field `CommittedWitness.message`
   and consumed by `beep::commit` to build the oracle (level-0 rows, level-0 tree).
2. `CommittedWitness` is read at three places only: `root()` (R_0, a hash); `binding()` ->
   `Policy::bind` (the two header binding values: linear functionals of m at points squeezed from a
   transcript of (R_0, frame, data_words, mixer seed)); and `beep::prove(policy, claim,
   &committed.message, &committed.oracle)`. A grep for `.message`, `committed.`, `mixer_seed`,
   `extend_weights`, `random_fields`, `random_seed` over the crate finds no other reader.
3. The pre-BEEP layers receive: `masked_pallas::prove(values, batch, padding.arithmetic, transcript)`;
   `fp64_bit_sumcheck::prove(batch.words, witness, padding.witness.words[..], padding.rounds, transcript)`;
   `bitz::reduce(Prover { data: witness, padded, masks: &committed.binary_masks })`;
   `masked_binary_claim(Some(&committed.binary_masks))`;
   `ring_switch::reduce_masked(Some((padded, &committed.binary_masks)))`. Their arguments are the
   witness, the padded witness (`Packed`, masked with the BitZ pads and binary masks, which come from
   their own seeds) and the binary masks. None has the type of the compact message, and their bodies
   (`bitz/mod.rs` 1-760, `ring_switch/mod.rs` 1-560, `trace_packing.rs`, `sumcheck.rs`, the head of
   `binary_sumcheck.rs`) reach no global state.
4. No global carries the message: the statics and thread-locals of the crate are POWERS, BASIS, the
   hasher tables, FIXED_RANDOMNESS (test-only), and the lowmem MODE flag; `unsafe` occurs only in the
   binary-field arithmetic and the SIMD hash files.
5. The claim handed to BEEP satisfies dot(extend_weights(w), m) = dot(w, data) identically (the mixer
   contributions cancel in characteristic 2; READ in `extend_weights`), so it is pad-independent.

Every place the mask or its seed is read:

| place | reads | enters the verifier's view as | accounted in the level-0 rank argument? |
|---|---|---|---|
| `Policy::prepare_message` / `Layout::mask` (prover) | draws mixer seed, pads; builds m | nothing directly | - |
| `beep::commit` | m | R_0 (hash) | not linear; handled by the leaf hop / Lemma F, not by rank |
| `Policy::bind`, `binding_points`, `bind_policy` | m, mixer seed, R_0 | mixer seed (public, on the wire, `proof_encoding.rs`); 2 binding values | YES: the 2 header rows of V |
| `Binding::absorb` (main transcript, `proof/mod.rs` 204-219; `Opening::exchange`) | mixer seed, binding values | challenges of every later layer (hash outputs) | via Proposition IND (fresh hash outputs), not rank |
| `Layout::extend_weights` in `beep::prove_or_verify` (both sides) | mixer seed | public | it is the map G; inside V |
| `beep::prove` | m, oracle | all remaining rows of V; opened rows; siblings | YES (rows of V) / leaf hops |

So the pads enter the verifier's view (a) through the rows of V, all F-linear in m: this is what
the rank argument counts (1,438 / 1,954 / 1,344 rows); (b) through digests (R_0, siblings of level 0,
level-1 digests): the leaf hops; (c) through challenges = hash outputs at inputs containing R_0 and
the binding values: Proposition IND. There is no fourth channel. The part of hypothesis (A3-read)
that "rested on argument lists only" is now READ.

Facts found while reading that the model of hybrid.md does not mention (none breaks a hop; each is
handled in section 3):

(a) A further keyed stream `suite::weights(seed)` (label "Hinoki/S1/binary-weights",
    `binary_sumcheck.rs`), keyed by a PUBLIC 32-byte value squeezed from the transcript.
(b) Two work-hash domains: `WORK_DOMAIN` over (digest, bits, nonce) for the BEEP grinds and
    `SUMCHECK_WORK_DOMAIN` over (32 squeezed bytes, nonce) for the sumcheck grinds (WORK_BITS = 10).
    The sentence of (A3-read) "the work hash is over (digest, bits, nonce) only" is true for the BEEP
    grinds only.
(c) A second honest abort, before BEEP: with compact opening work (`relation.selections` non-empty,
    COMPACT_WORK_BITS = 11) the nonce is stored as u16 and `u16::try_from(nonce).ok()?` fails if no
    nonce below 2^16 works: probability (1 - 2^-11)^65536 <= e^-32 per grind.
(d) Rejection loops in pre-BEEP samplers make the number of finalisations variable.
(e) Secret seeds: 6 in P_s, 5 in P_h, plus one fresh seed per retry of the BitZ pad sampler
    (`bitz/mod.rs` l.176-182; probability <= 2 x 59 / 2^64 per pad). hybrid.md's n_seed = 6 is an upper
    bound for the expected number in P_h; n_seed + 1 = 7 for P_s.

Not covered: the lowmem and device-prover paths (`lowmem::active()`, `lowmem::device()` in
`commitment.rs`, `ring_switch/mod.rs`, `bitz/integer_folds.rs`, `beep/mod.rs::random_seed`). The
statements below are for the stock path.

---------------------------------------------------------------------------------------------------
## 3. Model and hypotheses

F = GF(2^128), rho := 1/(2^128 - 1).

**(M_h') ideal-hash model.** As (M_h) of hybrid.md section 2, with two additions. Independent uniform
random functions: H (BLAKE2s, personalisation `HinokiS1`: transcript finalisations, mixer digest, both
work hashes); X (unkeyed expander; a squeeze is X(H(P))); X_k (one independent stream per (256-bit
key, label), labels row-salts, field-masks, binary-weights); H_A (`HinokiA1`, salted leaf); H_B
(`HinokiB1`, level-0 leaf of P_h); H_N (node). D knows statement and witness and makes at most Q_T,
Q_X, Q_A, Q_B, Q_N queries (Q_X counts X and all X_k).

**(A2)** The secret seeds and the mixer seed are uniform, mutually independent, independent of
witness and oracles, fresh for the proof.

**(A3-read')** = (A3-read) of hybrid.md with the pre-BEEP clause now READ (section 2), the work-hash
clause replaced by (b), and: the hash inputs of H are length-prefixed-label first (`suite::domain`:
8-byte length, label), so inputs under different labels are different strings.

**(A3-fft)** The committed level-0 row at position x equals the direct evaluation
row_x[l] = sum_a m[16 a + l] X_a(alpha_x), alpha_x = from_bits(x). Supported by the crate's tests and
by the earlier row model that reproduced real proofs at 2^15; NOT proved here for 2^16 / 2^17 / 2^13.

**(A4)** clear-view zero knowledge, OPEN, as in hybrid.md; the simulator must now also answer the
binary-weights stream at a public key (it is a public random function: no additional secret).

**Aborts.** All experiments are conditioned on the proof being produced: x_0 != 0 (2^-128) and no
compact-nonce overflow. The second event is a function of work-hash answers at inputs that contain a
fresh 256-bit string; in (M_h') it is independent of witness and pads and has probability at most
n_g e^-32 <= 2^-37 (n_g <= 2^9). Conditioning multiplies every bound below by at most
1/(1 - 2^-37); not written.

**Definitions.** omega, V(omega), G, d_x, E_0 as in hybrid.md section 2, with V the 1,438 / 1,954 /
1,344-row matrix of section 1. E_0 := some unopened level-0 row x has d_x <= 1.

---------------------------------------------------------------------------------------------------
## 4. Proposition IND for the real schedule (PAPER; re-derived)

**Lemma DI' (distinct inputs; READ + PAPER).** In one proof of P_s or P_h, the inputs at which the
honest prover evaluates H are pairwise distinct strings, except for the two binding points, which
are evaluated twice with the same input (a repeated query, not a collision).
Proof. Non-test `Blake2sTranscript` objects of one proof: exactly five, with labels "Halo2 BEEP
witness binding v1", "Halo2 BEEP opening v1", "Halo2 BitZ circuit proof v1" (`new()`), "Halo2 BitZ
Akita reduction v1", "Halo2 BitZ ring switch v1" (the two `exchange` transcripts); every other
construction is inside a `#[cfg(test)]` module. Inputs of different transcripts differ in the
length-prefixed label. Within one transcript the input of the k-th finalisation is a strict extension
of that of the (k-1)-th or is separated from it by an absorption (READ: a squeeze absorbs nothing and
is followed by an absorption or a counter change before the next finalisation; this is the inherited
part, `t100-indep.md` section 3, and it does not depend on the geometry). Work-hash inputs carry the
labels of (b), different from all transcript labels; two grinds of the same domain have different
256-bit prefixes unless two fresh digests / squeezed seeds collide (counted in eps_coll). The mixer
digest has its own label. QED

Every transcript absorbs R_0 before its first squeeze at an offset fixed by the statement (READ: main
transcript: domain, key digest, log_rows, instance, root; exchange transcripts: 32-byte context, then
root; binding and opening transcripts: root first).

**Proposition IND' (PAPER).** In (M_h') under (A2), (A3-read'), for the honest prover of one proof
of P_h (or P_s), up to statistical distance

    eps_coll  <=  E[ C(2 n_fin + 16, 2) ] / 2^256      (<= 2^-232.9 if n_fin <= 2^11; <= 2^-215.0 if n_fin <= 2^20),

the pad selection pi, the scales, the field challenges (138 / 142 / 152 including the binding points)
and the query positions are mutually independent and independent of pads and data; the scales are
uniform on F \ {0}; the challenges are uniform given the positions; pi has the law of `Layout::visit`
with ideal index draws up to total variation 128 B 3048 / 2^64, B the number of mixed blocks
(<= 2^-35.6 for B = 896, the worst circuit; each index is `u64 % remaining`, remaining <= 3,048).
Proof. By Lemma DI' each H-value used by the prover is the value of a random function at a new
point, hence uniform and independent of everything defined before, unless (i) two of the at most
n_fin digests collide, or a digest collides with a squeezed work seed, the binary-weights key or one
of the at most 7 seeds (then an X or X_k stream could be reused); (ii) nothing else: X is evaluated
only at digests, X_k at seeds. The union over pairs among at most 2 n_fin + 16 uniform 256-bit strings
gives eps_coll (the count 2 n_fin + 16 = digests, squeezed 32-byte seeds, binary-weights keys, secret
seeds, mixer seed; hybrid.md's (E[C(n_fin,2)] + 3)/2^256 did not count the squeezed work seeds and the
binary-weights key). Outside that event all squeezed streams are independent uniform strings, and
challenges, positions, scales, indices are functions of disjoint parts of them (READ: scales are
consecutive 16-byte outputs with zero rejected; positions by rejection of duplicates). QED
The mixer statistics matter for tier 1 only; tier 2 uses "scales uniform nonzero, independent of pi,
pads and data".

---------------------------------------------------------------------------------------------------
## 5. Lemma K, Lemma KP, Theorem PF at the real geometry (PAPER; re-proved)

Code facts (READ, `commitment.rs` `NovelBasis::scaled_at`, `evaluate_rows`; `compact_mask.rs`
`Layout::visit` / `mask`): row x, lane l of level 0 is sum_a m[16a + l] X_a(alpha_x), with
X_0 = 1 and X_1(alpha) = alpha for EVERY basis size log >= 1 (normalizers[0] = from_bits(1) = 1), so
for log = 12, 17 - 4 = 13 and 9; alpha_x = from_bits(x) are distinct for distinct x < n0. m[p] = r_p
for p < 3,072 (192 words, all 16 lanes of words 0..191); words between the pads and first_block are 0;
m[pos] = D[pos] + s(pos) r_{pi(pos)} for pos >= first_block >= 3,072 (enforced: `visit` returns None
otherwise). Under (A3-fft).

**Lemma K (single row).** For every N in {2^13, 2^16, 2^17}, every level-0 row x and every pi, with
scales independent uniform on F \ {0}:
    Pr_s[ rank(R_x G) <= k - 1 ] <= (k rho)^floor(16/k), k = 1..16;   E_s[ max_sigma Pr_r[row_x = sigma] ] <= |F|^-2 + (2 rho)^8 = 2^-256 (1 + 2^-760).
Proof. The coefficient of pad p = l (word 0, lane l) in lane l' of row x is
[l = l'] X_0(alpha_x) + sum over mixed pos with pos mod 16 = l', pi(pos) = l of s(pos) X_{pos >> 4}(alpha_x).
For a group L of k lanes the k x k minor on lanes L and pads L is a polynomial of total degree <= k in
the scales of positions with pos mod 16 in L, equal to X_0^k = 1 at s = 0; Schwartz-Zippel on
(F \ {0})^n gives Pr[minor = 0] <= k rho; floor(16/k) disjoint groups have disjoint variables, hence
independent events. The row is uniform on a coset of dimension rank(R_x G), so max_sigma Pr = |F|^-rank
<= |F|^-2 + 1[rank <= 1]. Needs pads 0..15 only. QED

**Lemma KP (pair).** For every pair x != y of level-0 rows and every pi:
    Pr_s[ rho_xy <= k - 1 ] <= (k rho)^floor(16/k);   E_s[ |F|^-rho_xy ] <= |F|^-16 + sum_{k=1..16} (k rho)^floor(16/k) |F|^-(k-1) < 2^-886.63.
Proof. As in `hyb-pair.md` 2.2 with u_a = X_a(alpha_x) + X_a(alpha_y): u_0 = 0, u_1 = alpha_x + alpha_y
= from_bits(x xor y) != 0; minors on lanes L and pads {16 + l : l in L} (word 1) equal u_1^k != 0 at
s = 0. Needs pads 16..31, which exist for 3,072 pads; uses nothing about N, pi, or the pad count
beyond that. Exact arithmetic: RUN, `nums.py` (2^-886.634). QED

**Theorem PF (position-free level-0 hop) at the real geometry.** As `hyb-pair.md` 2.3 with
    delta_0 <= C(n0, 2) 2^-886.63 = 2^-851.6 (n0 = 2^18), 2^-849.6 (2^19), 2^-861.6 (2^13).
The proof is unchanged (Lemma C: Pr_r[X_x = X_y] is 0 or |F|^-rho_xy, for any affine-in-pads rows).

---------------------------------------------------------------------------------------------------
## 6. Theorem HYB at 3,072 pads, real circuits (tier 2), hop by hop

**Setting.** P_h = P_s with (H1)-(H6) of hybrid.md section 1 (level-0 leaf `HinokiB1`(tag(i) || row)
or `HinokiB1`(row); level 1 unchanged). Profile: one of the eight pinned circuits; PAD_WORDS = 3072;
(M_h'); (A2), (A3-read'), (A3-fft). Constants per geometry: (n0, q0, J0, n1, q1, J1, d0) from section 1.
n_g = grinds of the whole proof, n_fin = finalisations (expectations if random), n_seed = 6.
D' := replay the verifier, compute omega, output 0 on E_0, else run D.

**Theorem HYB-3072 (tier 2, absolute; CONDITIONAL on A4).** With S_h := Pi_h o S_int,

    | Pr_real[D = 1 and not E_0] - Pr_sim[D = 1 and not E_0] |  <=  eps_int + eps_prg + eps_fs^h + eps_salt1 + eps_leaf0,

    eps_prg   = n_seed Q_X / 2^256
    eps_fs^h  = Q_B 2^-256 (1 + 2^-760) + ( d0 Q_N + (1 + n_g) Q_T + n_fin (Q_X + 1) ) / 2^256
    eps_salt1 = ( (Q_A + q1) J1 + C(J1, 2) ) / 2^256
    eps_leaf0 = (Q_B + q0) / 2^256                              (position-bound leaf)
    eps_leaf0 = (Q_B + q0) J0 / 2^256 + delta_0                 (position-free leaf; delta_0 of section 5).

Hops (Pi_h as in hybrid.md section 4; it classifies no row):

G_0 -> G_1 (PRG; PAPER). Replace the keyed streams at the secret seeds (BitZ pads x 2, binary masks,
compact pads, level-1 salts; at most n_seed in expectation, 5 + retries in P_h) by uniform strings. D
distinguishes only by querying X_k at a secret 256-bit key: n_seed Q_X / 2^256. The binary-weights
stream has a public key and is left as an oracle. Geometry-independent.

G_1 -> G_2 (Fiat-Shamir programming, Lemma F; PAPER). The digests H(p_i), the streams X(H(p_i)) and
the work-hash answers are replaced by fresh values programmed after the fact. This is perfect unless D
queried one of the programmed points before receiving the proof:
* an H-input containing R_0. Path argument: fix the level-0 leaf 0. R_0 is undetermined for D unless
  it queried H_N at the pair of children of the root, which needs the child on the path to leaf 0,
  and so on down d0 node levels (d0 Q_N / 2^256), ending at H_B(tag(0) || row_0) (or H_B(row_0)), which
  needs row_0: Q_B E max_sigma Pr[row_0 = sigma] <= Q_B 2^-256 (1 + 2^-760) by Lemma K at this geometry.
  Otherwise R_0 is a uniform unknown 256-bit string: Q_T / 2^256.
* a work-hash input: each contains a fresh digest (BEEP grinds) or a fresh squeezed 32-byte string
  (sumcheck grinds), n_g of them: n_g Q_T / 2^256. Fact (b) changes the wording, not the count.
* X at one of n_fin fresh digests: n_fin Q_X / 2^256; the prover's own evaluation of X at the mixer
  digest is one more early point: n_fin (Q_X + 1).
The level-1 root and all pre-BEEP messages are absorbed into inputs that already contain R_0, so they
need no separate term (section 2: no pre-BEEP message carries the pads except through such inputs).

G_2 -> G_3 (salted level-1 hop, Lemma S; LEAN abstract). Hidden level-1 leaf digests -> uniform. Hidden
preimage (salt_j, row_j), salt uniform and independent of the view: guessing probability 2^-256 per
leaf, no property of the level-1 rows used. Cost (Q_A + q1) J1 / 2^256 + C(J1, 2) / 2^256.

G_3 -> G_4 (level-0 hop, Lemma B; LEAN for one public datum). On each omega outside E_0 every unopened
level-0 row has d_x >= 2, i.e. guessing probability <= |F|^-2 = 2^-256 given the linear view.
Position-bound: one query names one leaf: (Q_B + q0) / 2^256. Position-free: (Q_B + q0) J0 / 2^256 +
delta_0. Averaging over omega as in hybrid.md. The order "salted hop first" is required for the same
reason as in hybrid.md (a hidden salted digest depends on the pads through its row).

G_4 -> G_5 (A4; OPEN): eps_int.

Single statement for G_2 -> G_4 (LEAN, section 9): for one public datum, with all leaf queries counted
together (Q_L = Q_A + Q_B),

    |Pr[real] - Pr[ideal]|  <=  (Q_L + q0 + q1) max( E_0 / M_0, J1 / 2^256 ) + delta_0 + J1^2 / 2^256,

E_0 / M_0 = |F|^-2 (position-bound; delta_0 = 0 there) or J0 |F|^-2 (position-free). Since
max(a, b) <= a + b this is never worse than the two-hop sum except for the birthday term J1^2 instead
of C(J1, 2) (a factor 2 of a term below 2^-220).

**Theorem REL-3072 (tier 2, relative; A4 NOT used).** With Conv as in hybrid.md section 4 (replay the
P_s verifier, keep clear view, digests g_i and level-1 salts, discard both salted roots, all siblings
and the q0 level-0 salts, rebuild both trees as Pi_h, program H at the P_h inputs),

    | Pr[D(pi_h) = 1 and not E_0] - Pr[D(Conv(pi_s)) = 1 and not E_0] |  <=  Delta_rel
    Delta_rel = eps_prg + eps_fs^h + eps_salt1 + eps_leaf0 + eps_prg^s + eps_fs^s + eps_conv
    eps_prg^s = (n_seed + 1) Q_X / 2^256
    eps_fs^s  = Q_A 2^-256 + ( d0 Q_N + (1 + n_g) Q_T + n_fin (Q_X + 1) ) / 2^256
    eps_conv  = ( n0 Q_A + (n0 - 1) Q_N + Q_T + 2 ) / 2^256                  (inherited form)
    eps_conv' = ( Q_A + d0 Q_N + Q_T + 2 ) / 2^256                            (path form; PAPER, new, not reviewed).

Salted side: PRG hop with one more stream (level-0 salts); Lemma F for P_s (the path ends at
H_A(salt_0 || row_0), salt uniform: Q_A 2^-256); then the only residue of the salted run in Conv's output
is g_i = H(p_i) at inputs p_i that contain the discarded salted root R_0^s.
Path form of eps_conv. Compare with the game in which the g_i are fresh uniform. The games are
identical unless D queries H at an input containing R_0^s. In the fresh game D's view is independent
of salt_0, of the leaf digest l_0 = H_A(salt_0 || row_0), of the d0 - 1 inner nodes v_1..v_{d0-1} on
the path from leaf 0 and of R_0^s = v_{d0} (none is in Conv's output; all q0 level-0 salts are
discarded). Bad events, each bounded in the fresh game where D's queries are independent of these
uniform values: D queries H_A at a preimage beginning with salt_0 (Q_A / 2^256); D queries H_N at a
pair containing l_0 or v_k in the position of the path, k < d0 (d0 Q_N / 2^256); D queries H at an input
containing R_0^s (Q_T / 2^256). If none occurs, R_0^s is, for D, a uniform value never touched, and the
two games coincide. The inherited form is the union over all leaves and nodes instead of one path;
both are valid, the path form is smaller by the factor ~ n0 in the Q_A and Q_N coefficients.

**What changed from the stand-in statement.** 17 -> d0; 131,035 -> J0; 65,508 -> J1; 37 -> q0; 28 -> q1;
2^17 -> n0 in eps_conv; delta_0 2^-853.6 -> section 5; eps_coll counts 2 n_fin + 16 strings; one more
conditioning event (compact nonce); the binary-weights oracle. Nothing else in the hops depends on N or
on the pad count: the pad count enters tier 2 only through "outside E_0" (tier 1) and through the
existence of pad words 0 and 1 (Lemmas K, KP).

---------------------------------------------------------------------------------------------------
## 7. Numbers (RUN: `nums.py`, logs `nums.log`, `nums_stated.log`, `table.log`; exact rationals)

Convention: every oracle budget set to the same Q (Q_T = Q_X = Q_A = Q_B = Q_N = Q), which over-counts
a distinguisher with Q queries in total. n_seed = 6. Entries are log2 of the bound. "Delta_h - eps_int"
is the hash part of the absolute form (A4's eps_int is not a number anyone has). No entry includes
the tier-1 probability Pr[E_0] or eps_coll.

Measured envelope (n_fin <= 2^11, n_g <= 2^9):

| geometry | leaf | Q | Delta_h - eps_int | Delta_rel (inherited eps_conv) | Delta_rel (path eps_conv') |
|---|---|---|---|---|---|
| N = 2^16 | position-bound | 2^64 / 2^100 / 2^128 | -174.97 / -138.97 / -110.97 | -172.67 / -136.67 / -108.67 | -174.94 / -138.94 / -110.94 |
| N = 2^16 | position-free | same | -173.41 / -137.41 / -109.41 | -172.18 / -136.18 / -108.18 | -173.40 / -137.40 / -109.40 |
| N = 2^17 | position-bound | same | -173.99 / -137.99 / -109.99 | -171.67 / -135.67 / -107.67 | -173.97 / -137.97 / -109.97 |
| N = 2^17 | position-free | same | -172.41 / -136.41 / -108.41 | -171.19 / -135.19 / -107.19 | -172.41 / -136.41 / -108.41 |
| N = 2^13 | position-bound | same | -178.61 / -142.61 / -114.61 | -177.14 / -141.14 / -113.14 | -178.30 / -142.30 / -114.30 |
| N = 2^13 | position-free | same | -177.80 / -141.80 / -113.80 | -176.79 / -140.79 / -112.79 | -177.61 / -141.61 / -113.61 |

Stated fallback (n_fin <= 2^20, n_g <= 2^12; the term n_fin Q dominates):

| geometry | leaf | Q = 2^64 / 2^100 / 2^128: Delta_h - eps_int | Delta_rel (inherited) | Delta_rel (path) |
|---|---|---|---|---|
| N = 2^16 | position-bound | -171.83 / -135.83 / -107.83 | -170.60 / -134.60 / -106.60 | -170.91 / -134.91 / -106.91 |
| N = 2^16 | position-free | -171.54 / -135.54 / -107.54 | -170.47 / -134.47 / -106.47 | -170.75 / -134.75 / -106.75 |
| N = 2^17 | position-bound | -171.67 / -135.67 / -107.67 | -170.30 / -134.30 / -106.30 | -170.83 / -134.83 / -106.83 |
| N = 2^17 | position-free | -171.19 / -135.19 / -107.19 | -170.09 / -134.09 / -106.09 | -170.54 / -134.54 / -106.54 |
| N = 2^13 | position-bound | -171.98 / -135.98 / -107.98 | -170.98 / -134.98 / -106.98 | -170.99 / -134.99 / -106.99 |
| N = 2^13 | position-free | -171.97 / -135.97 / -107.97 | -170.97 / -134.97 / -106.97 | -170.98 / -134.98 / -106.98 |

Terms at Q = 2^128, measured envelope, position-bound: N = 2^16: eps_prg -125.42, eps_fs^h -116.67,
eps_salt1 -111.00, eps_leaf0 -128.00, eps_prg^s -125.19, eps_fs^s -116.67, eps_conv' -123.68 (inherited
eps_conv -109.0). N = 2^17: eps_salt1 -110.00, eps_conv' -123.61 (inherited -108.0). N = 2^13: eps_salt1
-115.01, eps_conv' -124.09 (inherited -114.0). The dominant term of the hybrid side is the SALTED
level-1 hop, Q J1 / 2^256; the unsalted level-0 hop costs Q / 2^256 (position-bound).

Per leaf query: hybrid position-bound max(2^-256, J1 2^-256) = 2^-239.0003 (2^16), 2^-238.0002 (2^17),
2^-243.006 (2^13); hybrid position-free max(J0, J1) 2^-256 = 2^-238.0002, 2^-237.0001, 2^-243.006;
P_s as coded (both trees salted, one leaf oracle `HinokiA1`, position-free): (J0 + J1) 2^-256 =
2^-237.415, 2^-236.415, 2^-242.008. Constants: C(J1, 2)/2^256 = 2^-223.00, 2^-221.00, 2^-231.01; P_s:
C(J0 + J1, 2)/2^256 = 2^-219.83, 2^-217.83, 2^-229.02. So outside E_0 the hybrid's leaf terms are below
the salted protocol's own leaf terms in the same model, in every geometry.

Reading for "the computational bound when we are not in the bad event": a distinguisher with 2^64 hash
queries has tier-2 advantage at most 2^-172 (relative form, inherited eps_conv, measured envelope, worst
geometry 2^17 position-free: 2^-171.19) and at most 2^-170 with the stated fallback; with 2^100
queries 2^-135 / 2^-134; with 2^128 queries 2^-107 / 2^-106. These are bounds against Conv o S_s
(relative) or conditional on A4 (absolute, plus eps_int); they are not an unconditional
zero-knowledge statement.

---------------------------------------------------------------------------------------------------
## 8. What is and is not established

PROVED on paper here for 3,072 pads and the three real geometries (in (M_h'), under (A2), (A3-read'),
(A3-fft)): Lemma DI', Proposition IND', Lemmas K and KP, delta_0, Theorem HYB-3072 tier 2 absolute
form modulo A4, Theorem REL-3072 with the inherited eps_conv; the path form eps_conv' (new, one
author, no second reader). READ: the pre-BEEP data flow (section 2). RUN: Policy at 3,072 pads for all
eight circuits; transcript counts on real proofs. LEAN: section 9.

NOT established here:
1. Tier 1 at 3,072 pads (Pr[E_0] for 1,438 / 1,954 / 1,344 view rows): other tasks. Every tier-2
   statement is "and not E_0".
2. A4 (clear-view simulator): OPEN. The absolute form is conditional; the relative form compares with
   the salted protocol and says nothing absolute about either.
3. (A3-fft): committed row = direct evaluation, tested, not proved, for these N.
4. E[n_fin] and n_g for the circuits are measured (max 1,567 and 481 over the runs listed), not
   derived; with the fallback 2^20 / 2^12 the tables lose about 3 bits. n_fin has an unbounded
   (geometric) tail from prime sampling; the bound needs its expectation only.
5. lowmem and device-prover paths: not covered.
6. The model: BLAKE2s / BLAKE2Xs under personalisations, labels and keys as independent random
   functions. In particular H_A and H_B independent requires the own personalisation `HinokiB1` of the
   code change, which is NOT APPLIED in the repository.
7. The transcript of P_h at these profiles was not executed (P_h does not exist in the tree); "same
   sequence of finalisations as P_s" is by the diff of hybrid.md section 9 (nothing absorbed in place
   of the level-0 salts), READ, not RUN at 3,072 pads.
8. The reduction of the averaged statement (over omega) to the per-datum Lean lemma is on paper.
9. Multi-proof composition: not treated (one proof).

---------------------------------------------------------------------------------------------------
## 9. Lean

New file `/home/user/common/crates/hinoki/formal/HinokiZK/HybridReal.lean` (1,075 lines), registered by
one line `import HinokiZK.HybridReal` in `/home/user/common/crates/hinoki/formal/HinokiZK.lean`.
`lake build`: "Build completed successfully"; no sorry / admit / native_decide / axiom in the file;
`#print axioms` of the six main theorems: propext, Classical.choice, Quot.sound.

* `HybridReal.hit_count_pt`, `total_hit_pt`, `leafHiding_pt_real_le`, `leafHiding_pt_ideal_le`,
  `leafHiding_pt_abs`: L5 with a per-POINT hypothesis (sum over hidden leaves of Pr[preimage_i = sigma |
  view] <= B / M for every point sigma), conclusion (q + |JS|) B / M + delta.
* `HybridReal.hybrid_point`: for preimages Rows0 (+) (Salt x Rows1), B = max(E0 |Salt|, n1 M0) over
  M0 |Salt|; no hypothesis on salted rows.
* `HybridReal.hybrid_mixed`: THE single statement: advantage <= (q + |JS|) max(E0/M0, n1/|Salt|) +
  delta_0 + n1^2/|Salt|.
* `hybrid_mixed_position_bound` (preimage names its leaf: tag (X0 w x) = x; E0 = per-leaf bound; no
  delta_0), `hybrid_mixed_position_free` (E0 = sum of per-leaf bounds).
* `hybrid_mixed_linear_position_bound`, `hybrid_mixed_linear_position_free`: in the linear model of
  `Main.lean` with excess >= d for every hidden unsalted row: max(|F|^-d, n1/|Salt|) resp.
  max(n0 |F|^-d, n1/|Salt|) + delta_0.
* `HybridReal.Numbers`: `hidden_leaves`, `salt_bytes` (38 x 32 = 1216, 58 x 32 = 1856), `view_rows`
  (1438, 1954, 1344 <= 3072), `mixed_coeff_pb`, `mixed_coeff_pf`, `salt_birthday`, `pair_clause`, and 72
  theorems `stated_*` / `meas_*` (geometry n16 / n17 / n13, Q = 2^64 / 2^100 / 2^128, pb / pf, inh /
  path): the totals of section 7 as exact rational inequalities with the next integer exponent
  (e.g. `meas_n17_q128_pf_inh`: hash part < 2^-108, with REL < 2^-107).

What the Lean does NOT say: that Hinoki's rows satisfy the excess hypothesis (tier 1), anything about
PRG / Fiat-Shamir hops, A4, delta_0 (explicit term; paper bound), or that the inputs of `Numbers` are
the code's parameters (they are copied from section 1). The model has one oracle on the disjoint union
of the two preimage types = two independent leaf oracles.

---------------------------------------------------------------------------------------------------
## 10. Files

* `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/policy.py`, `policy_py.log`, `policy3072.log`: Policy port and the real code's output.
* `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/nums.py`, `nums.log`, `nums_stated.log`, `table.log`, `meas.json`: tier-2 arithmetic.
* `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/genlean.py`, `genlean.log`, `lean/part3_generated.txt`, `lean/HybridReal.lean.copy`.
* `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/meas1.log`, `meas2.log`, `ws_build.log`, `build3072.log`: runs on the real circuits.
* `/tmp/claude-0/s/819529963963/scratchpad/r3k/tier2/ws/`: instrumented scratch copy of the workspace (not the repository).
