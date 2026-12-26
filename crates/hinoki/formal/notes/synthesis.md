# Synthesis: does Hinoki stay zero knowledge without Merkle salts?

Inputs: all twelve notes in `/tmp/claude-0/s/819529963963/scratchpad/notes/` (5 reading notes, 4 attempts,
3 reviews), read in full. This note consolidates them, fixes the errors the reviews found, and gives one
theorem, one proof outline, a lemma decomposition and a Lean plan.

Status words used below:
- **PAPER**: proved on paper (by an attempt, re-derived by a reviewer and/or by me here). Not machine-checked.
- **COMPUTED**: exact computation on sampled instances. Evidence for genericity, a certificate only for the instance.
- **OPEN**: neither proved nor refuted.

Nothing in this note was machine-checked. I ran no new experiment. Where two reviewers disagreed (the shape of
the equality event) I re-derived the argument myself and say so explicitly.

## 0. Bottom line

1. **Not proved.** Nobody has proved that unsalted Hinoki is zero knowledge, for any profile. What exists is a
   conditional reduction (PAPER) plus strong per-instance evidence (COMPUTED) for the condition.
2. **The reduction.** In the random-oracle model, against distinguishers with a bounded number Q of hash
   queries:

       unsalted ZK error  <=  eps_int  +  beta  +  (query-bounded hash terms)

   - `eps_int`: ZK error of the *clear* (non-hash) view with the compact mask. This is the same quantity the
     salted protocol needs and `docs/protocol.md` section 10 (l.354-363) declares it open.
   - `beta`: probability, over mixer seed, challenges and query positions, that some unopened Merkle row is in
     the dangerous middle class B (determined by clear view + data, but not by the clear view). **OPEN.**
     Supported by zero class-B rows in about 66 sampled transcripts (36 of them on the real code), which bounds
     the bad fraction only at a few percent with 95% confidence.
   - hash terms: with the measured ranks they are of order Q/2^256, the same order as with salts.
3. **Salt removal adds a hypothesis.** `beta` small is *not* implied by salted ZK. Salts make leaf hiding
   unconditional on row contents (BCS Lemma 3.4, `bcs.txt:770`); without salts a class-B row is a one-hash
   test of a witness guess. No one exhibited such a row; no one excluded it.
4. **The owner's intuition is right generically and wrong literally.**
   - Right: on the Recovery geometry every unopened level-0 row keeps all 16 field dimensions (2,048 bits) and
     every unopened level-1 row keeps 7 of 8 (896 bits) given the clear view and the full data vector, in every
     sampled transcript.
   - Wrong literally: (a) for small data (`data_words <= ~2,800` at `packed_log` 15, and the log-12
     `4-7~12-11` geometry) *every* unopened level-1 row has zero entropy; (b) on Recovery, zero-entropy
     unopened level-1 rows occur with probability about 2^-80 by position clustering. Both cases are computable
     from the proof alone (class S), so they are harmless **only if the simulator computes them**.
   - "It follows as in BCS and BEEP" has no referent: BCS derives all hiding from the salt; BEEP
     (`beep.txt:1024-1027`) and BitZ (`bitz.txt:3832`) have no ZK argument. The precedent is Zook Appendix B
     (`zook.txt:5124-5225`), whose hypotheses (fresh per-row seeds of length t+1, fresh randomness in every
     oracle, position-bound leaf hash) Hinoki does not meet.
5. **No statistical claim is possible.** Pads are a BLAKE2Xs expansion of one 256-bit seed and about 750
   sibling digests carry more bits than the residual pad entropy. Salted Hinoki is likewise only query-bounded.

## 1. Facts the theorem rests on (all re-checked by at least one reviewer against the code)

Paths relative to `/home/user/common/crates/hinoki/src`. F = GF(2^128).

| Fact | Where | Status |
|---|---|---|
| Two prover trees, both salted: R0 (16 lanes, 2^17 rows) and R1 (8 lanes, 2^16 rows); final 256 words in clear | `pcs/mod.rs:267`, `pcs/beep/mod.rs:899-911` | read |
| Leaf = BLAKE2s(`HinokiA1`; salt ‖ row), no position/level/length; node = BLAKE2s(`HinokiN1`; l ‖ r) | `pcs/commitment.rs:446-456, 591-622` | read |
| Masked message m = G r + iota(D), G = [I_2048; 0; S], S one nonzero scale per occupied row | `pcs/beep/compact_mask.rs:47-97` | read, 3 reviewers |
| Only `beep::commit`, `Policy::bind` and `beep::prove` read m; every pre-BEEP message is a function of (D, challenges) | `pcs/mod.rs:267, 281, 394` | call-site audit, stock path only |
| Every field-valued BEEP disclosure is F-linear in m for fixed challenges | `pcs/beep/mod.rs:835-857, 895-896, 913-916, 936-944` | read; asserted on real proofs (1,164 values) by the rank experiment |
| Pads r, D-masks, bitz pads, mixer seed: separate OS seeds | `pcs/beep/mod.rs:219-222, 453-491`, `pcs/mod.rs:231`, `pcs/bitz/mod.rs:166-188` | read |
| R0 is absorbed before any squeeze in each of the (at least four) transcripts | `proof/mod.rs:204-219`, `proof/prover.rs:75-82`, `pcs/beep/mod.rs:252-263, 792-796`, `pcs/mod.rs:330-370` | read |
| Grinding takes the first valid nonce under a separate domain; next challenge is a fresh squeeze | `transcript/mod.rs:74-80, 93-135` | read |
| Only BEEP prover abort: first-fold x = 0 | `pcs/beep/mod.rs:864-869` | read |
| Mixer XOF uses the transcript personalisation `HinokiS1` and is called before the root exists | `pcs/beep/compact_mask.rs:53-57`, `suite.rs:20-35` | read |
| `Policy::new` checks only `view_count() <= 2048` | `pcs/beep/mod.rs:128-135` | read |
| Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`: view_count 1136, 37/28 queries | `pcs/beep/mod.rs:1161-1199` | test-pinned, and executed |

Not audited by anyone: the lowmem/device prover paths. Not in this repo: the real Recovery `data_words`
(<= 30,720; stand-ins 30,100 / 30,720 / 20,000 were run) and the real device key-switch geometry.

## 2. Model and definitions

**Oracles.** Independent random oracles with 256-bit output: `H_L` (unsalted leaf: input is the row bytes; rows
of different length are different inputs), `H_N` (node), `H_T` (all transcript hashing: challenge XOF, grinding,
position draws), `H_M` (the compact-mixer XOF, evaluated at the public mixer seed), `H_X` (the keyed-BLAKE2Xs
expanders for pads and masks). This idealises BLAKE2s under distinct personalisations/keys as independent
monolithic oracles. The production unsalted leaf hasher must have its own personalisation.
Q_L, Q_N, Q_T, Q_X are the distinguisher's query counts; Q their sum.

**Idealised randomness (game hop first).** The real pads are an expansion of one 256-bit seed, and the clear
view contains about 1,126 independent linear functionals of them, so for the *real* prover every row is
information-theoretically determined by (view, witness). Every entropy statement below is therefore about the
idealised prover whose pad stream and D-mask streams are uniform strings. The hop costs
`eps_prg <= (#seeds) * Q_X / 2^256` in this model. (Review-crypto: the ROM attempt had this in the wrong order.)

**Trees and cover.** Tree t in {0,1} has n_t leaves with rows X_{t,j}. I_t = opened positions (37, 28).
Cov = multiproof sibling nodes (m <= 434 + 312 = 746). N = total nodes (about 2^18.6).
n_un = 131,035 + 65,508 = 196,543 unopened leaves.

**Clear view z.** Everything in the proof and its verification except digests and salts: statement, mixer
seed, all pre-BEEP masked messages, binding/DEEP/fold/pin values, final message, opened rows, and all
challenge-derivation answers *as raw sampled bytes* (challenges, first-valid nonces, every position draw
including duplicates).

**Interactive distribution D_int(x, w).** Run the idealised honest prover with all challenge-derivation
answers supplied by a fresh private random function, no row hashing, conditioned on first-fold x != 0; output
(z, X). It is the same for the salted and unsalted protocols.

**Linear model.** In D_int, given D and the challenges: clear BEEP view = V m, row x = R_x m, m = G r + iota(D),
r uniform in F^2048 independent of (D, mixer seed, challenges, positions). V has view_count + (queries at the
last level) rows (1,164 for Recovery). U = {m : m[2048..first_block] = 0}. K = ker(VG).

**Row classes (per unopened leaf x, a function of public data only).**
- d_x := rank[VG; R_x G] - rank(VG).
- **H** (hidden): d_x >= 1.
- **S** (view-computable): every lane functional of R_x lies in rowspace(V) on U. Then
  row = Lambda_x * (view values) for a public Lambda_x (the only pad-free view combination with a data part
  observed is the claim relation, whose value is the public target t).
- **B** (bad): d_x = 0 and not S. Then row = Lambda*view + psi(D) with psi G = 0, psi o iota != 0.
- pair rank: pr_{x,y} := rank((R_x - R_y) G restricted to K), for x != y in trees with equal lane count.

**Row condition RC(beta, gamma, delta)** for a profile (statement about D_int only):
- Good(z) := no unopened leaf of either tree is class B, and pr_{x,y} >= 1 for all pairs of distinct class-H
  unopened leaves with the same row length.
- beta := sup over (x, w) of Pr[Good(z) = 0].
- gamma := sup over good z of max_sigma Sum_{x in H} Pr[X_x = sigma | z] <= Sum_{x in H} 2^(-128 d_x).
- delta := sup over good z of Pr[two class-H unopened rows of equal length coincide | z]
  <= Sum_{pairs} 2^(-128 pr_{x,y}).

Remarks.
- Conditioning on all of D is stronger than conditioning on (z, w) and implies it:
  Pr[X = s | z, w] = E[Pr[X = s | z, D] | z, w] (review-crypto section 2, review-algebra section 3).
- Class B as defined over-counts: psi(D) could lie in the span of pre-BEEP clear linear functionals of D
  (sacrifice openings, ring-switch A, trace values). So "B is at worst a witness-guess test".
- This is the **per-leaf** condition. A sharper **per-node** condition (one designated H leaf per sibling
  node, class-B leaves tolerated next to it) is in section 5.3.

## 3. Main theorem (conditional)

**Theorem (unsalted Hinoki, single proof, programmable ROM, query-bounded). PAPER, conditional.**
Fix a profile and consider the variant in which both trees use leaf digest H_L(row). Assume:

- (A1) the oracle model of section 2;
- (A2) fresh randomness: the pad seed, the D-mask seeds and the mixer seed are uniform, mutually independent,
  independent of the witness, and fresh per proof (false for a stuck/replayed device RNG);
- (A3) structure (verified for the stock prover path, section 1): only binding and the BEEP opening read the
  masked message; all field-valued BEEP disclosures are F-linear in it; every transcript absorbs R0 before its
  first squeeze; grinding uses the first valid nonce; the only prover abort is first-fold x = 0;
- (A4) **clear-view ZK [OPEN, also needed with salts]**: there is an efficient S_int(x) (with oracle access to
  H_M) whose output is eps_int-indistinguishable from the z-marginal of D_int(x, w), for every (x, w), against
  distinguishers that know w, have oracle access, and see raw challenge bytes and nonces;
- (A5) **row condition [beta OPEN]**: RC(beta, gamma, delta) holds for the profile.

Let S_u be the simulator:
1. z~ <- S_int(x).
2. Classify every unopened leaf of both trees from the public data in z~. For class S compute the row
   Lambda_x * (values in z~) and hash it with H_L. For every other unopened leaf draw a uniform 256-bit digest.
   Hash the opened rows. Build both trees and multiproofs with H_N.
3. Program H_T at the resulting transcript prefixes with the challenge-derivation answers recorded in z~
   (for each grind, all nonces below the recorded one are programmed invalid). Abort if a point is defined.
4. Output the proof.

S_u programs only H_T. Then for every (x, w) and every distinguisher D that knows w:

    | Pr[D^H(x, w, pi_real) = 1] - Pr[D^{H[S_u]}(x, w, pi_sim) = 1] |
        <=  eps_int + beta + (Q_L + n_S + |I_0| + |I_1|) * gamma + delta + eps_fs + eps_prg

    eps_fs  <= Q_L * 2^-k0 + (N^2 + 2 N Q_N + 3 Q_T) / 2^256      (k0 = marginal min-entropy of one level-0 row)
    eps_prg <= (#seeds) * Q_X / 2^256

where n_S is the number of class-S unopened leaves. Constants are paper-derived and generous, not optimised.

**Instantiation of the hash terms (Recovery geometry, COMPUTED ranks, valid only on Good transcripts).**
- Measured: d_x = 16 for all level-0 unopened leaves, d_x = 7 for all level-1 unopened leaves (6 under the
  aliasing of section 6.3), so gamma <= 131,035 * 2^-2048 + 65,508 * 2^-896 < 2^-879 and k0 = 2,048.
  The hash terms are then dominated by eps_prg, of order Q/2^256: **the same order as with salts**.
- Pair ranks were only certified >= 1: delta <= (C(131035,2) + C(65508,2)) * 2^-128 < 2^-94.
  (Probably far smaller; not measured.)
- Hypothetical worst case if only d_x >= 1 were known: gamma <= 196,543 * 2^-128 = 2^-110.4 per query
  (2^-118.5 with the per-node refinement; 2^-128 with position-bound leaves).

**Corollary C (salted ZK implies unsalted ZK, given RC). PAPER.** If the salted non-interactive protocol is ZK
with simulator S and error eps_s(Q), then S' := (strip salts and digests from S's proof; redo step 2 and step 3
above) simulates the unsalted protocol with error
`eps_s(Q + N) + beta + (Q_L + n_S + |I|) * gamma + delta + O((Q m + N^2 + N Q)/2^256)`.
Vacuous until salted ZK is proved.

**Proposition N (the row condition cannot be dropped). PAPER.** If with probability p an unopened leaf-level
sibling row equals g(z, w) for a known g that is not constant on the witnesses of x, the distinguisher that
hashes g(z, w) and compares with the sibling digest has advantage at least
p - Pr[simulator's digest equals H_L(g(z~, w))] - 2^-256 against any simulator that fixes its H_L programming
before seeing the distinguisher's queries; against an online-programming simulator the target must be hidden
among decoy queries (review-attack 1.3). Consequence: unsalted ZK is strictly stronger than salted ZK. The
red team's separating regime (view of rank exactly 2,048 on the pads, no data leak) was not exhibited: in the
margin experiment the cliff coincides with a clear-view leak, which breaks the salted protocol as well.

**What the theorem does not cover.** Multi-proof ZK (section 5.4, sketch only); lowmem/device paths; the real
Recovery `data_words`; quantum queries; statistical ZK (impossible).

## 4. Proof outline (with the reviewers' corrections applied)

**G0 = real unsalted proof.**

**G0 -> G1 (PRG hop).** Replace the pad stream and D-mask streams by uniform strings. Cost eps_prg.
From here r is uniform on F^2048 and independent of (D, mixer seed).

**G1 -> G2 (Fiat-Shamir resampling).** Answer the prover's challenge-derivation queries from a private random
function and write them into H_T. Identical unless a distinguisher pre-query to H_T already contains R0.
R0 is an H_N output whose preimage chain reaches a level-0 row with k0 bits of marginal entropy, so this costs
at most Q_L 2^-k0 + (N Q_N + Q_T)/2^256. The mixer stream is H_M at a fresh 256-bit point chosen before the
root (review-attack 1.2: it is *not* a root-determined transcript query, so it is modelled separately; no
programming needed). After this hop (z, X) is distributed exactly as D_int(x, w) and is independent of
H_L, H_N. This is what removes the circularity "the view contains hashes of the hidden rows": the entropy
condition is only ever evaluated on the clear view.

**G2 -> G3 (unsalted leaf hiding; the only step that uses RC).** Bad transcripts cost beta. On a good z apply
Lemma L5 (section 5.2) to the family of all unopened leaves: real digests H_L(X_x) versus [uniform for class H,
H_L(Lambda_x view) for class S]. The wrapper that hashes opened rows and class-S rows, builds the trees with
H_N and re-derives the H_T points counts as Q_L + n_S + |I| leaf queries. Cost
(Q_L + n_S + |I|) gamma + delta. The roots change; the re-derived H_T points are fresh except with probability
2 Q_T/2^256. Internal sibling digests need no separate argument in this per-leaf formulation: they are
functions of leaf digests and H_N (post-processing).

**G3 -> G4 (clear view).** G3 is "sample z from D_int, apply steps 2-3 of S_u". Replace z by S_int(x). Both
games apply the same efficient oracle procedure to z: cost eps_int. G4 is the simulated experiment.

**Corrections relative to the attempts.**
1. *PRG order* (review-crypto): the hop comes first; RC is about idealised pads.
2. *Equality event* (review-attack 1.1, review-crypto 3.1): the ROM attempt's (Xc) was too narrow and its
   Lemma 1 false as stated (two-query counterexample with equal rows under sibling nodes of different heights).
   The per-leaf formulation used here needs pairwise distinctness of class-H rows, which is what the
   experiments tested. Section 5.3 gives the corrected per-node event.
3. *Simulator must compute class-S leaves* (review-attack 2.2, red team 2.3). "Treat every sibling as hidden"
   has beta = 1 for small-data profiles and beta >= ~2^-80 for Recovery.
4. *Queries by the patch* count (review-crypto): hence Q_L + n_S + |I|.
5. *Assumption FS* restated truthfully: several transcripts, each seeded with R0; mixer XOF separate;
   D_int conditional on x != 0.
6. *Aliasing lemma* of the linear-algebra attempt is incomplete (section 6.3); nothing in the theorem uses it.
7. *2^-90.6* is conditional on the per-proof combinatorial data (section 6.2); it is not a bound on beta.
8. *Red-team rank formula* `view_count - 1 - s_last - Z` holds only in the generic regime (fails at
   data_words 2,900 and 2,800); the number of identically dependent rows must be determined per layout.

## 5. Lemma decomposition

### 5.1 Linear algebra

**L1 (conditional law). PAPER.** F finite field, V : F^n -> F^s and A : F^n -> F^k linear, r uniform on F^n.
For every c in range(V) and every sigma: #{r : V r = c, A r = sigma} is 0 or |ker(V x A)|, and
#{r : V r = c} = |ker V| = |ker(V x A)| * |F|^d with d = rank(V x A) - rank(V). Hence
Pr[A r = sigma | V r = c] <= |F|^-d, with equality on a coset. With A = (R_x - R_y) G it gives the pair bound.
Hidden hypotheses that must be stated: r uniform and independent of everything that defines V and the affine
shifts; challenges independent of r (true in D_int); V may depend adaptively on earlier challenges.

**L2 (trichotomy). PAPER.** If d = 0 then A = Lambda V on F^n for some Lambda, so leaf = Lambda*view + psi(D)
with psi pad-free. Exactly one of H, S, B holds for each unopened leaf, and the class depends only on public data.

**L3 (queries + 1 criterion; review-attack section 4). PAPER.** Let P be the pad-free functionals on U. If
span(V) ∩ P = span(claim row) and span(V ∪ R_x) ∩ P = span(claim row), then x is not class B. So the row
condition for a transcript follows from the *salted* fixed-challenge leak-freeness condition applied to the
view extended by any one extra opened row. This is the Hinoki analogue of Zook's t+1 seed coordinates
(Lemma B.1). It does not give the pairwise condition.

**L4 (robustness; review-algebra 6.2). PAPER.** Deleting or adding k view rows changes d_x by at most k.
Consequences: level-0 leaves keep d_x >= 2 for arbitrary packed weights q once the q-free view is generic
(only 14 rows depend on q); level-1 leaves sit at the structural maximum lanes - 1 and tolerate at most 6
further scalar disclosures.

**L4' (pad-only rows; review-algebra section 4). PAPER.** For rows that are functions of pads only (level-0
p < 128, level-1 p' < 16), class B is impossible when the clear view has no data leak beyond the claim.

### 5.2 Random-oracle hiding, per leaf (the lemma the theorem uses)

**L5 (unsalted position-free leaf hiding). PAPER; my re-derivation, follows Zook Lemma B.2 and the
swap/replay structure of the removed `W375Salted.lean`.**
Let (z, X) be jointly distributed, independent of a uniformly random function H : Rows -> Dig, with X = (X_i)
for i in a finite index set J = J_H ⊔ J_S. Assume: X_i = rec_i(z) for i in J_S; for i in J_H and all sigma,
Pr[X_i = sigma | z] <= eps_i; and Pr[X_i = X_j for some i != j in J_H | z] <= delta. Then for every
deterministic adaptive algorithm making at most q queries to H,

    | Pr[A^H(z, (H(X_i))_{i in J}) = 1] - Pr[A^H(z, (u_i)_{i in J_H}, (H(rec_i z))_{i in J_S}) = 1] |
        <= (q + |J_S|) * Sum_{i in J_H} eps_i + delta.

Proof. Fix the prover randomness with the X_i (i in J_H) pairwise distinct. The map
Phi(H, u) := (H with H(X_i) replaced by u_i for i in J_H, (H(X_i))_i) is an involution of
(Rows -> Dig) x (J_H -> Dig). The real run on coins (H, u) and the ideal run on coins Phi(H, u) see the same
labels and the same oracle answers except at the points X_i, so they are identical unless the *ideal* run
queries some X_i (the wrapper's |J_S| evaluations at rec_i(z) count as queries). In the ideal run the t-th
query is a function of (z, u, H) only, which is independent of X given z, so it equals X_i with probability at
most eps_i. Sum over t and i; add delta for non-distinct rows. No factor 2 and no 1/(1 - q eps) correction is
needed. QED.

Differences from Zook B.2 (`zook.txt:5183-5203`): no position in the hash, so the per-query bound is
Sum_i eps_i instead of max_i eps_i, and the distinctness term delta appears. With H(level, index, row) both
disappear and the lemma is exactly B.2.

**L5s (salted baseline). PAPER / previously formalised.** With independent uniform 256-bit salts and *no*
hypothesis on rows the same replacement costs n(n - 1 + q)/2^256 (`W375Salted.saltedBound`, removed Lean
development, wide profile). This is the precise sense in which salts decouple leaf hiding from the mask.

**L6 (post-processing).** Roots and sibling digests are functions of leaf digests and H_N; applying the same
oracle procedure to two views does not increase their distance. Trivial.

### 5.3 Per-node refinement (optional, sharper, more delicate)

Only the m <= 746 sibling digests are visible, so one may require less: each sibling node is *pub* (all leaves
class S) or *hid* (one designated leaf j*(v) with min-entropy k; other leaves under it may be class B).
Then gamma <= m 2^-k (9.5-bit instead of 17.6-bit union loss).

The equality event must be (review-crypto 3.1, repairing the ROM attempt's (Xc)):

    Eq* := for some hid v, some node c on the chain from j*(v) up to v (any height 0..height(v)), and some
           other hid sibling node a of the same height as c in a tree with the same row length:
           the leaf of a at the offset of j*(v) in c holds the same row as j*(v).

Rows under pub nodes and opened rows are covered by counting the wrapper's hashes as leaf queries.
At most m^2 < 2^19.1 pairs for Recovery, so delta* <= 2^19.1 * 2^-128 < 2^-108 at pair-rank 1.

Adjudication of the two reviews. Review-attack demands "designated row differs from every other unopened row"
(about m * n pairs, 2^-101). Review-crypto demands Eq* (same-offset leaves of equal-height visible nodes).
I re-derived the single-coupling proof (ideal oracle = real oracle off the chains, u_v := H(top chain point)):
the only chain values visible to the distinguisher are the u_a of hid sibling nodes, so a chain digest of v
leaks only when a chain point of v equals the top point of another hid sibling node a, which (barring hash
collisions) forces leaf-by-leaf equality of the two subtrees, in particular at j*(v). That is Eq*. A
non-designated leaf elsewhere with the same row is harmless because exploiting it needs an H_L query at the
designated row. So Eq* suffices and review-attack's version is a valid stronger condition. This adjudication
is PAPER only; because one attempt already got this event wrong, the Lean effort should target L5 (per leaf),
where the bad event is simply "two hidden rows equal".

Per-node bound: beta' + (Q_L + n_pub + |I|) * m 2^-k + delta* + (N^2 + Q_N m h_max)/2^256.

### 5.4 Many proofs (sketch only)

T proofs with fresh independent pads, adaptively chosen statements: run L5 on the union of all proofs' leaves.
Hit term gains a factor T (a position-free, proof-free query is tested against all proofs); equality term
gains cross-proof pairs, about T^2 * n^2 * 2^-(128 * pair rank); beta and eps_int scale by T.
Not written out as hybrids. A per-proof tag in the leaf hash removes the cross-proof terms.

### 5.5 Fiat-Shamir

**L7 (resampling / programming). PAPER.** If every challenge-derivation input contains a value (the root)
that is fresh with respect to the distinguisher's earlier queries, answering those inputs from an independent
random function and programming H_T is perfectly indistinguishable; the freshness failure is the eps_fs term.
Grinding: the first valid nonce is geometric and independent of the witness; the challenge after it is an
independent oracle output (audited, `transcript/mod.rs:99-130`).

### 5.6 The row condition itself

**L8 (Schwartz-Zippel, conditional on a certificate). PAPER.** Fix the combinatorial data
Pi = (layout, pad selection, opened sets). All entries of VG and R_x G are polynomials in
theta = (scales, DEEP/pin points, fold challenges, batching scalars) of total row-degree sum about 9.07e5 <
2^19.8. If for one theta* the non-identically-dependent view rows have full rank rho and some lane of row x
raises the rank to rho + 1, then Pr_theta[d_x = 0] <= 2^19.8/(2^128 - 1); union over 196,543 rows: 2^-90.6.
*Improvement (review-algebra 6.2)*: the packed weights q enter only multiplied by the first batching scalar,
so a certificate computed with q = 0 is valid for every q.
*What this is not*: a bound on beta. Pi is fresh in every proof. The honest reading is
`beta <= Pr_Pi[row x is neither identically S nor certifiable] + 2^-90.6`, and the first term is OPEN.

**L9 (counting). PAPER.** At most 2,047 - 37 level-0 and 255 - 28 level-1 unopened rows can have d = 0.
Counting can never give zero bad rows; a probabilistic or computational argument is unavoidable.

**C1 (computed ranks).** Three independent implementations agree, plus a reviewer's rerun:

| Source | Code | Recovery-geometry transcripts | Result |
|---|---|---:|---|
| rank experiment (`crates/hinoki/formal/experiments/rank/`) | verbatim crate sources, real prover/verifier | 11 (+5 other profiles) | rank 1126 (A=30,100) / 1130 (A=30,720); kernel 922 / 918; d = 16 / 7; 0 class S, 0 class B; rows pairwise distinct on a kernel sample |
| red team (instrumented scratch copy) | real prover | 4 (+13 other specs) | same; small data: all level-1 leaves class S; tightest accepted policy (view_count 2,046): residual 12, d = 12 everywhere |
| review-algebra rerun | rank-experiment harness | 3 | same |
| linear-algebra C model | structure-faithful, not bit-exact | 20 (+13 by review-attack, structured positions) | same; class-S rows under forced low-position clusters; no class B |

View-rank deficit in the generic regime: view_count - rank = 1 + Z + s_last (claim relation; Z public-zero
final words; last-fold DEEP samples implied by the clear final message). Every pad-free view combination is
either an identity on the message space or the public claim: per-sample evidence for the *salted* clear-view
condition at fixed challenges as well. Margin: 56 extra level-0 rows or 131 extra level-1 rows are tolerated
in the sampled instance; then a cliff where the clear view itself leaks.

### 5.7 Idealised variant where everything is provable

**L10 (Zook-style, no pad reuse). PAPER (Zook Lemma 3.29 / B.1).** If each of K >= 2 lanes of an oracle has
t + 1 dedicated uniform lowest coefficients used nowhere else, t columns are opened and at most one linear
combination of the lanes is revealed downstream, then every unopened column is uniform on a coset of dimension
K - 1 given the view and the messages. With exactly t random coefficients an unopened symbol is a
deterministic function of (opened symbols, message): the threshold is sharp. Combined with L5 this is an
unconditional unsalted-hiding theorem for the idealised protocol. Hinoki level 0 has 128 > 37 such
coefficients per lane (entangled by reuse); level 1 has 16 < 28, so its hiding rests entirely on the reused
pads.

## 6. Structural phenomena a correct statement must tolerate

### 6.1 Small data: the whole level-1 tree is class S
At packed_log 15 with data_words <= 2,800 (<= 22 occupied blocks) and at the log-12 `4-7~12-11` geometry the
level-1 message is fully determined by the proof: all unopened level-1 leaves have d = 0 and are class S
(level-0 d = 15). data_words 2,900 gives d = 3; from 3,100 up d = 7. True with salts too, but the unsalted
simulator must recompute that tree from the simulated clear view, after fixing all of z~ (the level-1 root
precedes the final message in the transcript, so this needs the non-interactive simulator's programming).

### 6.2 Position clustering on Recovery (review-attack 2.2)
- P[>= 7 of the 37 level-0 positions in [0,8)] = 2^-80.4: level-1 leaf 0 becomes class S.
- P[>= 7 in [16,32)] * P[level-1 row 2 or 3 opened] = 2^-80.1: a single-leaf sibling node recomputable from
  the proof.
So "every unopened leaf is hidden" fails with probability about 2^-80 per Recovery proof. Benign only because
S_u computes class-S leaves. Partial losses are common: a level-0 position < 16 occurs in 0.45% of proofs and
lowers d of level-1 row 0 or 1 from 7 to 6.

### 6.3 Cross-tree dependencies (corrected aliasing statement)
For every j, an opened level-0 row with p < 8 * 2^j gives one public linear relation among level-1 rows
0..2^j - 1 jointly (the row's e-fold depends only on level-1 coefficients below 2^j per lane). The
linear-algebra attempt's "exactly 16 alias pairs, exhaustive" covers only j = 0 and is false as a completeness
claim (confirmed computationally by review-attack: positions {17..23} plus level-1 row 3 opened make level-1
row 2 class S). All such relations are identities on the message space, hence class S, never class B.

### 6.4 Where class B could come from
Every degeneracy observed is an identity in m (interpolation, zero block, final-message relations) and is
class S. Class B needs a relation valid on the pad image G F^2048 but not on U, i.e. a coincidence created by
the mixer scales. Heuristically 2^-128-scale per row for non-degenerate position sets. **Heuristic, not
proved**; no structural mechanism for class B was found and none is excluded. The class-B branch of the
classifiers has never had a positive control.

### 6.5 Budget fragility
`view_count <= 2048` is a count. The residual pad dimension stays >= 6 only through three structural
dependencies (claim, last-fold DEEP, zero final words). Nothing enforces a margin; a future extra disclosure
could erase it without failing any check.

## 7. Lean 4 + Mathlib formalisation plan

Project: `/home/user/common/crates/hinoki/formal`, library `HinokiZK`, Mathlib v4.37.1, toolchain v4.37.1.
`HinokiZK/Basic.lean` currently only imports Mathlib modules (finite dimension, Matrix rank, Vandermonde,
Lagrange, `Mathlib.Algebra.MvPolynomial.SchwartzZippel`, Fintype cardinalities). `build-full.log` shows Mathlib
being compiled from source (cache host was blocked by the proxy), last seen at about 15,000 of 18,445 targets.
Probabilities are stated as cardinality inequalities over finite types (no measure theory).

| File | Content | Difficulty |
|---|---|---|
| `HinokiZK/Coset.lean` | L1. `theorem card_fiber_prod_le` and the exact count via rank-nullity | easy-medium |
| `HinokiZK/Trichotomy.lean` | L2, L3, L4, L4' as statements about `LinearMap` / `Submodule` of the dual | easy-medium |
| `HinokiZK/Oracle.lean` | adaptive query tree `Client`, `run`, random function as `Rows -> Dig` with `Fintype` | medium |
| `HinokiZK/LeafHiding.lean` | L5 via the swap involution; corollary with position-bound hash (Zook B.2) | medium-hard (main effort) |
| `HinokiZK/Vandermonde.lean` | L10: joint uniformity of t evaluations; t+1 residual-entropy lemma | medium |
| `HinokiZK/SchwartzZippel.lean` | abstract L8: degree bound for a minor, rank-drop probability | medium |
| `HinokiZK/Main.lean` | abstract conditional theorem: structure `RowCondition` + `ClearViewSim` as hypotheses, conclusion by composing L1, L2, L5, L6; idealised unconditional instance from L10 | medium |
| `HinokiZK/Numbers.lean` | arithmetic of the Recovery instantiation (`norm_num`) | easy |

Statement sketches.

- L1: for `[Field F] [Fintype F] [DecidableEq F]`, `V : (Fin n -> F) →ₗ[F] (Fin s -> F)`,
  `A : (Fin n -> F) →ₗ[F] (Fin k -> F)`:
  `(univ.filter fun r => V r = c ∧ A r = σ).card * Fintype.card F ^ d ≤ (univ.filter fun r => V r = c).card`
  with `d = finrank (range (V.prod A)) - finrank (range V)`. Proof: a nonempty fiber of a linear map is a
  coset of its kernel; `LinearMap.finrank_range_add_finrank_ker`; `Module.card_eq_pow_finrank`.
- L2: `ker V ≤ ker A → ∃ Λ, A = Λ ∘ₗ V` (factorisation through a quotient / `LinearMap.exists_extend`-style
  argument over a field).
- L5: coins `Ω × (Rows -> Dig) × (J_H -> Dig)` with `Ω` a finite type of prover randomness,
  `z : Ω -> Z`, `X : Ω -> J -> Rows`; hypotheses as counting inequalities
  `∀ z0 σ i, #{ω | z ω = z0 ∧ X ω i = σ} * 2^k ≤ #{ω | z ω = z0}`; conclusion
  `|#accept_real - #accept_ideal| * 2^k ≤ ((q + |J_S|) * |J_H| + pairs) * #coins`-style bound.
  Steps: (i) `swap` is an involution when hidden rows are distinct; (ii) `run` on real coins equals `run` on
  swapped ideal coins unless a query hits (induction on the query tree); (iii) count hits query by query using
  that the t-th ideal query is a function of `(z ω, u, H)`.
- L8: for `M : Matrix (Fin r) (Fin r) (MvPolynomial ι F)` with row total degrees `deg i`,
  `(det M).totalDegree ≤ Σ i, deg i` (Leibniz expansion, `totalDegree_finset_sum_le`,
  `totalDegree_finset_prod_le`), then Mathlib's Schwartz-Zippel for the vanishing probability.

Out of scope for formalisation, with reasons.
- The concrete rank facts C1 (1,164 x 2,048 eliminations over GF(2^128) and two full encodings per transcript):
  computational; `native_decide` on this scale is neither practical nor trustworthy.
- The Hinoki-specific functional matrix V (novel basis, folds, interleaved DEEP weights, mixer): would require
  porting `prove_or_verify`; the fidelity check lives in the Rust harness.
- The full Fiat-Shamir compilation (L7) for the concrete transcript schedule, grinding included: formalise at
  most an abstract one-commitment-then-challenge version.
- The PRG hop, the independence of BLAKE2s personalisations, eps_int (A4) and beta (A5): these enter Lean as
  explicit hypotheses of the main theorem, never as proved facts.

## 8. Unresolved

1. **beta.** No bound on Pr[some unopened row is class B] over (pad selection, positions, challenges).
   Schwartz-Zippel handles challenges given the combinatorial data; positions cannot be Schwartz-Zippel
   variables (row degree up to 2,047 against a 2^17 domain). The removed W375 Lean development hit the same
   obstacle for the salted rank statement.
2. **eps_int.** Clear-view ZK with the compact mask, open even with salts.
3. Real Recovery `data_words` and the real device key-switch geometry (the two agents ran `4-7~12-11` at
   different packed_log values with opposite level-1 outcomes).
4. Pair ranks were certified only >= 1; cross-tree pairs for equal-lane profiles (wide profile, 16/16 lanes)
   were never tested.
5. No positive control for the class-B classifier; no q = 0 mode in the real-code harnesses.
6. The multi-proof theorem is a sketch.
7. lowmem/device prover paths unaudited; stuck-RNG device mode is outside every statement (and equally fatal
   with salts).
8. The per-node equality event Eq* (section 5.3) rests on my paper adjudication between two reviewers.
9. Nothing is machine-checked; the Lean library is still an import stub and Mathlib was still compiling.
10. Why salts were introduced and what the "fixed-challenge rank experiments" of `docs/protocol.md` computed
    cannot be recovered from this shallow clone.

## 9. Recommendations (none applied; no repo source or doc was changed)

1. Do not remove salts on the strength of the current evidence alone if a *proved* ZK statement is the goal:
   removal saves 2,080 of 62,894 proof bytes (3.3%) and about 31% of tree hashing (derived, not measured), and
   buys one more unproved hypothesis (beta) on top of the already open eps_int.
2. If salts are removed anyway:
   - hash (tree level, row index), and ideally a per-proof public tag such as the mixer seed, into the leaf,
     under a new personalisation. This removes the union factor, the distinctness condition, and the
     cross-proof terms, and makes L5 literally Zook Lemma B.2. Whether BLAKE2s parameter-block fields can carry
     this at no extra compression was not validated against the SIMD hashing code.
   - add an explicit rank margin to `Policy::new` (for example `view_count + 2 * lanes <= PAD_WORDS`) instead
     of the bare count.
   - ship the rank harness as a per-profile test, run with the real `data_words`, with a q = 0 mode and a
     class-B positive control; restrict it to the <= 746 sibling nodes to get many more samples.
3. Intermediate option: keep salts on the level-1 tree only. That tree is the tight one (no fresh randomness,
   lanes - 1 free dimensions, entirely class S for small data); level 0 holds two thirds of the leaves and 37
   of the 65 salts.
4. To make the claim provable rather than conjectural (Zook Appendix B route): give each lane of each committed
   oracle dedicated, non-reused random low coefficients numbering at least queries + 1 (level 1: >= 29 per
   lane, 232 fresh words), which turns the row condition into L10.
5. Document that small-data profiles have a publicly recomputable level-1 tree, and that every statement
   assumes a healthy per-proof RNG.
