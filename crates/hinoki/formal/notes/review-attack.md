# review-attack: adversarial review of the four attempts (ROM simulator, linear algebra, red team, rank experiment)

Lens: look for counterexamples the hypotheses fail to exclude, and for hypotheses that are false for the real
implementation. Code read directly at HEAD (paths relative to `/home/user/common/crates/hinoki/src`). Nothing in the
repo was modified. Experiments of this review: a patched copy of the linear-algebra agent's C model
(`/tmp/claude-0/s/819529963963/scratchpad/review-attack/rank2.c`, `rank3.c`; outputs `struct.txt`, `full6.txt`,
`full7.txt` in the same directory). That model is structure-faithful but not bit-exact (local PRNG), as its author says.

Status words: **REFUTED** = I have a counterexample; **CONFIRMED** = checked by me against code or by computation;
**NOT ESTABLISHED** = no error found but the claim is not proved.

## 0. Verdict

* Overall conclusion of the four attempts stands: "unsalted Hinoki is ZK" is **not proved**; what exists is a
  conditional reduction plus per-instance numerical evidence. I could not break the Recovery profile either.
* I found **one false lemma statement** (ROM attempt, Lemma 1 / Condition (Xc): the equality event is too narrow;
  explicit counterexample below, cheap repair), **one false "proved, exhaustive" claim** (linear-algebra attempt,
  aliasing lemma 3.5: cross-tree dependencies are a whole family, not 16 pairs; verified by computation), and
  **one quantitative overstatement that follows from it** (the 2^-90.6 figure is conditional on the position sets;
  unconditionally, zero-entropy unopened level-1 leaves occur with probability about 2^-80 in Recovery by position
  clustering alone; they are class S, so this is a simulator/beta bookkeeping issue, not an attack).
* Several modelling hypotheses of Theorem A are not literally true of the code (mixer XOF is a transcript-oracle
  call made before the root; several transcripts, not one) but are repairable.
* A useful positive reformulation (proved here, section 4): the unsalted row condition is implied by
  "the salted fixed-challenge leak-freeness condition still holds after adding any one extra opened row".

## 1. ROM attempt (attempt-rom-simulator.md)

### 1.1 Lemma 1 is false as stated: REFUTED (repairable)

Condition (Xc) only forbids `X_i = X_{j*(v)}` for leaves `i` sitting at the same relative offset inside a node `a`
of the **same height** as `v` with `a in Cov u Path`. The proof then claims
`Pr_G1[Hit] <= Pr_G2[Hit] + Delta(G1,G2)` with `Delta <= delta + N^2/2^(lambda+1)` "jointly with (z, X)".

Counterexample (satisfies X0, Xa, Xb, Xc with beta = delta = 0, gamma = 2*2^-k):
* `v` = a leaf-level sibling node (height 0), row `X_v` with min-entropy k given z.
* `v'` = a height-1 sibling node with leaves `i1, i2`; `X_{i1} = X_v` always (perfectly correlated), `X_{i2}` a
  public function of z. `j*(v') = i1`, so v' is "hid". No node of height 0 in Cov u Path other than v holds the
  row, and no height-1 node has an equal leaf at the same offset, so Eq never happens.
* Distinguisher: read `g_v` from the proof, query `h2 = H_L(X_{i2})` (known row), query `H_N(g_v || h2)`, compare
  with `g_{v'}`. Real: equal with probability 1 (`H_L(X_{i1}) = H_L(X_v) = g_v`). Ideal: both uniform, equal with
  probability 2^-256. Advantage ~1 with two queries, neither of them at a designated leaf.

Where the proof breaks: in G1 the chain point of v' is `(g_v || h2)` and `g_v` is visible, so `Hit_N` has
probability 1 in G1 while it is negligible in G2; the views of G1 and G2 are identically distributed, so the step
"Pr_G1[Hit] <= Pr_G2[Hit] + Delta" is invalid (Hit is not a function of the distinguisher's view) and the claimed
joint bound on Delta does not hold. The sentence "Hit_N without Hit_L <= Q_N m h / 2^lambda because chain digests
are virtual uniform values independent of D's view" is exactly what fails: a chain digest can equal a *visible*
digest of a node of different height.

Repair: replace Eq by "some designated row `X_{j*(v)}` equals the row of **any other leaf** `i` (any position, any
height of covering node, any tree with the same row length, any proof in the multi-proof game) whose leaf digest is
visible or lies under a hid node; opened and pub rows are already covered by Hit_L". With pair-rank >= 1 on the
kernel (what the experiments test: all unopened rows of a tree pairwise distinct on a kernel sample) the term is
`delta' <= m * n * 2^-k2`, n = number of leaves. For Recovery with k2 = 128: 746 * 2^17.6 * 2^-128 ~ 2^-101, not the
2^-112 of the note's section 9; for T proofs the cross-proof term is ~ T^2 * 2^-101 (T = 2^20: 2^-61) if only
pair-rank 1 is assumed. With the measured ranks (7 and 16 per row) all of this is far below 2^-128; the point is that
the hypothesis list of the lemma was wrong, and that the "only O(m * 2 max|I|) relevant pairs" economy in section 9
is not available: the pairwise condition must cover every (designated leaf, any unopened leaf) pair.
Consequence for Theorems A, C, M: they inherit the repaired (Xc); their shape is unchanged.

Also not covered by any experiment: cross-tree equal rows when both trees have the same lane count (wide profile
`Policy::new(16,[6,7],18,4,..)`: 16 lanes at both levels, same leaf personalization, `commitment.rs:451-456`,
`hash_row` at `commitment.rs:613-622` has no length/level/position input). Distinctness was only tested within a tree.

### 1.2 Assumption FS versus the code: partly false as stated, repairable (NOT ESTABLISHED as written)

* (FS-i) "tree-1 rows depend only on (x, w, coins)": false literally. The rows depend on the mixer stream
  `suite::expand(domain("Halo2 BEEP compact mixer v1") || mixer_seed)` (`pcs/beep/compact_mask.rs:53-57`), which is
  the same BLAKE2s personalization `HinokiS1` as the transcripts (`suite.rs:20-35`), i.e. an H_T query made
  **before** the root exists and on an input that does not determine rt_1, contradicting (FS-iii) too. Repair: treat
  the mixer stream as a separate oracle evaluated at a fresh 256-bit prover-chosen point (extra term Q/2^256), let
  S_int have oracle access to it (no programming needed), and state the Schwartz-Zippel independence of the scales
  from everything else explicitly.
* "ONE running BLAKE2s state": the proof uses at least four transcripts, each seeded with the root: the main one
  (`proof/prover.rs:80`), the binding-point transcript (`pcs/beep/mod.rs:259-263`), two `exchange` transcripts
  (`pcs/mod.rs:330-347`, `:357`, `:370`) and the BEEP transcript continuing the second exchange
  (`pcs/beep/mod.rs:792-796`). All absorb R0 before any squeeze (CONFIRMED at these call sites), so (FS-iii) holds
  in substance; the note's description is inaccurate, not fatal.
* Order facts CONFIRMED: R0 and the binding values are produced before the first circuit challenge
  (`proof/prover.rs:75-82`); R1 is absorbed before the level-1 pin points and before the level-0 query positions
  (`pcs/beep/mod.rs:907-938`); sibling digests and salts are absorbed (`:949-955`); positions are
  `field().bits() & (positions-1)` drawn until distinct (`:715-721`); first-valid nonce (`transcript/mod.rs:98-131`).
* The first-fold challenge x = 0 makes `prove` return `None` (`pcs/beep/mod.rs:867-869`). Witness-independent
  abort of probability 2^-128; D_int must be defined conditional on x != 0 (the LA note does this, the ROM note
  does not mention it). Harmless.

### 1.3 Proposition N: imprecise (minor)

"advantage >= p - Pr[S queried H_L at g] - 2^-lambda with ONE query" ignores that a simulator in a programmable ROM
may also *program* H_L. Against a non-adaptive (explicitly programmable, BCS-style) simulator the statement holds
with "queried or programmed"; against a simulator that answers the distinguisher's queries online, a single-query
distinguisher is defeated by answering the first well-formed leaf query with the sibling digest, so the
distinguisher must hide the target among decoys. The conclusion (the middle case is a real distinguisher) stands.

### 1.4 Everything else in that note: NOT ESTABLISHED (no further error found)

Theorem A/C/M are paper sketches, not machine-checked; Theorem M is admittedly sketch-level. `eps_int` (clear-view
ZK with the compact mask) and Condition X are hypotheses, both open. The node-level refinement ("one entropic leaf
per sibling node suffices") survives after the repair of 1.1.

## 2. Linear-algebra attempt (attempt-linear-algebra.md)

### 2.1 Aliasing lemma 3.5 ("the aliases are exactly p in {0..7} -> 0 and {8..15} -> 1", "proved + exhaustive"): REFUTED as a completeness claim

The enumeration only looked for single-row aliases. The true statement: for every j, a level-0 row with
`p < 8 * 2^j` has an e-fold `sum_{i < 8*2^j} B_i(alpha_p) m1[i]` that depends only on level-1 coefficients below 2^j
per lane, hence is a public linear relation among the level-1 rows `0..2^j-1` jointly (interpolation of a
"degree < 2^j" lane polynomial at the out-of-domain point). This is an identity on the whole message space.
Computational confirmation (Recovery geometry, A = 30,100, patched model):
* `full7.txt`: level-0 positions {17..23} opened (7 positions in [16,32)) and level-1 row 3 opened: unopened
  level-1 row 2 has all 8 lanes "identically dependent on earlier rows (pads and data)" = class S, d = 0.
  The LA lemma predicts no effect for p >= 16.
* `struct.txt` posmode 2 seed 7002 (level-0 positions random in [0,128), level-1 random in [0,64)): an unopened
  level-1 row among {0,1,2} has rank 0 on 8 kernel vectors; rows 0 and 1 have 4 and 5 (the LA lemma's cases), so
  the rank-0 row is row 2 (7 level-0 positions in [16,32) = {17,18,19,21,24,26,27}, row 3 opened).
* `full6.txt`: level-0 positions {0..6} opened, **no** level-1 row near 0 opened: unopened level-1 row 0 is
  class S (all 8 lanes identically view-dependent). 7 aliased relations + the final-message relation fix all 8 lanes.
Consequences: (a) item 3.2(e) of that note (the dependency count) is incomplete; (b) class-S and reduced-d rows at
level 1 are produced by level-0 position clusters without any nearby level-1 opening; (c) section 3.5's
"d drops by one ... with 7 independent ones the level-1 leaf becomes class S" is right for row 0, but the family is
larger. All instances found are class S (identities in m), none class B.

### 2.2 The 2^-90.6 bound is conditional on the position sets; unconditional floor is higher: overstatement to fix

Honest-run probabilities for Recovery (37 distinct positions of 2^17, 28 of 2^16; hypergeometric, computed):
* P[>= 7 level-0 positions in [0,8)] = 2^-80.4: level-1 leaf 0 has zero entropy given the view (class S).
* P[>= 7 level-0 positions in [16,32)] = 2^-69.9; with level-1 row 2 or 3 opened (2 * 2^-11.2): 2^-80.1, and then
  the other row is a single-leaf sibling node whose digest is recomputable from the proof.
So "every unopened leaf is hidden" fails with probability about 2^-80 per proof, i.e. the simplest instantiation
of Condition X in the ROM note ("class == hid everywhere, failures into beta") has beta >= ~2^-80 for Recovery
(a real distinguisher: recompute the leaf from the view, hash, compare with the sibling digest). This is
benign only if the simulator computes pub nodes, which requires the rank/classification computation the ROM note
calls optional. Profiles with fewer lanes or more queries have a higher floor. The S-Z statement itself
(given a certificate for (Pi, q)) is not contradicted: these position sets have no certificate.
Partial reductions of d are common: P[some level-0 position < 8] = 0.23%, < 16: 0.45% (d = 7 -> 6 at level-1
row 0 or 1), which the LA note reports.

### 2.3 Schwartz-Zippel reduction 3.6: NOT ESTABLISHED beyond its stated hypothesis; hypotheses checked

* Independence hypotheses CONFIRMED in the ideal-XOF model: scales and pad selections come from one stream keyed
  by the mixer seed with rejection only for zero scales (`compact_mask.rs:59-78`); pads `r`, the D-side masks and
  the bitz pads are drawn from **separate** `random_seed()` calls (`compact_mask.rs:88`, `pcs/mod.rs:231`,
  `pcs/bitz/mod.rs:166-188`, `pcs/beep/mod.rs:453-491`), the mixer seed from another (`pcs/beep/mod.rs:220`).
* DEEP and pin points are plain `challenger.fields` (no domain exclusion), fold challenge 0 rejected only at the
  first fold (`pcs/beep/mod.rs:818`, `:861-869`, `:915-919`): consistent with the note.
* The removed rows are dependent with coefficients rational in the challenges (the last-fold relation divides by
  x or 1+x); a measure-zero exception, harmless.
* Weak points, all acknowledged by the author and still open: no bound on Pr[(Pi, q) has no certificate]
  (section 2.2 shows it is at least ~2^-80 through positions alone, harmlessly); q is not a S-Z variable; the
  degree bound 9.1e5 was not re-derived by me; each certificate in that note is for a PRNG-generated (Pi, q) that
  never occurs in a real transcript.

### 2.4 Lemma 1, trichotomy, counting bound, identical dependencies (b),(c),(d): no error found

The structural premise "pre-BEEP messages never read r" is CONFIRMED at the call-site level: the masked message
`CommittedWitness.message` is used only by `binding` (`pcs/mod.rs:281`) and by `beep::prove` (`pcs/mod.rs:394`);
`bitz::reduce`, `masked_binary_claim`, `ring_switch::reduce_masked`, `masked_pallas::prove`, `bits.prove` receive
`witness`, `padded` and `binary_masks` only (`pcs/mod.rs:357-386`, `proof/prover.rs:84-111`). Conditioning on all
of D is the worst case (D keeps residual entropy given (w, transcript), e.g. GKR triple operands: two revealed
combinations d, e for four masks). Not audited: the lowmem/device paths.

## 3. Red team and rank experiment

* The three independent implementations (C model, instrumented real prover, verbatim-source harness) agree on
  rank 1126 / kernel 922 (A = 30,100), 1130 / 918 (A = 30,720), d = 16 / 7. I reproduced seed 100 of the C model
  (identical output) and ran 10 structured-position instances: sibling pairs (p, p^1) at both levels (2 runs),
  an aligned block of 32 level-0 rows plus 28 of an aligned block of 32 level-1 rows at high positions (2 runs),
  clustered low positions (4 runs), {0..36}/{0..27} (2 runs). Level 0: d >= 2 for all 131,035 unopened rows in all
  10. Level 1: d = 7 except in the low-cluster runs (ranks 0, 3, 4, 5 at rows below 32; rows 28..31 rank 0 in the
  {0..27} run as the red team found). No unexpected degeneracy at high positions; no class-B row.
* Red-team condition 6 (pairwise distinctness of any two H rows, or an H row and a known row) is the right
  generality; the ROM note's (Xc) is narrower and wrong (1.1). Missing from the red-team list: cross-tree pairs for
  equal lane counts, and cross-proof pairs for the T-proof statement.
* Red-team section 5 ("a regime where salted survives and unsalted is broken") stays hypothetical: in the rank
  experiment's margin run the cliff (kernel 0) coincides with a clear-view leak (data column pivot), i.e. salted
  fails there too. A view of rank exactly 2,048 with no further row is needed for the separation; it was not exhibited.
* Profile coverage is inconsistent between agents: the red team ran `4-7~12-11` at packed_log 12 (all level-1
  leaves class S), the rank experiment at packed_log 15 "guessed" (level-1 d = 7). The real device key-switch
  geometry and the real Recovery `data_words` are not in this repo; no claim about those profiles is established.
* Sample sizes: 20 + 17 + 16 instances from the attempts plus 13 of mine (1 reproduction, 10 structured-position
  runs, 2 full-space probe runs; C model only), zero class-B rows. This bounds the fraction of bad (mixer,
  positions, challenge) draws at a few percent with 95% confidence, nothing more.
* The rank-experiment files live in the repo tree under `crates/hinoki/formal/experiments/rank/` (untracked;
  `git status` shows only `?? crates/hinoki/formal/`). No tracked file changed.

## 4. A reformulation that I can prove (small, but it pins down "same kind of statement")

Let P be the pad-free functionals on the message space U (P = {ext(u)}), V the clear-view functionals, and suppose
`span(V) ∩ P = span(claim row)` (fixed-challenge leak-freeness of the salted clear view, the condition the experiments
call "data column is not a pivot"). For an unopened row x with lane functionals R_x:
if `span(V ∪ R_x) ∩ P = span(claim row)` then x is not class B.
Proof: if some lane f of x has fG in rowspace(VG) then f = Lambda V + psi with psi in P, so
psi in span(V ∪ R_x) ∩ P, hence psi in span(V) and f in span(V): that lane is view-computable. So either all lanes
are view-computable (S) or some lane is outside rowspace(VG) (H). QED.
So condition (*) for a transcript is implied by: the salted leak-freeness condition holds for the view extended by
any single extra opened row (38 / 29 queries). This is the Hinoki analogue of Zook's "t + 1 seed coordinates"
(Lemma B.1), it explains the rank experiment's margin table (56 extra level-0 rows or 131 extra level-1 rows are
tolerated in the sampled instance), and it means any future proof of the salted rank statement that is uniform in the
opened set (or loses a union factor 2^17.6 over the extra row) yields the unsalted row condition for free. It does
not remove the need for that proof, and it does not cover the equality condition of 1.1.

No structured source of class B was found: every degenerate case observed comes from identities in m (pure
interpolation / zero-block / final-message relations), which are class S by construction. Class B needs a relation
valid on the pad image but not on U, i.e. a coincidence created by the mixer scales; heuristically probability
~2^-128-scale per row for non-degenerate position sets. Heuristic, not proved.

## 5. Hypotheses checked against the implementation (summary)

| Hypothesis used by the attempts | Status |
|---|---|
| Leaf hash has no position/level/length; trees share leaf personalization; node hash separate | CONFIRMED (`pcs/commitment.rs:446-456`, `:603-622`) |
| Pads r independent of D-side randomness and of the mixer seed | CONFIRMED for stock path (separate OS seeds); device path: seeds = keyed BLAKE2s(seed_key(advice, instance, inputs); draw index, device random) (`lowmem/mod.rs:141-158`, `:575-590`), deterministic in the witness if the device RNG repeats; equally fatal with salts |
| Only `binding` and `beep::prove` read the masked message | CONFIRMED at call sites (not for lowmem/device paths) |
| R0 absorbed before every challenge | CONFIRMED (four transcripts, each seeded with the root) |
| Prover oracle calls only through root-determined transcript inputs | FALSE literally (mixer XOF, same personalization, before the root); repairable |
| Honest prover has no witness-dependent abort in BEEP | CONFIRMED for `prove_or_verify` (only x = 0 and RNG failure) |
| `Policy::new` enforces only `view_count <= 2048` | CONFIRMED (`pcs/beep/mod.rs:128-135`) |
| view_count formula | CONFIRMED by reading (`pcs/beep/mod.rs:143-163`); numbers 1136, 37, 28 not re-run by me |
| Level-1 commitment has no fresh masking | CONFIRMED (`pcs/beep/mod.rs:907-911`) |
| Aliasing between trees limited to 16 position pairs | REFUTED (section 2.1) |
| Lemma 1 of the ROM note under (Xc) as written | REFUTED (section 1.1) |

## 6. What a correct theorem statement must now say

1. ROM lemma with the repaired equality condition: every designated hidden row differs, with probability
   >= 1 - 2^-k2 given (z, w), from every other unopened row of every tree with the same row length (and of every
   other proof in the multi-proof game). Cheapest way to delete the condition: hash (level, index) into the leaf.
2. The simulator must compute pub (class-S) sibling nodes, or else carry beta >= ~2^-80 (Recovery) from position
   clustering; small-data profiles have entire class-S level-1 trees, so "all hid" is not an option there anyway.
3. Condition (*) / Condition X remains a hypothesis: no bound on Pr[class B]. Section 4 reduces it to the salted
   leak-freeness condition at queries + 1.
4. eps_int (salted clear-view ZK with the compact mask) remains open (docs/protocol.md section 10).
5. Model: query-bounded, three BLAKE2s personalizations as independent oracles, mixer XOF as a fourth, PRG pads.
6. Per profile and per data_words; real Recovery data_words and the device profile geometry are unknown here.
