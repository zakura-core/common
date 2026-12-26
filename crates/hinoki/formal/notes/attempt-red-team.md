# Red team: breaking zero knowledge of unsalted Hinoki (leaf = H(row))

Scope: `crates/hinoki` at the checked-out HEAD, variant "leaf = BLAKE2s(row) with no salt, everything else unchanged",
for both Merkle trees (witness oracle R0, folded oracle R1). Nothing in `/home/user/common` was modified or committed.

## 0. Bottom line

* **No practical attack found on the Recovery profile** (`beep-mask-pallas-compact:6-8~14-10`, packed_log 15) or on
  the other profiles tried. In every executed transcript every unopened leaf of both trees is either
  (H) hidden with at least 384 bits (Recovery: 896 bits at level 1, 2,048 bits at level 0) of min-entropy
  conditioned on (clear view, full data vector D), or (S) computable from the proof alone. The dangerous middle
  class (B) "determined by (view, D) but not by the view" was observed **zero** times.
* The owner's intuition is **not literally true in general**: in small-data profiles the *entire* level-1 tree is
  class (S) (every unopened level-1 leaf is computable by anyone from the proof). This is benign for ZK (a
  simulator can compute those leaves as well) and it is true with salts too, but a proof that says "unopened
  leaves are unpredictable" is false there. The correct statement is the trichotomy H / S / B with B excluded.
* What I could **not** do: bound the probability of class B over mixer seed, challenges and positions. The
  experiments show the generic rank is as good as it can be; they say nothing about events of probability 2^-40.
  That remains a proof obligation (section 6).
* Unsalted ZK is strictly conditional on something salted ZK does not need: a per-row rank condition. Section 5
  gives a concrete regime (pad budget exhausted) where salted hiding of the clear view would survive and the
  unsalted variant is completely broken. `Policy::new` does not allow that regime today, but only by an
  accident of three structural dependencies, not by design (section 4.6).

## 1. Method (what was actually executed)

Scratch copy of the repo (tar copy, no `.git`): `/tmp/claude-0/s/819529963963/scratchpad/redteam/repo`.
Instrumentation diff against the real sources: `/tmp/claude-0/s/819529963963/scratchpad/redteam/instrumentation.patch`
(test-only recorder in `src/pcs/beep/mod.rs`, new `src/pcs/beep/redteam.rs`, `encode_all` helper and two
visibility changes). Raw logs: `/tmp/claude-0/s/819529963963/scratchpad/redteam/all_runs.log`
(plus `batch0.log`, `batch1.log`, `batch2.log`, `batch.log`). Run with
`RT_SPEC="log,rate0,rate1,fold,data_words,slack0,slack1,16" cargo test --release --lib redteam::spec -- --nocapture`
inside the copy (about 4 minutes per Recovery-size transcript).

Per transcript the harness does the following, using the **real prover** (`prove`, real Fiat-Shamir, real grinding,
salted commit) on a random data vector D, random claim weights q, target = <q,D>, and the real compact mask:

1. Records, at the exact places where `prove_or_verify` (beep/mod.rs:769-1005) writes a message-dependent field,
   the linear functional on the *current* (folded) message, and pulls it back through the recorded fold
   challenges to a weight vector on the 2^packed_log-word masked message m. Recorded: 2 header pins,
   DEEP pairs, 2 fold-polynomial coefficients per fold, level-1 pins, final message words, opened rows
   (level 1 without the omitted lane). Count asserted equal to `Policy::view_count()`.
2. **Self-check**: asserts `<functional_k, m> == revealed value_k` for all k (1,136 for Recovery). Proof verified.
   Label counts for Recovery: header_pin 2, deep 74, foldpoly 14, pin1 2, row0 592, final 256, row1 196.
3. Restricts every functional to the 2,048 pads through the mixer (`Layout::visit`), Gauss-Jordan over
   GF(2^128) with a tracking identity: rank, left kernel (pad-free combinations of view symbols), right kernel.
4. For each pad-free combination: its data part is compared with the claim weights q.
5. **Full-space kernel check**: random data change d with <q,d>=0; asserts there are pads k with
   view(G k + iota(d)) = 0 (i.e. no pad-free view combination depends on data orthogonal to the claim).
6. 16 random pad-kernel vectors k_i; difference messages G k_i (data 0) are encoded completely at level 0,
   folded with the real challenges, encoded completely at level 1. For every unopened row p,
   rho(p) = rank of the 16 x lanes matrix of row values = min(16, dim of the row's distribution given (view, D)).
7. Rows with rho = 0 are classified with the full-space direction from step 5:
   zero there => (S) view-computable; nonzero => (B) data-dependent but pad-determined = the dangerous class.
8. Distinctness: counts unopened rows whose values coincide on kernel direction 1 (difference determined by (view, D)).

Limitations: D is random words, not a real Recovery witness (all rank statements are D-independent because rows
and views are affine in D with pad parts not depending on D). The pre-BEEP layer is not exercised; by the earlier
code reading it depends on the pads only through Fiat-Shamir. 16 kernel vectors make rho exact up to 16.
(B) vs (S) uses one random data direction (one-sided error 2^-128).

## 2. Results

| Spec (log, rates, fold, data_words, slacks) | view_count | rank on pads | residual pad dim R | level-0 rho (all unopened rows) | level-1 rho (all unopened rows) | S rows | B rows |
|---|---:|---:|---:|---|---|---:|---:|
| 15, 6-8, 3, 30,100, ~14-10 (Recovery stand-in), 3 independent transcripts | 1136 | 1126 | 922 | 16 for all 131,035 | 7 for all 65,508 (7 = maximum, lanes-1) | 0 | 0 |
| 15, 6-8, 3, 30,720 (maximum data, no zero block) | 1136 | 1130 | 918 | 16 | 7 | 0 | 0 |
| 15, 6-8, 3, 6,000 | 1136 | 937 | 1111 | 16 | 7 | 0 | 0 |
| 15, 6-8, 3, 3,600 | 1136 | 919 | 1129 | 16 | 7 | 0 | 0 |
| 15, 6-8, 3, 3,100 | 1136 | 915 | 1133 | 16 | 7 | 0 | 0 |
| 15, 6-8, 3, 2,900 | 1136 | 912 | 1136 | 16 | **3** for all 65,508 | 0 | 0 |
| 15, 6-8, 3, 2,800 | 1136 | 907 | 1141 | 15 | **0** for all 65,508 | 65,508 | 0 |
| 15, 6-8, 3, 2,600 / 1,500 / 300 | 1136 | 899 / 827 / 755 | 1149 / 1221 / 1293 | 15 | 0 | 65,508 | 0 |
| 12, 4-7, 3, 1,800, ~12-11 (key-switch-like small profile) | 1224 | 1117 | 931 | 15 for all 4,041 | **0** for all 4,064 | 4,064 | 0 |
| 16, 6-7, 4, 33,427 (the 1,496-view profile of mod.rs:1150) | 1496 | 1373 | 675 | 16 for all 262,105 | 15 for all 32,734 (16 lanes) | 0 | 0 |
| 16, 4-5, 4, 60,000 | 1962 | 1943 | 105 | 16 | 15 | 0 | 0 |
| 17, 5-5, 4, 128,000 (tightest policy `Policy::new` accepts, view_count 2046) | 2046 | 2036 | **12** | 12 for all 262,098 | 12 for all 16,338 | 0 | 0 |
| Recovery stand-in, level-1 positions forced to {0..27} | 1136 | 1126 | 922 | 15 for 256 rows, 16 otherwise | 0 for rows 28..31, 7 otherwise | 4 | 0 |
| Recovery stand-in, level-0 positions forced to {0..36} | 1136 | 1122 | 926 | 16 | 0 for rows 0..3, 7 otherwise | 4 | 0 |

In every run: self-check passed, the full-space kernel check passed (17 completed runs with that check, no
panic), and the number of hidden unopened row pairs with a (view,D)-determined difference was 0 (the only
"duplicates" reported are class-S rows, which are all zero on a kernel direction by definition).

### 2.1 Structure of the view found by the experiments

* The view's rank on the pads is **not** view_count. Dependencies (all harmless), verified by label and count:
  * 1 combination whose data part is proportional to the claim weights q and whose value is lambda*target
    (the final check `dot(weights, final) == claim`, beep/mod.rs:896). This is the only pad-free combination
    with a nonzero data part.
  * `fold_samples` of the last fold (5 for Recovery): the last fold's DEEP pair (e0,e1) satisfies
    interpolate(e0,e1,x) = <B(z), final message>, and the final message is sent in the clear.
  * one per public-zero final word: final words i with 2048 <= 128 i < first_block are literally 0
    (4 for data_words 30,100; 0 for 30,720; 219 for 2,600).
  So for Recovery R = 2048 - 1126 = 922 (30,100) or 918 (30,720), not 912.
* For Recovery, a level-1 leaf has exactly 7 free F-dimensions (the 8th is fixed by the public final message),
  a level-0 leaf all 16. Min-entropy given (clear view, D): 896 bits and 2,048 bits. (Information-theoretic
  in the pads; the pads themselves are a BLAKE2Xs expansion of a 256-bit seed, see 4.3.)

### 2.2 Systematic structure of small positions (confirmed by the forced-position runs)

`NovelBasis`: B_i(alpha_p) = 0 whenever i has a bit j with 2^j > p (S_j vanishes on span(1..2^(j-1))).
So rows p < 2^j depend only on coefficients i < 2^j of each lane, by an invertible map. Consequences:

* Level-0 rows p < 128 are functions of the pads only (coefficients 0..127 of each lane = message[0..2048]).
  Row 0 is pads[0..16] verbatim, i.e. the first 256 bytes of the pad PRG stream.
* Level-1 rows p' < 16 depend only on m1[0..128] (pad combinations).
* Opening all rows of a block [0, 2^j) reveals all coefficients < 2^j. With the public-zero block this makes
  nearby unopened rows view-computable: forcing level-1 positions {0..27} made rows 28..31 class S
  (coefficients 16..19 are public zeros, so 28 rows determine the 28 unknown coefficients below 32);
  forcing level-0 positions {0..36} made level-1 rows 0..3 class S (message[0..512] becomes known).
  Under honest Fiat-Shamir these position sets have negligible probability (they need about 2^j specific
  positions out of 2^16 or 2^17), but they prove that class-S rows are a real phenomenon that a simulator or
  a probability bound must cover, and they are the natural place to look for class B.

### 2.3 Small-data regime: the level-1 tree has no hidden leaves at all

m1 (the level-1 message, 2^(packed_log-4) words) has 128 pad-only words plus 8 words per occupied 128-word
block (blocks B = (words - first_block)/128). The view contains about 300 independent functionals of m1
(196 row words, the nonzero final words, 37 level-0 row folds, pins, DEEP values). When 128 + 8B is below
that, m1 is completely determined by the proof. Measured: at packed_log 15, data_words <= 2,800 (B <= 22)
gives rho = 0 for **all** level-1 rows, 2,900 (B = 23) gives rho = 3, 3,100 gives 7. The log-12 profile
(4,096 words, 32 level-1 queries against 32 coefficients per lane) is entirely in this regime.
All of these rows were classified S (computable from the proof without the witness), none B.
In the same regime level-0 rho drops from 16 to 15 because the fold of every level-0 row is then known.

This is not an attack: the same information is public in the salted protocol (only the leaf digests of
the level-1 tree change from "random-looking" to "recomputable"). But:
(i) any theorem must not claim min-entropy for those leaves;
(ii) the simulator for the unsalted variant must compute class-S leaves from the simulated clear view;
(iii) the transition window (level-1 residual 1..6 dimensions, here rho = 3 at data_words 2,900) is where
per-leaf entropy is smallest; a profile could land on residual 1, giving exactly 128 bits per leaf and a
17-bit union loss with the position-free hash.

## 3. Attack candidates and verdicts

| # | Candidate | Concrete procedure | Verdict |
|---|---|---|---|
| 1 | Unopened leaf determined by (view, witness): test a witness guess | Guess w, derive D (pads in D are pinned by the pre-BEEP transcript), solve the 1,136 linear view equations for the pads, recompute a sibling leaf, compare with the digest in the proof. Cost: one 1136x2048 elimination + one hash per guess. | **Fails on all tested transcripts**: the system leaves 918-922 free pad dimensions and every unopened row has rho >= 7 (level 1) / 16 (level 0). Works iff some row is class B. Not excluded by proof. |
| 2 | Pad-free rows / lanes / cosets (mask scale cancels) | Look for a row functional with zero pad part. | None. Scales are nonzero (compact_mask.rs:69-76); rows p<128 at level 0 and p'<16 at level 1 are the opposite extreme (pads only). A pad-free row would show as rho=0/B; none seen. |
| 3 | Public zero words / filler words | message[2048..first_block] = 0; filler words carry scale*pad only. | Creates view dependencies (zero final words) and class-S rows under forced positions; no data leak. Verified S, not B. |
| 4 | Small late-level oracle nearly determined | Level 1: 8 lanes, 1 fixed by the final message; small profiles. | Recovery: 7 free dims per leaf. Small-data profiles: whole tree determined by the proof, class S (2.3). Benign but must be handled. |
| 5 | Leaves equal across proofs of the same witness | Compare digests between proofs. | Pads are fresh per proof: `CommittedWitness::new` (pcs/mod.rs:251-267) is called once per proof (proof/prover.rs:75), `prepare_message` draws a new seed (beep/mod.rs:219-222). Equal only if the RNG repeats, in which case salts repeat too (same `random_seed`, beep/mod.rs:453-476). No difference between variants. |
| 6 | Equal rows inside one tree (position-free hash) | Look for equal sibling digests. | 0 determined differences among hidden rows in all runs. Equal class-S rows are computable anyway. Needs a pairwise condition in the proof, or hash (level, index) into the leaf. |
| 7 | Sibling digests of unopened leaves / internal nodes | Each revealed leaf digest is a test oracle for one row; an internal digest needs both children. | Covered by rho; success per random-oracle query <= (#leaves) * 2^(-128 rho_min) with the position-free hash. Recovery: 196,608 * 2^-896. |
| 8 | Low-memory path `commit_salted_roots` | Different leaves? | Same tree (commitment.rs:121-125, 178-202; test `salted_streaming_matches_materialized_rows_and_leaves`). No separate leak; not audited line by line beyond that. |
| 9 | Deterministic or weak seeds | Device mode: seed = BLAKE2s keyed by `seed_key(advice, instance, inputs)` over (draw index, device random) (lowmem/mod.rs:142-160, 579). | With a stuck/known RNG both variants are deterministic functions of the witness and both fail identically (a witness guess reproduces the whole proof). Salts give no extra protection because they come from the same generator. |
| 10 | Pad seed has only 256 bits | Enumerate the pad seed (2^256), check against an opened row, then every leaf and 1,126 linear functions of D are known. | Works against salted and unsalted alike (once the pads are known the clear view already leaks D). So neither variant is statistically ZK; the unsalted error term T/2^256 for seed guessing equals the salted one for salt-seed guessing. |
| 11 | Query-unbounded distinguisher | Revealed sibling digests exceed the residual pad entropy. | True, but see 10: the salted variant is only computational as well. |
| 12 | Budget: 2,048 pads vs symbols revealed | If the view had rank 2,048 on the pads, all pads and so all leaves are determined by (view, D): every sibling digest is a witness test. | Not reachable today: over 9,148 accepted policies (query_work 18) the maximum view_count is 2,046 and the structural dependencies keep R >= 12 there (measured: rho = 12 everywhere). But `Policy::new` (beep/mod.rs:131-134) only checks `view_count() <= PAD_WORDS`; nothing enforces a margin. See section 5. |
| 13 | Fold challenge making a row pad-free | x = 0 at the first fold is rejected (beep/mod.rs:851-853); other degenerate challenges have probability about 2^-128 each. | No attack; must appear as a probability term. |
| 14 | Cross-tree / leaf-vs-node confusion without salt | Leaf preimages are lanes*16 bytes (256 at level 0; 128 at level 1 for Recovery, 256 when the second fold is 4), nodes are 64 bytes under personalization `HinokiN1`. | Leaves and nodes cannot be confused. The two trees share the leaf personalization, so with 16 lanes at both levels a level-0 and a level-1 row that are equal would hash equally; this is an equality-pattern item (condition 6), not an attack. |
| 15 | Grinding nonces, rejection of x=0, position resampling | Side information about hidden rows? | All are functions of the public transcript. No leak; the simulator must reproduce them (program Fiat-Shamir). |

## 4. Details behind the verdicts

### 4.1 Why the generic case is robust (degree count)
Given the view, the pads range over a coset of an R-dimensional space K (R about 920). A row is class
"rho = 0" only if all its `lanes` functionals vanish on K. If k rows beyond the opened ones vanished, K would be
a space of interleaved codewords vanishing at (queries + k) points; at level 1 that forces
R <= 7 * (252 - 28 - k) - (other constraints), so by counting alone there is room for on the order of 100 bad
level-1 rows: counting cannot exclude class B, only bound its size. The experiments show the generic number is 0.

### 4.2 What "conditioned on the entire view" has to mean
The condition must be stated relative to the **clear** (non-hash) view and D. Conditioning on the digests
themselves is circular. The proof then runs identical-until-bad in the random-oracle model: bad = the
distinguisher queries the leaf hash on a hidden row.

### 4.3 Entropy is computational
Pads = keyed BLAKE2Xs("Hinoki/S1/field-masks") of one 256-bit seed (beep/mod.rs:478-491, suite.rs:42-44).
"896 bits of min-entropy" is modulo the PRG; the real guessing bound is min(128 rho, 256) bits.

### 4.4 The view leaks nothing linear about D beyond the claim (fixed challenges)
Step 5 passed in all 17 runs: every pad-free combination of view symbols is either identically zero on the
message space or a multiple of the claim. This is evidence for the (still open) salted clear-view statement at
the BEEP layer and it is what makes the class-S simulation meaningful.

### 4.5 Position-free leaf hash
`hash_salted_leaf(row, salt)` (commitment.rs:607-611) has no position; the unsalted test hasher `hash_leaf`
(commitment.rs:603) neither. Unsalted, one oracle query tests a guess against all leaves of a tree, and
equal rows give equal digests. With rho_min >= 2 the union loss is irrelevant; with rho_min = 1 the bound is
about T * 2^-111.

### 4.6 Why R cannot be 0 today, and why that is fragile
R >= 2048 - view_count + 1 + fold_samples(last fold) + (#zero final words) because of the dependencies in 2.1.
With view_count <= 2048 this gives R >= 6. That is a side effect, not a stated invariant. Adding one more
disclosure type, raising queries, or changing PAD_WORDS can silently reach small R. Small R does not by itself
create class B (R = 12 still gave rho = 12 for every row), but it removes all slack from the argument: with
R = 1 the hidden space is a single codeword direction and any row where that codeword vanishes in all lanes
is determined by (view, D).

## 5. A regime where salted hiding survives and unsalted is broken (hypothetical, shows the condition is necessary)

Take any parameter set in which the clear view has full rank 2,048 on the pads (R = 0) while the view is still
free of data-dependent pad-free combinations other than the claim. Then for every D the clear view is uniform
on the same affine space (salted hiding of the clear view holds, with salted leaves hiding everything else),
but given (view, D) the pads are unique, so every unopened leaf of both trees is a deterministic function of
(view, D) and not of the view. Distinguisher: guess w, derive D, solve for the pads (one elimination),
recompute any revealed sibling digest (one hash), compare. Cost per guess: about 4*10^9 field multiplications.
So "unsalted ZK" is **not** implied by "salted ZK"; the extra hypothesis is exactly the per-row condition.

## 6. Conditions a proof MUST include

1. **Model.** Leaf hash as a random oracle, distinguisher limited to T oracle queries; pads pseudorandom
   (256-bit seed, BLAKE2Xs). No statistical ZK claim (candidates 10, 11).
2. **Baseline hypothesis.** ZK of the salted protocol in the ideal-leaf form: the joint clear view (pre-BEEP
   transcript and the BEEP symbols) is simulatable. Still open (docs/protocol.md section 10). The unsalted
   theorem can only be a reduction to it.
3. **Trichotomy per unopened row, both trees, relative to (clear view, D):** H (rho >= 1), S (row functional
   in the span of the view functionals on the whole message space, public zero words taken into account),
   B (neither). The theorem needs Pr[some row is B] <= beta over mixer seed, Fiat-Shamir challenges and query
   positions, per profile and data_words. Equivalent form: for every unopened row j,
   rank_pads([V; R_j]) - rank_pads(V) = rank_message([V; R_j]) - rank_message(V) whenever the left side is 0.
   This is the crux and is unproved. The experiments only show the generic value.
4. **Class S must be simulated, not assumed away.** Whole level-1 trees are class S in small-data profiles
   (2.3); isolated S rows arise from clustered low positions (2.2). The simulator computes them from the
   simulated clear view.
5. **Error term.** T * sum over H rows of 2^(-128 rho_j) (position-free hash: a guess is tested against every
   leaf of the tree), plus T/2^256 for pad-seed guessing, plus beta, plus collision terms. Requires a lower
   bound on rho_min: measured 7 / 16 for Recovery, 3 at the level-1 transition, 12 at the tightest policy.
6. **Equality pattern.** Without position binding, equal rows give equal digests. Either prove that two H rows
   (or an H row and a known row) coincide with probability <= 2^(-128) each (experiment: no determined
   differences), or add (level, index) to the leaf preimage, which also removes the factor #leaves in 5.
7. **Pad budget with margin.** R = 2048 - rank(view on pads) must be bounded below with margin for every
   profile; `view_count <= 2048` is not that condition (section 4.6, section 5). Any future extra disclosure
   must be re-checked against it. Note rank is view_count minus (1 + last-fold DEEP samples + zero final words).
8. **Fresh, witness-independent, uniformly distributed pads per commitment**, never reused across openings
   (true today: one commitment and one opening per proof). RNG failure is out of scope for both variants.
9. **Both trees and all revealed digests** (roots, leaf siblings, internal siblings) are covered; the
   level-1 tree has no fresh randomness and only lanes-1 free dimensions per leaf.
10. **Fiat-Shamir coupling and ordering.** Challenges, positions, nonces and the rejection of x = 0 depend on
    the roots. In the hybrid, digests of H rows are replaced by fresh uniform strings before challenges are
    derived. A class-S row is a function of clear symbols that are sent *after* its tree's root (for example a
    level-1 row determined by level-1 openings and the final message), so the simulator cannot build the tree
    first and learn the S rows later without programming the Fiat-Shamir oracle or fixing the whole clear view
    first (the BCS-style simulator already programs it). The proof must state this order explicitly.
11. **Discrete degeneracies.** Position clusters in [0, 2^j) and the public zero block change the class of
    nearby rows (2.2). The probability bound in 3 has to treat positions as discrete events; a
    Schwartz-Zippel argument in the field challenges alone is not enough.

## 7. Honest assessment

* I could not break the unsalted variant for the profiles in the repo. The measured margins are large
  (918-922 spare pad dimensions; every unopened leaf at full attainable rank) and the two things that would be
  real attacks (class B rows, exhausted budget) do not occur in any executed transcript.
* The claim is nevertheless **not proved**, and it is not a corollary of BCS or of "a random polynomial is
  uniform off its queries": BCS derives hiding from the salt only; BEEP and BitZ have no ZK argument; the
  Zook Appendix B argument needs dedicated per-row randomness and position-bound leaves, neither of which
  Hinoki has. What survives is a reduction with condition 3 as an explicit hypothesis plus numerical evidence.
* Cheap hardening that would make the argument much easier: hash (level, index) into the leaf; add an explicit
  rank margin to `Policy::new` (for example view_count + 2*lanes <= PAD_WORDS); optionally ship the rank test
  of section 1 as a per-profile test in the repo. Each is a protocol or code change and none was made.
