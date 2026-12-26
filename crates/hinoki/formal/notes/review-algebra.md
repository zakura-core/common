# Adversarial review, linear algebra / coding theory lens

Reviewed: attempt-linear-algebra.md (LA), attempt-rank-experiment.md (RE), attempt-red-team.md (RT),
attempt-rom-simulator.md (ROM, only where it consumes the rank condition).
Code read by me at HEAD: `src/pcs/beep/compact_mask.rs` (whole file), `src/pcs/beep/mod.rs:60-240, 400-530, 560-1010`,
`src/transcript/mod.rs:20-140`, `src/pcs/mod.rs:240-300`, plus greps over `src/` for every consumer of the masked message.
Executed by me: 3 fresh Recovery trials of the RE harness (seed 7771), log
`/tmp/claude-0/s/819529963963/scratchpad/review-algebra-run.log`. Nothing in the repo was modified.

Legend: [OK] checked and sound; [ERR] wrong or overstated; [GAP] unjustified/missing; [NEW] observation of mine
(paper argument, not machine-checked).

## 0. Verdict

I could not refute the rank condition for the Recovery geometry, and I found no error in the linear model, the
disclosure inventory, the conditional-law lemma or the experiment design. The three independent computations
(LA's C model, RT's instrumented crate, RE's verbatim-source harness) agree with each other and with my rerun:
pad-rank 1126, kernel 922, d = 16 (level 0) and d = 7 (level 1) for every unopened leaf, no class-S or class-B leaf.

What is NOT established, and what the summaries partly overstate:
* The Schwartz-Zippel bound 2^-90.6 is conditional on the combinatorial data Pi = (pad selection, Q0, Q1), and Pi is
  fresh in every proof. It is therefore not a bound on the failure probability of a proof. The only evidence about
  Pr over Pi is the sample count (about 38 Recovery-geometry transcripts in total: 20 in LA's non-bit-exact model,
  about 4 RT, 11 RE, 3 mine; 95% upper bound on the bad fraction is about 8%). No cryptographic bound exists.
* So the deliverable remains: "unsalted ZK <= salted clear-view ZK + Pr[(*) fails] + ROM terms", with Pr[(*) fails]
  a conjecture supported by generic-rank evidence.

## 1. Model fidelity: m = G r + iota(D)  [OK]

`compact_mask.rs:83-97` (`mask`): `message = random_fields(2048)`, resized with zeros to `words`; `visit` calls
`mix(pos, pad, scale)` for every `pos` in `first_block..words` (lane by lane, `step_by(final_lanes)`), and
`message[pos] = word + scale * message[pad]` with `word = data[pos - start]` or 0 below `start`. Pads are indices
< 2048 with `pad % final_lanes != lane` (`:61`), drawn by partial Fisher-Yates reset per lane (`:60-67`), so the pad map
is injective within a residue class mod 128 and never hits the lane's own residue. Scales are rejection-sampled nonzero
(`:68-75`). `first_block >= 2048` is enforced (`:51-53`), so the pad anchors are never overwritten and
`message[pad]` read inside the closure is always the raw pad. Hence G = [I; 0; S], rank 2048, exactly as modelled.
`extend_weights` (`:99-113`) gives <ext(q), G k> = 0 in characteristic 2 (each occupied position contributes
`scale*q_i*r[pad]` twice). [OK]

Independence of r and D: D = packed witness words + `mask_layout.sample()` (`pcs/mod.rs:263-265`); r comes from a
separate `random_seed()` inside `random_fields` (`beep/mod.rs:478-491`); mixer seed from a third `random_seed()`
(`beep/mod.rs:219-221`). [OK] All three are 256-bit seeds expanded by an XOF, so every entropy statement is
computational. In device/stuck-RNG mode the hypothesis fails (flagged by others, not re-audited).

## 2. Disclosure inventory  [OK, with one confirmed-by-grep strengthening]

* The masked message has exactly three consumers in the non-test, non-lowmem code: `beep::commit` (`pcs/mod.rs:267`),
  `policy.bind` (`pcs/mod.rs:281`, the 2 header binding evaluations, F-linear, `beep/mod.rs:276-283`), and
  `beep::prove` (`pcs/mod.rs:394`). No bitz/gkr/ring_switch/proof code reads it. So every pre-BEEP prover message is a
  function of (D, challenges) only. This closes the "structural reading, not audited" caveat for the standard path.
  The lowmem path (`lowmem/`, `commit_salted_roots`) was not audited by me.
* Inside `prove_or_verify` every `transcript.fields(..)`/`final_rows(..)` call is F-linear in the current folded message:
  DEEP pairs (`:835-848`), 2 fold coefficients (`:849-857`, linear in the message for fixed running weights), level-1 pin
  claims (`:913-916`), opened rows (`:936-944`), final message (`:895-896`). The wire otherwise carries only nonces,
  the level-1 root, sibling digests and salts. RE asserts that all 1164 = view_count + 28 values of a real proof are
  reproduced by its explicit functionals (experiment.rs:602-608); RT asserts the same for 1136. So V is pinned to the
  real protocol, not to a model. [OK]
* One commitment and one opening per proof (`proof/prover.rs:75`, `pcs/mod.rs:394`); no second opening of R0 that
  would double the view. [OK]
* Non-field disclosures that depend on r: roots, sibling digests, and (through Fiat-Shamir) challenges, positions and
  PoW nonces. All are hash-type; none is an algebraic function of r. [OK]

## 3. Conditional law (LA Lemma 1) and the non-F-linear disclosures  [OK, hypotheses made explicit]

Claim: for the interactive protocol with independent uniform challenges, given (D, pre-BEEP view, clear BEEP view),
r is uniform on r0 + ker(VG). Proof check: posterior(r) is proportional to prior(r) * prod_i Pr[challenge_i | past]
* 1[messages consistent]. Challenges are independent of r, so the challenge factors cancel; the consistent set is
{r : V_chi G r = c - V_chi iota(D)}, an affine coset, even though V_chi depends adaptively on earlier challenges
(each row of V is fixed by challenges drawn before the corresponding message is sent, or, for opened rows, by
positions drawn independently of r). Pre-BEEP messages are constants given (D, challenges) by section 2.
The non-F-linear disclosures (XOR-, F_p-, F_q2-masked messages, F_2-linear trace values, products c = ab, r^2)
therefore do not touch the coset argument: they involve D only. [OK]

Hidden hypotheses that should be written into the lemma:
1. r is uniform and independent of (D, mixer seed) (PRG idealisation; false in stuck-RNG device mode).
2. Challenges are independent of r. In the real protocol they are hashes of a transcript containing R0 = hash(m);
   this is exactly the step ROM Theorem A handles by resampling, and it is needed here too.
3. PoW does not bias challenges. I audited this (LA left it as an assumption): `grind` (`transcript/mod.rs:119-130`)
   hashes `digest || bits || nonce` under a separate domain (`WORK_DOMAIN`), then absorbs the nonce into the transcript
   state; the next challenge is an XOF squeeze of that state (`fill_sampling_bytes`, `:74-80`). The PoW predicate
   and the challenge are outputs of different oracle inputs, so in the ROM the challenge after a first-valid nonce is
   uniform. [OK]
4. The prover never aborts as a function of r except with probability 2^-128 (`x == 0` on the first fold, `:864-866`).

Conditioning on all of D is the worst case and averages correctly: Pr[X = s | z, w] = E[Pr[X = s | z, D] | z, w]
<= 2^-128 d_x. [OK]

## 4. Is the rank condition the right one?  [OK, with two clarifications]

d_x = rank[VG; R_xG] - rank(VG) and the H/S/B trichotomy are correct. Clarifications:
* Class B as defined (d_x = 0 and R_x not in rowspace(V) on the message space U) is conservative. The pre-BEEP view
  reveals further public F- or F_2-linear functionals of D in the clear (the sacrifice openings d, e; ring-switch
  A = r + sum delta s; trace-zero values), and psi(D) could lie in their span. That only over-counts B; it is not a
  safety error. The claim functional ext(q) is in rowspace(V) on U (final check `dot(weights, message) == claim`,
  `:896`), provided the product of the leading batching scalars gamma[0] is nonzero, so "leaf = Lambda c + lambda t"
  is correctly class S.
* [NEW] For pad-only rows (level-0 p < 128, level-1 p' < 16) class B is impossible whenever the clear view has no
  D-leak beyond the claim (LA 3.3 / RE "data-column-pivot = false"): R_x iota = 0, so psi iota = Lambda V iota is a
  pad-free view combination, hence a multiple of q. For all other rows no such implication exists (RT's
  full-pad-rank hypothetical is a correct counterexample), so (*) is genuinely additional to the salted condition.
* What ZK actually needs is weaker than (*): only the <= 746 multiproof sibling nodes matter (ROM Condition X), and a
  subtree is fine if it contains one H leaf. (*) for all leaves is sufficient, not necessary.

## 5. Is the experiment testing the stated condition?  [OK, minor gaps]

RE harness (read: experiment.rs:598-830). It (i) verifies the real proof, (ii) asserts all disclosed values equal the
recomputed functionals, (iii) builds [VG | V iota(d')] column by column by pushing unit pad vectors and one data
direction through the same `disclose` routine, (iv) row-reduces with pad columns first, (v) samples 17 pad-kernel
vectors, asserts the first leaves the view unchanged, encodes the difference message at both levels with the crate's
encoder (cross-checked against `Code::evaluate_rows`), and takes the per-row rank across samples.
* The per-row rank across T uniform kernel samples equals min(T, d_x) except with probability about 2^-128, and a
  nonzero value is an exact certificate of d_x >= 1. With T = 17 >= 16 the level-0 value d = 16 is exact. [OK]
* "leak" = data column pivot detects any pad-free view combination whose data part is not proportional to q, with
  one-sided error 2^-128 over the random d' in q-perp. A single random direction is sufficient for this. [OK]
* Distinctness is tested as "no two unopened rows agree on one kernel sample", which certifies
  rank((R_i - R_j)G | K) >= 1 for every pair. [OK]
* [GAP, minor] The S-versus-B classifier has no positive control for B: class B never occurred, and in RE's margin
  run at kernel dimension 0 leaves are labelled BAD by default without the test. RT exercised the S branch
  (65,508 S rows in small-data runs, 4 in forced-position runs) but also never the B branch.
* [GAP] D and q are random; the pre-BEEP layer is not run. For the rank statements this is immaterial (they are
  D-independent, and see 6.2 for q).
* Reproduction: my 3 fresh trials give pad-rank 1126, kernel 922, level-0 d = 16 for 131,035 leaves, level-1 d = 7
  for 65,508 leaves, 0 view-computable, 0 BAD, 0 coincident rows, in each trial.

RT's view-rank formula "rank = view_count - 1 - fold_samples(last) - Z" is [ERR, minor] stated too generally: it
fails on RT's own table in the transition/small-data regime. With Z = (first_block - 2048)/128: A = 2,900 gives
Z = 217, formula 913, measured 912; A = 2,800 gives Z = 218, formula 912, measured 907. It holds for
A in {3,100; 3,600; 6,000; 20,000; 30,000; 30,100; 30,720} (I recomputed 915, 919, 937 for the first three). The
number rho of identically dependent rows used in the Schwartz-Zippel step must therefore be determined per layout.

## 6. Schwartz-Zippel and counting steps

### 6.1 What is valid  [OK]
* Entries of VG and R_xG are polynomials in theta = (scales, pin/DEEP points, fold challenges, batching scalars):
  B_i(z) has degree i in z, folding is multilinear in the fold challenges, G is linear in the scales, the running
  weights are polynomial in everything. The header pin points are `binding_points(root, mixer_seed)`
  (`beep/mod.rs:259-263`), i.e. hash outputs, uniform in the ROM.
* Degree: I re-added LA's row degrees: 2*32,768 + 12*16,384 + 12*8,193 + 10*4,098 + 10*2,051 + 14*32,800 + 2*2,052
  + 10*(1,029+518+263) + 592 + 252*8 + 196*5 + 5 = about 9.07e5 < 2^19.8. The fold-coefficient rows are the
  largest (weights inherit degree about 32,768 from the interleaved header pins). [OK]
* Logic: the removed rows are dependent identically in theta, so rank(VG) <= rho for all theta; a nonzero
  (rho+1)-minor of [V'G; r_xG] at one theta* makes that minor a nonzero polynomial, and d_x(theta) = 0 forces it to
  vanish. Variables are independent and uniform on sets of size >= 2^128 - 1. Bound per row 2^19.8/(2^128-1), union
  over 196,543 rows gives 2^-90.6. [OK] PoW independence audited in section 3.
* Counting bounds (LA 3.4): a nonzero k in K gives a nonzero lane polynomial of degree < 2048 vanishing on opened and
  d = 0 rows, so at most 2,047 - 37 unopened level-0 rows are d = 0; analogously 255 - 28 at level 1 if the pad-to-m1
  map does not kill K. [OK] As LA says, this can never give zero.

### 6.2 q can be removed from the hypotheses  [NEW, closes LA gap 2]
The packed weights enter only through the running weight vector, and there always multiplied by the first batching
scalar: `claim = gamma[0]*target + ...`, `batch_interleaved` computes `gamma[0]*w + ...` (`:802-810`, `:545-552`), and
every later batch again multiplies by its own gamma[0] (`batch_weights`, `:717-733`). gamma[0] is one of the
Schwartz-Zippel variables. Specialising it to 0 makes every view functional equal to the one for q = 0. Hence a
certificate computed with q = 0 is a certificate for every q simultaneously: P_x(theta; q) restricted to gamma_0 = 0
equals P_x(theta; 0), so it is a nonzero polynomial in theta for every q. Only the 14 fold-coefficient rows depend on
q at all. LA's seeds 400-401 are q = 0 runs (rank 1126, all leaves H) in its non-bit-exact model; the real-code
harnesses have no q = 0 mode (RE unwraps a nonzero pivot of q), so this should be added there.
Related robust inequality [NEW]: removing k rows from the view changes d_x by at most k. Level-0 leaves therefore
keep d_x >= 16 - 14 = 2 for arbitrary q once the q-free part of the view is generic; level 1 (d = 7 < 14) has no such
slack and needs the gamma_0 = 0 argument.

### 6.3 What the bound does not give  [ERR in emphasis / GAP in substance]
* The 2^-90.6 is Pr over theta given Pi. Pi (pad selection for 30,208 words, a 37-subset of 2^17, a 28-subset of
  2^16) is fresh per proof and never repeats, so a certificate for one Pi says nothing about the next proof. LA
  states this in its section 6, but its headline and the swarm summary ("failure probability <= 2^-90") read as a
  protocol bound. The correct reading: failures are not spread thinly over challenges; any non-negligible failure
  probability must come from the combinatorics of (pad selection, positions). That is a useful reduction of the
  conjecture, not a bound.
* LA's 20 instances are certificates only for LA's own model, which is "structure-faithful, not bit-exact". Its
  agreement with the real-code harnesses on every reported count (1126/1130, 922/918, 16, 7) is good evidence of
  fidelity but not a proof of it. Only RT/RE/my runs are certificates about the real functionals.
* Position sets cannot be made Schwartz-Zippel variables (row degree up to 2,047 against a 2^17-point domain). Known
  position-driven degeneracies are all class S and all improbable under honest sampling: aliasing of level-0
  positions < 16 with level-1 rows 0/1 (about 0.45% per proof, d drops 7 -> 6), and low-position clusters (RT forced
  runs). No structural mechanism producing class B was found by anyone, and none is excluded.
* Pairwise distinctness by Schwartz-Zippel is only 2^-73 over about 2^35 pairs (LA says so); it also needs a
  per-pair certificate per Pi.

## 7. Additional points for whoever writes the theorem

* Effective pad budget is rank(VG) = view_count - (1 + s_last + Z) (generic regime), 1126 not 1136; residual 922.
  `Policy::new` checks only `view_count() <= 2048` (`beep/mod.rs:130-134`). Level-1 leaves sit at the structural
  maximum d = lanes - 1 = 7, so 6 further scalar disclosures touching a level-1 row would be tolerated, not more.
* Level-1 hiding lives entirely in the pad-to-m1 map (128 pure-pad words + 8 words per occupied block). It collapses
  to class S for small data (RT: all level-1 leaves S for A <= 2,800 at packed_log 15 and for the log-12 profile;
  d = 3 at A = 2,900). For such profiles "treat every sibling as hidden and charge failures to beta" (ROM section 10)
  gives beta = 1; the simulator must compute those leaves. This must be a per-profile case split.
* The real Recovery `data_words` is not in the repo; results are stable for A in {20,000; 30,000; 30,100; 30,720}
  and change only below about 3,100, but the check must be rerun with the real A (and `Policy::new` raises
  packed_log if A + 2048 > 2^15).
* Query-unbounded ZK is impossible unsalted: about 750 sibling digests x 256 bits > 922 x 128 residual pad bits
  (and the pads are a 256-bit seed anyway). [OK]
* A per-proof evaluation of (*) by the prover (LA section 7) costs one 1164 x 2048 elimination over GF(2^128) plus two
  full encodings, 13-25 s on 4 cores in the harnesses; that is not a realistic prover-side fix without restricting
  the check to the <= 746 sibling nodes.

## 8. Suggested next computations

1. Add q = 0 (or gamma_0 = 0) mode to the real-code harness; each passing run is then a q-universal certificate.
2. Add a positive control for class B (synthetic view rows that pin the pad part of one unopened row but not its data
   part) so the classifier's B branch is exercised.
3. Importance-sample structured Pi (positions in [0, 2^j) at both levels, aliased pairs, positions whose sibling is
   in the low block) rather than more uniform samples; uniform sampling cannot see events below about 1/40.
4. Restrict the per-transcript check to the multiproof sibling cover to get many more samples per CPU-hour.
