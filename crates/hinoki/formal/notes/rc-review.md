# rc-review: adversarial review of the prover-side rank check (five lines)

Reviewed: rc-theorem.md, rc-exact.md, rc-cheap.md, rc-lean.md, rc-redteam.md.
All my code and logs: /tmp/claude-0/s/819529963963/scratchpad/rc/review/ (h/ = patched copy of the exact line's harness,
k/kchk.c = my independent kernel checker, hunt/ = my RC13 + drivers, num/ = numeric recomputation, logs/).
No file under crates/*/src was modified; nothing committed. The Lean file was only built and read.

Policies: wallet `Policy::new(13,[4,7],13,3,3692,Some([12,11]))` (N=2^13, n=1344 view rows, 58+33 queries);
large `Policy::new(15,[6,8],18,3,data,Some([14,10]))` (n=1438 at 2^16, 1954 at 2^17).
Crate constant today: PAD_WORDS = 2048 (compact_mask.rs l.18). "3072" below is a parameter change, not the shipped code.

## 0. Verdict summary

| # | Claim | Verdict |
|---|---|---|
| T1 | Lemma LOOP: SD((T,z_T) or CAP) <= min(R, 1/max(p,p')) * delta_F | CORRECT (re-derived; exact-rational test 16,000 cases, 0 violations, bound tight) |
| T2 | Theorem REJ in G_int: SD <= min(R,1/max(p_W,p_S)) (eps_pre+eps_res), full restart, cap R=16 aborts | CORRECT as a G_int statement (paper). Hash-model section is a sketch: OPEN |
| T3 | "no earlier layer can be kept" / Prop PART (keeping inner masks leaks when Good depends on a prover-influenced q) | CORRECT WITH REPAIR (wording: it is the mask/seed redraw that matters; the nonce is a second free coin, see F4) |
| T4 | rc-theorem numbers | CORRECT WITH REPAIR (4,746 vs 4,733 constant; two exponents at 2^17 are truncated not rounded) |
| E1 | Algorithm E accepts iff (CV) for the row model | CORRECT on everything I could throw at it: 53/53 agreement with my from-scratch kernel computation |
| E2 | E cost table | CORRECT (rerun: 2.75 s / 64.4 MB at 3072, 1.90 s / 42.3 MB at 2048, wallet; 2.45 s / 56.7 MB at 2^16, 30,916) |
| E3 | Rank forms R / R' are sufficient | CORRECT, but they reject every transcript at 2048 pads on the wallet (rank-form accept 0 of 4): not usable there |
| E4 | P_80 device form (subset 4:24: 0.06 s, 0.75 MB) | measured numbers reproduced (30/30 accept; 4:22 accepts 0/30). Changes mixer law => verifier/format change; soundness of the subset as a sufficient check not re-proved by me: CONDITIONAL |
| C1 | Theorem RC: RC13 pass => rank equality => (CV) up to residual 4,733 rho | No counterexample: 20,980 pairs + 84 end-to-end pairs, 0 violations. CORRECT WITH REPAIR (needs M13 for stock mixer; needs Lemma G0 repair; constant) |
| C2 | Lemma PASS: Pr[RC13 pass] >= 2^-8.0487 | CORRECT (product recomputed). Very loose: measured 4,010/4,010 uniform pairs pass |
| C3 | M13 retry <= 2^-12.10 | CORRECT (my Monte-Carlo, own matching: 211 fails in 10^6 = 2^-12.21; every failure is a mixed word with all 16 coordinates on pads < 1280) |
| C4 | Prop RET: eps_pre + delta/p | CORRECT (special case of LOOP); with the abort cap the better bound 16(eps_pre+delta) applies |
| L1 | RankCheck.lean statements say what rc-lean.md claims; no sorry/axioms | CORRECT. Abstract: nothing in it mentions Hinoki's code or field |
| R1 | F1: at 2048 pads, wallet has rank 1274 and 12 extra data-free identities | CONFIRMED (my checker: rank 1274, kernel 70 incl. zero rows, leak 0; red team binary: same) |
| R2 | F2: two words of one block on one pad leak at 2048 | CONFIRMED (my own forcing rule, 2 instances leak 1; same pair at 3072: leak 0) |
| R3 | F3: a q-blind check is not exact; Lemma G0 15/2^128 | CONFIRMED + CORRECT WITH REPAIR (lambda's other factors) |
| R4 | F4: verifier accepts any valid nonce | CONFIRMED by reading transcript/mod.rs check_work (only valid_work). Red team's second-nonce experiment not re-run by me |
| R5 | F5: device seed counter restarts per prove_with_device | CONFIRMED by reading lowmem/mod.rs (draws: 0 in enter_device) |
| X1 | Cross-line consistency | CORRECT WITH REPAIR (three items, section 6) |

Nothing is WRONG outright. Seven repairs, section 7.

## 1. Rejection theorem (rc-theorem.md)

Re-derivation. One attempt draws all prover coins and all interactive challenges fresh; z = full transcript; Good is a
predicate of z. Real one-attempt law mu, simulator one-attempt law nu. Filtered distance
delta_F = (1/2) sum_{z in Good} |mu(z)-nu(z)| + (1/2)|p-p'|, with p = mu(Good), p' = nu(Good). Then
- released law with cap R: Pr[T=k, z] = (1-p)^(k-1) mu(z) on Good, CAP with (1-p)^R.
- SD <= sum_k [(1-p)^(k-1) delta_F' + |(1-p)^(k-1) - (1-p')^(k-1)| p'] ... which gives both R*delta_F and delta_F/max(p,p').
I checked the algebra by hand and by exact rational enumeration: /tmp/claude-0/s/819529963963/scratchpad/rc/review/num/loop_check.py,
16,000 random (mu, nu, Good, R) cases, 0 violations, max ratio SD/bound = 1.0 (tight). The 1/p factor is real: example
with delta_F = 0.01, p = 0.01 gives SD = 1.0.

Points I tried to break:
1. Witness influence on Good / on the retry count. Handled: the released object in LOOP includes T; the bound is on the
   joint law. The witness may change p_W; that is inside delta_F (the |p-p'| term). No division by Pr[Good] is needed when the
   cap form R*delta_F is used, so a witness that makes Good rare cannot blow the bound up; it can only cause CAP (abort),
   whose probability is also within R*delta_F of the simulator's. CORRECT.
2. Division by Pr[Good]. Only the uncapped form divides; it needs a proved lower bound on p. For RC13 that is 2^-8.05
   (Lemma PASS), giving the 2^-107.7 figure. The capped form gives 2^-111.79 for the wallet. Both valid; do not mix them.
3. What is redrawn. The theorem needs every attempt to be an independent copy: pads, binary masks, mixer seed, sumcheck
   masks, and (in G_int) challenges. Prop PART's leak when masks are kept is real: I re-ran the theorem line's toy
   (logs/toy_rerun.log, exit 0): kept masks + q depending on a prover message gives SD 1/128 (exact check) with eps_pre = 0.
   Exception that IS sound and that the cheap line uses: a check that is a function of the mixer seed alone, run before
   anything is committed (M13), may redraw the seed alone. That is plain rejection sampling of one independent coin.
4. Simulator efficiency / well-definedness. The simulator runs the same loop with the same cap; at most R attempts; Good
   is computable from the transcript alone (E takes the mixer and challenges, RC13 the positions and fold points, M13 the
   seed). Well defined. With p_S possibly tiny the capped simulator still halts. CORRECT.
5. The model. Everything is in G_int (challenges are fresh uniform coins per attempt). In the real protocol the
   challenges are hashes of the commitment, hence of the witness; section 7 of rc-theorem only sketches the transfer. OPEN.
   Related: the wall-clock time of rejected attempts is observable. In G_int the check's inputs (pad part V G, V iota,
   positions) are functions of coins only, so timing adds nothing; in the hash model this needs the same transfer.

Repair T3: the sentence that no earlier layer can be kept should read: every coin that the rejected view depends on must
be redrawn; a retry that changes only the proof-of-work nonce (F4) reuses pads and mixer and is not covered.

## 2. Exact check (rc-exact.md)

Method. I patched my copy of the harness (h/src/rc.rs) to dump, per instance, the mixer, q and the n x N view rows taken
from the harness's `functional` (not from the tensor model E uses), plus message and view values for real proofs. My
checker k/kchk.c (own PCLMUL GF(2^128) multiplication with a bit-serial self-test) builds B = V G and V iota, eliminates
[B | I] densely, takes every kernel vector's data part, tests membership in F q, and reports accept, pad rank, kernel
dimension, leak dimension. It shares no code with E.

Results (logs/battery1.log, battery_qadv.log, battery_2p16.log):
- 53 of 53 instances AGREE on accept, pad rank, kernel dimension (E's kernel + zero rows = mine) and leak dimension.
  2 real wallet proofs at 3072; 44-configuration battery at 2^13 (26 at 3072 stock, 10 at 2048, 8 under P_80);
  4 adversarial-q instances; 3 instances at N=2^16 (30,916 synthetic with and without a forced leak; 62,280 real at 2048).
- Families covered: honest; pad collisions; few pads; word forced below 512 / below 64 with special position sets;
  all fold challenges 1 / 0 / boolean; lowest positions; 58 of [0,64); degenerate deep points; gamma = unit;
  lane / level-1 lane / into mixers; pair on one pad; P_80 block subsets; real proofs.
- Data-free identities: accepted exactly when all kernel vectors have data part in F q. Examples: 3072 honest rank 1294,
  kernel 50, 0 leak, accept; lowest positions rank 1180, accept; 2048 honest rank 1274, 12 extra data-free identities,
  accept (rank forms reject it, E does not: E is the only exact one).
- Rejections all real leaks: collide (leak 130), forced word (1), 2048 pair on one pad (1), 2048 all-fold-challenges-1 with
  pos0 = 0 (23), P_80 blocks 7:8 (4), 8:20 (1), adversarial q with gamma = unit (1).
- View vs message: on the 5 real proofs, V * message equals the proof's view values in every row (0 mismatches of
  1344 / 1438). So the row model is the actual view on those proofs. This is a check of the model, not a proof of it.
- Adversarial q (my addition, nobody had run E on one): q built so that an even/odd pad cancellation exists, with
  gamma = unit: E and mine both reject, leak 1 (q01). Same q with random gamma: accept (q04). Control q: accept (q03).
- Cost rerun, single thread (logs/cost_rerun.log): wallet 3072: 2.75 s CPU, matrix 64.4 MB; wallet 2048: 1.90 s, 42.3 MB;
  P_80 wallet: 1.64 s full, reserve-only exact 0.33 s / 12.5 MB, subset 4:24 0.06 s / 0.75 MB; 2^16 30,916: 2.45 s, 56.7 MB.
  Matches rc-exact's table.

Verdict: E1 CORRECT (tested, not proved; the paper proof of "E accepts iff (CV)" is linear algebra and I find no gap).
Limit: E is 42-64 MB at N=2^13. It cannot run on the device.

## 3. Cheap check (rc-cheap.md), wallet

My RC13 (hunt/hunt.c: own field code, own novel-basis tables, own echelon, written from the tables in rc-cheap 2.1) vs the
cheap line's rc13() and its ranks_U():
- 20,980 position pairs (logs/hunt.log): 4,010 uniform; 15,190 grid (40 special level-0 families x 38 level-1 families:
  low, subspace, coset, arithmetic progression, affine, top, repeated-block); 1,440 mutations of the known failing pairs;
  340 boolean fold challenge / degenerate point cases.
  Mine vs theirs: 0 disagreements. VIOLATION (pass but rank_U(T) != rank_U(nc)+13): 0.
  Pass: uniform 4,010/4,010; grid 14,918/15,190; mutated 1,353/1,440. 124 families reject at least once.
  Boolean fold challenge: rejected by the nonzero test in all 140 while the rank equality holds (false reject, harmless).
- End to end against the harness row model on identical positions with an honest-law mixer (hunt/e2e.sh, logs/e2e.log):
  84 special pairs. Every RC13 pass (78) has rank(V G) = rank_U(nc)+13 and E accept. 0 violations.
  In the 6 RC13 rejections E still accepts: RC13 is sufficient, not necessary, as claimed.
- Retry and residual recomputed (num/nums.py): Lemma PASS product 2^-8.0487; M13 Hall bound 2^-12.10 and my Monte-Carlo
  2^-12.21 (10^6 samples, own matching code, hunt/m13.c; 0 failures in 200,000 under the P_80 law); residual
  4,733 rho = 2^-115.791 (4,746 rho = 2^-115.788); delta/p = 2^-107.74; 16*delta = 2^-111.79.
- RC13 cost rerun: 674k-677k field multiplications, working memory 376,208 bytes on uniform positions; 468,496 bytes on
  the lowest-positions set. So "0.26 MB" is not the peak: budget 0.47 MB. Not run on device hardware by anyone.

Verdict: no counterexample. Theorem RC is paper-proved, conditional on inherited rp-ks13 statements, and needs M13 for
the stock mixer (the residual itself uses no mixer law). CORRECT WITH REPAIR (G0, constant, memory figure).

## 4. Lean (rc-lean.md)

- `lake build` in crates/hinoki/formal: "Build completed successfully (6731 jobs)", exit 0 (logs/lake_build.log).
- grep in RankCheck.lean for sorry / admit / native_decide / axiom / unsafe / implemented_by / extern / opaque:
  one hit, a comment. No "declaration uses sorry" in the build log.
- 53 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`.
- Statements read: checked_close, checked_sufficient, released_cond, released_close, released_or_abort_close,
  releasedAt_close, pr_stopAt_shared, checked_composed, capped_composed, opening_perdatum / checked_exact / loop_exact /
  mixture / composed. They match rc-lean.md. `pr A` is counting measure on a finite coin type;
  `CV V G iota q := forall delta, q delta = 0 -> exists rho, V (iota delta) = V (G rho)`.
- Not vacuous: hypotheses are satisfiable (the file has small GF(2) instances).
- What it is: uniform-coin rejection-sampling lemmas and the composition arithmetic, over abstract V, G, iota, q.
  What it is not: any statement about Hinoki's mixer, row model, RC13, M13, Algorithm E, or the hash model.
- Gap, not an error: no single theorem states the joint law of (retry count, release, abort) in one event; it follows by
  complement from two that are there. rc-lean.md does not claim it.

Verdict: CORRECT.

## 5. Red team (rc-redteam.md) and attacks they missed

F1 CONFIRMED (b-series at 2048: rank 1274, 12 extra data-free identities, leak 0; red team binary rf2048, 3 seeds, same).
   Consequence: at 2048 pads every rank-equality check (RC13, R, R') rejects every wallet transcript. Only E works there.
F2 CONFIRMED with my own forcing rule `pair:k:p:la:lb` (two instances leak 1 at 2048; same pair at 3072 no leak).
   Probability under the honest law 2^-326.5 recomputed. It matters as proof that 2048 has zero slack, not as an attack.
F3 CONFIRMED twice: red team's rfq3072 at 2^16 (leak 1 with the adversarial q; 0 of 2 after redrawing gamma_0), and my
   independent qadv construction at 2^13 through E and kchk. gamma[0] is an independent transcript challenge
   (beep/mod.rs l.801-802).
   REPAIR to Lemma G0: the proof treats lambda as (nonzero public factor) * gamma_0-polynomial. The other factors (later
   leading batching scalars, fold challenges) are themselves challenges and can be zero. Either Good_0 tests them nonzero,
   or add (number of factors)/2^128, about 31/2^128 = 2^-123.0, to eps_res. Does not move any headline exponent.
F4 CONFIRMED by reading: check_work only tests valid_work; the prover's first_nonce is a convention, not enforced.
   So a prover-side retry that re-grinds is accepted by the verifier and breaks the independence REJ needs.
F5 CONFIRMED by reading: device_seed = BLAKE2s keyed by seed_key over (draws counter, hardware random); draws resets to 0
   in enter_device; seed_key = hash(key digest, instance, advice, inputs).

Additional attacks I examined:
A1. Retry by calling prove_with_device again. The counter restarts at 0, so freshness rests on the hardware random
    word alone. If it repeats, the attempt is byte-identical and fails again: a liveness failure, bounded by the cap,
    not a leak (identical randomness, identical transcript). Still: put the loop inside one enter_device scope, or hash
    an attempt index into the seed.
A2. Where the loop starts. prove_with_advice calls `self.opening.pad(&witness)` and then CommittedWitness::new, which
    samples binary masks and the mixer seed (prepare_message). A full restart must re-enter before `opening.pad`.
    `values` is dropped after the Pallas reductions, so a restart re-runs witness_from_advice (advice is `impl Fn`,
    callable again) or holds `values`: time or memory cost on the device, not a soundness issue.
A3. Release of rejected material. Root, binding, nonce and any streamed proof bytes of a rejected attempt must not leave
    the prover. With RC13 after the proof, the proof must be buffered (about 43 KB at the wallet).
A4. M13 seed-only redraw: sound (section 1 item 3) provided the redraw uses fresh seed randomness and nothing has been
    committed. If M13 were moved after commitment it would become a kept-mask retry.
A5. RNG failure mid-loop, mixer law conditioning, cap-abort as a signal: covered by LOOP (CAP is part of the released
    law). Nothing new.
A6. E on adversarial q had not been run by any line: done here (section 2), E is exact there.

## 6. Consistency between lines

1. Constant: rc-theorem uses 4,746 rho (from rp-ks13), rc-cheap 4,733 rho. Same rounded exponent 2^-115.79. Use one; I use
   4,746 (the larger) until rp-ks13 is reconciled.
2. rc-theorem's "-113.27 / -113.67" at N=2^17 are truncations of -113.2777 / -113.6773; rc-cheap's -113.28 / -113.68 are
   right. All seven c_U rho recomputed: -113.21, -113.30, -113.83, -114.27 (2^16); -112.65, -113.28, -113.68 (2^17).
3. k*: red team 58 (counts 19 zero blocks' rows) vs exact line 39 after dropping zero rows. Same object.
4. Same predicate: the theorem's Good = the check as implemented. For E: Good = (CV), eps_res = 0. For RC13: Good is
   positional, eps_res = residual + G0 term. Lean's capped form = R * delta_F, uncapped = (epre+eres)/(1-efail). Consistent.
5. Redraw rule: theorem = full restart; cheap = M13 seed-only pre-commit, RC13 full restart; consistent after T3 wording.

## 7. Repairs

1. Lemma G0: add the nonzero test on lambda's other factors to Good_0, or add about 31/2^128 to eps_res.
2. Retry must redraw pads, binary masks and mixer seed; never re-grind only. State it in the theorem and enforce it in
   code review (the verifier cannot enforce it).
3. Device: loop inside one enter_device scope, restart before `opening.pad`, attempt index into the seed hash, buffer the
   proof until the check passes.
4. Theorem RC statement: name M13 (or P_80) as a hypothesis for the stock mixer; say the wallet needs 3072 pad words.
5. Constant 4,746 vs 4,733; truncated exponents at 2^17.
6. RC13 memory: quote 0.47 MB peak (special positions), not 0.26 MB.
7. Quote the capped bound (16 * (eps_pre + delta)) and the uncapped bound (eps_pre + delta/p) separately; they have
   different hypotheses (abort allowed vs proved lower bound on p).

## 8. Composition per pinned circuit

Seven large circuits (N=2^16: 30,916 / 34,525 / 51,931 / 62,280; N=2^17: 69,332 / 100,656 / 114,581):
- Ship: Algorithm E after the proof is built, full restart, cap R = 16 then abort. Stock mixer. Works at today's 2048
  pad words; no verifier or format change.
- Bound: Good = (CV) exactly, so eps_res = 0 and SD <= 16 * eps_pre in G_int: 2^-249.98 (2^16) / 2^-249.87 (2^17) with the
  measured n_P, 2^-244.99 with the crude count. eps_pre is inherited from clearview.md (R2-R7), which I did not re-audit.
- Retry: proved <= 2^-17.12 / 2^-16.87 per attempt only at 3072 pad words with the stock law. At 2048: no proved bound;
  no rejection observed (exact line's runs; my one real proof at 62,280).
- Cost (measured, host CPU): 1.6-6.6 s, 38-90 MB per check (mine: 2.45 s / 56.7 MB at 30,916). Host only.
- Alternative: M16 seed check at 3072, bound c_U rho = 2^-112.65 to 2^-114.27. Weaker bound, tiny cost, needs 3072.

Wallet (3,692, N=2^13):
- At 2048 pad words there is no affordable check: rank-equality checks reject everything (F1), E needs 42 MB.
- Ship: 3072 pad words (parameter change, verifier must agree), stock mixer, M13 before commitment (seed-only redraw),
  RC13 after the proof (full restart), cap 16 then abort, G0 nonzero tests.
- Bound: SD <= 16 * (eps_pre + 4,746 rho + G0 term) = 2^-111.79 in G_int (uncapped form: 2^-107.7).
- Retry: M13 <= 2^-12.10 proved, 2^-12.21 measured; RC13 pass >= 2^-8.05 proved, 4,010/4,010 measured on uniform pairs
  (7,000/7,000 in the cheap line's runs). The gap between proved and measured liveness is OPEN.
- Cost: about 675k field multiplications, up to 0.47 MB. Measured on a host; not on the device.
- Alternative: P_80 mixer with subset check 4:24 (0.06 s, 0.75 MB measured): changes the mixer law, so verifier and
  format change; its sufficiency proof was not re-derived by me.

Status separation:
- Machine-checked (Lean, standard axioms only): abstract rejection-sampling closeness, capped and uncapped composition,
  per-datum (CV) => exact simulation, over abstract finite coin types. Nothing about Hinoki's code.
- Paper-proved: Lemma LOOP, FILTER, GEO, Theorem REJ (G_int); E accepts iff (CV); Theorem RC; Lemma PASS; M13 Hall bound;
  Lemma G0 (with repair 1).
- Inherited, not re-audited here: clearview.md R2-R7 (eps_pre), rp-ks13 constants, rankstmt.md, rulep.md.
- Measured (my own code): E vs independent kernel 53/53; RC13 20,980 + 84 pairs, 0 violations; M13 rate; costs; view =
  V * message on 5 real proofs.
- Read in source only: F4 (check_work), F5 (device_seed counter), loop placement.
- Open: transfer from G_int to the hash (Fiat-Shamir) model; proved RC13 liveness beyond 2^-8.05; retry bound for E at
  2048; row model = actual view as a theorem (only tested); device-hardware cost; P_80 subset sufficiency re-derivation.
