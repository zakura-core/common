# rankcheck: the prover-side rank check (consolidated)

Consolidation of the round "design and prove the prover-side rank check": line notes `rc-theorem.md`
(rejection theorem), `rc-exact.md` (exact check, Algorithm E), `rc-cheap.md` (cheap checks RC13, M13,
M16), `rc-lean.md` (`HinokiZK/RankCheck.lean`), `rc-redteam.md` (red team), and the adversarial review
`rc-review.md`. Where a line note and this note differ, this note is the corrected version; section 9
lists the corrections. Background: `clearview.md` (Theorem RED, condition (CV), the game G_int),
`rankstmt.md`, `rulep.md`, `rp-ks13.md`.

Nothing under `crates/*/src` was changed and nothing was committed. **No check, no retry loop and no
pad-count change is in the crate**: the crate has `PAD_WORDS = 2048` (`pcs/beep/compact_mask.rs` l.18)
and the stock mixer. The checks exist as a module of a scratch copy of the replay harness (Algorithm
E, Rust) and as standalone C programs (RC13, M13, M16). Nothing was run on a device or an emulator.

Status words. LEAN: a theorem of `RankCheck.lean` (standard axioms only), counting for exactly its
statement. PAPER: complete argument in a line note, not machine-checked. INHERITED: taken from an
earlier note and not re-derived in this round. CONDITIONAL: proved from a hypothesis that is open or
unreviewed. MEASURED: exact GF(2^128) computation on finitely many instances; evidence for those
instances. READ: read in the source. OPEN: neither proved nor refuted.

Policies. Wallet (key-switch authorization, 3,692 data words, N = 2^13):
`Policy::new(13, [4,7], 13, 3, 3692, Some([12,11]))`, n = 1,344 view rows, 58 + 33 queries. Seven
large circuits: `Policy::new(15, [6,8], 18, 3, data, Some([14,10]))` with data = 30,916 / 34,525 /
51,931 / 62,280 (N = 2^16, n = 1,438) and 69,332 / 100,656 / 114,581 (N = 2^17, n = 1,954), 38 + 28
queries. rho := 1/(2^128 - 1).

---------------------------------------------------------------------------------------------------
## 0. Verdict

What is not established, first.

1. **Everything is a statement in the ideal-transcript game G_int** (every squeezed value fresh),
   one checked proof, honest prover, honest verifier. The passage to the Fiat-Shamir proof string
   with discarded attempts is a sketch (`rc-theorem.md` section 7) on top of the inherited one-proof
   wrapper. OPEN.
2. **Nothing machine-checked is about Hinoki.** `RankCheck.lean` proves the abstract
   rejection-sampling and composition statements. That one attempt of the prover is such an
   experiment, that a check implies (CV), and every constant are PAPER, INHERITED or MEASURED.
3. **At the crate's 2,048 pads there is no check the hardware wallet can run.** Every rank-equality
   check (RC13, the rank forms) rejects every wallet transcript there (MEASURED: pad rank 1,274,
   12 further data-free identities, on every transcript); the only check that works, Algorithm E,
   needs 42 MB. The wallet result below needs `PAD_WORDS = 3072`, a constant the verifier shares:
   for the wallet, "the verifier and the proof format do not change" is NOT met.
4. **Whether the wallet can afford the cheap check is not established.** RC13 costs about 675,000
   field multiplications and up to 0.47 MB in the test program (MEASURED on an x86 host). The
   repository states no RAM figure for the device beyond "a few megabytes"; RC13 and M13 were not
   written in Rust, not integrated, not run on the device, on an emulator or without carry-less
   multiply.
5. **No proved liveness for the wallet.** The proved pass rate of RC13 is only >= 2^-8.05; with a
   cap of 16 that proves nothing about termination (the proved bound on "all 16 fail" is 0.94).
   Measured: 4,010 of 4,010 (review), 7,000 of 7,000 (cheap line), 300 of 300 (this consolidation)
   uniform position pairs pass. Zero knowledge does not depend on this; availability does.
6. **The wallet bound is conditional on inherited algebra** (R2-R7 of `rc-cheap.md` 3.3: Lemma S1'
   and system (W) of `rp-ks13.md`, Proposition C at N = 2^13, Theorem R+, Proposition IND): paper
   proofs of earlier rounds, one author and one reader for the newest. No counterexample in 20,980
   + 84 adversarially chosen position pairs.
7. **eps_pre is inherited** (Theorem L of `clearview.md`: one complete reading of the code); its
   message count n_P is measured for three circuits and assumed < 4,096 for the other five.
8. The exact check decides (CV) of the row model. That the row model is the prover's view is tested
   (53 of 53 against an independent kernel computation; view = V * message on 5 real proofs; entry
   by entry against the harness), not proved.

What is established (in G_int, with the hypotheses of section 3).

* **Seven large circuits**: exact check E after the proof, full restart, cap 16 then abort, stock
  mixer, at 2,048 or 3,072 pads, no verifier or format change:
  SD <= 16 eps_pre = 2^-249.98 (30,916), 2^-249.87 (114,581), < 2^-244.99 (the other five).
  PAPER (Theorems REJ and E); abstract core LEAN.
* **Wallet**, 3,072 pads, stock mixer, M13 before the commitment, RC13 and nine nonzero tests after
  the proof, full restart, cap 16 then abort:
  SD <= 16 (eps_pre + 4,746 rho + 31/2^128) < 2^-111.77. PAPER, CONDITIONAL on item 6.
* The 2^-100 target is therefore reached on paper for all eight circuits **only** with 3,072 pads
  for the wallet, in G_int, and with the device cost unmeasured.

---------------------------------------------------------------------------------------------------
## 1. The checked prover, exactly

### 1.1 Common rules (both configurations)

**Attempt.** One complete run of the body of `HinokiKey::prove_with_advice` (`proof/prover.rs`
l.57-143) from `self.opening.pad(&witness)` on, with every seed fresh: BitZ tail and Pallas pads,
binary masks, mixer seed, compact pads, level-0 salts, level-1 salts (seven draws through
`random_seed`, `pcs/beep/mod.rs` l.453). The witness-side data (synthesis, `witness_from_advice`,
packing) are deterministic and may be kept.

**Late check.** Evaluated when the proof is complete (the level-1 positions and the last batching
scalars exist only at the end of `beep::prove`), on public data only: statement, mixer seed, the
challenges, both position sets and, for E, the claim vector q. It never reads pads, masks, the
message or the witness. It is a function of (statement, proof string).

**On failure: full restart.** Erase the attempt (proof bytes, pads, masks, salts, trees) and run a
new attempt with all seven seeds fresh. **Every coin the rejected view depends on is redrawn.** Not
allowed: keeping the inner masks or pads; taking the next valid proof-of-work nonce and keeping the
commitment (the verifier accepts any valid nonce, READ `transcript/mod.rs` l.137-142, so this would
verify, and it is not covered by the theorem); releasing the last attempt at the cap.

**Cap.** R = 16 attempts. After 16 failures return an error and release nothing. "Cap reached" is to
be treated as a configuration bug (with a failure rate of 2^-11 it has probability 2^-176), never as
a reason to fall back to the unchecked prover.

**Nothing of a rejected attempt leaves the prover**: root, binding, nonces, proof bytes. The proof is
buffered until the check has passed (about 43 kB for the wallet).

### 1.2 Configuration L (seven large circuits; host)

Good_L := Algorithm E accepts (`rc-exact.md` section 2): build the n x PAD_WORDS pad matrix B = V G
without its zero rows; Gaussian elimination with recorded row operations; for each of the kernel
vectors c so obtained compute its data part c V iota through the eight tensor accumulators (Lemma T)
and test c V iota in F q. Accept iff all tests pass. Any pad count, any mixer, any position set.

### 1.3 Configuration W (wallet; needs `PAD_WORDS = 3072`)

**Early check M13, before anything is committed** (inside `Policy::prepare_message`,
`pcs/beep/mod.rs` l.219-222, right after the mixer seed is drawn): bipartite graph with left side the
232 mixed words and the 112 pad words [80,192), right side the 1,792 pads [1280, 3072); a mixed word
is joined to the pads >= 1280 selected by its 16 coordinates, a pad word to its own 16 pads. Pass iff
a matching saturates the 344 left vertices. **On failure redraw the mixer seed alone** and repeat
(cap 16, then abort). This is the one partial redraw that is sound: the seed is an independent coin,
nothing has used it and nothing has been hashed (`rc-theorem.md` 6.4; review item 3 of section 1).
If M13 were evaluated after the commitment it would have to be a full restart.

**Late check Good_W** := RC13 passes AND the nine leading batching scalars of the opening are
nonzero (the first `gamma[0]`, l.801; the one after each of the seven folds, l.880; the one of the
level switch, l.983). RC13 (`rc-cheap.md` 2.1): reject if a fold challenge x_0..x_6 is 0 or 1; reduce
the 33 x 53 matrix (X_k(beta_q)) of the opened level-1 positions; push the 95 remaining word-level
generators and then the 7 targets through lam (x) pi_B into an echelon basis of F^(7 nf); pass iff
all 7 targets are independent of what precedes them. Inputs: 7 fold challenges, 22 DEEP points,
2 level-1 pins, 58 + 33 positions.

The nonzero tests are repair 1 of the review: the claim relation has data part lambda q, lambda the
product of the leading batching scalars and the fold challenges, and the kernel argument needs
lambda != 0. I count 16 factors in `prove_or_verify` (9 batching scalars, 7 fold challenges; the
fold challenges are already tested by RC13). The review counted "about 31". The bound below tests
the factors AND charges 31/2^128, the larger of the two treatments.

---------------------------------------------------------------------------------------------------
## 2. Model and hypotheses

G_int and D_int(x, W) as in `clearview.md` sections 2-3. Hypotheses, all of them:

| | hypothesis | status |
|---|---|---|
| H1 | (A2) the seven seeds of an attempt are uniform, independent, with idealised streams | assumption (stock path: `SysRng`) |
| H2 | (A2-R) the seeds of different attempts are fresh and independent | assumption; FALSE on the device path with a repeating generator if the loop re-enters `prove_with_device` (section 6) |
| H3 | (COMPL) an honest attempt aborts only on coin events | READ, INHERITED |
| H4 | (H-noread) no message before the opening depends on pads, mixer seed or salts | READ by three earlier readers, INHERITED |
| H5 | (H-lin) the opening's view is V(omega, q)(iota D + G r): the row model | INHERITED; MEASURED this round (section 5.1) |
| H6 | (PRE) Theorem L: the pre-opening messages are simulatable with error eps_pre <= n_P 2^-260.99 | INHERITED, PAPER, one complete reading; n_P = 29 / 129 / 139 measured for 3,692 / 30,916 / 114,581; n_P < 4,096 assumed for the other five (proofs below 131,072 bytes; measured 59 to 72 kB) |
| H7 | (H-pub) the check reads public data only | by construction; an implementation property to audit (section 7, M5) |
| H8 | the redraw rule and the cap of section 1.1 | implementation property; the verifier cannot enforce it |
| H9 | wallet only: `PAD_WORDS = 3072`; the product experiment (Proposition IND: scales uniform nonzero and independent of selection, positions, challenges; challenges uniform given the positions); R3-R7 of `rc-cheap.md` 3.3 | parameter change; INHERITED, PAPER |

---------------------------------------------------------------------------------------------------
## 3. Theorems

**Lemma LOOP (PAPER; re-derived by the reviewer; exact-rational tests 16,000 + 15,000 cases, 0
violations, bound attained).** mu, nu laws of one attempt, G a set, p = mu(G), p' = nu(G),
delta_F = (sum_{z in G} |mu(z) - nu(z)| + |p - p'|)/2. For the loops with cap R releasing
(T, z_T) or CAP:  SD <= min(R, 1/max(p, p')) delta_F.

**Theorem REJ (PAPER, in G_int; `rc-theorem.md` section 4).** Under H1-H8, for every valid (x, W),
with O_W the output (number of attempts, released view) or CAP of the checked prover and O_S that of
the simulator that runs the same loop around S_int:

    SD(O_W, O_S)  <=  min(R, 1/max(p_W, p_S)) (eps_pre + eps_res),
    eps_res := sup_q Pr_omega[ Good and (CV)(omega, q) fails ]     (0 if Good implies (CV)).

The retry count is part of the compared object. The form R (eps_pre + eps_res) uses no lower bound
on Pr[Good]; the form with 1/max(p_W, p_S) needs one. They are different statements and are quoted
separately below (repair 7).

**Theorem E (PAPER; `rc-exact.md` section 2).** Given H5 and exact field arithmetic, for every
public datum (every mixer list, every pair of position sets, every challenge value) and every q:
Algorithm E accepts iff (CV)(omega, q). No probabilistic step, no inherited rank lemma; special
low or aliased position sets need no special treatment (their extra identities are kernel vectors
whose data part is computed to be 0).

**Theorem RC (PAPER, CONDITIONAL on H9; `rc-cheap.md` 3.2, with the review's repairs).** Wallet
geometry at 3,072 pads, stock mixer. For every pad selection pi that passes M13, every pair of
position sets, every fixed q:

    Pr_{scales, challenges}[ Good_W and (CV)(omega, q) fails ]  <=  4,746 rho + 31/2^128.

No law of the pad selection is used. M13 (or the P_80 law) is a hypothesis: without it there is no
bound for the stock mixer. At 2,048 pads the statement is void (RC13 rejects every transcript).
Constant: 4,733 = 3,318 + 15 + 44 + 1,343 + 13 when the condition (N) (no fold challenge in {0,1})
is tested, as RC13 does; `rp-ks13.md` l.406 charges (N) with 13 rho more, 4,746. Both are 2^-115.79;
the larger is used. RC13 is sufficient, not necessary: it rejects some transcripts for which (CV)
holds (6 of 84 special pairs in the review's end-to-end run).

### 3.1 Per circuit

All in G_int, one checked proof, H1-H8 (and H9 for the wallet), cap R = 16 with abort.

| circuit | N | data words | pads | mixer | check | capped bound, no liveness assumption | status |
|---|---|---|---|---|---|---|---|
| IronwoodJoinSplit<2> | 2^16 | 30,916 | 2,048 or 3,072 | stock | E | 16 eps_pre = 2^-249.98 | PAPER (REJ, E); H6 INHERITED |
| OrchardRecovery | 2^16 | 34,525 | same | stock | E | < 2^-244.99 (n_P < 4,096) | same |
| SaplingRecovery | 2^16 | 51,931 | same | stock | E | < 2^-244.99 | same |
| payment, first key | 2^16 | 62,280 | same | stock | E | < 2^-244.99 | same |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | same | stock | E | < 2^-244.99 | same |
| payment, second key | 2^17 | 100,656 | same | stock | E | < 2^-244.99 | same |
| key-switch validity | 2^17 | 114,581 | same | stock | E | 16 eps_pre = 2^-249.87 | same |
| key-switch authorization (wallet) | 2^13 | 3,692 | **3,072 only** | stock | M13 + Good_W | 16 (eps_pre + 4,746 rho + 31/2^128) < 2^-111.77 | PAPER, CONDITIONAL on H9 |
| the same, on a host | 2^13 | 3,692 | 2,048 or 3,072 | stock | E | 16 eps_pre = 2^-252.13 | PAPER; 42 to 64 MB, not a device option |

Uncapped form for the wallet (needs the proved pass rate p >= 2^-8.0487 of Lemma PASS):
(eps_pre + 4,746 rho + 31/2^128)/p <= 2^-107.72. With the cap the capped bound applies and this one
is not needed. (The review quotes 2^-111.79 and 2^-107.74 for these two numbers; those are the
values without the 31/2^128 term: 2^-111.7875 against 2^-111.7781 with it.)

What the table does not say: nothing in the hash model (section 0 item 1); nothing about
liveness; nothing for a prover that deviates from section 1.1; nothing against a malicious verifier
(the interactive protocol leaks, `clearview.md`); nothing for the wallet at 2,048 pads; nothing for
any Policy other than the eight.

---------------------------------------------------------------------------------------------------
## 4. Status table

| statement | LEAN (theorem of `RankCheck.lean`) | PAPER | INHERITED | CONDITIONAL | MEASURED |
|---|---|---|---|---|---|
| Conditioning on a public check costs Delta / Pr[check]; attained | `cond_sub_le`, `cond_close`, `checked_close`, `checked_sufficient` | Lemma LOOP (b) | | | exact-rational tests |
| Loop capped at n: n Delta on every event of (retry count, released view or abort), no division | `released_close`, `released_or_abort_close`, `releasedAt_close`; no single theorem for the three jointly | Lemma LOOP (a) | | | 16,000 + 15,000 cases, 0 violations |
| Retry count geometric, independent of the released view; released view has the conditional law | `pr_retry`, `retry_view_factorise`, `released_cond`, `pr_abort` | Lemma GEO | | | toy enumeration |
| Exact check: equal laws, no eps_CV term | `checked_exact`, `opening_checked_exact`, `opening_loop_exact`, `opening_composed` (abstract V, G, iota, q) | Theorem REJ (exact) | | | |
| Composition e0 + n (epre + eres) + e4 and e0 + (epre + eres)/(1 - efail) + e4 | `capped_composed`, `checked_composed` | | | | |
| Arithmetic 2^-111, 2^-106, 2^-244 from the constants of this note as hypotheses | `arith_wallet_capped`, `arith_wallet_uncapped`, `arith_exact_capped` | | | | `consolidate/check.py` |
| Secrets the check does not depend on may be kept | `pr_stopAt_shared` | Prop PART (i), (ii) | | | |
| Keeping inner masks when q depends on prover messages leaks | | Prop PART (iii) | | | toy: SD = 1/128 with eps_pre = 0 |
| One attempt of Hinoki's prover in G_int is such an experiment (pads independent of datum, attempts independent) | none | Lemma RED+, FILTER | Lemma PC, (A2), (H-noread) | | |
| eps_pre <= n_P 2^-260.99 | none | | Theorem L | n_P < 4,096 for five circuits | 3 circuits |
| Algorithm E accepts iff (CV) of the row model | none (`ClearView.CV.row_form` is one direction of the duality) | Theorem E, Lemma T | | | 53 of 53 vs independent kernel computation; 378 honest transcripts accepted (the crate's commit, bind, prove, verify at the eight geometries on random data and random q, not the circuits' witnesses); all forced leaks rejected |
| Row model = view of the executing prover | none | | harness rounds 1-4 | | view = V * message on 5 real proofs; 0 mismatches in entrywise comparisons with the harness |
| RC13 computes the word-level statement (Lemma Q) | none | `rc-cheap.md` 3.1 | | | RC13 = direct = U-level rank on every instance run |
| Good_W and M13 imply the rank equality outside 4,746 rho + 31/2^128 (Theorem RC) | none (Lemma U abstract: `RuleP.lemmaU`, `rowCV_imp_CV`) | chain of `rc-cheap.md` 3.2; Lemma G0 with repair | Lemma S1', system (W), Prop C at 2^13, Theorem R+, IND | on those | 20,980 + 84 pairs, 0 pass-with-violation |
| Pr[RC13 passes] >= 2^-8.0487 (Lemma PASS) | none | `rc-cheap.md` 4.1 | degree count 12,045 | | 4,010 / 4,010, 7,000 / 7,000, 300 / 300 uniform pairs pass |
| Pr[M13 fails] <= 2^-12.10, stock law | none (Hall machinery for the P_80 law: `PrivateReserve.lean`) | `rc-cheap.md` 4.2 | | | 2^-12.41, 2^-12.21, 2^-12.55 in three Monte-Carlo runs |
| M16 for the seven large circuits (c_U rho) | none | Theorem MU, one author | Theorem U and its lemmas | **not reviewed**; K_mix slices not compared with a prover dump | 10,000 selections per circuit, 0 failures |
| P_80 device form (column subset 4:24) | none | Corollary S-rank | | sufficiency not re-derived by the reviewer; changes the mixer law | 430 / 430 accept; 4:22 accepts 0 / 30 |
| G_int to the Fiat-Shamir proof string with discarded attempts | none | sketch only | one-proof wrapper | | OPEN |

---------------------------------------------------------------------------------------------------
## 5. The checks: cost and retry rate

### 5.1 Exact check, Algorithm E (host)

Cost, single thread, x86-64 with PCLMULQDQ, shared machine (process CPU seconds / stored matrix;
`rc-exact.md` section 7; rerun by the reviewer at three points within the same figures):

| data words | N | E at 2,048 pads | E at 3,072 pads | BEEP opening CPU, same instance |
|---|---|---|---|---|
| 3,692 | 2^13 | 1.78 s / 42.3 MB | 2.72 s / 64.4 MB | 0.02 s |
| 30,916 | 2^16 | 1.59 s / 38.3 MB | 3.20 s / 57.8 MB | 0.44 s |
| 34,525 | 2^16 | 1.62 s / 39.2 MB (4 threads) | 2.79 s / 59.4 MB | |
| 51,931 | 2^16 | 1.99 s / 43.5 MB | 3.21 s / 65.6 MB | |
| 62,280 | 2^16 | 2.35 s / 46.1 MB | 3.44 s / 70.0 MB | |
| 69,332 | 2^17 | 2.50 s / 47.8 MB | 3.73 s / 72.8 MB | |
| 100,656 | 2^17 | 3.28 s / 55.9 MB | 5.22 s / 84.3 MB | |
| 114,581 | 2^17 | 3.33 s / 59.4 MB | 6.59 s / 90.1 MB | 0.85 s |

Resident-set increase is higher (55 to 130 MB). Against the whole proof (inherited timings of other
runs, indicative): a quarter to four fifths of its CPU at 2^16 and 2^17. The implementation is a
harness module that replays the verifier; it is not a prover API.

Retry rate of E = Pr[(CV) fails]:

| | proved | measured |
|---|---|---|
| seven large circuits, 3,072 pads, stock | <= 2^-17.12 (2^16), 2^-16.87 (2^17) per attempt (Theorem U, INHERITED); Pr[cap] <= 2^-269 | 0 of 88 honest transcripts (exact line); 0 of 230 model instances (red team) |
| seven large circuits, 2,048 pads, stock | none | 0 of 88 (exact line); 0 of 7 (theorem line); 0 of 410 model instances (red team) |
| wallet, 3,072 pads | none | 0 of 30 (stock); 0 of 60 under P_80; 0 of 404 model instances |
| wallet, 2,048 pads | none; a pure mixer-seed failure of probability 2^-326.5 exists (F2) | 0 of 30; 0 of 206 model instances |

Evidence that E decides (CV) (MEASURED): the reviewer's independent checker (own field code, rows
taken from the harness functionals, dense elimination of [B | I]) agrees with E on accept, pad rank,
kernel dimension and leak dimension on 53 of 53 instances: honest, pad collisions, forced words,
all-Boolean fold challenges, lowest positions, degenerate points, P_80 block subsets, adversarial q,
real proofs, at 2^13 and 2^16, at 2,048, 3,072 and P_80. E accepts rank-deficient transcripts whose
extra kernel vectors are data-free (for instance the honest wallet transcript at 2,048 pads: rank
1,274, 12 extra identities, leak 0) and rejects every forced leak with the right leak dimension.

Rank forms R and R' of `rc-exact.md` section 3 are sufficient checks and cheaper in memory (18 to
40 MB); they reject every wallet transcript at 2,048 pads (R) and are not used.

### 5.2 Cheap checks for the wallet (3,072 pads)

| check | when | input | cost (MEASURED on an x86 host with PCLMUL, C test program) | retry |
|---|---|---|---|---|
| M13 | before the commitment | pad selection of the seed | no field arithmetic; 11 to 18 kB; < 0.5 ms | proved <= 2^-12.10 per seed (ideal law; factor 1 + 2^-40.5 for the real sampler); measured 184, 211 and 50 failures in 10^6, 10^6 and 3 x 10^5 selections, every one a mixed word with all 16 pads below 1,280; costs one `Layout::visit` |
| RC13 + 9 nonzero tests | after the proof | challenges, DEEP points, pins, positions | 674,000 to 677,000 field multiplications on uniform positions (including 135 inversions of 254 products), 261,263 on the lowest-positions pair; working memory of the test program 376,208 bytes on uniform positions and **468,496 bytes on the lowest-positions pair**; 4 ms | proved pass rate only >= 2^-8.0487 (Lemma PASS); measured 0 rejections in 4,010 + 7,000 + 300 uniform pairs; a rejection costs a whole proof |

Memory (repair 6): budget 0.47 MB. The 0.26 MB of `rc-cheap.md` is an estimate for a streaming
implementation at typical positions (echelon 102 x 140 field elements); that implementation was not
written, and at special positions the echelon is 102 x 196 to 102 x 203. For scale: opening the 58
level-0 rows costs 475,136 field products, and the low-memory prover already holds the committed
message of 131,072 bytes.

Special positions (MEASURED, reviewer's own RC13): grid of 40 x 38 structured families, 14,918 of
15,190 pass; mutations of the known failing pairs, 1,353 of 1,440 pass; all 140 Boolean
fold-challenge cases rejected by the nonzero test. In every case RC13 passes exactly when
rank_U(T) = rank_U(nc) + 13. The 25 known failing pairs are rejected at 100 of 100 challenge points.
The failing set is not classified: besides "at least 56 level-0 positions below 256" (2^-278.49) the
cheap line found failures with a uniform level-1 set when at least 54 level-0 positions lie in
[0,64) (2^-408.86), which corrects `rp-ks13.md` 5.2 and `rulep.md` 2.2. This is why the check
computes the rank instead of excluding position patterns.

End to end (review): 84 special pairs through RC13 and through the harness row model with an
honest-law mixer; each of the 78 RC13 passes has rank(V G) = rank_U(nc) + 13 and E accepts.

### 5.3 Alternatives, not recommended now

* **M16** for the seven large circuits at 3,072 pads, stock mixer (`rc-cheap.md` 2.3, 3.4): greedy
  column basis of a 108 (110) x (24 + B) slice matrix and one bipartite matching, after the proof.
  Residual c_U rho = 2^-113.21 / -113.30 / -113.83 / -114.27 (2^16) and 2^-112.65 / -113.28 /
  -113.68 (2^17); capped without a liveness assumption 16 c_U rho = 2^-108.65 to 2^-110.27; retry
  <= 2^-17.12 / 2^-16.87. Cost is an estimate (0.2 MB, 10^7 multiplications at the largest size).
  **Not reviewed** (no verdict in `rc-review.md` beyond its constants); its block slices were not
  compared with a prover dump. CONDITIONAL.
* **Rule P_80 with the column-subset form** for the wallet (`rc-exact.md` section 5): subset 4:24,
  0.06 to 0.10 s and 0.75 MB of pivot storage, 430 of 430 accept (4:22: 0 of 30, a sharp threshold
  with no proof of where it lies). It changes the mixer law, hence verifier and proof format; its
  sufficiency proof was not re-derived by the reviewer; total working memory not measured.
* **Rule P_80 + RC13** for the wallet: the same bound as stock + M13 + RC13, with a verifier change.

---------------------------------------------------------------------------------------------------
## 6. The device

What the source says (READ): `lowmem/mod.rs` l.1 "devices with a few megabytes of RAM"; the device
key is about 0.6 MB; no RAM size, stack size or timing is stated anywhere in `crates/hinoki` or in
the key-switch directory. Field products on 32-bit Arm without `std` are linked from the firmware;
their cost is not stated.

Answers.

1. **Exact check on the device: no.** 42 MB (2,048 pads) or 64 MB (3,072).
2. **At 2,048 pads: no check at all for the device.** Cause (red team F1): the level-1 message has
   360 nonzero coordinates and the view has 361 independent functionals of it, so the level-1
   message is determined by the view, rank(V G) = rank(nc) + 7 instead of + 13, and every
   rank-equality check fails with probability 1. (CV) itself held on every transcript measured.
3. **At 3,072 pads: M13 + RC13, plausibly within "a few megabytes", not demonstrated.** 0.47 MB and
   675,000 multiplications on a host; the device figures do not exist. This is the largest
   engineering unknown of the round.
4. **The retry loop on the device** (READ; confirmed again in this consolidation):
   - `device_seed` hashes (draw counter, device random bytes) under a key derived from (key digest,
     instance, advice, inputs); the counter is set to 0 in `LowMemory::enter_device`
     (`lowmem/mod.rs` l.181-191), once per `prove_with_device`. A retry that calls
     `prove_with_device` again and meets a repeating generator reproduces the same attempt: the
     loop spins to the cap. No leak (identical attempt), a liveness failure. **Put the loop inside
     one `enter_device` scope, and hash an attempt index into the seed.**
   - The restart must begin before `self.opening.pad(&witness)` (`prover.rs` l.70-75), otherwise
     the BitZ tail and Pallas pads are reused, which is the kept-mask retry the theorem does not
     cover. `values` is dropped after the Pallas reductions (l.93) and the advice closure is
     consumed, so a restart re-runs `witness_from_advice` or keeps `values`: time or memory.
   - Buffer the proof (about 43 kB) and release nothing before the late check passes; overwrite the
     buffer, pads and masks of a rejected attempt (the device code frees without overwriting).
   - With a failed generator the proof and the retry count are deterministic functions of (witness,
     statement); H2 is false and no theorem applies, as for the unchecked prover.
5. **Do not outsource the check to the host.** A malicious host answers "good" for a bad attempt and
   receives the leaking proof; no cheap certificate for the device is known.

---------------------------------------------------------------------------------------------------
## 7. Red-team findings and required mitigations

| # | finding | status | consequence / mitigation |
|---|---|---|---|
| F1 | wallet at 2,048 pads: rank 1,274, 12 extra data-free identities on every transcript; in the model the equality also fails at 46 pad + mixed blocks (5 extra identities, + 8) and holds from 47 on (one honest instance each); at 2,049 data words the prover has 96 extra identities (2 transcripts); other sizes below 45 blocks not run | MEASURED (prover 5 + 30, model 206; reviewer's checker); the block thresholds MODEL, one instance each | no rank-equality check there; a check must take its target rank from the layout, never from a table; regression test: prove once with the check enabled at every pinned Policy |
| F2 | 2,048 pads, wallet: two mixed words on one pad leak one functional for generic positions and challenges; probability 2^-326.53 | MEASURED in models (red team 5, reviewer 2), PAPER mechanism | far below 2^-100; shows the 2,048-pad wallet layout has no slack; removed by 3,072 pads |
| F3 | a q-blind check is not exact: for an honest datum there is a q with (CV)(q) false; Lemma G0: at most 15 bad values of the first batching scalar | MEASURED (8 instances; reviewer's own construction at 2^13), PAPER | E must use the actual q; the adversarial-q instances are mandatory test vectors; Lemma G0 repair: test the other factors of lambda or charge 31/2^128 (done in section 1.3) |
| F4 | the verifier accepts any valid nonce, not the first | READ (`check_work`); the second-nonce run of the red team (208 of 209 tests pass with all nonces non-first) was not re-run | a nonce re-grind is a retry that keeps the commitment; it verifies, it is not covered by Theorem REJ, and for a q-dependent check it reuses the masks. Forbidden (H8). A proof for a positional re-grind is a sketch only |
| F5 | device seed counter restarts per `prove_with_device` | READ | section 6 item 4 |
| F6 | honest-run testing cannot validate a check (`true` passes) | argument | negative known answers at the level of the public datum (`rc-redteam.md` section 9: 11 instances per pad count with boundary pairs, 8 adversarial-q instances); a test-only entry point taking the pad selection explicitly; two implementations compared on V G and on V iota |
| F7 | a (CV) failure is detectable and exploitable offline by anyone holding the proof | PAPER | proofs of an unchecked prover stay exposed; third parties can run the check |

Required mitigations, in one list:

- M1. Full restart with all seeds fresh on every late-check failure; never a nonce-only retry; never
  release at the cap; never a run-time switch that disables the check.
- M2. M13 only before the commitment, with a fresh seed per redraw.
- M3. Buffer and erase: nothing of a rejected attempt is released; rejected buffers overwritten.
- M4. Device: loop inside one `enter_device` scope, attempt index in the seed hash, restart before
  `opening.pad`.
- M5. The check has the signature (verifier key, instance, proof bytes) -> bool, or an equally
  auditable guarantee that no secret enters it.
- M6. Negative and boundary test vectors (F6), the adversarial-q vectors, mutation tests.
- M7. The nonzero tests on the leading batching scalars and the {0,1} tests on the fold challenges
  in the wallet's late check.
- M8. Wallet: 3,072 pads, with the pad count bound into the frame or key digest (already required by
  `zk-unsalted.md` 8.1 item 8 for any pad-count change).

Not found: an honest transcript with a (CV) failure; a statement, witness or claim vector that
changes Pr[Good] in the model; any effect on soundness (the verifier is unchanged and the checked
prover's proofs are proofs of the unchecked one).

---------------------------------------------------------------------------------------------------
## 8. Open, in order of leverage

1. **From G_int to the Fiat-Shamir proof string with discarded attempts**: distinctness of hash
   inputs across attempts, min-entropy of every input of a discarded attempt, programming for the
   released attempt; and the inherited one-proof wrapper under it. Every bound of this note waits
   on it.
2. **The device**: RC13 and M13 in Rust inside the low-memory prover, peak memory and time on the
   target without carry-less multiply, the loop placement of section 6. Until then "a check the
   hardware wallet can afford" is a design with host measurements.
3. **Liveness of RC13**: a pass-rate bound better than 2^-8.05 (needs a classification of the
   failing position pairs, which the cheap line shows is not the one conjectured earlier).
4. **The inherited algebra of Theorem RC** (Lemma S1', system (W), Proposition C at N = 2^13,
   Theorem R+, Proposition IND): second derivation or machine check.
5. **The row model as a theorem**, and an independent implementation of its data side written from
   `beep/mod.rs`.
6. **A retry bound for E at 2,048 pads** and for the wallet at 3,072 (availability only).
7. **Theorem L**: second complete reading; n_P for the five circuits where it is assumed.
8. **The wallet at 2,048 pads**: a check for the degenerate layout, or a derivation of the 12
   identities; otherwise the wallet has no checked prover at the crate's constant.
9. **M16**: review, comparison of its slices with a prover dump, measured cost; it would replace E
   for the large circuits at 3,072 pads at a small fraction of the cost.
10. **A theorem for the positional nonce re-grind** (cheap retry for the device), or a verifier
    rule "first valid nonce" that closes both the option and the covert channel (a verifier change).
11. Machine check of Lemma FILTER and of the identification of one attempt with the Lean
    experiment; a single Lean statement for the joint law of (retry count, release, abort).
12. Several proofs under one oracle; side channels of the proving arithmetic; malicious verifier.

---------------------------------------------------------------------------------------------------
## 9. Repairs applied in this consolidation (review section 7)

1. Lemma G0: the wallet's late check tests the nine leading batching scalars (the fold challenges
   were already tested), and the bound charges 31/2^128 as well. Exponent 2^-111.79 -> < 2^-111.77.
2. The redraw rule is stated as "every coin the rejected view depends on"; the nonce-only retry is
   named and excluded (sections 1.1, 7). `rc-theorem.md` verdict item 5 ("no earlier layer can be
   kept") is true for seed redraws only.
3. Device loop placement, attempt index, buffering: section 6.
4. Theorem RC names M13 and 3,072 pads as hypotheses.
5. Constants: 4,746 = 4,733 + 13, the 13 rho of condition (N), which RC13 tests; 4,746 is quoted.
   The 2^17 exponents are -113.28 and -113.68 (`rc-theorem.md` truncated them to -113.27, -113.67).
6. RC13 memory: 0.47 MB.
7. Capped and uncapped wallet bounds quoted separately.

Also corrected against the line notes: k* is 58 with the 19 zero-block rows and 39 without (the same
object); the measured RC13 pass counts are 4,010 (review), 7,000 (cheap), 6,000 (`rp-ks13.md`).
`RankCheck.lean`: no statement needed correction; three arithmetic theorems with the constants of
this note and two header paragraphs were added (1,468 lines, 56 `#print axioms` lines, all
`[propext, Classical.choice, Quot.sound]`; `lake build`: 6,731 jobs, success).

Checked in this consolidation with my own script (`rc/consolidate/check.py`, exact rationals except
the M13 sum): every number of sections 0, 3 and 5.2; Lemma LOOP on 15,000 random cases (0
violations, ratio 1.0 attained). Re-run from source on fresh seeds (`rerun.log`): RC13 against the
exact U-level ranks on 300 uniform and 72 structured position pairs (0 disagreements), the two
memory figures, M13 on 300,000 + 100,000 selections. Read again in the source: `check_work`,
`enter_device`, `prove_with_advice`, `prepare_message`, the batching scalars of `prove_or_verify`.
Not re-run: Algorithm E, the 53-instance comparison, the 20,980-pair hunt, the red team's batteries,
the second-nonce test suite.

---------------------------------------------------------------------------------------------------
## 10. Recommendation

**Ship: 3,072 pads, the stock mixer, and the check.**

- **Pad count 3,072** (bound into the frame or key digest). Reason: without it the wallet has no
  check, and the 2,048-pad wallet layout is rank-degenerate with no slack (F1, F2). Cost: every
  proof and fixture changes once; the largest data size per N drops by 1,024 words (payment first
  key keeps 184 words of room); no proof bytes. It is the same change the hybrid already asks for.
- **Stock mixer, not rule P_80.** With the check the rule buys nothing that M13 does not give: the
  wallet bound is the same, the large circuits get 2^-244 from E against 2^-112 from the rule, and
  the rule is a second verifier change with three paper steps between its Lean files and the code.
- **Seven large circuits: Algorithm E after the proof, full restart, cap 16, abort.** Reasons: it is
  exact, it was confirmed against an independent implementation, it needs no rank theory, and it
  can be turned on today at 2,048 pads with no verifier change. Cost: 1.6 to 3.4 s and 38 to 60 MB
  of one host core at 2,048 pads, 2.7 to 6.6 s and 58 to 90 MB at 3,072, per proof; retries are
  rarer than 2^-16.87 where proved and were never observed. M16 could later replace it at 3,072
  pads for about 0.2 MB, once reviewed.
- **Wallet: M13 before the commitment, RC13 with the nonzero tests after the proof, full restart,
  cap 16, abort**, with mitigations M1-M8. Cost on a host: 0.47 MB and 675,000 field
  multiplications per proof; a seed redraw at most once in about 4,400 seeds (proved), about once
  in 5,000 measured. **Conditional on a measurement
  on the device** (item 2 of section 8); if it does not fit, the wallet has no checked prover and
  its clear-view error stays unbounded by proof (measured failures: none).
- State the result as: clear-view zero knowledge of the salted protocol with error below 2^-111 for
  all eight circuits **in the ideal-transcript model, on paper, with the abstract core
  machine-checked**; not as "proved zero knowledge".

## 11. Files

Line notes and review: `rc-theorem.md`, `rc-exact.md`, `rc-cheap.md`, `rc-lean.md`, `rc-redteam.md`,
`rc-review.md`. Lean: `HinokiZK/RankCheck.lean`. Sources, diffs and logs:
`experiments/models/rc/` (README there): `exact/` (Algorithm E: `rc.rs` and the harness diff),
`cheap/` (`rc13.c`, `match.c`), `theorem/` (toy model, numbers, 2,048-pad kernel runs), `redteam/`
(row models with the pad count as a parameter, adversarial q, known answers, `second_nonce.diff`),
`review/` (independent kernel checker `kchk.c`, own RC13 `hunt.c`, own M13, numbers), `lean/`
(brute-force check of the Lean statements), `consolidate/` (`check.py`, `rerun.log`, build log).

---------------------------------------------------------------------------------------------------
## 12. Final audit (a reader who wrote none of the above)

Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/rc/audit/` (session scratch, not kept in
the repository). Nothing under `crates/*/src` was touched; nothing committed.

Done.
* `lake build` with `RankCheck.olean` deleted first: success, 6,731 jobs; 56 `#print axioms` lines of
  `RankCheck`, all `[propext, Classical.choice, Quot.sound]`; the word grep over `HinokiZK/*.lean`
  matches 14 comment lines in 13 files and nothing else. Statements of the headline theorems read
  against section 4 and the document: each says what is claimed and no more.
* Every number of sections 0, 3 and 5.2 recomputed with an own script in exact rationals (the Hall sum
  of M13 included: 2^-12.1045, 1,912 terms, i.e. at most one redraw in 4,403 seeds); Lemma LOOP on
  16,000 further cases with the retry count in the compared object (0 violations, ratio 1 attained),
  and delta_F = sup over events D of |mu(D and G) - nu(D and G)| on 4,000 cases, which is the
  hypothesis form of the Lean theorems. The hypotheses of the three `arith_*` theorems hold for the
  constants of this note.
* Algorithm E rebuilt from `experiments/models/rc/exact/rc.rs` + `harness.diff` on a fresh copy of
  `experiments/rank/`, at 2,048 and at 3,072 pads. Fresh seeds, openings by the crate's code on random
  data and random q: 30 of 30 accepted (6 + 3 + 3 + 3 per pad count at 3,692 / 30,916 / 62,280 /
  114,581); wallet at 2,048 pads rank 1,274 with 12 extra data-free vectors on 6 of 6, rank form
  rejects all 6; model validated entry by entry, 0 mismatches. Forced failing configurations in the
  row model, fresh seeds: 7 of 7 rejected, with the harness's own reference agreeing on rank and leak
  (2^13: colliding selection and a word below 512 with low positions at 2,048 pads, block subsets 7:8
  and 8:20 at 3,072; 2^16: word below 512 at 3,072 (30,916) and at 2,048 (62,280); 2^17: the same at
  3,072 (114,581)); 4 controls accepted. (`pi=collide` at 114,581 does not force a failure, since the
  rule falls back to the honest selection at that size: accepted by E and by the reference.)
* RC13 and M13 recompiled from `cheap/`: 500 of 500 fresh uniform position pairs pass, verdict equal
  to the exact U-level rank statement on all 500; the 25 known failing pairs rejected at 3 fresh
  challenge points each (75 of 75); 676,126 and 261,263 multiplications, 376,208 and 468,496 bytes;
  M13 fails on 82 of 500,000 fresh selections (2^-12.57), each with a dead word.
* Read in the source: `check_work`, `enter_device`, `prove_with_advice` l.66-93, `prepare_message`,
  `random_seed`, the three `gamma[0]` sites, `Layout::visit` and `PAD_WORDS = 2048`.

Corrected by the audit: the F1 row of section 7 (the block thresholds are model results on one
instance each, and the numbers at 46 blocks differ from those at 45).

Not done: no re-derivation of Theorem RC's inherited algebra (R2-R7), of Theorem L or of Theorem U;
Theorem E was re-derived only as linear algebra given the row model; the 53-instance comparison, the
20,980-pair hunt, the red team's model batteries, the adversarial-q instances and the second-nonce
suite were not re-run; M16 and the P_80 column-subset form were not examined; no run with a circuit's
own witness and claim vector, none on a device.
