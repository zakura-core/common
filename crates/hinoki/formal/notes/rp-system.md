# rp-system: impact of rule P_80 ("private reserve") on everything except the hybrid

Scope. Rule P_80 = `PAD_WORDS = 3072` and, in `Layout::visit`, the candidate list of final lane lam is
{pad in [1280, 3072) : pad mod final_lanes != lam} (stock: {pad in [0, PAD_WORDS) : ...}); the patched
`Policy::new` checks `mixed blocks <= selectable - ceil(selectable / final_lanes)` with selectable = 1,792.
Patch text: `formal/experiments/models/rs/mixer/private_reserve_rule.diff` (scratch copy applied by exact
string replacement). The crate itself has `PAD_WORDS = 2048` and the stock rule; **nothing under
`/home/user/common` was modified, no Lean was added (my task names no Lean file), nothing was committed.**

Everything below was run on scratch copies under `/tmp/claude-0/s/819529963963/scratchpad/rp/system/`:
`src-stock3072` (PAD 3072, stock rule), `src-p80` (PAD 3072 + patch), `src-p80-2048` (PAD 2048 + patch with
reserve 1280), compiled into the rank harness (`rank/`, a copy of the existing scratch harness plus my file
`src/experiment_rp.rs`), which includes the crate's own `compact_mask.rs` / `mod.rs` / transcript / field.

Status labels: **PAPER** = proved here on paper from the code; **MEASURED** = exact computation on the real
code (finite sample, not a proof); **NUMERIC** = number computed by my own script; **INHERITED** = statement
of another note that I did not re-derive; **CONDITIONAL**; **OPEN**. Nothing here is machine-checked in Lean.

Pinned circuits (N, data words, mixed blocks B): ks-auth 2^13 3,692 (29) with
`Policy::new(13,[4,7],13,3,3692,Some([12,11]))`; 2^16: 30,916 (242), 34,525 (270), 51,931 (406), 62,280 (487);
2^17: 69,332 (542), 100,656 (787), 114,581 (896), all with
`Policy::new(15|16|17,[6,8],18,3,data,Some([14,10]))` (packed_log = max(arg, ceil_log2(data + PAD_WORDS))).
Candidates per final lane (128 lanes): stock 3,048, P_80 1,778.

## 0. The one structural fact used throughout

**Support inclusion (PAPER).** For the same layout, every selection (pi, scales) that P_80 can output is a
selection the stock rule at PAD 3072 can output: per final lane the pads are distinct and
pad mod final_lanes != lane in both; P_80 adds only pad >= 1280. Hence every statement of the form "for every
selection obeying the two mixer rules" holds under P_80 verbatim. Only statements about the *law* of pi can
change. This splits the nine questions cleanly: (1), (2), the deterministic parts of (3) and (6) are
"for every selection"; (4), (5), the probabilistic part of (6), (7), (8) depend on the law.

## Table

| # | property | changed by P_80? | evidence | residual risk |
|---|---|---|---|---|
| 1 | completeness / opening correctness, <ext(q), G r> = 0, anchors, binding weights | no | PAPER (sec. 1); MEASURED 13 layouts x 3 seeds x 3 builds, all identities true; 13 real prove+verify transcripts at the 8 circuits accepted | the crate unit test `buffered_mixer_matches_the_unbuffered_stream` hard-codes the stock candidate list and FAILS under the patch (must be updated with the rule) |
| 2 | soundness of the PCS and of the whole proof | no (same Security numbers; the bound is for every seed and every committed word) | PAPER (sec. 2): the verifier's check is <q, L_seed m> for a linear map L_seed defined for every m in F^N; seed is absorbed before the challenges; no Security parameter depends on the rule | soundness inherits the crate's own analysis (not re-proved); cross-rule proofs are rejected, not accepted (MEASURED) |
| 3 | pre-opening layers, eps_pre (Theorem L), Theorem RED, simulator S_int | Theorem L: no. RED: only through eps_CV. S_int: must use the same rule (it does, it calls the same `visit`) | PAPER/INHERITED (sec. 3) | eps_CV under P_80 is the hybrid's subject, not covered here |
| 4 | Proposition IND / IND', sampler bias | proof unchanged, constant improves: bias factor 1 + 2^-36.704 (stock 3072, worst circuit) -> 1 + 2^-37.735 | NUMERIC exact rationals (sec. 4) | the IND proof itself is INHERITED; the ideal law it compares to is now the P_80 ideal law |
| 5 | per-word hiding statistics, hypotheses (A), (A7), (N), (B*), nu, K_mix | reuse statistics get worse by the factor 3072/1792 = 1.714; hypotheses on challenges/positions do not depend on the law | NUMERIC + MEASURED on the real mixer (sec. 5) | Hall slack shrinks (free pads 182 at 114,581); see (7) for N = 2^18 |
| 6 | malicious interactive verifier (all fold challenges 1) and Boolean families | row-0 and low-level-0-row variants: removed (probability exactly 0). Low-level-1-row variant: PERSISTS. SH/CAP/BOOL: probability 0 | MEASURED forced runs in both builds (sec. 6) | P_80 is not a fix for the malicious-verifier leak; honest-verifier statement only |
| 7 | capacity | identical accepted data sizes for N <= 2^17 in all profiles; at N = 2^18 with 128 final lanes max data 259,072 -> 227,584 | MEASURED by scanning the real `Policy::new` (sec. 7) | at N = 2^18 the admission check is NOT sufficient for privacy under P_80: counting bound gives a forced rank deficit for B >= 1,669 (PAPER, conditional on the k* formula; not measured, run was killed for memory) |
| 8 | rule at PAD 2048 / smallest (pad, reserve) | at (2048, 1280): 2 circuits rejected, Theorem P's matching impossible for 5 more; certificate needs selectable >= 1,664 (step 128) | NUMERIC own certificate code (sec. 8); MEASURED 5 honest runs at (2048,1280) LEAK = 0 | "no leak observed" at (2048,1280) is one transcript each, not a bound; certificate-only at other pad counts |
| 9 | compatibility, versioning | proofs: incompatible both ways. Key digests, frame, device key, proof length range: bit-identical | MEASURED cross-verification (sec. 9); code reading | silent incompatibility: same key digest, different proof language. Recommend bumping the mixer domain string and binding PAD_WORDS / reserve into the frame or key digest |

## 1. Completeness (PAPER + MEASURED): unchanged

Code: `compact_mask.rs` `mask` writes m = iota(D) + G r: r on [0, PAD), data on [start, N), and for every
visited (pos, pad, scale): m[pos] += scale * r[pad]. `extend_weights(seed, w)` returns ext with
ext[start + i] = w[i] and ext[pad] += scale * w[pos - start] for every visited pos >= start.

Claim: for every seed for which `visit` returns Some, every w, D, r:
<ext(w), iota(D) + G r> = <w, D>. Proof. <ext, iota(D)> = <w, D> since iota(D) is zero on [0, PAD) and ext
equals w on [start, N). For a pad rho, G e_rho = e_rho + sum_{pos in pi^-1(rho)} s(pos) e_pos, so
<ext, G e_rho> = ext[rho] + sum s(pos) ext[pos] = sum s(pos) w[pos - start] + sum s(pos) w[pos - start] = 0
in characteristic 2 (positions in [first_block*FL, start) carry weight 0 on both sides: they are visited by
`mask` but skipped by `extend_weights` and ext is 0 there). No property of pi is used: the identity holds
for any function pos -> (pad, scale), hence for P_80. QED

The verifier recomputes ext with the same `visit`, so prover and verifier agree iff they use the same rule
(sec. 9). Anchors / header binding points / binding weights (`mod.rs`) are computed from the weights after
`extend_weights` and from the transcript; none of them reads pi.

MEASURED (`logs/compl_{p80,stock,p80-2048}.log`, mode rp-compl, the crate's own functions): 8 pinned
layouts + 5 edge layouts (one word, one block, 256 final lanes, lane-capacity), 3 seeds each: every position
>= first_block visited exactly once; pad < PAD_WORDS; pad % FL != lane; per-lane distinct; scale != 0;
<ext(w), mask(D)> = <w, D>; <ext(w), G e_rho> = 0 for all 3,072 pads; ext zero on [PAD, start).
Minimum selected pad: 1,280 under P_80, 0 under stock. Real prove + real verify under P_80: 13 honest
transcripts over the 8 circuits, all accepted (`logs/x6_p80_*.log`).

Unit tests of the included crate files (PAD 3072 scratch copies; test constants that assume 2,048 pads
adjusted, proptest-only modules disabled; `logs/unittest_*.log`): stock3072 16/16 pass; P_80 15/16, the
failure is `compact_mask::tests::buffered_mixer_matches_the_unbuffered_stream`, whose reference
re-implementation enumerates `(0..PAD_WORDS)` - expected, the test pins the stock rule. The whole-crate test
suite and the stored proof fixtures were not run by me.

## 2. Soundness (PAPER, relative to the crate's existing soundness analysis): unchanged

1. For a fixed seed, ext(q) = U_seed^T q for the linear map U_seed: F^N -> F^active,
   (U_seed m)[i] = m[start + i] + scale(start + i) * m[pad(start + i)], so that <ext(q), m> = <q, U_seed m>
   for all q and m. This is defined for **every** m in F^N, not
   only for honestly masked ones. So the statement the BEEP opening proves, "<ext_seed(q), m> = claim for
   the committed m", is the evaluation claim for the well-defined word D* := U_seed m. A cheating prover
   who commits an arbitrary m and picks an arbitrary seed is bound to D* exactly as under the stock rule.
   The rule only changes which linear map U_seed is, not the structure of the argument.
2. Order: the seed is in the proof header and is absorbed into the opening transcript together with the
   root before any opening challenge is drawn; the extended weights are absorbed (`absorb_fields(&weights)`)
   before the proximity challenges. Unchanged by the patch.
3. `Security`/`Policy` (positions, Johnson slack logs, list size, fold_work, batch_work, query counts,
   fold_sample_bits, binding_samples, grinding bits) are functions of the code parameters and packed_log.
   PAD_WORDS enters only through packed_log and the admission checks; the reserve enters only the new
   admission check. MEASURED: frame and key-digest policy part identical in both builds for all 8 circuits.
4. The zero region [PAD, first_block*FL), first_block and the final words are layout facts, identical.
   The final-word consistency checks are linear checks on the committed word; they do not read pi.
5. "Does a public block of never-reused pads help a cheating prover?" No: the prover already chooses all
   of m including [0, 3072), and the seed. Coordinates [0, 1280) now have ext = 0 **for every q**
   (no position maps there), i.e. the opening never constrains m[0..1280) through q. That is harmless for
   binding of D* (D* does not depend on m[0..1280)), and the proximity test still covers the whole codeword.
   It does mean 1,280 committed words are free for the prover; they carry no statement.

Not claimed: I did not re-prove the BEEP soundness bound; the argument is that its hypotheses and
parameters are untouched and its conclusion is per (m, seed).

## 3. Pre-opening layers, Theorem RED, S_int

* Theorem L of clearview.md (eps_pre <= n_P 2^-260.99): INHERITED; its proof concerns the layers before the
  opening and contains no reference to `visit`; unchanged.
* Theorem RED (eps_int <= eps_pre + eps_CV): the reduction is rule-agnostic; the rule enters only eps_CV
  (clear-view event of the opening), which is the hybrid's subject.
* S_int builds G from the public seed with the verifier's `visit`; under P_80 it must use the P_80 `visit`.
  Nothing else in the simulator reads the candidate list.
* Deterministic lemmas quantified over all selections obeying the two rules (Prop D Boolean case, Prop F,
  Lemma U, Theorem K, Theorem F, SZ''): transfer by support inclusion (sec. 0). Their generic-J parts that
  were only *measured* on stock mixers (Prop D: 320 stock mixers) are not re-measured here.

## 4. Proposition IND / sampler bias (NUMERIC, exact)

The stream parsing is identical (8 bytes index, 16 bytes scale per position, same order); only
`remaining` changes: 3048 - i -> 1778 - i. The IND argument (INHERITED) bounds the likelihood ratio of the
real sampler (u64 mod remaining) against the ideal per-lane uniform injection. Exact max ratio - 1 over the
whole selection (`scripts/num_stats.py`, `logs/num_stats.log`):

| circuit | B | stock (3072) | P_80 |
|---|---|---|---|
| ks-auth | 29 | 2^-41.622 | 2^-42.367 |
| 30,916 | 242 | 2^-38.498 | 2^-39.405 |
| 34,525 | 270 | 2^-38.342 | 2^-39.280 |
| 51,931 | 406 | 2^-37.736 | 2^-38.717 |
| 62,280 | 487 | 2^-37.483 | 2^-38.465 |
| 69,332 | 542 | 2^-37.337 | 2^-38.302 |
| 100,656 | 787 | 2^-36.864 | 2^-37.880 |
| 114,581 | 896 | 2^-36.704 | 2^-37.735 |

Per draw: 1 + remaining/2^64: 2^-52.426 -> 2^-53.204. At lane capacity B = 1,778: 2^-37.303. So the bias
factor is smaller under P_80 for every pinned circuit. The scale sampler is untouched.

## 5. Reuse statistics and hypotheses

Exact formulas (`logs/num_stats.log`), confirmed on the real mixer over 20 seeds (`logs/stat_*.log`):

| statistic | stock 3072 | P_80 |
|---|---|---|
| pads ever selected | 3,072 | 1,792 |
| Pr[two coordinates of one block share a pad] | 1/3072.19 | 1/1792.11 |
| expected colliding pairs, word (16) / block (128) | 0.0391 / 2.646 | 0.0670 / 4.535 |
| expected distinct pads, word / block | 15.961 / 125.39 | 15.933 / 123.57 |
| mean load of a selectable pad at 114,581 | 37.3 | 64.0 |
| lane fill B / candidates at 114,581 | 0.294 | 0.504 |
| distinct pads on one level-0 lane, 30,916 | 1478.6 | 1230.6 |
| distinct pads on one level-1 lane, 30,916 | 2245.5 | 1616.1 |
| Hall free pads (Theorem P requirement system), 30,916 / 114,581 | 1090 / 422 (*) | 850 / 182 |

(*) stock column of sec. 6 of num_stats.log uses a 1,024-word reserve inside the candidates.

So every pure "how many independent pads cover this object" statistic is worse under P_80, by about
3072/1792. What P_80 buys instead is that the 1,280 reserve pads appear in the view only as themselves.
Within a lane pads are still drawn without replacement, so a single lane never collides.

Hypotheses: (N), (A), (A7), (B7)/(B*), (C), (D2), (D3), nu, kappa are conditions on challenges, positions
and layout (read in r3k-rederive.md sec. 2 and rankstmt.md); none is a statement about the law of pi.
K_mix is a function of positions/challenges. They did not "silently" use the stock law. Where the law is
used is the matching/union bound (r3k-rederive 9.2, Theorem P) - the hybrid's subject. The Rado/counting
cap rank(V G) <= 3072 is unchanged; under P_80 there is an additional cap, see sec. 7.

Observed discrepancy in rs-mixer.md sec. 2: its P_80 "free" column (834, 806, 670, 589, 520, 275, 166)
corresponds to 128 pad words; with 112 selectable pad words my count is 850, 822, 686, 605, 536, 291, 182.
The note's numbers are the smaller (conservative) ones.

## 6. Malicious interactive verifier and Boolean families (MEASURED)

Forced runs, real prover, exact left kernel, same seed in both builds (`logs/x6_{stock,p80}_l1{js,ks}.log`).
LEAK = dimension of view relations beyond the structural ones. "pred" = my prediction counting only data
words m[128b+127] whose pad is in the clear (a lower bound on LEAK).

| forcing | 30,916 stock | 30,916 P_80 | ks-auth stock | ks-auth P_80 |
|---|---|---|---|---|
| honest | 0 | 0 | 0 | 0 |
| all 7 fold challenges = 1, honest positions | 0 | 0 | 0 | 0 |
| + level-0 row 0 opened | 2 (pred 2) | 0 (pred 0) | 0 (pred 0) | 0 (pred 0) |
| + low level-0 rows | 48 (pred 48) | 0 (pred 0) | 12 (pred 6) | 0 (pred 0) |
| + low level-1 rows | 10 (pred 6) | **5** (pred 3) | 1 (pred 1) | **2** (pred 2) |
| + both | 56 (pred 52) | **5** (pred 3) | 6 (pred 6) | **2** (pred 2) |

Reading: P_80 removes the row-0 / low-level-0 variants exactly (no P_80 candidate lies below 1,280, and a
low level-0 row set reveals pads >= 1,280 only if rows [0,128) were all opened; there are 58 / 38 queries),
but low level-1 rows reveal pads 128k + 16l' + 15 for k < 16, of which 42 (ks-auth: 98) are P_80 candidates
of final lane 127; with all fold challenges 1 the final word of block b is m[128b+127] + its pad term, so
the data word leaks. Per block probability 42/1778; Pr[at least one word] 0.998 at 30,916. The excess of
the measured LEAK over my prediction (10 vs 6, 12 vs 6, 5 vs 3) is not explained by me (OPEN, minor).

Probability of these position/challenge patterns for an honest (Fiat-Shamir / uniform) verifier
(`logs/num_misc.log`): all seven fold challenges Boolean 2^-890; level-1 set containing [0,16): 2^-202.9
(2^16), 2^-218.9 (2^17), 2^-133.6 (2^13). So this matters only for a malicious interactive verifier.

SH(b), CAP(b), BOOL(g,b) of rankstmt.md sec. 6 need mixed coordinates with pads below 16*2^b <= 512:
probability exactly 0 under P_80 (PAPER, from the candidate list). Dead-word event: 0. TB-type events
(t whole blocks on t+1 pads) get likelier by (3048/1778)^(128t) but stay negligible: union term at t = 7,
B = 896: 2^-7548 -> 2^-6858.

Margins (synthetic extra opened level-0 rows until the first leak; one transcript each;
`logs/margin_*.log`): 30,916 under P_80 first leak at 120 extra rows (stock reference 120); ks-auth 116
(stock reference 116). In both the leak appears exactly when the pad rank reaches 3,072, i.e. the margin is
set by the total pad count, not by the selectable count. The other margin families (low rows, mixed), the margins at 62,280 and 114,581, and the P_80 runs with structured honest-challenge position sets (low, alias, coset, block) were started but not finished in the time available: NOT MEASURED.

## 7. Capacity (MEASURED on the real `Policy::new`, all data sizes scanned)

`logs/cap_{stock,p80,p80-2048}.log`. Accepted data sizes are contiguous from 1 to max; the mixer runs at max.

| profile | N | stock 3072 max data | P_80 max data |
|---|---|---|---|
| recovery 6-8 ~ 14-10, k3, g18 | 2^12..2^17 | 1,024 / 5,120 / 13,312 / 29,696 / 62,464 / 128,000 | same |
| | 2^18 | 259,072 (2,024 blocks) | 227,584 (1,778 blocks = lane capacity) |
| ks-auth 4-7 ~ 12-11, k3, g13 | 2^12..2^17 | same six values | same; 2^18 rejected in both (view_count > 3,072) |
| default 6-8 k3 g18 | as recovery | | 2^18: 259,072 -> 227,584 |
| default 6-7 k4 (256 final lanes) | all | N - 3,072 | same (no change even at 2^18) |

For N <= 2^17 the binding constraint is N - PAD_WORDS (data + pads must fit), 1,000 blocks at most, below
the lane capacity 1,778, so P_80 changes nothing. Headroom of the pinned circuits (blocks used / lane
capacity 1,778): 29, 242, 270, 406, 487, 542, 787, 896: the largest uses 50.4 %. All eight are accepted
under P_80 with the same N, first_block, view_count, frame and key-digest policy part.

**N = 2^18 under P_80: admission is not sufficient (PAPER counting bound, CONDITIONAL; not measured).**
Under P_80 the columns of V G indexed by reserve pads are the columns of V itself restricted to [0,1280).
Their rank is at most 2 (header pins) + 14 (coefficient rows) + 2 (level-1 pins) + 16*38 (each opened
level-0 lane restricted to 80 rows) + 82 (DEEP values) + 10 (final words of blocks 0..9) + 80 (level-1
lanes restricted to 10 rows x 8 lanes) = 798, so rank(V G) <= 1,792 + 798 = 2,590. With the kernel count
of the pinned circuits extrapolated to 2^18 (n = 2,980, k* = 28 + 5 + Z + 1, Z = 2,024 - B) the clear view
needs rank n - k* = 922 + B. Hence for B >= 1,669 (data > 213,504 words) the view must have at least
B - 1,668 extra relations (110 at the admitted maximum 227,584), whereas the stock rule's cap is 3,072.
Theorem P's requirement system has no slack long before that (free pads negative from about 1,100 blocks
with the 2^17 requirement system, `logs/cert_run3.log` part C). I tried to measure 2^18 directly; the run
was killed for memory, so this is not measured. None of the eight pinned circuits is at 2^18.
Consequence: if P_80 ships, the admission check should also refuse N = 2^18 (or cap B far lower) until a
2^18 requirement system is analysed.

REPAIRED after review (`rp-review.md` M1, repair 5). The guard of the patch, "mixed blocks <= 1,778", is
necessary for `visit` and NOT sufficient for the analysis. The proofs need in addition:
(a) 16 nu <= 1,280 with nu = (level-0 queries) + 2 + s_0 + s_1 + s_2 + s_3: nu = 63 / 64 / 80 for the
    three pinned profiles, zero slack at the 4-7~12-11 profile; a policy with nu > 80 passes the guard
    and is outside Corollary P13 / Theorem KS_P;
(b) number of groups <= 1,792: 112 + 8 kappa + (B - kappa) for system (F), 112 + 8 B for the all-words
    system (W); the N = 2^18 case above is an instance;
(c) at the 6-8~14-10 profile at least kappa = 84 mixed blocks (10,752 data words); smaller circuits at
    that profile pass the guard and have no eps_CV statement.
None of this affects the eight pinned circuits. Rule P_80 is analysed for those eight Policies only and
`RESERVE_WORDS = 1280` is a constant tied to them. Understated above: against the repository as it is
(2,048 pads) the largest data size per N drops by 1,024 words; payment first key has 62,280 + 3,072 =
65,352 of 65,536, 184 words of room before N doubles.

## 8. PAD_WORDS = 2048 and the smallest (pad, reserve) (NUMERIC, own code `scripts/cert_p.py`)

My code reproduces all 16 entries of rs-mixer.md 5.1 to 4 decimals (`logs/cert_run1.log`); leading term
(i,j,h) = (0,2,0) = C(8B,2) * SP / CAND^32, exact rational; the float part is a log-sum with every term
rounded up. Certificate over data sizes at (3072, 1280): 2^13: 2^-329.86 .. 2^-319.03; 2^16: 2^-316.88 ..
2^-311.81; 2^17: .. 2^-309.74 at the admitted maximum 128,000 (`logs/cert_run3.log`).

At (2048, 1280): 768 selectable pads, 762 candidates per lane.
* `Policy::new` REJECTS 100,656 (787 blocks) and 114,581 (896 blocks); max data at 2^17 is 97,536; nothing
  at 2^18 (MEASURED, `logs/cap_p80-2048.log`).
* Theorem P's matching cannot exist for the five other large circuits: groups to match 934 / 962 / 1,098 /
  1,179 / 1,248 > 768 selectable pads; the certificate is void (> 1). Only ks-auth keeps a certificate
  (2^-282.06, 280 groups).
* MEASURED honest transcripts at (2048, 1280), one each: ks-auth, 30,916, 51,931, 62,280, 69,332: all
  verified, LEAK = 0 (`logs/x6_p80-2048_*.log`). So the rule does not visibly break there, but the proof of
  the rank statement does not apply, and two production circuits do not fit. Rule P_80 does not make sense
  at 2,048 pads.

Scan PAD 2048..3200 step 128 (`logs/cert_run2.log`; bits = log2 of the certificate, worst circuit):

| reserve | smallest PAD (step 128) with certificate < 2^-120 | value there | fails just below because |
|---|---|---|---|
| 1,280 (all eight circuits) | 2,944 | 2^-306.74 | 2,816: 114,581 has groups 1,608 > 1,536 selectable |
| 1,024 (2^16 / 2^17 circuits only; 2^13 needs nu = 80 reserve words) | 2,816 | 2^-310.05 | 2,688: 114,581 free 41, certificate > 1 |
| 1,152 (2^16 / 2^17 only) | 2,816 | 2^-306.74 | |
| 1,408 (all eight) | 3,072 | 2^-306.74 | |

The certificate is essentially a threshold in the number of free pads: once the matching has a few dozen
spare pads it is at 2^-306 or below; there is no regime between "void" and "far below 2^-120" on this grid.
The step is 128; I did not resolve finer. These are statements about the Hall certificate only: nu, kmax
and the group counts at other pad counts come from my re-implementation of the requirement system
(`scripts/cert_run2.py`), and the rest of the chain (hybrid constants) was not re-derived at other sizes.

## 9. Compatibility and versioning (MEASURED + code reading)

* Cross verification (`logs/xver.log`, ks-auth and 30,916): P_80 -> P_80 ACCEPT, stock -> stock ACCEPT,
  P_80 prover -> stock verifier REJECT, stock prover -> P_80 verifier REJECT. Proof lengths are in the
  accepted range of both.
* What binds the rule into the transcript: only the extended weights (`absorb_fields(&weights)` after
  `extend_weights` in the "Halo2 BEEP opening v1" transcript) and, implicitly, the final check. The rule is
  **not** in the frame (`[packed_log|0xC0, query_work, lanes, rates, ...]`), not in `update_key_digest`,
  not in `key_digest` ("zcash/halo2-hinoki/key/v2"), not in the serialized Policy / device key, and the
  mixer domain string "Halo2 BEEP compact mixer v1" is unchanged by the patch. For the same seed both rules
  read the same stream and produce the same scales; only the pads differ.
* Consequence: verifying keys and key digests are bit-identical before and after the rule change
  (MEASURED: frame and key-digest policy part equal in both builds), while every proof made under one rule
  fails under the other. Stored fixtures (`src/proof/tests/*.proof`, `*_proof.bin`) and any pinned proof
  bytes would stop verifying; pinned key digests would not change. PAD_WORDS itself (2048 -> 3072) is
  visible only through packed_log / first_block, again not through an explicit field.
* Recommendation: no soundness or ZK argument needs a domain bump (cross-rule proofs are rejected), but for
  hygiene bump the mixer domain string to v2 and bind PAD_WORDS and the reserve into the frame or the key
  digest, so that a rule mismatch shows up as a key mismatch instead of an unexplained proof failure, and
  update the unit test of sec. 1.

## 10. Not done / limits

* No Lean. No whole-crate test run, no end-to-end circuit proof; the harness exercises the BEEP opening
  layer with the crate's own prover and verifier.
* Honest-transcript LEAK = 0 under P_80: 13 transcripts (1-3 per circuit). Finite sample.
* The hybrid / eps_CV under P_80 is another task's subject.
* N = 2^18 under P_80: counting argument only, not measured.
* Certificate tails are float64 log-sums (rounded up) with exact leading terms.

## 11. Files

All under `/tmp/claude-0/s/819529963963/scratchpad/rp/system/`: `src-stock3072/`, `src-p80/`, `src-p80-2048/`
(scratch crate files), `rank/src/experiment_rp.rs` (modes rp-cap, rp-compl, rp-stat, rp-l1pred, rp-prove,
rp-verify), `scripts/{geo.sh,runA.sh,runBCD.sh,num_stats.py,num_misc.py,cert_p.py,cert_run1.py,cert_run2.py,cert_run3.py}`,
`logs/` (build_*, compl_*, cap_*, stat_*, num_stats, num_misc, cert_run1..3, xver, x6_*, margin_*, unittest_*).
