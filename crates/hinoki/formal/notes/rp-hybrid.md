# rp-hybrid: impact of the mixer rule P_80 ("private reserve") on the unsalted level-0 (hybrid) results

Line "hybrid" of the round "formally prove the mixer rule change, and tell me its impacts on the rest of
the system". Question of this line: every tier-1 and tier-2 statement about removing the level-0 Merkle
leaf salts (`real3072.md`, `r3k-rederive.md`, `r3k-circuits.md`, `r3k-cert.md`, `r3k-tier2.md`,
`hybrid.md`) was proved for the STOCK selection law of `Layout::visit` at 3,072 pads. Which of them
survive under rule P_80, with which numbers, and does anything get worse?

Nothing under `crates/*/src`, no Lean file and no document was changed by this line; nothing was
committed. Everything of mine is under `/tmp/claude-0/s/819529963963/scratchpad/rp/hybrid/` (section 13).
The rule exists only in scratch copies of the crate sources.

Status words. PROVED: complete paper argument in this note from the stated hypotheses (one author, no
review). PROVED-MOD X: complete except for the named hypothesis X. INHERITED: taken from an earlier
note, read by me, not re-derived; I say which note. LAW-FREE: an inherited statement whose proof I
re-read line by line for one question only: does it use the law of the pad selection pi, or only a
fixed pi; the proof itself is not re-derived. CERTIFIED: number produced by my own script; I say whether
the arithmetic is exact (rationals / integers) or an outward-rounded float sum. MEASURED / RUN: exact
computation on finitely many transcripts of the executing prover of a SCRATCH build; evidence for those
transcripts only, no probability content. MACHINE-CHECKED: a named Lean theorem of an earlier round,
used exactly as it stands. OPEN: neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**What is not proved or not done, first.**

1. **No part of this line is machine-checked** (one exception after review: the matching tail of the
   pinned circuits, see the repair note in 3.3). My task names no Lean file, so I added none. The Lean
   statements that exist (section 9) are abstract (leaf hop, composition, arithmetic brackets) and say
   nothing about Hinoki's matrices or about the selection law; they are unaffected by the rule and
   remain usable exactly as before. Tier 1 under the rule is a paper proof, as tier 1 under the stock
   rule is.
2. **Every tier-1 number is a bound in the product experiment of Proposition IND** (pi, scales,
   positions, field challenges independent; challenges uniform given the positions). Proposition IND is
   INHERITED (`t100-indep.md`; restated for the real schedule in `r3k-tier2.md` section 4). Under the
   rule its only change is the sampler constant (section 1). It is a hypothesis of everything below.
3. **The challenge-side lemmas are INHERITED, not re-derived here**: the row model, Lemma 5.1,
   Theorem F, the lane lemma, Proposition C, the degree counts (c_P, c_K), Steps 1-5 and 7-8 of Theorem
   KS. I re-read each for its use of the law of pi (section 2: none uses it) and took its statement as
   it stands in `real3072.md`. In particular the qualifiers Q5-Q8 of `real3072.md` are unchanged:
   N = 2^17 has no table-level model check; the device and low-memory prover paths of key-switch
   authorization were not examined.
4. **The matching tail of circuits 1-7 is CERTIFIED twice**, neither time as an exact rational sum: an
   outward-rounded float64 log-sum (2^-310.05 for the worst pinned circuit, leading terms exact) and an
   integer-only upper bound (< 2^-307, no floating point in the bound). For key-switch authorization the
   tail is an exact rational sum (2^-319.956). All of them sit 190 bits below the term that decides the
   result.
5. **The rule is not in the repository.** I compiled it in scratch copies and ran the crate's prover
   and verifier with it (sections 10, 11): that is evidence that the patch does what the theorem
   assumes, not a statement about shipped code. `PAD_WORDS` in the tree is 2,048.
6. **A4 (clear-view zero knowledge) is OPEN**, so the absolute form of tier 2 stays CONDITIONAL. The
   rule improves one ingredient of A4, the rank statement (CV), in another line (`rankstmt.md` 3.4,
   `rs-mixer.md` 5); at N = 2^13 that ingredient is still conditional on H51. The RELATIVE form of
   tier 2 uses neither A4 nor H51, with or without the rule.
7. **The relative form compares the hybrid under the rule with the SALTED protocol under the same
   rule**, not with the stock salted protocol.
8. The level-1 tree keeps its salts in the hybrid. The two-tier criterion for BOTH trees unsalted is
   not met and the rule does not change that (section 8).
9. Not covered, as before: a prover that chooses its seeds, several proofs under one oracle, several
   openings of one commitment, soundness of the changed protocols, BLAKE2s as it is, quantum queries.

**What is established** (paper; product experiment; one honest proof; stock prover path;
`PAD_WORDS` = 3,072; rule P_80: the candidate list of final lane lam is
{pad in [1,280, 3,072) : pad mod 128 != lam}; protocol P_h of `hybrid.md` section 1 on top of it):

| # | circuit | data words | N | tier 1 under P_80: Pr[E_0] <= (add eps_coll) | stock 3,072 (`real3072.md`) | largest k with Pr[some unopened level-0 row has d_x <= k] <= the same number: rule / stock | tier 2 relative, Q = 2^64 / 2^100 / 2^128 | criterion (level 0) met under the rule, on paper? |
|---|---|---|---|---|---|---|---|---|
| 1 | IronwoodJoinSplit<2>, recovery | 30,916 | 2^16 | **2^-113.188** | 2^-113.188 | 10 / 7 | 2^-172.2 / -136.2 / -108.2 | **yes**; qualifiers below |
| 2 | OrchardRecovery | 34,525 | 2^16 | **2^-113.275** | 2^-113.275 | 10 / 7 | same | yes |
| 3 | SaplingRecovery | 51,931 | 2^16 | **2^-113.792** | 2^-113.792 | 10 / 7 | same | yes |
| 4 | payment, first key | 62,280 | 2^16 | **2^-114.220** | 2^-114.220 | 10 / 7 | same | yes |
| 5 | IronwoodJoinSplit<5>, recovery | 69,332 | 2^17 | **2^-112.649** | 2^-112.649 | 10 / 7 | 2^-171.2 / -135.2 / -107.2 | yes; N = 2^17 qualifier Q7 |
| 6 | payment, second key | 100,656 | 2^17 | **2^-113.274** | 2^-113.274 | 10 / 7 | same | yes; Q7 |
| 7 | key-switch validity | 114,581 | 2^17 | **2^-113.673** | 2^-113.673 | 10 / 7 | same | yes; Q7 |
| 8 | key-switch authorization | 3,692 | 2^13 | **2^-114.949** (Theorem KS_P) | 2^-114.949 + 2^-127.17 | 8 / 1 (stock: d_x <= 2 has 2^-111.72) | 2^-176.8 / -140.8 / -112.8 | yes, **stock prover path only** (Q8); no use of H51 |

Reading.

* **Tier 1 survives for all eight circuits, with the same headline numbers to three decimals.** The
  numbers are the challenge term c rho of two determinant degrees, which does not involve the mixer.
  What the rule changes is the matching part: from 2^-163 .. 2^-184 (circuits 1-7) and 2^-127.18
  (circuit 8) to below 2^-307 for every circuit. PROVED-MOD Proposition IND and the INHERITED
  challenge-side lemmas (sections 3, 4).
* **The proofs get simpler.** Under the rule no mixed coordinate can land on a reserved pad, so there
  are no dead words; the reserve of the proofs (words [0,64) for circuits 1-7, [0,80) for circuit 8)
  lies inside the private region; the Hall property holds for every admissible block set at once with
  failure 2^-307, so the convolution sum_j p_{n-j} Q_j of Theorem G collapses to p_1 + Q_n and the
  question "may K_mix depend on the positions" (Corollary FIX, (M2) of `hybrid.md`) disappears.
* **The bounds get better in the slack, not in the headline.** The row condition can be raised from
  d_x >= 2 to d_x >= 11 (circuits 1-7; stock: 8) and to d_x >= 9 (circuit 8; stock: 2, and 3 only at
  2^-111.72) without changing the bound. Key-switch authorization loses its dependence on the 2^-127
  dead-word tail, which was the thinnest margin of the stock analysis.
* **Nothing gets worse for the hybrid.** I looked for a loss in every place where the candidate set
  (3,048 -> 1,778 per lane) or the number of spendable pads (2,048 resp. 1,776 -> 1,792) enters:
  counting (at most 1,610 left vertices against 1,792 pads; holds up to 1,000 mixed blocks, i.e. for
  every data size with N <= 2^17), `Policy::new` (896 <= 1,778), the sampler bias (smaller), Lemma K
  and Lemma KP of tier 2 (they become deterministic). One refinement is lost and is not needed: the
  E_D form of Theorem KS wants 81 reserved words and the private region has exactly 80 (section 4.2).
* **Tier 2 is unchanged to four decimals**, and two of its terms become exact: under the rule every
  level-0 row has pad-rank 16 and every pair of rows has pair rank 16, for every pi in the support and
  ALL scales (Lemma K_P, section 5). The position-free leaf's collision term delta_0 drops from
  2^-849.6 .. 2^-861.6 to at most 2^-2011 (2^-2013 / 2^-2011 / 2^-2023 at N = 2^16 / 2^17 / 2^13).
* **The level-1 floor (2^-65.70) is not moved by the rule** (section 8): its upper-bound half
  (d <= 7 - k_pos for the alias rows) holds for every pad selection whatsoever, and the forced instance
  still has d = 1 under the rule at all three N (MEASURED). The hybrid keeps the level-1 salts, so the
  floor does not enter it.

Qualifiers of the word "yes" (all inherited from `real3072.md` section 0 except Q9, Q10):
Q1 paper proofs modulo Proposition IND, not machine-checked. Q2 "comparable to salts" in the relative
form; the absolute form needs A4. Q3 neither `PAD_WORDS` = 3,072, nor the rule, nor the unsalted leaf
is in the code. Q4 one proof, honest prover, fresh independent seeds, stock prover path. Q5 row model
validated on finitely many transcripts. Q6 data sizes of circuits 2, 3 have no digest fixture. Q7
N = 2^17: reviewer's re-derivation of the stock theorem only, no table-level model check. Q8 device
and low-memory paths not examined; the device prover must implement the same candidate list. **Q9 the
challenge-side lemmas are inherited, not re-derived in this line.** **Q10 the comparison protocol of
the relative form is the salted protocol with the same rule.**

---------------------------------------------------------------------------------------------------
## 1. The rule and the law of pi under it

### 1.1 The rule (READ: `private_reserve_rule.diff`; RUN on scratch copies)

`compact_mask.rs`: `PAD_WORDS = 3072`, new `RESERVE_WORDS = 1280`, and in `Layout::visit` the candidate
list of a lane is `(RESERVE_WORDS..PAD_WORDS).filter(|i| i % self.final_lanes != lane)`. `mod.rs`
(`Policy::new`): `hidden_pads_per_lane = selectable - selectable.div_ceil(final_lanes)` with
`selectable = PAD_WORDS - RESERVE_WORDS`. Nothing else: the XOF stream, the order of the lanes, the
partial Fisher-Yates step `j = i + u64 % remaining`, the scale sampling, `mask`, `extend_weights` and
the frame are unchanged. `scripts/apply_rule.py` applies exactly these three replacements to a copy of
`crates/hinoki/src` (the diff of the copy against the tree is these lines and nothing else).

Consequences read off the code:

* Every final lane (final_lanes = 128 for all eight circuits) has 1,792 - 14 = **1,778 candidates**
  (each residue class mod 128 has 14 pads in [1,280, 3,072)); `visit` needs one candidate per mixed
  block of the lane, so it needs B <= 1,778 (B = number of mixed blocks; 29 .. 896 for the pinned
  circuits, at most 1,000 for any N <= 2^17).
* The pads [0, 1,280) (the words a < 80, all 16 level-0 lanes of each) are never selected: the cluster
  {j} u pi^-1(j) of such a pad is the singleton {j}. **m[j] = r_j is used nowhere else.**
* `extend_weights` still satisfies <ext(q), G r> = 0 for every r (the same visitor drives `mask` and
  `extend_weights`), so the claim relation of the opening is untouched.
* `Policy::new` with the patch accepts all eight pinned sizes and returns the same layout, query
  counts, fold samples, view counts and FRAME BYTES as the stock 3,072-pad build (RUN, the crate's own
  `Policy::new` in the scratch build: `logs/policy_p80.log`; identical to the table of `real3072.md`
  section 1). So N, kb = first_block/128, the number of mixed blocks and every degree count are
  unchanged.

### 1.2 Lemma 1_P (law of pi under the rule; PROVED from the patched code, ideal-stream model)

Assume the XOF output is a uniform byte string (the conclusion of Proposition IND for the mixer
stream; INHERITED). Write pi_lam(i) for the pad of the i-th mixed position of lane lam,
C_lam := {p in [1,280, 3,072) : p mod 128 != lam}, |C_lam| = 1,778. Under the idealised draw
"j uniform in [i, len)":

(i) pi_lam is a uniformly random injection {0..B-1} -> C_lam; (ii) pi_0, .., pi_127 are independent;
(iii) the restriction of pi_lam to any subset of the positions of the lane is a uniform injection of
that subset into C_lam. For the real draw `u64 % rem` (rem <= 1,778): each value has probability at
most (1/rem)(1 + rem/2^64), hence for EVERY event A of pi

    Pr_real[A] <= exp(128 B 1,778 / 2^64) Pr_ideal[A] <= (1 + 2^-36.2) Pr_ideal[A]     (B <= 1,000),

2^-36.40 for B = 896, 2^-41.3 for B = 29. (Stock: 3,048 in place of 1,778; the rule lowers the bias.)

Proof. As Lemma 1 of `r3k-cert.md` with the candidate list replaced: after step i of a partial
Fisher-Yates the prefix `available[0..=i]` is a uniform arrangement of i + 1 distinct elements of the
list; the 8-byte reads are disjoint segments of the stream; scale retries only move the read offset.
(iii) is the exchangeability of a uniform injection. The list is a function of the lane only. QED

Proposition IND under the rule: its statement about pi becomes "pi has the law of Lemma 1_P up to the
factor 1 + 2^-36". Its proof (distinct hash inputs, fresh streams) does not look inside `visit`; the
mixer digest, its label and the number of bytes consumed per position are unchanged. INHERITED with
this one substitution.

MEASURED (own checker `c/rk.c`, check M, on every dump of section 10): the mixer list of the scratch
prover has 128 B triples, each position of [first_block, N) once, every pad in [1,280, 3,072), pad mod
128 != position mod 128, injective per final lane, nonzero scales.

---------------------------------------------------------------------------------------------------
## 2. Where the law of pi enters the hybrid results: the complete list

I went through `real3072.md` sections 2-4 and their sources statement by statement. "Law" = the
distribution of pi; "support" = which pads a mixed position can have; "fixed pi" = the statement is
for an arbitrary fixed pi (then it holds for every pi in the support of P_80, which is a subset of
the stock support).

| statement (source) | what it uses of pi | under P_80 |
|---|---|---|
| Row model, tables of 1.5 / 3 (`r3k-rederive.md`) | G for a fixed pi (the form (G r)[pos] = s(pos) r_pi(pos)) | unchanged. LAW-FREE |
| 5.1 upper bound a <= rank_U(nc) + 13; identities (I0)-(I3); Proposition C | fixed pi; ext_s(q) G = 0 | unchanged. LAW-FREE |
| conditions (N), (A), (B7), (C), (D2), (D3); Lemma 5.1; Theorem F; lane lemma 5.2 | nothing (functionals on F^U) | unchanged; c_P unchanged. LAW-FREE |
| the cap kappa <= 84 / 86 on K_mix (rank of D1 on the 24 pad blocks) | nothing | unchanged. LAW-FREE |
| Lemma P, Lemma T | nothing (linear algebra and independent scalars) | unchanged. LAW-FREE |
| Theorem R+ (scales) | fixed pi through the clusters; scales uniform nonzero | unchanged; singleton clusters are the "pad" case with an empty sum. LAW-FREE (section 6) |
| 9.1: an unmatched left vertex costs one unit of rank | fixed pi; a mixed coordinate on a reserved pad is not an edge | **changes in our favour**: no mixed coordinate is on a reserved pad (support) |
| 9.2 / Lemma 3, Lemma 4, Theorem U of `r3k-cert.md`: the tails p_t | **the law** (uniform injection per lane into 3,048 candidates of which 1,016 are reserved) | **re-derived**: Theorem U_P, section 3 |
| Corollary FIX (`r3k-cert.md`): one fixed K_mix suffices | independence of pi and (positions, challenges) | still true; no longer needed (Theorem U_P is uniform over K_mix and its tail is 2^-307) |
| Theorem G composition (10.2 of `r3k-rederive.md`): sum_j p_{n-j} Q_j | pi independent of the rest; p_t | **re-derived**: Theorem G_P, section 4.1 |
| Theorem KS Step 6 and 5.4 (`r3k-circuits.md`): one graph, reserve [0, 1,296), tail p_t | **the law** (reserve hits with probability 1,286/3,048 per coordinate) | **re-derived**: Theorem KS_P, section 4.2; the reserve becomes [0, 1,280) |
| Theorem KS Steps 1-5, 7, 8 | fixed pi | unchanged. LAW-FREE |
| Proposition IND / IND' | the sampler | constant 3,048 -> 1,778 (section 1.2) |
| Lemma K (tier 2, Fiat-Shamir hop) | fixed pi; scales | **becomes deterministic**: Lemma K_P, section 5 |
| Lemma KP, Theorem PF (tier 2, position-free leaf) | fixed pi; scales | **becomes deterministic** (section 5) |
| leaf hops, PRG hop, conversion (tier 2) | nothing ("outside E_0" only) | unchanged |
| Lemma UB / Proposition FL (level-1 floor) | upper bound: every pi; lower bound: a matching tail of the 2,048-pad stand-in | section 8 |

So exactly three computations had to be redone (the two matching tails and the compositions on top of
them) and two tier-2 lemmas restated. Everything else is a statement about functionals on F^U or about
a fixed pi.

---------------------------------------------------------------------------------------------------
## 3. The matching under the rule

### 3.1 The graph (circuits 1-7)

Notation of `r3k-rederive.md` sections 8, 9. Private pads: [0, 1,280) = the words [0, 80). Selectable
pads: [1,280, 3,072), 1,792 of them, = the words [80, 192) (112 words). The reserve of the proof is
A0 = [0, 64) (it carries hypothesis (a) of Theorem F through condition (A): 63 slice vectors independent
on [0,63) at N = 2^16; 64 on [0,64) at N = 2^17). K1 = [0,24) u K_mix with |K_mix| <= kappa (84 at
N = 2^16, 86 at N = 2^17), a function of positions and challenges.

    Sigma*_P := all 1,280 private pads (every lane of every word a < 80)
                + one coordinate for each left vertex of M_P(pi, K_mix),

    M_P(pi, K_mix):  left   the 112 selectable pad words            (neighbours: their own 16 pads)
                            the 8 words of each block of K_mix      (neighbours: pi(c) for its 16 coordinates c)
                            one vertex per mixed block outside K_mix (neighbours: pi(c) for its 128 coordinates)
                     right  the 1,792 selectable pads.

Differences to the stock graph: the pad words [64, 80), which were left vertices competing for their
own pads, are private now and go into Sigma* with all their lanes; the right side shrinks from 2,048
to 1,792 pads; **every mixed coordinate is an edge** (under the stock rule a coordinate with
pi(c) < 1,024 was not).

Hypotheses of Theorem F for Sigma*_P: (a) all 16 lanes of the words of A0 are in Sigma*_P (A0 is inside
the private region); (b) every word of K1 is covered (words [0,80): all lanes; words [80,192) and the
words of K_mix: their left-vertex coordinate), D1 -> F^K1 injective by the choice of K1; (c) every block
of K_U has a covered word. The lane lemma is proved on the words of A0 and Lam_x can only shrink when
Sigma* grows, so dim Lam_x <= 4 holds for Sigma*_P. Both lemmas are LAW-FREE and are used as they stand.

Sigma := Sigma*_P minus the coordinates of the t unmatched left vertices of a maximum matching is a
partial transversal of the pad clusters: the private pads are 1,280 distinct singleton clusters; the
matched coordinates lie in pairwise distinct clusters of selectable pads. So, as in 9.1,
rank(T''_x on Sigma) >= rank(T''_x on Sigma*_P) - t(pi, K_mix). t(pi) := max over K_mix with at most
kappa blocks; a function of pi alone.

Counting: at most 112 + 8 kappa + (B - kappa) left vertices: 942 / 970 / 1,106 / 1,187 (circuits 1-4),
1,256 / 1,501 / 1,610 (circuits 5-7), against 1,792 pads. With B = 1,000 (the largest B for which
`visit` runs at N = 2^17): 1,714.

### 3.2 Theorem U_P (PROVED; ideal law of Lemma 1_P)

For B mixed blocks and cap kappa, for every t >= 1,

    Pr_ideal[ t(pi) >= t ]  <=  p_t^P :=
        sum over 0 <= i <= 112, 0 <= j <= 8 kappa, 0 <= h <= B - ceil(j/8),
                 tau := i + j + h - t,   max(16 i, 1) <= tau <= 1,792,   2 tau - 16 i <= E := 16 j + 128 h
        of  C(112, i) C(8 B, j) C(B - ceil(j/8), h) C(1,792 - 16 i, tau - 16 i) min(1, (tau/1,778)^E),

and Pr_real <= (1 + 2^-36) p_t^P. No independence between pi and K_mix is used.

Proof. Deficiency >= t for some K_mix iff some left set S of M_P(pi, K_mix) has |N(S)| <= |S| - t
(defect form of Hall's theorem). Take S inclusion-minimal with this property. Then |N(S)| = |S| - t
(otherwise delete any vertex: the smaller set still violates; S has at least two vertices because a
single vertex has a neighbour) and every pad of N(S) has at least two neighbours in S (otherwise delete
its unique neighbour). Let S consist of i pad words, a set J of j words of K_mix blocks and a set H of
h block vertices; T := N(S), tau := |T| = i + j + h - t. T contains the 16 i own pads of the pad words,
so tau >= 16 i. The blocks of J belong to K_mix and H avoids K_mix, so the E = 16 j + 128 h mixed
coordinates of J u H are distinct positions, at most one per (block, final lane), and **all of them are
mapped into T** (under the rule every coordinate is an edge). Hence tau >= 1 as soon as E >= 1, and
E = 0 is impossible (then S consists of pad words only and |N(S)| = 16 i > i - t). A pad of T owned by
a pad word of S has one neighbour among the pad words and needs one mixed coordinate; every other pad
of T needs two: 16 i + 2 (tau - 16 i) = 2 tau - 16 i <= E. For fixed (J, H, T): in one final lane the m
coordinates of J u H receive a uniform injection into the 1,778 candidates of the lane (Lemma 1_P
(iii)), of which at most tau lie in T: probability prod_{c<m} (tau - c)^+/(1,778 - c) <= (tau/1,778)^m
for tau <= 1,778; lanes are independent (Lemma 1_P (ii)); so the probability is at most
min(1, (tau/1,778)^E). Number of configurations that can occur for SOME K_mix: C(112, i) for the pad
words; at most C(8 B, j) for J (j <= 8 kappa because J lies in at most kappa blocks); at most
C(B - ceil(j/8), h) for H (J meets at least ceil(j/8) blocks and H avoids them); C(1,792 - 16 i,
tau - 16 i) for the pads of T that are not own pads. Union bound. QED

Compared with 9.2 of `r3k-rederive.md` the only differences are 112 for 128, 1,792 for 2,048, and the
probability (tau/1,778)^E in place of ((1,016 + tau)/3,048)^E. The second is what matters: with tau = 0
the stock term is 3^-16 per dead word, the new one is 0.

Theorem U_P is the restriction of Theorem P of `rs-mixer.md` 5.1 to t = 1, rw = 80 and the hybrid's
class (kmax = kappa), extended to t >= 2. I derived it from the patched code and the stock 9.2 before
comparing; the formula for t = 1 coincides with that of `rs-mixer.md`, and my code reproduces its table
(kmax = 128 / 96 / 29, rw = 80 and 64: ten entries, all to the printed three decimals;
`num/match_p.log`, last block).

### 3.3 Numbers (CERTIFIED; own code)

`num/match_p.py` (float64 log2-sum; tables from `decimal` at 40 digits; every table entry rounded up
by 2e-9 bit; sum relative to the largest term times 1 + 1e-9; the leading term recomputed as an exact
rational): log2 p_t^P <=

| B, kappa | circuit | t = 1 | t = 2 | t = 3 | terms (t = 1) |
|---|---|---|---|---|---|
| 242, 84 | 1 (30,916) | -313.829 | -477.233 | -641.053 | 3,785,979 |
| 270, 84 | 2 (34,525) | -313.513 | -476.759 | -640.421 | 4,485,797 |
| 406, 84 | 3 (51,931) | -312.336 | -474.993 | -638.066 | 8,385,276 |
| 487, 84 | 4 (62,280) | -311.811 | -474.205 | -637.015 | 11,102,075 |
| 488, 84 | any N = 2^16 size | -311.805 | -474.196 | -637.003 | 11,137,454 |
| 542, 86 | 5 (69,332) | -311.502 | -473.742 | -636.398 | 13,561,493 |
| 787, 86 | 6 (100,656) | -310.426 | -472.128 | -634.245 | 24,506,398 |
| 896, 86 | 7 (114,581) | **-310.051** | -471.566 | -633.496 | 30,261,951 |
| 1,000, 86 | any N = 2^17 size | -309.735 | -471.091 | -632.862 | 36,262,249 |

In every case the sum equals its largest term to four decimals: (i, j, h) = (0, t + 1, 0), tau = 1:
"t + 1 words of K_mix blocks with all their 16 (t + 1) coordinates on one pad",
C(8B, t+1) 1,792 / 1,778^(16 (t+1)), exact rationals in the log. (Stock: p_1 = 2^-14.37, p_11 = 2^-184.12
for circuit 1.)

`num/cert_int.py`, a second evaluation of p_1^P with **no floating point in the bound**: log2 of a
binomial is bounded by the bit length of the exact integer; log2(1,778/tau) >= a_tau/4096 with a_tau
verified by the exact integer inequality 2^a_tau tau^4096 <= 1,778^4096; each term is then at most
2^(k/64) with an integer k computed in int64; the histogram of k is summed in exact rationals with
verified rational upper bounds of 2^(r/64). It visits the same index set (identical term counts) and
gives

    p_1^P < 2^-311 / -310 / -309 / -309 (circuits 1-4),  2^-308 / -307 / -307 (circuits 5-7),  2^-307 (B = 1,000).

The 3 to 4 bits lost against the float sum are the bit-length rounding of four binomials. I use
**p_1^P <= 2^-307** for all seven circuits below. Since Pr[t >= t0] <= Pr[t >= 1], no p_t with t >= 2 is
needed.

REPAIRED after review (`rp-review.md` repair 4). For the seven pinned circuits and circuit 8 the tail is
covered by MACHINE-CHECKED bounds that are stronger than this certificate: p_1^P is the sum pPriv of
`HinokiZK/PrivateReserve.lean` with kmax = kappa, pPriv is monotone in kmax (non-negative terms) and
kappa <= 96, so `pPriv_le_311` (N = 2^16, NMB <= 487), `pPriv_le_310` (N = 2^17, NMB <= 896) and
`pPriv_le_319` (N = 2^13) give p_1^P <= 2^-311 / 2^-310 and p_1^KS <= 2^-319, for the abstract model under
the ideal law. The integer certificate 2^-307 and the float value 2^-309.7 remain the only evidence for
the data-size-free statement at N = 2^17 with up to B = 1,000 mixed blocks, which Lean does not cover
(its bound stops at NMB = 896). Every number below computed with 2^-307 is unchanged in its printed
digits.

Toy check of the union bound (`num/toy.py`, same graph structure at small sizes, 100,000 to 200,000
samples of the ideal law per parameter set, maximum over K_mix by brute force): 6 parameter sets, 12
comparisons, Monte Carlo frequency <= formula in each (the formula is loose there, as a union bound is).
Monte Carlo of the real-size graphs under the ideal law of the rule (`c/mc.c`, `logs/mc.log`): deficiency
0 and no dead word in 20,000 samples of the circuit-8 graph and 3,000 / 2,000 / 2,000 / 1,000 samples at
B = 242 / 487 / 896 / 1,000 (the same code with the stock law and the 1,296-pad reserve of Theorem KS
finds 3 dead words in 20,000 samples, consistent with the stock p_1 = 2^-11.77). These samples cannot
see 2^-307; they check the graph construction.

---------------------------------------------------------------------------------------------------
## 4. Tier 1 under the rule

Notation: F = GF(2^128), rho := 1/(2^128 - 1), V the matrix of all clear BEEP values, G = G(pi, s) the
linear part pads -> message, d_x := rank[V G; R_x G] - rank(V G) for an unopened level-0 row x,
E_0 := {some unopened level-0 row has d_x <= 1}.

**Hypotheses, all of them.**

* (H1_P) Product experiment under the rule: (i) pi has the law of Lemma 1_P up to the factor
  1 + 2^-36 and is independent of the rest; (ii) the scales are independent, uniform on F \ {0},
  independent of the rest; (iii) given both position sets the field challenges are independent and
  uniform on F (x_0 uniform on F \ {0}). The conclusion of Proposition IND (INHERITED; ideal-hash
  model, honest prover, one proof, fresh independent seeds) with the sampler constant of section 1.2.
* (H2) The row model of the BEEP opening (`r3k-rederive.md` 1.5, section 3). INHERITED. It does not
  depend on how pi is chosen.
* (H3_P) `PAD_WORDS` = 3,072, rule P_80, the layout of `real3072.md` section 1 (RUN: unchanged under
  the rule).
* (H4) The challenge-side statements as proved in the cited notes, INHERITED and LAW-FREE:
  for circuits 1-7 the Proposition of `r3k-rederive.md` 10.1 in the form "for every position set,
  EVERY pi, all scales, outside E_ch: d_x >= 16 - dim Lam_x - t - delta_s(x) - delta_d(x), dim Lam_x <= 4"
  for any coordinate set Sigma* that satisfies (a), (b), (c) of Theorem F and contains all lanes of A0,
  with t the number of its coordinates removed to reach a partial transversal; Pr[E_ch] <= c_P rho;
  Theorem R+ and Proposition C. For circuit 8 Steps 1-5, 7, 8 of Theorem KS (`r3k-circuits.md` 5.3).
  For N = 2^17 these rest on the reviewer's re-derivation recorded in `real3072.md` (Q7).

### 4.1 Theorem G_P (circuits 1-7; PROVED-MOD (H1_P), (H2), (H4))

Policy of ladder 6-8~14-10, recursive_k 3, query work 18, N = 2^16 or 2^17, `PAD_WORDS` = 3,072, rule
P_80, at least kappa mixed blocks. In the product experiment, for every position set of both trees and
every integer k with 1 <= k <= 11:

    Pr[ some unopened level-0 row has d_x <= k ]  <=  c_P rho + (1 + 2^-36) p_1^P + Q_{12-k},

    c_P = 13 + deg(A) + 60 (kb + kappa - 1) + 39 + 15 + 18 + 2,
    N = 2^16:  deg(A) = 7,502, kappa = 84, Q_n = min(1, 262,106 C(1,466, n) rho^n),
    N = 2^17:  deg(A) = 7,686, kappa = 86, Q_n = min(1, 524,250 C(1,982, n) rho^n),
    p_1^P as in Theorem U_P (<= 2^-307).

In particular (k = 1) Pr[E_0] <= c_P rho + (1 + 2^-36) p_1^P + Q_11.

Proof. Fix the position sets. Outside E_ch (probability <= c_P rho; E_ch does not involve pi, the
scales or the 13 chosen batching scalars) choose K_mix as in section 8 of `r3k-rederive.md` and Sigma*_P
as in 3.1; it satisfies the hypotheses of Theorem F and contains all lanes of A0. By (H4) every
unopened row has d_x >= 12 - t(pi) - delta_s(x) - delta_d(x). So

    {some d_x <= k} is contained in E_ch u {t(pi) >= 1} u {not E_ch, t(pi) = 0, some x has delta_s(x) + delta_d(x) >= 12 - k}.

Pr[t(pi) >= 1] <= (1 + 2^-36) p_1^P (Theorem U_P; t(pi) is the maximum over all K_mix, so no relation
between K_mix and pi is needed). On {t(pi) = 0} the set Sigma = Sigma*_P is a partial transversal, a
function of (pi, positions, challenges); Theorem R+ gives Pr[delta_s(x) >= a | pi, positions,
challenges] <= C(1,453, a) rho^a (1,969 at N = 2^17; k is bounded by the number of rows of T''_x, which
does not depend on Sigma, so the larger Sigma*_P does not change the constant) and Proposition C gives Pr[delta_d(x) >= b | all but
the 13 scalars] <= C(13, b) 2^(-128 b); as in 10.2 of `r3k-rederive.md` the union over the rows is at
most Q_n conditionally on (pi, positions, the other challenges), hence unconditionally. QED

Numbers (CERTIFIED, exact rationals with p_1^P replaced by 2^-307: `num/tier.py`, `num/tier.log`):

| # | data | kb | c_P | c_P rho | k = 1 (E_0) | k = 2 | k = 10 | k = 11 |
|---|---|---|---|---|---|---|---|---|
| 1 | 30,916 | 270 | 28,769 | 2^-113.188 | **2^-113.188** | 2^-113.188 | 2^-113.188 | 2^-99.48 |
| 2 | 34,525 | 242 | 27,089 | 2^-113.275 | **2^-113.275** | same | same | 2^-99.48 |
| 3 | 51,931 | 106 | 18,929 | 2^-113.792 | **2^-113.792** | same | same | 2^-99.48 |
| 4 | 62,280 | 25 | 14,069 | 2^-114.220 | **2^-114.220** | same | same | 2^-99.48 |
| 5 | 69,332 | 482 | 41,793 | 2^-112.649 | **2^-112.649** | same | same | 2^-98.05 |
| 6 | 100,656 | 237 | 27,093 | 2^-113.274 | **2^-113.274** | same | same | 2^-98.05 |
| 7 | 114,581 | 128 | 20,553 | 2^-113.673 | **2^-113.673** | same | same | 2^-98.05 |

Q_1 = 2^-99.48 / 2^-98.05, Q_2 = 2^-217.97 / 2^-216.10. The k = 11 column is the scale term Q_1, a union
over 2^18 / 2^19 rows; it is not a mixer term and the rule cannot improve it.

Independence of the measured data sizes (the analogue of `real3072.md` section 2): for every data size
of this ladder with N = 2^16 and at least 84 mixed blocks, c_P <= 38,249 and Pr[E_0] <= 2^-112.777; for
N = 2^17 and at least 86 mixed blocks, c_P <= 69,153 and Pr[E_0] <= 2^-111.922. Under the stock rule the
second statement was CONDITIONAL on a matching tail at up to 1,000 blocks that only one author had
computed; under the rule that tail is the last line of the table of 3.3 (2^-309.7, integer certificate
< 2^-307), so the statement is now on the same footing as the per-circuit ones.

### 4.2 Theorem KS_P (circuit 8, key-switch authorization; PROVED-MOD (H1_P), (H2), (H4))

Policy of ladder 4-7~12-11, recursive_k 3, query work 13, N = 2^13, 3,692 data words (fold samples 5^7,
58 / 33 queries, 29 mixed blocks = 232 mixed words), `PAD_WORDS` = 3,072, rule P_80.

The stock proof (`r3k-circuits.md` 5.3) reserves A0 = [0, 81) (1,296 pads). Under the rule take

    A0_P := [0, 80)  =  the private region, exactly.

What each step needs of A0, re-read:

* Step 3 (the six sources) and Step 4 (fold-through): condition (A), "the nu <= 80 slice vectors are
  independent on the words a < 80", and that all 16 lanes of the words a < 80 are in Sigma*. Holds for
  A0_P. LAW-FREE.
* Step 5 (lane lemma), the part used by the theorem: dim Lam_x <= 4 always. Its proof takes the slice
  vectors as independent on A0 ((A)), writes ev_x on A0 in terms of them when it lies in their span,
  and uses that ev_x and the <= 58 positional vectors, at <= 59 distinct points, are independent on a
  prefix of at least 59 words. All of this holds on 80 words. What does NOT survive is the refinement
  "dim Lam_x = 1 outside E_D(x)": with nu = 80 the slice vectors span F^80, so ev_x is always in their
  span on A0_P and case (ii) is the only case. That refinement needs an 81st reserved word. It enters
  only the E_D form of `r3k-circuits.md` 5.6, which "is only needed below 2,816 pads"; statement (c) of
  Theorem KS, which is what `real3072.md` uses, never uses it. **Rule P_80 has zero slack here:
  1,280 = 16 nu for this circuit.** If the E_D form were ever wanted for this circuit the constant would
  have to be 1,296 (P_81), or the word 80 used as a reserved selectable word (then a mixed coordinate
  can land on its 16 pads; not analysed).
* Step 6 (matching) under the rule. One graph, a function of pi only: left = the 112 selectable pad
  words [80, 192) and all 232 mixed words (344 vertices); right = the 1,792 selectable pads; a pad word
  is joined to its own 16 pads, a mixed word to the pads of its 16 coordinates, ALL of which are
  selectable. Sigma* := the 1,280 private pads, the matched coordinate of every matched vertex, one
  coordinate of every unmatched vertex; Sigma := Sigma* minus the t(pi) coordinates of unmatched
  vertices; a partial transversal as in 3.1.

**Theorem KS_P.** In the product experiment, for every position set:

    (a) outside a challenge event of probability <= c_K rho, for every pi in the support of the rule and
        all scales: d_x >= 10 - t(pi) - delta_s(x) - delta_d(x) for every unopened level-0 row x;
    (c) for 1 <= k <= 9:  Pr[some unopened level-0 row has d_x <= k] <= c_K rho + (1 + 2^-41) p_1^KS + Q_{10-k},
        c_K = 7 + 79 * 107 + 18 + 9 = 8,487,   Q_n = min(1, 8,192 C(1,422, n) rho^n),
        p_t^KS := sum over i <= 112, j <= 232, tau := i + j - t, max(16 i, 1) <= tau <= 1,792
                  of C(112, i) C(232, j) C(1,792 - 16 i, tau - 16 i) min(1, (tau/1,778)^(16 j)).

Proof. (a) Steps 1-5, 7, 8 of `r3k-circuits.md` with A0_P and the graph above (they are statements for
a fixed pi; (H4)). (c) Deficiency >= t gives S with |N(S)| <= |S| - t; shrink S to |N(S)| = |S| - t and
put T := N(S); with i pad words and j mixed words in S, T contains the 16 i own pads and every one of
the 16 j coordinates of the mixed words is mapped into T (rule); the 16 coordinates of a word lie in 16
different final lanes and a lane holds at most 29 of the coordinates; Lemma 1_P gives the factor;
union over (I, J, T). Then split as in Theorem G_P: E_ch, {t >= 1}, {t = 0 and some row has
delta >= 10 - k} (Theorem R+ with k <= 1,416, Lemma T with 6 scalars, union over <= 8,192 rows). The
bias factor is exp(3,712 * 1,778/2^64) < 1 + 2^-41. QED

Numbers (CERTIFIED, exact rationals, `num/tier.py`): p_1^KS = 2^-319.956 (leading term (i, j) = (0, 2):
two mixed words with all 32 coordinates on one pad), p_2^KS = 2^-486.43, p_3^KS = 2^-653.33;
c_K rho = 2^-114.949; Q_1 = 2^-104.53, Q_2 = 2^-223.05.

    Pr[E_0] <= 2^-114.949                      (stock: 2^-114.949 + 2^-127.17)
    Pr[some unopened level-0 row has d_x <= k] <= 2^-114.949 for k <= 8;   2^-104.53 for k = 9
                                               (stock: 2^-111.72 for k = 2; above 2^-100 from k = 3 on).

Nothing here uses Lemma 5.1, (B7), block slices or H51; those belong to the rank statement (CV) at
N = 2^13, not to the bad event E_0.

### 4.3 The row condition, stated once

Under the hypotheses above, with probability at least 1 - (the number of the table) - eps_coll over one
honest proof, EVERY unopened level-0 row x has d_x >= 2 (indeed d_x >= 11 for circuits 1-7 and d_x >= 9
for circuit 8): given the whole clear view and the data, the row is uniform on an affine space of
dimension d_x over GF(2^128), so it has at least 2 free field elements (256 bits of min-entropy) and in
particular is not recomputable from the view. This is the tier-1 half of the criterion for the level-0
tree. d_x >= 3 holds with the same probability.

---------------------------------------------------------------------------------------------------
## 5. Tier 2 under the rule

### 5.1 Lemma K_P (PROVED; replaces Lemma K and Lemma KP under the rule)

Let pi be any pad selection in the support of rule P_rw with rw >= 2 (no mixed position has its pad
below 16 rw), and let the scales be arbitrary (zero allowed). Under (A3-fft) (the committed row is the
direct evaluation row_x[l] = sum_a m[16 a + l] X_a(alpha_x)):

    (i)   for every level-0 row x:                rank(R_x G) = 16;
    (ii)  for every pair x != y of level-0 rows:  rank((R_x + R_y) G) = 16;
    (iii) for every set X of at most rw distinct level-0 rows: rank of the 16 |X| functionals
          {R_x G : x in X} is 16 |X|.

Proof. For a pad j = 16 a + l with a < rw the cluster of j is {j}, so column j of R_x G is column j of
R_x: entry (lane l', pad 16 a + l) = [l = l'] X_a(alpha_x). The 16 |X| x 16 rw submatrix on the private
pads is therefore I_16 (x) (X_a(alpha_x))_{x in X, a < rw}. The matrix (X_a(alpha_x))_{x, a < |X|} is a
Vandermonde matrix in the distinct points alpha_x = from_bits(x) times an invertible triangular matrix
(deg X_a = a; inherited property of the basis, used in the same way in `hyb-pair.md`), hence of rank |X|:
(iii), and (i) is |X| = 1 (X_0 = 1). (ii): the same submatrix for
R_x + R_y on the pads of word 1 is (X_1(alpha_x) + X_1(alpha_y)) I_16 = from_bits(x xor y) I_16 != 0
(X_1(alpha) = alpha). QED

Consequences, with the pads uniform: for every pi of the rule and all scales, every level-0 row is
uniform on F^16 a priori (max_sigma Pr_r[row_x = sigma] = |F|^-16 = 2^-2048, against Lemma K's
2^-256 (1 + 2^-760) on average over the scales); Pr_r[row_x = row_y] = 2^-2048 for x != y (Lemma C of
`hyb-pair.md`: the probability is 0 or |F|^-rho_xy; against Lemma KP's 2^-886.63 on average); any 80
level-0 rows are jointly uniform a priori. These are a-priori statements (not given the view); they are
what the Fiat-Shamir hop and the collision term use.

MEASURED: `c/rk.c` checks on every level-0 probe row of every dump that the columns of the 1,280
private pads are 0 off the lane diagonal, 1 on word 0 and from_bits(x) on word 1 (section 10: 0
violations).

### 5.2 The hops (`hybrid.md` section 4, `r3k-tier2.md` section 6): what depends on the mixer

| hop | uses of the mixer | under P_80 |
|---|---|---|
| Proposition IND' (tier 1 only needs the law; tier 2 needs "scales uniform nonzero, independent of pi, pads, data") | the sampler | TV constant 128 B 3,048/2^64 -> 128 B 1,778/2^64 (<= 2^-36.4) |
| G_0 -> G_1 PRG | none | unchanged: n_seed Q_X/2^256. The rule draws no new seed and reads the same number of stream bytes |
| G_1 -> G_2 Fiat-Shamir programming (Lemma F) | the end of the path argument: guessing row_0, by Lemma K "for every pad selection" | Lemma K_P: the term Q_B 2^-256 (1 + 2^-760) becomes Q_B 2^-2048. The "+1" for the prover's own evaluation of X at the mixer digest stays |
| G_2 -> G_3 salted level-1 hop | none (no property of the level-1 rows is used) | unchanged |
| G_3 -> G_4 level-0 hop | "outside E_0" (tier 1); position-free leaf: delta_0 from Lemma KP / Theorem PF | position-bound: unchanged. Position-free: delta_0 <= C(n0, 2) 2^-2048 = 2^-2013 / 2^-2011 / 2^-2023 (N = 2^16 / 2^17 / 2^13), against 2^-851.6 / 2^-849.6 / 2^-861.6 |
| conversion Conv, salted side (eps_prg^s, eps_fs^s, eps_conv) | none | unchanged; the salted comparison protocol is P_s WITH the rule |
| G_4 -> G_5 (A4) | the clear view's law depends on the rule | OPEN as before; see section 0 item 6 |

So nothing in the hop sequence depends on the LAW of the pad selection; two hops used a statement "for
every pad selection, on average over the scales", and under the rule both hold for every pad selection
and every scale vector.

**Theorem REL-3072_P / HYB-3072_P.** Statements of `real3072.md` section 4 with E_0 bounded by section 4
of this note and

    eps_fs^h  = Q_B 2^-2048 + ( d0 Q_N + (1 + n_g) Q_T + n_fin (Q_X + 1) ) / 2^256,
    delta_0  <= C(n0, 2) 2^-2048                                    (position-free leaf only),

all other terms unchanged. PROVED-MOD the hypotheses of `real3072.md` section 4 ((M_h'), (A2),
(A3-read'), (A3-fft), the inherited hop structure) and Lemma K_P. Every term is at most the
corresponding stock term, so **the stock bound Delta_rel remains a valid bound under the rule** and so
do the MACHINE-CHECKED integer-exponent brackets of `HybridReal.Numbers` (they are upper bounds of the
stock formulas).

Numbers (CERTIFIED, exact rationals, own script `num/tier2.py`, which first reproduces the twelve stock
entries of `real3072.md` section 4 to the printed two decimals): log2 Delta_rel at Q = 2^64 / 2^100 /
2^128, all budgets Q, n_seed = 6:

| geometry | leaf | measured envelope (n_fin <= 2^11, n_g <= 2^9) | stated fallback (n_fin <= 2^20, n_g <= 2^12) | change against stock |
|---|---|---|---|---|
| N = 2^16 | position-bound | -172.667 / -136.667 / -108.667 | -170.603 / -134.603 / -106.603 | 2e-6 bit |
| N = 2^16 | position-free | -172.185 / -136.185 / -108.185 | -170.473 / -134.473 / -106.473 | 2e-6 |
| N = 2^17 | position-bound | -171.672 / -135.672 / -107.672 | -170.296 / -134.296 / -106.296 | 1e-6 |
| N = 2^17 | position-free | -171.189 / -135.189 / -107.189 | -170.090 / -134.090 / -106.090 | 8e-7 |
| N = 2^13 | position-bound | -177.142 / -141.142 / -113.142 | -170.978 / -134.978 / -106.978 | 5e-5 |
| N = 2^13 | position-free | -176.792 / -140.792 / -112.792 | -170.972 / -134.972 / -106.972 | 4e-5 |

The measured envelope (finalisations and grinds per proof) was measured on stock builds; the rule does
not change the transcript schedule (same absorptions, squeezes, grinds), so I use it unchanged; I did
not re-measure it.

---------------------------------------------------------------------------------------------------
## 6. The law-free lemmas, re-read

For each I state what the proof uses and why the rule does not touch it. I did not re-derive them.

* **Lemma P** (`r3k-rederive.md` section 4): a fixed k x k matrix W and independent scalars m_i with point
  probabilities <= r: Pr[corank(W + diag(m)) >= d] <= C(k, d) r^d. Pure linear algebra; no pi.
* **Lemma T**: rows v_i = w_i + m_i u_i with u_i independent modulo R and w_i adapted; reduces to Lemma P.
  No pi.
* **Theorem R+**: T'' scale-free, pi FIXED, Sigma a partial transversal of the pad clusters,
  k = rank(T'' on Sigma), scales independent uniform on F \ {0}: Pr_s[rank(T'' G(s)) <= k - d] <=
  C(k, d) rho^d. The proof writes column j of Phi G(s) as Phi[:, j] + sum_{pos in pi^-1(j)} s(pos)
  Phi[:, pos] and treats two cases for the chosen coordinate sigma_i of cluster j_i: a mixed position
  (then its own scale is the fresh variable) or the pad itself (then an auxiliary multiplier mu_i is
  introduced). A private pad is the second case with an EMPTY sum: the column is u_i, multiplied by
  mu_i it is 0 + mu_i u_i, and the argument goes through verbatim. So the theorem holds for every pi of
  the rule, with the same constant. It never uses how pi was drawn.
* **Proposition C** (13 batching scalars; 6 in Theorem KS Step 8): identities between functionals of m,
  composed with G for a fixed pi; randomness = the scalars. No pi-law.
* **Corollary FIX** (`r3k-cert.md`): for omega independent of pi and any rule K1 = kappa(omega),
  Pr[def(pi, K1(omega)) >= t] <= p_t^fix. Its hypothesis (independence) is part of (H1_P) and its proof
  (condition on omega) is unchanged, so it is true under the rule with p_t^fix <= p_t^P. It is not used:
  Theorem U_P is uniform over K_mix and already at 2^-307.
* **Lemma 2 of `r3k-cert.md`** (monotonicity in K and in the number of blocks): graph-theoretic plus
  Lemma 1 (iii); holds under the rule with Lemma 1_P (iii). Not used (every circuit has its own row in
  3.3).

Own exhaustive checks of Lemma P / Lemma T exist in the earlier rounds (`num/small.py` of
`r3k-rederive.md`, `py/lemmas.py` of `hyb-inherit.md`); I did not repeat them, since nothing about
these lemmas changes.

---------------------------------------------------------------------------------------------------
## 7. The criterion, circuit by circuit

Criterion of the user (two tiers): (1) a bad event, a function of public data, of probability at most
2^-100 for the honest prover; (2) outside it every unopened row that is not recomputable from the view
has at least 2 free field elements given the view, and the hybrid is then computationally as hiding as
32-byte salts.

For the hybrid (level-0 tree unsalted, level-1 tree salted) under rule P_80, on paper:

| # | circuit | (1) bad event E_0 <= | (2) outside E_0: every unopened level-0 row has d_x >= 2 (none is recomputable); relative bound at 2^64 queries | holds? |
|---|---|---|---|---|
| 1 | IronwoodJoinSplit<2>, recovery (30,916; 2^16) | 2^-113.188 | yes; 2^-172.2 | **yes** |
| 2 | OrchardRecovery (34,525; 2^16) | 2^-113.275 | yes; 2^-172.2 | **yes** (data size without digest fixture) |
| 3 | SaplingRecovery (51,931; 2^16) | 2^-113.792 | yes; 2^-172.2 | **yes** (same remark) |
| 4 | payment, first key (62,280; 2^16) | 2^-114.220 | yes; 2^-172.2 | **yes** |
| 5 | IronwoodJoinSplit<5>, recovery (69,332; 2^17) | 2^-112.649 | yes; 2^-171.2 | **yes**, with the N = 2^17 qualifier (inherited challenge-side proof has one re-derivation and no table-level model check) |
| 6 | payment, second key (100,656; 2^17) | 2^-113.274 | yes; 2^-171.2 | **yes**, same qualifier |
| 7 | key-switch validity (114,581; 2^17) | 2^-113.673 | yes; 2^-171.2 | **yes**, same qualifier |
| 8 | key-switch authorization (3,692; 2^13) | 2^-114.949 | yes; 2^-176.8 | **yes for the stock prover path**; the device / low-memory paths, on which this circuit is deployed, are outside the statement |

Each "yes" is: PROVED-MOD Proposition IND, the row model, the inherited challenge-side lemmas, and for
(2) the hypotheses of `real3072.md` section 4; relative to the salted protocol with the same rule;
absolute form CONDITIONAL on A4; add eps_coll <= 2^-232.9 (measured envelope) or 2^-215.0 (fallback).
The answer is the same as under the stock rule at 3,072 pads; what the rule adds is margin in the
mixer part and in the row condition, and a simpler proof.

For the two-tier criterion with BOTH trees unsalted the answer is no, with or without the rule: section 8.

---------------------------------------------------------------------------------------------------
## 8. The level-1 floor

The statement (`target100.md` section 6, `t100-indep.md` 6.1): for the 2,048-pad stand-in (N = 2^15,
37 level-0 queries) the event E_2 "some unopened row of either tree is not class S and has d_x <= 1"
has probability at least 2^-65.70, because of two alias rows of the level-1 tree: if exactly 6 of the
level-0 positions fall into the octet {8P..8P+7}, P in {0, 1}, and level-1 row P is unopened, that row
has d = 1.

Does rule P_80 move it?

* **Upper-bound half: no, for a structural reason (PROVED, inherited proof, law-free).** Lemma UB:
  for every public datum, "every pad selection, all scales, all challenges, all positions", an unopened
  level-1 row has d_x <= rank_U(nc + lanes x) - rank_U(nc) <= 7 - k_pos(x). Its proof uses only that
  rank(W G) = dim(W|U) - dim(W|U n PF) for the fixed G, and Theorem A (i) of `level1.md`, which is about
  functionals on F^U. U (pads and mixed region) is the same set under the rule. So on the event "6
  opened positions in an alias octet" the row has d <= 1 whatever the mixer rule is. No rule that only
  restricts pi can raise d there; the cause is the evaluation points (c(P) = b(P) for P in {0, 1}).
* **Lower-bound half (the row is not class S, d = 1 exactly): not re-proved.** Proposition FL obtains
  it from Theorem P of `level1.md`, Theorem 5.2' and a matching tail, all for the 2,048-pad stand-in;
  the rule is defined at 3,072 pads, where the floor was already only "PROVED-MOD transfers". I did not
  redo the level-1 matching under the rule. MEASURED instead: on the executing scratch prover with rule
  P_80, forcing 6 of every low octet (variant `lo6of8`: level-0 positions {0..5, 8..13, ..}, level 1
  honest) gives exactly two level-1 rows with d = 1 and class H (not recomputable) at N = 2^13, 2^16 and
  2^17, and forcing 5 gives two rows with d = 2 (`logs/run/floor1{3,6,7}.rust.log`; own checker on the
  dumps: the same d on the probe rows 0..15). So the mechanism is alive under the rule at all three
  geometries.
* **The value 2^-65.70 is the stand-in's.** For the pinned geometries the probability of the
  triggering position event (exactly 6 of the q0 distinct level-0 positions in one fixed alias octet,
  28 (q0)_6 / n0^6 to first order) is 2^-72.3 (N = 2^16), 2^-78.3 (N = 2^17) and **2^-38.4 (N = 2^13)**
  per octet (COMPUTED from the formula; not a proved floor at these geometries, because the "not class
  S" half is not proved there). At N = 2^13 reduced level-1 rows also occur in honest runs: two of the
  honest transcripts of section 10 have a level-1 row with d = 5 resp. d = 6 (all others 7).

Consequence for the hybrid: none. E_0 contains no level-1 row and a salted leaf needs no property of
its row (`hybrid.md` section 4). Consequence for "remove both salts": the obstruction is positional and
is untouched by the rule; the level-1 salts are still not removable on this evidence.

---------------------------------------------------------------------------------------------------
## 9. The split: machine-checked / paper / inherited / conditional / measured / open

| item | status |
|---|---|
| Composition "|Pr_real[D=1] - Pr_sim[D=1]| <= Delta + Pr[E_0] + eps_coll" | MACHINE-CHECKED in abstract form (`TwoTier.two_tier_real_le`); says nothing about Hinoki; unaffected by the rule |
| Leaf hop for one public datum, both leaf families (`HybridReal.hybrid_mixed`, `hybrid_mixed_position_bound`, `hybrid_mixed_position_free`, `hybrid_mixed_linear_position_bound` / `_free`; hypothesis: excess >= d for every hidden unsalted row) | MACHINE-CHECKED, abstract oracle model; the hypothesis is discharged by tier 1 (paper); unaffected by the rule |
| Integer-exponent brackets of the tier-2 tables (`HybridReal.Numbers`) | MACHINE-CHECKED for the stock formulas; valid upper bounds under the rule because every term is <= its stock value (this last sentence is paper, one line) |
| `HinokiZK/RuleP.lean` (another line of this round) | concerns the chain from a matching to the rank statement (CV); it does not state anything about d_x or E_0; not used here |
| Lemma 1_P (law of pi), Theorem U_P (matching), Theorem G_P, Theorem KS_P, Lemma K_P, the changed tier-2 terms | PROVED on paper in this note; one author; not reviewed; nothing machine-checked |
| p_1^P (circuits 1-7) | CERTIFIED: float log-sum with outward margins (2^-310.05 worst) and integer-only bound (< 2^-307) |
| p_t^KS | CERTIFIED: exact rational sum (2^-319.956) |
| totals of sections 4, 5 | CERTIFIED: exact rationals (`tier.py`, `tier2.py`) |
| Proposition IND / IND' | INHERITED hypothesis; sampler constant substituted |
| row model; Lemma 5.1; Theorem F; lane lemma; Proposition C; degree counts; Lemma P; Lemma T; Theorem R+; Steps 1-5, 7, 8 of Theorem KS | INHERITED; re-read for dependence on the law of pi only (LAW-FREE) |
| tier-2 hop structure, (A3-read'), (A3-fft), measured envelope | INHERITED |
| absolute form of tier 2 | CONDITIONAL on A4 (OPEN) |
| behaviour of the executing prover under the rule (section 10), hybrid diff on top of the rule (section 11) | MEASURED / RUN on scratch builds |
| level-1 floor under the rule: upper-bound half | PROVED (inherited, law-free); lower-bound half MEASURED only |

What could be machine-checked next for this line (not done): Lemma K_P (a block-identity submatrix
gives rank 16; elementary); the minimal-violator lemma and the union bound of Theorem U_P as a
statement about uniform injections (finite combinatorics; the numeric evaluation would need a
closed-form majorant of the 3 * 10^7-term sum); the arithmetic "c rho + 2^-306 + Q_11 < 2^-112.6".

---------------------------------------------------------------------------------------------------
## 10. Measurements under the rule (MEASURED; no probability content)

Setup. The rank harness of the earlier rounds (`r3k/run/rank`, mode `x5-run`: the crate's own commit /
bind / prove / verify with recording hooks, d_x of EVERY unopened row of both trees from 17 kernel
samples, dump of the exact model) was copied and built against the P_80 scratch sources. Every dump was
then checked by my own program `c/rk.c` (written for this line; own GF(2^128) arithmetic with a
bit-serial self test; it shares no code with the harness): (M) the mixer list obeys the rule; (G) the
proof's graph has a perfect matching of its left side (N = 2^13: the graph of Theorem KS_P, 344 left
vertices; N = 2^16 / 2^17: M_P(pi, K_mix) with K_mix = the first kappa and the last kappa mixed blocks,
two graphs per dump); (R) rank(V G) by my own elimination against the harness's value; (P) d_x of probe
rows of both trees by my own elimination against the harness's value (honest dumps: the first 24 probe
rows per tree, a cap I introduced because of the machine load; forced dumps: all probe rows); (C) the
private-column structure of Lemma K_P on every level-0 probe row. Machine load (other lines of the
round) forced a trimmed queue; one transcript was run twice (N = 2^13 trial 1, N = 2^17 js5 trial 0) and
gave different proofs each time, so the harness's randomness is not a function of (seed, trial) alone;
both runs are counted as transcripts, and the checker log of the first run of the js5 trial was
overwritten by the second.

**Honest transcripts under the rule** (harness: all unopened rows; `logs/run/*.rust.log`, `logs/summary.log`):

| geometry | circuits (data words) and transcripts | honest transcripts | unopened level-0 rows examined | level-0 d_x | recomputable (class S) / class B level-0 rows | level-1 d_x | checked by `rk` |
|---|---|---|---|---|---|---|---|
| N = 2^13 | 3,692: 21 + 1 | 22 | 178,948 | **16 in every row** | 0 / 0 | 7, except one row with 5 and one with 6 (two transcripts) | 20 dumps: rule ok 20, matching perfect 20/20, rank equal 20/20, 535 level-0 and 532 level-1 probe rows, 0 differences |
| N = 2^16 | 30,916: 10 + 1; 34,525: 3; 51,931: 2; 62,280: 5 | 21 | 5,504,226 | **16 in every row** | 0 / 0 | 7 in every row | 20 dumps: rule ok 20, matchings perfect 40/40, rank equal 20/20, 480 + 480 probe rows, 0 differences |
| N = 2^17 | 69,332: 5; 100,656: 4; 114,581: 12 + 1 | 22 | 11,533,500 | **16 in every row** | 0 / 0 | 7 in every row | 20 dumps: rule ok 20, matchings perfect 40/40, rank equal 20/20, 480 + 480 probe rows, 0 differences |

a = rank(V G): 1,294 (2^13); 1,158 / 1,186 / 1,322 / 1,403 (2^16, circuits 1-4); 1,462 / 1,707 / 1,816
(2^17, circuits 5-7); I did not compare these with the stock 3,072-pad measurements one by one.
`leak` = 0 in every transcript. Smallest pad in any mixer list: 1,280. Largest cluster: 10 (2^13),
56 (2^16), 89 (2^17). No dead word and no deficient graph in any dump. Private-column structure
violations: 0 on all 3,337 level-0 probe rows checked.

**Adversarial position sets** (the harness's `force` hook replaces the squeezed positions; no
probability content; `+l1` forces level 1 too; one transcript per geometry, plus `floor` runs):

| geometry | variants | level-0 result (all unopened rows) | level-1 result |
|---|---|---|---|
| N = 2^13 (3,692) | low, low0, alias0, alias1, octet, block, coset, fibre, lo15of16, rnd15of16, lo63of64, rnd7of8+l1, lo15of16+l1 | **min d_x = 15 or 16 in every variant** (at most 264 rows with 15); S = B = 0 | class S rows (d = 0) in low0 (4), alias0 (8), block (2), lo15of16 (4), lo63of64 (4); otherwise 6 or 7 |
| N = 2^16 (30,916) | low, alias1, octet, coset, fibre, rnd7of8+l1 | **min d_x = 15 or 16** (at most 2,053 rows with 15); S = B = 0 | 228 class S rows in low, alias1, rnd7of8+l1; otherwise 7 |
| N = 2^17 (114,581) | low, alias1, coset, fibre | **min d_x = 15 or 16** (at most 986 rows with 15); S = B = 0 | 100 class S rows in low, alias1; otherwise 7 |
| floor runs, all three N | lo6of8, lo5of8 (6 resp. 5 positions of every low octet) | 16 (one row with 15 at 2^13) | lo6of8: **two rows with d = 1, class H**, two with d = 2; lo5of8: two rows with d = 2 |

`rk` on the 29 forced dumps (13 + 6 + 4 + 6): rule ok 29/29, rank equal 29/29, all graphs it computes
for the proof perfect, 1,842 level-0 and 2,100 level-1 probe rows, 0 differences from the harness, 0
private-column violations.

Reading. (1) Under the rule the level-0 rows behave as under the stock rule at 3,072 pads: d_x = 16 in
every honest row, 15 at worst under forced positions, never a recomputable or class B row; the tier-1
theorems claim d_x >= 11 (resp. >= 9), so there are at least 4 units of slack between the theorem and
the worst forced measurement. (2) Level-1 rows with d = 0 or 1 under forced positions are the known
positional effect; they are why the hybrid keeps the level-1 salts. (3) The measurements say nothing
about probabilities; they check that the model the theorems are about is the one the patched prover
executes, and that the two rank computations agree.

Not done: 20 transcripts per CIRCUIT (it is 20 per geometry, as the task asked; the two smallest
N = 2^16 circuits have 3 and 2); forced variants at more than one data size per N; the `rk` probe cap on
honest dumps (24 of about 80 probe rows per tree; the harness's own count covers all rows).

---------------------------------------------------------------------------------------------------
## 11. Other effects of the rule on the hybrid, found on the way

* **The hybrid diff applies on top of the rule and the combination runs (RUN).**
  `models/hyb/thm/hybrid.clean.diff` applies cleanly to the P_80 scratch copy (`patch -p1`, no reject:
  the rule touches `compact_mask.rs` l.18, l.61 and `mod.rs` l.129-130; the hybrid diff touches
  `mod.rs` from l.172 on, `commitment.rs`, `pcs/mod.rs`). With both, the crate's own commit / bind /
  prove / verify at the eight pinned geometries: 4 proofs at N = 2^13 and 2 proofs for each of the
  seven other data sizes verify; 62 single-bit corruptions per proof, truncation and extension by 32
  bytes rejected; on about 600 sampled data words per proof the pad read off the crate's own
  `extend_weights` is >= 1,280 (smallest index seen 1,280) (`logs/hybrid_plus_p80.log`; harness
  `hybh/`, a parametrised copy of the `hyb/thm` harness). Proof sizes 41,120 .. 42,240 bytes (2^13),
  48,016 .. 48,592 (2^16), 58,096 .. 58,992 (2^17). `real3072.md` section 0 item 4 said "the transcript of P_h
  was not executed at these profiles"; it now has been, on a scratch build, with the rule. This is a
  functional test, not a security statement, and not the full test suite.
* **The rule is bound nowhere.** The frame bytes of the scratch P_80 build are those of the stock
  2,048- and 3,072-pad builds ([d0, 12, 04, 76, 03, 38], [d1, ..], [cd, 0d, 04, 54, 03, 47]; with the
  hybrid flag f0 / f1 / ed), and the mixer label is still "Halo2 BEEP compact mixer v1". A proof made
  with one rule is rejected by a verifier with another only because the extended weights differ (the
  opening equations fail), not by domain separation (argued; not run). `real3072.md` section 5 recommends
  putting the pad count or a version byte into the frame; the same change should cover the reserve
  bound, or the mixer label should become v2. If the hybrid ships together with the rule its frame
  flag (H6) separates it from every stock transcript.
* **Device prover.** Key-switch authorization is proved on the hardware wallet. Theorem KS_P is about
  the candidate list; a device implementation that keeps the stock list is outside it (and its
  proofs would not verify against a P_80 verifier). Not examined.
* **Pad reuse is higher.** A selectable pad masks on average 128 B/1,792 mixed positions (2.1 at
  N = 2^13, 17 .. 35 at N = 2^16, 39 .. 64 at N = 2^17) instead of 128 B/3,072; largest cluster seen:
  section 10. Every statement of this note accounts for reuse through the Hall property (Theorem U_P)
  and Theorem R+; I found no hybrid statement that needs small clusters.
* **Smallest sufficient pad count** (`real3072.md` section 6) is a stock-rule analysis and does not carry
  over: under a private reserve of 1,280 pads the selectable region must still match up to 1,610 left
  vertices, so P - 1,280 >= 1,610, i.e. the rule at fewer than about 2,944 pads fails by counting for
  key-switch validity. Not analysed further; the rule is stated at 3,072.

---------------------------------------------------------------------------------------------------
## 12. Gaps, in order of weight

1. Proposition IND for the real schedule, and under the rule: hypothesis of every number (inherited).
2. The challenge-side lemmas were not re-derived in this line; for N = 2^17 they have one
   re-derivation and no table-level model check (inherited gap Q7).
3. One author, no review, nothing machine-checked for Theorems U_P, G_P, KS_P and Lemma K_P.
4. The matching tail of circuits 1-7 has no exact rational evaluation (float sum with margins, plus an
   integer-only upper bound 3 to 4 bits weaker). Slack: 190 bits.
5. The rule and the hybrid are scratch-only code. Device and low-memory paths not examined.
6. Level-1 floor under the rule: the "not class S" half is measured, not proved; no floor value is
   proved for the pinned geometries.
7. The E_D refinement of Theorem KS is unavailable under P_80 (needs 81 reserved words). Not needed at
   3,072 pads.
8. The measured envelope of tier 2 (n_fin, n_g) was not re-measured under the rule (the schedule is
   unchanged by reading).
9. Rule P_g (only g lanes avoid the reserve; `rs-mixer.md` 5.5) and rule P_64 were not analysed for the
   hybrid. P_64 would serve circuits 1-7 (A0 = [0,64)) but not Theorem KS_P (needs 80 words).

---------------------------------------------------------------------------------------------------
## 13. Files (`/tmp/claude-0/s/819529963963/scratchpad/rp/hybrid/`)

| file | content |
|---|---|
| `scripts/apply_rule.py` | applies rule P_80 to a scratch copy of `crates/hinoki/src` (three exact replacements) |
| `src-p80/` | the patched copy (crate sources + rule) |
| `rank/`, `tgt-p80/` | copy of the rank harness of `r3k/run` (mode `x5-run`) built against `src-p80` with `HINOKI_SRC`, `HINOKI_X4_REPLAY=1`; `logs/build_p80.log` |
| `logs/policy_p80.log` | the crate's `Policy::new` under the rule for the eight sizes |
| `c/rk.c` | own exact rank checker for harness dumps (own GF(2^128) with bit-serial self test): rule check of the mixer list, matching deficiency of the proof graphs, rank(V G), d_x of probe rows, private-column structure |
| `c/mc.c`, `logs/mc.log` | Monte Carlo of the matching graphs under the ideal law (rule and stock) |
| `num/match_p.py`, `num/run_match.sh`, `num/match_p.log` | p_t^P, float log-sum with margins, exact leading terms; cross-check of the Theorem P table |
| `num/cert_int.py`, `num/cert_int.log` | integer-only certificate of p_1^P |
| `num/toy.py`, `num/toy.log` | toy Monte Carlo against the union bound |
| `num/tier.py`, `num/tier.log` | exact tail of Theorem KS_P; totals of Theorems G_P and KS_P in exact rationals |
| `num/tier2.py`, `num/tier2.log` | tier-2 totals, stock and rule, exact rationals |
| `scripts/queue.sh`, `scripts/queue2.sh`, `scripts/floor.sh`, `scripts/summ.py` | the runs of section 10 and their summary |
| `logs/run/*.rust.log`, `logs/rk/*.log`, `logs/summary.log` | harness logs (STAT lines), own checker logs, summary |
| `ws2/`, `hybh/`, `tgt-hybp/`, `logs/hybrid_plus_p80.log` | rule + `hybrid.clean.diff` on a scratch copy; parametrised copy of the `hyb/thm` harness; its run |
