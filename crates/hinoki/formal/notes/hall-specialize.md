# Hall(omega): proof attempt A (specialization / "fold-through" route)

Status in one line: Hall(omega) is NOT proved. What is proved is a deterministic reduction
(Theorem F below) that removes the scales, the pad geometry and the incompatible-bases problem
from the question and leaves (i) a pi-independent rank statement on the message space and
(ii) a bipartite matching statement about pi. Both are confirmed numerically at the recovery
parameters; neither has a negligible-probability proof. The simplest explicit recipe for (ii)
fails with probability about 0.75% over pi (measured, and explained), so it cannot be the
exceptional event of a final theorem without using more freedom.

Policy throughout: `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`; N = 2^15, 2048 pads,
zero region [2048,2668), mixed region [2668,N); level 0: 16 lanes, 2^17 rows, 37 queries;
level 1: 8 lanes, 2^16 rows, 28 queries; 256 final words (252 nonzero).
"T_0" = the verifier view with initial batching scalar gamma_0 = 0 (scale-free rows), as in
beta-research.md.

## 1. Coordinates and row types (read off mod.rs / compact_mask.rs / commitment.rs)

Message index j = 128k + 16l' + l  (k block 0..255, l' level-1 lane 0..7, l level-0 lane 0..15).
a = 8k + l' is the index of the level-1 message m1[a] = sum_l e0[l] m[16a+l], e0 = equality
table of the 4 level-0 fold challenges; fin[k] = sum_l' e1[l'] m1[8k+l'].
U = nonzero coordinates = pads [0,2048) and mixed [2668,N). Cluster of pad p = {p} u pi^-1(p).

Every row of T_0, and every lane of every row of either tree, is a functional w on m of one of
three types:

* type 0: arbitrary w; its "lane slices" are the 16 vectors a -> w[16a+l].
  (opened level-0 rows, lanes of a level-0 row, binding rows, level-0 DEEP rows, level-0 fold
  coefficients at gamma_0 = 0)
* type 1: w[16a+l] = e0[l] g(a) for a functional g on m1; its "block slices" are the 8 vectors
  k -> g(8k+l').  (level-1 pins, level-1 DEEP rows, level-1 fold coefficients including the
  gamma_q-weighted query terms, opened level-1 rows, lanes of a level-1 row)
* type 2: w = e0 (x) e1 (x) delta_k  (final words).

D  := span of all lane slices of the type-0 rows in play.
D1 := span of all block slices of the type-1 rows in play and of all block slices
      k -> u(8k+l') of all u in D.
All slice vectors are taken restricted to the nonzero region (a outside [128,160), k outside
16..19).

Measured (hall.c, 60+ transcripts): dim D = 62 = 37 opened + 24 challenge points + 1 lane-row x,
with reduced-basis pivots exactly 0..61, i.e. D is injective on the pad prefix a < 62 (this is
the novel-basis prefix property: slices are evaluation vectors at <= 62 distinct points).
dim D1 = 108 in generic position (54 from type-1 rows, 54 more from slices of D); it drops under
aliasing (106 / 99 / 88 with 2 / 9 / 20 forced low level-0 positions).

## 2. Theorem F (fold-through) -- PROVED

Let T be a set of functionals of types 0/1/2, D and D1 as above. Assume
  (N) e0[l] != 0 for all 16 l and e1[l'] != 0 for all 8 l'
      (equivalently no fold challenge is 0 or 1).
Let Sigma be a set of U-coordinates such that
  (a) there is a set A0 of indices a with (a,l) in Sigma for all 16 lanes l, and the
      restriction D -> F^A0 is injective;
  (b) there is a set K1 of blocks such that every word a = 8k+l', k in K1, is "covered"
      (some (a,l) in Sigma), and the restriction D1 -> F^K1 is injective;
  (c) every nonzero block contains a covered word.
Then every f in span(T) that vanishes on Sigma vanishes on U; i.e.
rank(T|Sigma) = rank_U(T).

Proof. Write f = f0 + e0 (x) g1, f0 the type-0 part (lane slices in D), g1 a functional on m1.
For each lane l put d_l = e0[0] f(.,l) - e0[l] f(.,0). The type-1/2 parts cancel, so
d_l = e0[0] f0(.,l) - e0[l] f0(.,0) is in D. It vanishes on A0 by (a), hence d_l = 0. So
f0(.,l) = e0[l] u with u = f0(.,0)/e0[0] in D, and f = e0 (x) g with g = u + g1 on the nonzero
region. If word a is covered by (a,l) in Sigma then 0 = f(a,l) = e0[l] g(a), so g(a) = 0.
Now g = g' + e1 (x) h where g' = u + (type-1 part) has block slices in D1 and h comes from the
final words. d'_l' = e1[0] g(.,l') - e1[l'] g(.,0) = e1[0] g'(.,l') - e1[l'] g'(.,0) is in D1
and vanishes on K1 by (b), hence is 0. So g = e1 (x) t with t = g(.,0)/e1[0]. By (c) every
nonzero block k has a covered word, so t(k) = 0 there. Hence g = 0 on nonzero blocks and f = 0
on U. QED

Corollary F1. If in addition Sigma is a partial transversal of the pad clusters, then by
Theorem T the generic pad-rank of T equals rank_U(T) (rank(T|Sigma) <= generic pad-rank <=
rank_U(T)). Apply to T = T_0 u {lanes of x}: Hall(omega) at row x holds as soon as
  (H1) rank_U(T_0 u {one lane of x}) >= b_up   (pi-free, scale-free), and
  (H2) a partial transversal Sigma with (a),(b),(c) exists.
Remark: (N) and gamma_0 = 0 are the only specialisation used. No Boolean fold challenges: they
violate (N) and make c2 degenerate.

## 3. The recipe for Sigma and what it needs from pi

* A0 = pad prefix a < 62: the 992 pads [0,992), each its own cluster. (a) holds by the prefix
  property (measured in every trial).
* K1 = ANY information set of D1 among the nonzero blocks. It always exists, has |K1| = dim D1
  <= 108, and depends only on (positions, challenges), not on pi and not on scales. This is the
  step that disposes of the "incompatible bases X vs X'" obstruction: no structure of D1 is
  needed, only its dimension.
* Matching M(pi,K1): left vertices = each word of each K1 block with a >= 62 (candidates: its
  16 coordinates whose cluster is a pad >= 992) and one vertex per nonzero block outside K1 with
  8k >= 62 (candidates: all its coordinates with cluster >= 992). Right = the 1056 spendable
  pads. Need a left-saturating matching. Left size <= 8*108 + 144 = 1008 <= 1056.

So: Hall(omega) at x  <=  (H1) and [exists an information set K1 of D1 with M(pi,K1)].

Counting constraint worth recording: this needs 8 dim D1 + (252 - dim D1) <= 1056, i.e.
dim D1 <= 114. Measured 108. The margin is small; it is the same phenomenon as the margin run
in zk-unsalted.md section 5.4.

## 4. What is open (exact residual statements)

(G1) Pr over pi that M(pi,K1) fails. For a FIXED K1 of 108 blocks it is about 0.75%
     (matchmc.c: 748 / 100000), and every failure was a word all of whose 16 coordinates have
     pads in the prefix [0,992): probability (992/2048)^16 = 9.1e-6 per word, times 864 words.
     No failure had any other cause. So with a fixed K1 the recipe is NOT a negligible-failure
     argument. To repair one must use the freedom in K1 (avoid blocks with a dead word: fails
     only if D1 has a nonzero element supported on the dead blocks) and/or in A0, and then prove
     Hall's condition for the random bipartite graph. Neither is done. The condition "D1 has no
     element supported on <= 2 blocks" is again position dependent.
(G2) (H1): rank_U(T_0 u lane) >= b_up for every unopened x and every position set outside the
     alias event. Only measured (1126 -> 1149 = +16 +7 with all 24 lanes of one row of each tree
     added, 60+ transcripts). Under aliasing rank_U drops (1124/1117/1106) and b_up must be
     recomputed with identity (e); not done.
(G3) The independence of pi and the positions (Fiat-Shamir) is assumed when K1 is treated as
     fixed while pi is random.
(G4) dim D <= 62 and prefix injectivity, dim D1 <= 108: paper derivation from the slice
     structure plus numerics; not written out row by row for binding / fold-coefficient rows.
(G5) Theorem F covers T_0 only (gamma_0 = 0). That matches the definition of Hall(omega).

## 5. Leads from the task, outcome

1. Boolean fold challenges: rejected. They kill (N) (lane-pair cancellation needs all e0[l] != 0)
   and decouple lanes onto pi-random index sets with no usable window.
2. Novel-basis factorisation on aligned windows: only the prefix property is used (for D on A0).
   Shifted windows fail for low positions (about 25% of transcripts have a level-0 position
   < 1024), so they are avoided entirely; D1 is handled by an abstract information set.
3. Random matching over pad selection: this is M(pi,K1); it is where the remaining
   probabilistic content sits (G1).

## 6. Numerical checks (all exact arithmetic in GF(2^128), structural model = la/rank.c)

* hall.c, 40 seeds (1000..1039), fixed K1 = 16 pad blocks + first 96 matchable mixed blocks:
  rank on Sigma (coordinates only, no scales) = pad-rank at random scales = 1126 (view) and
  1149 (view + 24 lanes), 40/40; D dim 62 pivots 0..61; D1 dim 108, injective on K1.
* same with 2 / 9 / 20 forced low level-0 positions (6 / 4 / 3 seeds): equality persists at
  1124/1147, 1117/1140, 1106/1129. Theorem F is insensitive to aliasing.
* hall.c -info (two passes; K1 := an information set of D1 computed in pass 1, |K1| = 108,
  of which 92 mixed blocks; |Sigma| = 1938): rank on Sigma = pad-rank = 1126 / 1149 in every
  completed trial of run_info.log (seeds 5000..), and with 9 forced low positions in
  run_info_low9.log. (An earlier build computed the slice lengths before the mixer had set N
  and reported dim 0 on the first trial; fixed, logs regenerated.)
* kpos.c (position-only part of D1: k -> X_k(beta) at 29 points, k -> X_8k(alpha) at 38 points):
  rank on K1 = rank on all nonzero blocks in 200000 trials (K1 = pads + 96 first mixed),
  100000 (pads + 92 random), 100000 (pads + 52 random); full-space deficiency (alias identities)
  occurs in 3.6% of trials. Stress with positions confined to tiny subdomains (2^7 / 2^6): a FIXED
  K1 then fails in 47353 / 50000 trials, and in 4 / 50000 with 2^11 / 2^8. So a fixed K1 is not
  valid for all positions; this is why section 3 takes K1 to be an information set. See kpos_runs.log.
* matchmc.c: see (G1). 100000 trials nk=108: 748 failures, all zero-candidate words;
  30000 trials nk=112: 231; 30000 trials nk=100: 207.

## 7. Files

/tmp/claude-0/s/819529963963/scratchpad/hall/specialize/{prelude.h,hall.c,kpos.c,matchmc.c}
and logs run_*.log, kpos_runs.log, matchmc.log in the same directory.

Addendum (final log state): run_info.log 8/8 seeds EQUAL at 1126/1149 with K1 = information set
(dim 108); run_info_low9.log 1 completed seed EQUAL at 1117/1140 (dim D1 = 99);
run_A30720.log (data length 30720 instead of 30100) 6/6 EQUAL at 1130/1153.
