# r3k-cert: matching-tail certificate for the real geometries (pad counts 2,048 to 4,096)

Key `cert`. Scope: ONLY the pad-dependent part of the level-0 bound (Theorem L0+ of `t100-lvl0.md`, general
form in `hyb-scope.md` 4.3): the tail of the matching deficiency t(pi) between mixed words and spendable
pads under the mixer's pad selection. Everything else of Theorem L0+ (conditions (A), (B7), (C), ..., the
constants c_P, Q_j, Pr[E_D], Theorem F, Lemma 5.1/5.2, Proposition IND) is NOT re-derived here and is used
only where a line says "inherited".

Files: `/tmp/claude-0/s/819529963963/scratchpad/r3k/cert/` (called `$C`). Nothing under
`/home/user/common` was changed; nothing was committed. The crate copy `$C/ws` (git archive of HEAD) has two
edits: `PAD_WORDS` (3072, then 2048) and one added `#[test]` that dumps the pads chosen by the real
`Layout::visit`.

Status words: PROVED (complete argument here), CERTIFIED (PROVED statement whose number is an
outward-rounded computation of my own code, section 4), INHERITED (taken from an earlier note, named),
MEASURED (Monte Carlo), NOT PROVED.

---------------------------------------------------------------------------------------------------
## 0. Results

1. **3,072 pads: the matching tail is negligible for every pinned circuit. CERTIFIED.** With the union over
   ALL admissible K_mix (no independence between K_mix and pi needed) and the safe cap |K_mix| <= del:

       circuit (data words, N, mixed blocks)            log2 p_10   p_11      p_13      p_14      matching part of L0+
       IronwoodJoinSplit<2> pinned (30,916, 2^16, 242)   -166.21   -184.12   -220.31   -238.56   <= 2^-238.56
       OrchardRecovery      (34,525, 2^16, 270)          -164.64   -182.39   -218.24   -236.34   <= 2^-236.34
       SaplingRecovery      (51,931, 2^16, 406)          -158.74   -175.90   -210.57   -228.09   <= 2^-228.09
       payment key A        (62,280, 2^16, 487)          -156.10   -173.01   -207.17   -224.40   <= 2^-224.40
       IronwoodJoinSplit<5> (69,332, 2^17, 542)          -150.96   -167.34   -200.46   -217.20   <= 2^-217.20
       payment key B        (100,656, 2^17, 787)         -145.57   -161.42   -193.46   -209.65   <= 2^-209.65
       key-switch validity  (114,581, 2^17, 896)         -143.70   -159.35   -191.02   -207.02   <= 2^-207.02
       ANY circuit with N = 2^16 at 3,072 pads (<= 488 mixed blocks)            p_11 -172.98, p_14 -224.37
       ANY circuit with N = 2^17 at 3,072 pads (<= 1,000 mixed blocks)          p_11 -157.60, p_14 -204.80
       key-switch authorization (3,692, 2^13, 29; all 29 blocks at word level)
                                                         -142.68   -158.26   -189.82   -205.77   (L0+ does not apply, sec. 7)

   "matching part" = p_14 + sum_{j=1..14} p_{14-j} Q_j + Pr[E_D] p_11 + sum_{j=1..11} p_{11-j} Q_j with the
   INHERITED Q_j, Pr[E_D] of `hyb-scope.md` 4.2; it equals p_14 to the printed digits. For the d_x >= 3
   criterion (t >= 13 resp. 10) it is p_13 to the printed digits. These reproduce the one-author numbers of
   `hyb-scope.md` 4.4 / `l0plus_safe_p3072.log` (2^-238.58 and 2^-207.04) to 0.02 bit with independent code
   and an integer certificate. **So the hyb-scope transfer is confirmed as far as the matching tail goes:
   at 3,072 pads the level-0 bound of every Recovery-ladder circuit is its challenge term c_P/2^128
   (2^-112.65 to 2^-114.22, INHERITED, not checked here); the pad-dependent part is below 2^-204.**

2. **Why 2,048 fails (section 5). Two different things, only one of them real.**
   (a) REAL, counting: the left side of the matching has NP + 8 kappa + (NMB - kappa) vertices against
       P - R spendable pads. With kappa = del: 1,062 > 1,024 already for the pinned Recovery circuit. With
       the sharper cap kappa = del - 16 = 92 (INHERITED rank-16 claim on the pad blocks) it fits only for
       NMB <= 316, i.e. IronwoodJoinSplit<2> (950) and OrchardRecovery (978); for the other five circuits
       the deficiency is >= 90 for EVERY pi. No combinatorial sharpening can change that.
   (b) ARTIFACT, the count of word sets: for IronwoodJoinSplit<2> / OrchardRecovery with kappa = 92 the
       published union bound diverges (my recomputation: p_14 "<=" 2^+127.6) because it counts ALL
       C(8 NMB, j) word sets, although only word sets lying in at most kappa blocks occur in any graph
       (j = 736: 2^1849 sets counted, at most C(242, 92) = 2^227.6 exist). With the exact count
       (Theorem U below) the union over all K_mix converges:

           2,048 pads, kappa = 92:   IronwoodJoinSplit<2>  p_11 <= 2^-80.97, p_13 <= 2^-98.30, p_14 <= 2^-107.09
                                     OrchardRecovery       p_11 <= 2^-79.21, p_13 <= 2^-96.20, p_14 <= 2^-104.83
           one fixed K_mix (Corollary FIX): both          p_11 <= 2^-96.51, p_13 <= 2^-116.74, p_14 <= 2^-127.01

       This is item (M1) of `hyb-scope.md` 4.4 / `hybrid.md` section 10 for these two circuits (CERTIFIED,
       conditional on the INHERITED cap kappa = 92, which I did not re-derive for N = 2^16). It does not
       help the other five circuits, so it does not change the decision to raise the pad count.

3. **Smallest pad count (multiples of 128, cap kappa = del, union over all K_mix; section 6).** The first
   P at which a saturating matching can exist at all, and the certified p_14 there:

       IronwoodJoinSplit<2> 2,176 (2^-126.95)   OrchardRecovery 2,176 (2^-124.71)   SaplingRecovery 2,304 (2^-135.00)
       payment key A 2,432 (2^-148.85)          IronwoodJoinSplit<5> 2,560 (2^-158.24)
       payment key B 2,816 (2^-181.51)          key-switch validity 2,944 (2^-193.27)   [2,816: 1,777 > 1,776, fails by one]

   So the smallest block-aligned pad count that works for all seven pinned Recovery-ladder circuits is
   **2,944**; 3,072 has one block of margin, and covers every N = 2^17 circuit up to 1,000 mixed blocks
   (128,000 data words). It does NOT cover N = 2^18 circuits in general (counting; section 6).

4. **Sharper tails (section 3). PROVED.** (i) Theorem U: exact count of the (word set, block set) pairs
   that occur in some graph; never worse than the published bound, removes the divergence of 2(b).
   (ii) Corollary FIX: under the product law of Proposition IND (pi independent of positions and
   challenges; the SAME hypothesis D_int that Theorem L0+ already uses for its products) the union over
   K_mix is not needed at all: t(pi, K1(omega)) is bounded by the tail for ONE fixed K_mix, which is the
   same for every K_mix by exchangeability of the blocks. This removes the "(M2) position-independent K1"
   condition of the earlier notes: K1 may depend on positions and challenges, only not on pi. At 3,072
   pads it gives p_14 <= 2^-254.95 (N = 2^16) and 2^-249.53 (N = 2^17) for every circuit.
   The union bound is tight at leading order: p_1 is within 1% of the exact expected number of dead words.

5. **Monte Carlo (section 8). MEASURED.** Port of the mixer's selection validated against the real
   `Layout::visit` (BLAKE2 stream) on 15,500 seeds. Deficiency 0 is typical at every pad count; every
   nonzero deficiency seen at >= 2,560 pads is a dead word; estimates agree with the certified leading
   terms (table in section 8).

Not done / gaps: section 9.

---------------------------------------------------------------------------------------------------
## 1. The mixer, read from the code

`crates/hinoki/src/pcs/beep/compact_mask.rs` (HEAD), `Layout::visit`, with `final_lanes` = 128 for every
profile here (`Policy::mask_layout`: 2^(packed_log - final_log); the real `Policy::new` prints
final_lanes=128 for N = 2^13, 2^16, 2^17, `r3k/tier2/policy3072.log`):

* start = words - active, first_block = start - start % 128; `None` unless first_block >= PAD_WORDS =: P.
* One XOF stream (`expand` of the hash of the seed). For lane = 0..127 in order: `available` := the pads
  p in [0, P) with p % 128 != lane, ascending (P - P/128 of them when 128 | P). For the i-th position
  pos = first_block + lane + 128 i (i = 0..NMB-1, NMB := (words - first_block)/128): read 8 bytes r,
  j = i + r % (len - i), swap(i, j), pad := available[i]; then read 16-byte scales until nonzero.
  `mix(pos, pad, scale)`.
* `mask`: message[0..P) = fresh random pads; message[pos] = data + scale * message[pad]; the words in
  [P, first_block) stay 0; the words in [first_block, start) hold scale * pad only.

So: block b (128 consecutive words, b >= first_block/128) is mixed in all 128 coordinates; coordinate
128 b + lam uses a pad of residue != lam; the NMB coordinates of one final lane use pairwise distinct
pads (partial Fisher-Yates). A "word" in the sense of the notes is 16 consecutive coordinates
[16 a, 16 a + 16); the 8 words of a block partition its coordinates; a pad word a < P/16 consists of its
own 16 pads.

**Lemma 1 (law of pi; PROVED from the code, in the ideal-stream model).** Assume the XOF output is a
uniform byte string (this is what Proposition IND delivers; INHERITED). Write pi_lam(i) for the pad of the
i-th mixed position of lane lam. Under the idealised draw "j uniform in [i, len)":
(i) pi_lam is a uniformly random injection {0..NMB-1} -> A_lam := {p < P : p % 128 != lam};
(ii) pi_0, ..., pi_127 are independent;
(iii) the restriction of pi_lam to any subset of positions is a uniform injection of that subset
      (so the blocks are exchangeable, and dropping blocks gives the law for fewer blocks).
For the real draw r % rem (r uniform on 2^64, rem <= 4,064 < 2^12): each value has probability
<= (1 + 2^-52)/rem, hence for EVERY event A on pi: Pr_real[A] <= (1 + 2^-52)^(128 NMB) Pr_ideal[A]
<= (1 + 2^-34) Pr_ideal[A] for NMB <= 1,024.
Proof. Partial Fisher-Yates: after step i the prefix available[0..i] is a uniform arrangement of i + 1
distinct elements. The 8-byte reads are disjoint segments of the stream; the number of scale retries only
moves the read offset, and bytes not yet read are uniform given everything read before. QED

Parameters of a profile (taken from the callers, not from memory): ladder strings
`beep-mask-pallas-compact:6-8~14-10` (`crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs`
l.45) and `4-7~12-11` (`.../key_switch/authorization.rs` l.55); data words from the orchard tests run with
one debug print by the scope round (`hyb/scope/logs/orchard_attrib.log`; I re-read the log, I did not re-run
the tests); query and fold-sample counts from the real `Policy::new` at PAD_WORDS = 3072
(`r3k/tier2/policy3072.log`, another agent of this round; identical to `hyb-scope.md` section 2):

    N = 2^16: 38 / 28 queries, fold samples [6,6,6,5,5,5,5], 2 header pins, 2 level-1 pins
              nu = 2 + 6+6+6+5 + 38 = 63 slice vectors, reserve R = 16 (nu + 1) = 1,024, del = 25 + 2 + 15 + 38 + 28 = 108
    N = 2^17: fold samples [6,6,6,6,6,5,5]: nu = 64, R = 1,040, del = 26 + 2 + 16 + 38 + 28 = 110
    N = 2^13 (key-switch authorization): 58 / 33 queries, fold samples [5]*7: nu = 80, R = 1,296, del = 130
    N = max(caller's packed_log, ceil_log2(data_words + P)); payment key A (62,280 words) stays at 2^16 up
    to P = 3,072 (first_block 3,200) and moves to 2^17 at P = 3,584 and 4,096. All other circuits keep N.

The definitions of nu, R, del are INHERITED (`hyb-scope.md` section 4); I only recomputed them.

---------------------------------------------------------------------------------------------------
## 2. The matching and what the proof needs from it

Fix P (multiple of 128), the reserve [0, R) (the pads of the words A0 = [0, nu + 1); R = 16 (nu + 1) <= P),
NMB, and a cap kappa. Spendable pads: [R, P), SP := P - R of them. NP := P/16 - (nu + 1) pad words outside
the reserve. For a set K of mixed blocks, M(pi, K) is the bipartite graph

    left:   the NP pad words outside the reserve          (neighbours: their own 16 pads; all spendable)
            the 8 words of each block of K                (neighbours: pi(c) for its 16 coordinates c, if pi(c) >= R)
            one vertex for each mixed block outside K     (neighbours: pi(c) for its 128 coordinates, if >= R)
    right:  the SP spendable pads.

def(pi, K) := (number of left vertices) - (size of a maximum matching); t(pi) := max over |K| <= kappa.

Why this graph (INHERITED: `t100-lvl0.md` 5.2, 6.2; `hyb-inherit.md` section 3). Theorem F needs a
coordinate set Sigma* with all 16 lanes of A0, one coordinate in every word of K1 = (pad blocks) + K_mix
and one in every other nonzero block; the rank through the mixer is taken on a partial transversal, i.e.
coordinates with pairwise different pad clusters; a reserved pad is the cluster of its own coordinate in
A0, so a mixed coordinate on a reserved pad cannot be used. Each unmatched left vertex costs one unit:
d_x >= 16 - dim Lam_x - t - delta_s - delta_d. Hence the tails needed are

    d_x >= 2 (the user's criterion):  Pr[t >= 14]  and  Pr[E_D] * Pr[t >= 11]   (and p_{14-j} Q_j, p_{11-j} Q_j)
    d_x >= 3:                          Pr[t >= 13]  and  Pr[E_D] * Pr[t >= 10].

The reserve. A0 is the prefix of nu + 1 words because hypothesis (a) of Theorem F is proved, by condition
(A), for the slice vectors on a PREFIX of words (distinct degrees). It is fixed by the profile, known
before the mixer seed is drawn and not chosen by the prover: an analysis device, independent of pi. It
cannot be placed "where the mixer cannot reach": every pad p is allowed in 127 of the 128 lanes. In lane
lam the reserved pads allowed are R - #{p < R : p = lam mod 128}, at most RES := R - floor(R/128)
(1,016 for R = 1,024; 1,032 for R = 1,040; 1,286 for R = 1,296) out of ALLOWED := P - P/128.

The cap kappa on |K_mix|. Hypothesis (b) needs D1 -> F^K1 injective, dim D1 <= del, K1 contains all pad
blocks; so a column basis needs at most del mixed blocks: kappa = del ("safe", used for every headline
number at >= 2,560 pads). If D1 has rank r on the pad blocks, kappa = del - r; the earlier notes use
r = min(P/128, 28) (the 28 level-1 points on the pad-block prefix; INHERITED, `hyb-inherit.md` section 3,
stated there for the stand-in). I call this "padrank"; it is needed only for the 2,048-pad statements.

**Lemma 2 (monotonicity; PROVED).** (i) K subset K' implies def(pi, K) <= def(pi, K'). (ii) Deleting left
vertices does not increase the deficiency; hence, by Lemma 1 (iii), Pr[t >= t0] is non-decreasing in NMB
for fixed (P, R, kappa).
Proof. (i) Passing from K to K' splits s block vertices into their 8 words (the neighbourhoods are
partitioned): the left side grows by 7 s; from a maximum matching of M(pi, K') keep, for each split block,
one matched word if there is one: a matching of M(pi, K) that lost at most 7 s edges. (ii) Removing one
left vertex lowers the left count by 1 and the matching number by at most 1. QED

So t(pi) is attained with |K| = min(kappa, NMB), and a certificate at the largest NMB covers smaller NMB.

---------------------------------------------------------------------------------------------------
## 3. The tail bounds

**Lemma 3 (minimal violators; PROVED, re-derived).** def(pi, K) >= t >= 1 iff some left set S has
|N(S)| <= |S| - t (defect form of Hall's theorem). For such an S of minimum size: |N(S)| = |S| - t (else
delete any vertex) and every pad of N(S) has at least two neighbours in S (else delete its unique
neighbour). Write S = I + J + H (i pad words, j words of K, h block vertices), T := N(S),
|T| = i + j + h - t. Then T contains the 16 i own pads of I (so |T| >= 16 i); all E := 16 j + 128 h mixed
edges of J + H land in (reserve) + T; a pad of T owned by I has one neighbour in I, so it needs one mixed
edge, every other pad of T needs two: at least e0 := max(0, 2|T| - 16 i) mixed edges land in T (if
e0 > E the configuration is impossible).

**Lemma 4 (probability of one configuration; PROVED, re-derived).** Fix (J, H, T) (any word set, any
block set of other blocks, any pad set). Under the ideal law of Lemma 1,

    Pr[all E mixed edges land in reserve + T]                         <= A := min(1, ((RES + |T|)/ALLOWED)^E),
    Pr[all land in reserve + T and at least e0 of them land in T]     <= B := sum_{e >= e0} C(E, e) (|T|/D)^e (RES/D)^(E-e),
    D := ALLOWED - min(j + h, NMB) + 1.

Proof. In one lane the n_lam coordinates of J + H (at most one per block, so n_lam <= min(j + h, NMB))
receive a uniform injection into A_lam, independently of the other lanes (Lemma 1). A: the k-th of them
lands in a set of size x <= RES + |T| with conditional probability (x - k')/(ALLOWED - k) <= x/ALLOWED.
B: given the earlier draws of the lane, the next coordinate is uniform on at least
ALLOWED - (n_lam - 1) >= D pads, of which at most |T| are in T and at most RES are reserved; so a fixed
pattern in {T, reserve}^E has probability <= (|T|/D)^(#T) (RES/D)^(#reserve); sum over the patterns with
at least e0 entries T. QED

**Counting the configurations.** W(b, j) := [x^j] ((1 + x)^8 - 1)^b = the number of j-subsets of the 8 b
words of b given blocks that meet each of them.

* (old, "loose"; `row-condition.md` 6, `hyb-inherit.md` 6.1) pairs (J, H): C(8 NMB, j) C(NMB - ceil(j/8), h),
  j <= 8 kappa.
* (exact, "unif") a pair (J, H) occurs as part of a left set of SOME M(pi, K), |K| <= kappa, iff J meets
  at most kappa blocks and H avoids the blocks of J. Their number is exactly

      N_unif(j, h) = sum_{b = ceil(j/8)}^{min(j, kappa, NMB - h)} C(NMB, b) W(b, j) C(NMB - b, h)
                   = C(NMB, h) sum_b W(b, j) C(NMB - h, b).

* (one K, "fixed") J among the 8 kappa words of K, H among the other blocks: C(8 kappa, j) C(NMB - kappa, h).

**Theorem U (uniform over K_mix; PROVED, numbers CERTIFIED).** For every t >= 1, under the ideal law,

    Pr[ t(pi) >= t ] <= p_t^unif := sum over i <= NP, j <= 8 kappa, h, with 16 i <= |T| := i + j + h - t <= SP, e0 <= E, of
                        C(NP, i) N_unif(j, h) C(SP - 16 i, |T| - 16 i) min(1, A, B),

and under the real law with the factor 1 + 2^-34. No independence between pi and the choice of K_mix is
used: t(pi) is a function of pi alone.
Proof. If t(pi) >= t, some K with |K| <= kappa and a minimal S as in Lemma 3 exist; (I, J, H, T) is one of
the counted configurations and the event of Lemma 4 holds for it. Union bound. QED
(The published p_t is the same sum with the loose count; since N_unif <= loose count termwise,
p_t^unif <= p_t^loose.)

**Theorem X (one fixed K_mix; PROVED, numbers CERTIFIED).** For every fixed K with |K| = kappa <= NMB:
Pr[def(pi, K) >= t] <= p_t^fix := the same sum with the fixed count (h <= NMB - kappa). By Lemma 1 (iii)
the left side is the same for every K of size kappa, and by Lemma 2 it bounds every K of size <= kappa.

**Corollary FIX (PROVED given the product law).** Let omega be any random variable independent of pi and
K1 = kappa(omega) any rule with |K_mix| <= kappa. Then Pr[def(pi, K1(omega)) >= t] <= p_t^fix; moreover for
every event F of omega, Pr[F and def >= t] <= Pr[F] p_t^fix, and for every event G with
Pr[G | pi, omega] <= q: Pr[G and def >= t] <= q p_t^fix.
Proof. Condition on omega; pi keeps its law. QED

Use in Theorem L0+ (my reading; the L0+ proof itself is not mine): in `t100-lvl0.md` 6.2 the admissible K1
is chosen from (positions, challenges) only (hypotheses (a), (b), (c) of Theorem F do not involve pi), and
the proof already assumes D_int: "pi independent of (positions, challenges)" for the products
p_11 Pr[E_D] and p_{14-j} Q_j. Under exactly that hypothesis Corollary FIX replaces every p_t by p_t^fix
(take a fixed tie-breaking rule for K1, e.g. the lexicographically first admissible block set). The
earlier notes asked for "(M2): an admissible K1 that does not depend on the positions"; that is stronger
than needed. What is needed is independence of K1 from pi, which is what Proposition IND states
(INHERITED: pi, scales, challenges and positions mutually independent up to eps_coll <= 2^-217).
The headline numbers of section 0 item 1 do NOT use Corollary FIX; it is an option, and it should get one
more reader before a statement relies on it, because it changes which hypothesis carries the term p_14.

---------------------------------------------------------------------------------------------------
## 4. The certificate (own code; `$C/gen_tables.py`, `cert_match.c`, `sum_hist.py`)

Integer fixed point, unit 2^-32 bit; no floating point in any certified quantity.

* `gen_tables.py`: L2UP[n] >= 2^32 log2 n >= L2DN[n] for n <= 140,000 from `decimal` at 60 digits
  (floor and floor + 1; assertion that the value is at distance > 10^-20 from an integer; powers of two
  exact), plus an independent pure-integer check 2^floor(1024 L2DN/2^32) <= n^1024 <= 2^ceil(1024 L2UP/2^32)
  for all n < 5,000 and every 97th n above. W(b, j) as exact big integers (checked against
  sum_b C(B, b) W(b, j) = C(8B, j)), stored as upper bounds of log2. EXPUP[k] >= 2^60 2^(-k/1024).
* `cert_match.c`: log-factorials are integer sums of the tables (LFUP, LFDN); log2 C(n, k) <= LFUP[n] -
  LFDN[k] - LFDN[n-k]; the power A uses L2UP of the numerator and L2DN of the denominator; B is the
  explicit terms e0..e*, e* the first e whose term ratio (E - e)|T| / ((e + 1) RES) is <= 1/64 (integer
  comparison), plus term(e*)/63 for the rest (the ratio decreases in e); if that needs more than 4,000
  terms the same with ratio 1/2, else A is used. Sums of exponentials (for N_unif and B) by an integer
  log-sum-exp: weights ceil-rounded from EXPUP, 128-bit accumulation, log2 of the sum from its top 11 bits
  rounded up (loss <= 0.003 bit). Which of 1, A, B is taken is irrelevant for rigour (each is a bound).
* Every term's upper bound x is counted in a histogram bucket with exponent >= x (resolution 1/64 bit,
  range 2^-2200 .. 2^600; below: counted as 2^-2200; above: the result is declared vacuous).
  `sum_hist.py` adds count * 2^(exponent) in exact integers with 2^(k/64) rounded up at 2^-80.
* Loss against a floating-point sum: <= 0.02 bit. Reproduction of published values (stand-in, loose
  count): p_14 <= 2^-117.7702 (published 2^-117.7784), p_11 <= 2^-89.3093 (2^-89.3227), 2,560 pads
  p_14 <= 2^-190.1629 (2^-190.1728); `hyb-scope` at 3,072 pads: 2^-238.58 and 2^-207.04 reproduced as
  2^-238.58 / 2^-207.03 (loose count, `grid.log`).
* Rigorous given: correct 64-bit / 128-bit integer arithmetic of gcc, correctly rounded `decimal`
  (cross-checked to 10 fractional bits in integers), and my reading of sections 1-3. Not machine-verified.
  All 16 values t = 1..16 are in the `.bin` files (`out/`, `out_scan/`); logs `grid.log`, `scan.log`,
  `final.log`.

---------------------------------------------------------------------------------------------------
## 5. Results by pad count, pinned Recovery circuit and largest circuit

log2 of certified upper bounds. "left / SP" = left vertices / spendable pads for |K_mix| = kappa.
unif = Theorem U (all K_mix); fixed = Theorem X / Corollary FIX; loose = the published count (for
comparison; "vac." = exceeds 1).

IronwoodJoinSplit<2>, pinned key: 30,916 data words, N = 2^16, 242 mixed blocks, R = 1,024, RES = 1,016.

    P      kappa         left/SP      count   p_1      p_2      p_10      p_11      p_13      p_14
    2,048  108 (del)     1,062/1,024  --      no saturating matching for ANY pi: deficiency >= 38  (Pr = 1)
    2,048   92 (padrank)   950/1,024  loose   vac.     vac.     vac.      vac.      vac.      vac. (2^+127.6)
                                      unif    -5.06   -11.13   -72.47    -80.97    -98.30   -107.09
                                      fixed   -6.46   -13.94   -86.58    -96.51   -116.74   -127.01
    2,560  108           1,094/1,536  unif   -10.21   -21.45  -124.13   -137.82   -165.58   -179.64
                                      fixed  -11.39   -23.78  -135.81   -150.68   -180.81   -196.03
    3,072  108           1,126/2,048  unif   -14.43   -29.87  -166.21   -184.12   -220.31   -238.56
                                      fixed  -15.59   -32.20  -177.90   -196.98   -235.51   -254.95
    3,584  108           1,158/2,560  unif   -17.98   -36.98  -201.81   -223.27   -266.56   -288.39
                                      fixed  -19.16   -39.31  -213.48   -236.12   -281.78   -304.77
    4,096  108           1,190/3,072  unif   -21.08   -43.16  -232.62   -257.17   -306.64   -331.53
                                      fixed  -22.23   -45.48  -244.31   -270.03   -321.84   -347.92

key-switch validity (largest pinned circuit): 114,581 data words, N = 2^17, 896 mixed blocks, R = 1,040,
RES = 1,032, del = 110.

    P      kappa         left/SP      count   p_1      p_2      p_10      p_11      p_13      p_14
    2,048  110 / 94      1,729 resp. 1,617 / 1,008     deficiency >= 721 resp. 609 for EVERY pi
    2,560  110 / 90      1,761 resp. 1,621 / 1,520     deficiency >= 241 resp. 101 for EVERY pi
    3,072  110           1,793/2,032  unif   -12.18   -25.37  -143.70   -159.35   -191.02   -207.02
                                      fixed  -15.20   -31.42  -174.03   -192.71   -230.48   -249.53
    3,584  110           1,825/2,544  unif   -15.73   -32.48  -179.28   -198.50   -237.28   -256.84
                                      fixed  -18.77   -38.55  -209.61   -231.86   -276.73   -299.34
    4,096  110           1,857/3,056  unif   -18.83   -38.66  -210.11   -232.41   -277.36   -300.00
                                      fixed  -21.84   -44.70  -240.44   -265.77   -316.81   -342.50

With the padrank cap (kappa = del - min(P/128, 28)) the unif values are equal to the printed digits (the
leading terms do not involve kappa) and the fixed values improve by 4 to 6 bits; see `grid.log`.
All other circuits at all five pad counts: `grid.log` (every line), `final.log`.

**Why 2,048 fails, precisely.**

(1) Counting (PROVED). A saturating matching needs NP + 7 kappa + NMB <= SP, i.e.
    P >= 16 (nu + 1) + (16/15)(7 kappa + NMB). At P = 2,048, kappa = del: 1,062 (JS<2>), 1,090 (Orchard),
    1,226, 1,307 (N = 2^16) > 1,024; 1,375, 1,620, 1,729 (N = 2^17) > 1,008. With the padrank cap
    (92 resp. 94): 950, 978 fit; 1,114, 1,195, 1,263, 1,508, 1,617 do not. In those cases
    def >= left - SP for every pi and Pr[t >= 14] = 1: the L0+ route is impossible, as `hyb-scope.md`
    4.4 says, and no sharper matching argument can exist.

(2) The divergence for JS<2> / Orchard with kappa = 92 is an artifact of the loose count. The family that
    explodes: S = (about 15 pad words) + (ALL 736 words that fit in 92 blocks) [+ block vertices],
    |T| about |S| - t. Largest term at t = 14: (i, j, h, |T|) = (15, 736, 0, 737), value 2^+125.1; at
    t = 1: (55, 736, 150, 940), 2^+317.7. Its factors: A = ((1,016 + 737)/2,032)^11,776 = 2^-2,509 against
    C(1,936, 736) = 2^1,849 "word sets" times C(784, 497) = 2^738 pad sets and C(64, 15) = 2^47 pad-word sets. But a set of 736 words fits in
    92 blocks only if it is the full word set of 92 blocks: there are C(242, 92) = 2^227.6 of them, not
    2^1,849. With N_unif the same family is below 2^-1,400 and the sum is dominated by the true leading
    family, "t dead words": i = h = 0, T empty, j = t, term C(8 NMB, t) (RES/ALLOWED)^(16 t)
    = C(1,936, 14) 2^-224 = 2^-107.55 at t = 14 (a word is dead when all 16 of its coordinates drew
    reserved pads; at 2,048 pads RES/ALLOWED = 1,016/2,032 = 1/2 exactly).
    The stand-in (R = 992: RES/ALLOWED = 0.4847, SP = 1,056) sat just below the point where the loose
    count diverges; R = 1,024 (two more slice vectors) is just above. That is why the earlier notes saw
    "the reserve" as the cause: the reserve moves the artifact, the artifact is the count.

(3) What remains true at 2,048 pads for the two circuits that fit: p_14^unif <= 2^-107.09 / 2^-104.83 is
    an honest bound but with little room: its leading term is 14 dead words among all 1,936 (2,160) mixed
    words, each dead with probability 2^-16. It needs the padrank cap (INHERITED claim), and the
    challenge side of L0+ at 2,048 pads (c_P etc.) is not mine. I do NOT claim tier 1 at 2,048 pads.

---------------------------------------------------------------------------------------------------
## 6. Smallest pad count, and the other levers

`scan.py` / `scan.log`: P = 2,048, 2,176, ..., 3,072, kappa = del, unif and fixed counts. First feasible P
and the certified tails there (log2):

    circuit                 first P with left <= SP     p_11 unif   p_14 unif   p_14 fixed
    IronwoodJoinSplit<2>    2,176 (1,070/1,152)          -96.48     -126.95     -143.43
    OrchardRecovery         2,176 (1,098/1,152)          -94.73     -124.71     -143.43
    SaplingRecovery         2,304 (1,242/1,280)         -102.80     -135.00     -161.95
    payment key A           2,432 (1,331/1,408)         -113.65     -148.85     -179.43
    IronwoodJoinSplit<5>    2,560 (1,407/1,520)         -121.02     -158.24     -190.60
    payment key B           2,816 (1,668/1,776)         -139.32     -181.51     (scan.log)
    key-switch validity     2,944 (1,785/1,904)         -148.54     -193.27     (scan.log)
                            2,816: left 1,777 > 1,776 spendable, fails by one vertex

As soon as a saturating matching can exist, the certified tail is far below 2^-101: the pad count is
decided by counting, not by the tail. At the first feasible P the union bound is already dominated by
dead words (probability (RES/ALLOWED)^16 per word).

* Pad count: 2,944 is the smallest multiple of 128 that serves all seven pinned circuits with
  kappa = del; 3,072 adds 128 pads of margin (left 1,793 of 2,032 for the largest circuit). With 3,072
  pads every N = 2^16 circuit (NMB <= 488) and every N = 2^17 circuit (NMB <= 1,000, i.e. up to 128,000
  data words) is covered: p_14 <= 2^-224.37 resp. 2^-204.80 (CERTIFIED at the extreme NMB; smaller NMB by
  Lemma 2 (ii)).
  LIMIT: `Policy::new` admits packed_log up to 18. A circuit at N = 2^18 has up to 2,024 mixed blocks; the
  left side then exceeds the spendable pads (with the N = 2^17 values of nu, del: NMB <= 1,135 is the
  counting limit at 3,072 pads; the N = 2^18 values of nu, del were not computed). No pinned circuit is
  there, but nothing in the code prevents one. 4,096 pads: NMB <= 2,095 by the same count with the
  N = 2^17 parameters.
* Reserve rule: the reserve is forced to be nu + 1 words by hypothesis (a) of Theorem F; `hyb-scope.md`
  already notes that one word fewer (63 words) does not rescue 2,048. A reserve chosen after pi (e.g.
  the words whose pads are least used) would need condition (A) for non-prefix word sets, uniformly:
  NOT PROVED, not attempted.
* Mixer rule (hypothetical protocol change, NOT analysed beyond the count): if mixed coordinates never
  selected reserved pads there would be no dead words, but the counting bound left <= SP is unchanged, so
  the five larger circuits would still need more pads; and the reserve is a proof object that depends
  on the profile's query counts, which the mixer does not know today. Not recommended over raising P.
* Covering rule: the count is driven by "one matched coordinate per mixed block" (hypothesis (c) of
  Theorem F: NMB - kappa block vertices). Any weakening of (c) is a change of Theorem F, outside this task.

---------------------------------------------------------------------------------------------------
## 7. Key-switch authorization (N = 2^13, 3,692 data words, ladder 4-7~12-11)

Geometry at P pads: first_block 4,480, 29 mixed blocks, R = 1,296 (nu = 80), del = 130 > number of nonzero
blocks, so K' of Lemma 5.1 does not exist and Theorem L0+ does not apply (INHERITED, `hyb-scope.md` 4.5).
The matching is NOT the obstruction: taking all 29 mixed blocks at word level (the largest possible K_mix;
232 words + NP pad words against SP pads) the certified tails are

    P        left/SP       p_1       p_2      p_11       p_14
    2,048    279/752       -2.66     -6.36    -54.85     -73.79      (dead word probability (1,286/2,032)^16 = 2^-10.6)
    2,560    311/1,264     -7.84    -16.70   -111.95    -146.82
    3,072    343/1,776    -12.04    -25.12   -158.26    -205.77
    4,096    407/2,800    -18.69    -38.41   -231.31    -298.75

So with 3,072 pads a level-0 bound for this circuit is blocked only by the rank accounting (Lemma 5.1 /
a different admissible K1 argument), not by pads. At 2,048 pads the matching tail alone (2^-73.8 for
t >= 14) would already miss 2^-100. No level-0 bound for this circuit follows from this note.

---------------------------------------------------------------------------------------------------
## 8. Monte Carlo on the mixer logic (MEASURED)

`$C/mc.c` (`mc2.c` = the same plus one more counter). Port of the selection of `Layout::visit` (available
list, j = i + r % (len - i), swap) with xoshiro256** for r; exact maximum matching by augmenting paths.
K_mix choices: (a) the first kappa mixed blocks (a fixed K_mix, Theorem X); (b) the kappa blocks ranked by
(number of dead words, then fewest spendable pads of a word): a heuristic LOWER bound for the maximum over
K_mix (the exact maximum over C(NMB, kappa) sets is not computed).

Validation against the real code: the added test `r3k_cert_dump_visits` in the crate copy calls the real
`Layout::visit` (real BLAKE2 XOF) for counter seeds and dumps the pad of every mixed position; `mc` reads
that file instead of its own generator. 6,000 seeds (JS<2>, PAD_WORDS = 3072), 1,500 (key-switch validity,
3072), 8,000 (JS<2>, 2048): exclusion pad % 128 != lane never violated, no repeated pad in a lane, chi-square
of the pad histogram of a lane 2,880 / 2,807 on 3,047 degrees of freedom (expected 3,047 (1 - 242/3,048) =
2,805 for sampling without replacement), fraction of coordinates on reserved pads 0.33332 (exact 1/3),
0.33851 (exact 0.33858), 0.49996 (exact 1/2), and the same deficiency statistics as the port (below). The
crate's own test `buffered_mixer_matches_the_unbuffered_stream` already checks the selection rule against
an independent replay of the stream.

    geometry (P, R, NMB, kappa)       source      trials     Pr[def >= 1]      Pr[def >= 2]     certified p_1 / p_2
    JS<2>  2,048, 1,024, 242, 92      real visit    8,000    (a) 95: 1.19e-2   (a) 1            fixed 2^-6.46 = 1.13e-2 / 2^-13.94 = 6.4e-5
                                                             (b) 251: 3.14e-2  (b) 5            unif  2^-5.06 = 2.99e-2 / 2^-11.13 = 4.5e-4
    JS<2>  2,048, 1,024, 242, 92      port        400,000    (a) 4,487: 1.122e-2   21: 5.3e-5   fixed 1.13e-2 / 6.4e-5
                                                             (b) 11,730: 2.933e-2  168: 4.2e-4  unif  2.99e-2 / 4.5e-4
    JS<2>  3,072, 1,024, 242, 108     real visit    6,000    0                 0
    JS<2>  3,072, 1,024, 242, 108     port      1,000,000    (a) 14: 1.4e-5    0                fixed 2^-15.59 = 2.03e-5 (expected 20.3)
                                                             (b) 42: 4.2e-5    0                unif  2^-14.43 = 4.53e-5 (expected 45.3)
    ksv    3,072, 1,040, 896, 110     real visit    1,500    0                 0
    ksv    3,072, 1,040, 896, 110     port        250,000    (a) 9: 3.6e-5     0                fixed 2^-15.20 = 2.66e-5 (expected 6.6)
                                      (two runs, 100,000 + 150,000)  (b) 57: 2.28e-4   0        unif  2^-12.18 = 2.16e-4 (expected 53.9)
    ksv    4,096, 1,040, 896, 110     port         30,000    0                 0                unif 2^-18.83 = 2.1e-6
    ksa    3,072, 1,296, 29, 29       port        300,000    60: 2.0e-4        0                unif  2^-12.04 = 2.37e-4 (expected 71)
    JS<2>  2,560, 1,024, 242, 108     port        300,000    (a) 120: 4.0e-4   0                fixed 2^-11.39 = 3.73e-4 (expected 112)
                                                             (b) 263: 8.8e-4   0                unif  2^-10.21 = 8.44e-4 (expected 253; exact E[dead words] 8.32e-4)

Reading. (i) Deficiency 0 is typical: at 3,072 pads about 1 proof in 22,000 (JS<2>) or 4,700 (key-switch
validity) has ANY dead word among all its mixed words, and that is the certified p_1 to within 1%
(exact expected number of dead words, `final.py`: 2^-14.440 against p_1^unif <= 2^-14.43; 2^-12.194 against
2^-12.18). (ii) At 2,048 pads the estimates sit just below the certified p_1, p_2 for both the fixed K_mix
and the heuristic worst K_mix: the union bound's leading terms are the true leading terms. Every count in the table is within two
Poisson standard deviations of the count predicted by the certified leading term. One sub-run stood out:
key-switch validity (a) had 7 events in the first 100,000 trials against 2.7 expected; the second run
(150,000 trials, other seed) had 2 against 4.0; pooled 9 against 6.6. I read it as a fluctuation (the
pooled count is unremarkable), not as a bias of the port. (iii) Events with deficiency different from the
number of dead words: 49 of 400,000 and 1 of 8,000 at 2,048 pads, none in any run at 2,560 pads or more.
I did not dissect them; the natural candidate is the family (i, j, h, |T|) = (0, 2, 0, 1) (two words whose
only spendable pad is the same), which the B bound puts at 2^-12.2, i.e. at most 85 in 400,000. (iv) Monte Carlo says nothing about 2^-100; it checks the model and the leading terms only.

---------------------------------------------------------------------------------------------------
## 9. Hypotheses, gaps, what was not done

Hypotheses of the certified numbers: (H1) the XOF stream is uniform (Proposition IND, INHERITED) - then
Lemma 1; (H2) the graph M(pi, K) and the cap |K_mix| <= kappa are what Theorem L0+ needs (INHERITED,
section 2; kappa = del needs nothing beyond dim D1 <= del); (H3) profile parameters nu, del as in section 1
(recomputed from the real Policy output, definitions INHERITED). Corollary FIX additionally uses
independence of pi from (positions, challenges) (D_int / Proposition IND, INHERITED).

Gaps.
1. I did not re-derive anything outside the matching: c_P, (A), (B7), Q_j, Pr[E_D], Theorem F, Lemma 5.1.
   The statement "tier 1 <= 2^-112.65 at 3,072 pads" rests on those; this note only removes the matching
   tail from the list of open items for the seven Recovery-ladder circuits.
2. The padrank cap (kappa = del - min(P/128, 28)) is INHERITED and only stated for the stand-in in
   `hyb-inherit.md`; the 2,048-pad numbers for JS<2> / OrchardRecovery depend on it. Not needed at >= 2,176.
3. Corollary FIX has one author (me) and contradicts the caution of `hyb-scope.md` (M2) / `hybrid.md`
   section 10; it should be reviewed before use. No headline number uses it.
4. The certificate is integer arithmetic with outward rounding, not exact rationals for all ~10^8 terms
   and not machine-verified (section 4 lists what it trusts).
5. Key-switch authorization: matching certified, no level-0 bound (section 7).
6. N = 2^18 circuits: not covered by 3,072 pads in general (section 6); parameters not computed.
7. Monte Carlo: the maximum over K_mix is only bounded from below by a heuristic; the port is validated
   statistically against the real stream, not bit for bit.
8. The data-word counts are read from the scope round's log of the orchard tests; I did not re-run them.

## 10. Files (`/tmp/claude-0/s/819529963963/scratchpad/r3k/cert/`)

    gen_tables.py, tables.bin      certified log tables, W(b, j)
    cert_match.c                   the union bound (modes 0 loose, 1 unif, 2 fixed), histogram output
    sum_hist.py                    exact summation of a histogram
    prof.py, grid.py, grid.log     8 circuits x 5 pad counts x caps x 3 counts
    scan.py, scan.log              P = 2,048..3,072 in steps of 128
    extreme.log                    3,072 pads at the largest NMB of N = 2^16 (488) and N = 2^17 (1,000)
    final.py, final.log            tables of this note, matching part with the inherited Q_j, Pr[E_D]; exact dead-word expectation
    out/, out_scan/                histograms (all t = 1..16), gzip-compressed after the runs (gunzip before sum_hist.py)
    mc.c, mc2.c, mc_out/           Monte Carlo; real_*.log are runs on the real Layout::visit
    ws/                            crate copy with the dump test (compact_mask.rs: PAD_WORDS edited, one test added)
    dbg.py                         float cross-check of single terms (stand-in)
