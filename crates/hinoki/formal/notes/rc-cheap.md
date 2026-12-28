# rc-cheap: cheap sufficient prover-side checks for (CV), above all for the hardware wallet (N = 2^13)

Line "cheap" of the round "design and prove the prover-side rank check". Everything of mine is in
`/tmp/claude-0/s/819529963963/scratchpad/rc/cheap/` (section 11). Nothing under `crates/*/src`, no Lean
file and no doc was touched; nothing committed. This line has no Lean file and proves nothing in Lean.

Status words. PROVED: complete paper argument in this note from the stated model and the named inherited
statements. INHERITED: taken from the cited note, read, not re-derived here. MEASURED: exact GF(2^128)
computation on finitely many instances (own code unless said otherwise); evidence for those instances
only. READ: read in the source. OPEN: neither proved nor refuted. Nothing here is machine-checked.

**Everything below is for `PAD_WORDS` = 3,072.** The crate constant is 2,048
(`pcs/beep/compact_mask.rs` l.18). At 2,048 pads the positional check of this note cannot work for the
hardware-wallet circuit (section 9: MEASURED, the device T is saturated there), and no matching graph of
this note was designed for 2,048 pads.

---------------------------------------------------------------------------------------------------
## 0. Verdict

Negative and limiting statements first.

1. **No combinatorial predicate on the two position sets was found that provably implies W51(pos)**, and
   I do not believe one can be had without the open cross-family mathematics of `rp-ks13.md` section 7.
   Any sound exclusion rule has to exclude every failing set, and the failing sets are not classified.
   New in this line (MEASURED, section 6.3): **W51 fails for pairs whose level-1 set is uniform random**,
   when at least 54 of the 58 level-0 positions lie in [0,64) (3 to 19 failures per 60 such pairs); the
   earlier description "every failing pair has at least 56 level-0 positions below 256, and 18 of 20
   share a level-1 condition" does not describe the failing set (the new pairs have only 54 positions
   below 256). Their honest probability is at most 2^-408.86, so no number changes; the point is that
   explicit rules are not a safe design.
2. What is delivered instead is the second option of the task: **a small exact rank computation on the
   positional core at the actual challenges (check RC13)**. It is small-algebra, not combinatorial:
   about 0.68 million multiplications in GF(2^128) and 0.26 MB of working memory in the typical case
   (0.36 MB worst case), against about 66 MB for the exact check on the view. The repository does not
   state the hardware wallet's RAM beyond "a few megabytes" (section 1), so **whether 0.26 MB is
   affordable on the device is not established here**; no number was invented.
3. **The rigorous lower bound on the pass probability of RC13 is weak: 2^-8.05** (Lemma PASS, section 4).
   The zero-knowledge error after rejection sampling is (joint residual)/(pass probability), so the
   fully proved conditional error is 2^-107.74, not 2^-115.79. Measured pass rate: 7,000 of 7,000 uniform
   position pairs of mine (plus 6,000 of 6,000 in `rp-ks13.md`); the true retry rate is far below 2^-12 on
   that evidence, but only "at most 1 - 2^-8.05" is proved.
4. The residual bounds inherit every challenge-side statement of the earlier rounds (section 3.3); the
   one new ingredient of the N = 2^13 chain, Lemma S1' / Proposition RED of `rp-ks13.md` (one author,
   read by one reviewer), is now also supported by exact ranks on U computed with my own code on
   every instance run (section 6), which is evidence and not a second proof.
5. The stock-mixer route for the seven large circuits needs the check AFTER the proof is produced (its
   graph depends on positions and challenges); only for 30,916 data words is there a seed-only graph.
6. Nothing was run on a device or an emulator. The checks were not written in Rust and not integrated
   into a scratch copy of the crate: they are standalone C programs fed by exact models and by dumps of
   the executing prover.

Positive part: three checks, each with a proof that passing it implies (CV) for that transcript up to a
stated residual, for every position set.

| check | input (all public) | what it decides | cost | where |
|---|---|---|---|---|
| **RC13** | 7 fold challenges, 2 + 5 + 5 + 5 + 5 DEEP points (first two of fold 2; folds 3, 4, 5, 6), 2 level-1 pins, 58 + 33 positions | x_g not in {0,1}; the 7 word-level targets of `rp-ks13.md` are independent modulo S_w at the actual challenge point | about 675,000 field multiplications; 259,856 bytes typical (331,296 + 31,376 worst case) | N = 2^13 only |
| **M13** | the pad selection of the mixer seed | a matching of the 232 mixed words and the 112 pad words [80,192) into the pads [1280,3072) | 0 field multiplications; about 11.4 kB; seed-only, can run before the commitment | N = 2^13 only |
| **M16** | pad selection, positions, challenges | a matching of Theorem U's graph (reserve R0, pad words [nu,192), the words of K_mix, the other mixed blocks) | one greedy column basis of the 108 (110) x (24 + B) slice matrix over GF(2^128) for K_mix (B = number of mixed blocks, 242 to 896) and one bipartite matching with at most 1,626 left vertices (2,065 in the variant "all"). Estimate, not measured on a counter: a basis of at most 110 vectors of length 110 is 193,600 bytes, and (24 + B) x 110^2 is about 1.1 x 10^7 multiplications at B = 896 | N = 2^16, 2^17 |

| circuit | route | checks | Pr[check passes and rank statement fails], every position pair, every fixed q (joint residual) | retry rate | error conditional on passing |
|---|---|---|---|---|---|
| key-switch authorization, 3,692 (2^13) | rule P_80 | RC13 | 4,733 rho + 2^-319 = **2^-115.79** | proved <= 1 - 2^-8.05; measured 0 of 7,000 (+ 6,000) | proved **<= 2^-107.74** |
| the same | rule P_80 | RC13 + M13 | 4,733 rho = 2^-115.79, with no use of Theorem P | the same (M13 fails with probability <= 2^-319 under the rule) | <= 2^-107.74 |
| the same | stock mixer | RC13 + M13 | 4,733 rho = **2^-115.79** | M13: proved <= 2^-12.10, measured 2^-12.4; RC13 as above | proved **<= 2^-107.65** |
| 30,916 / 34,525 / 51,931 / 62,280 (2^16) | rule P_80 | none | 2^-113.11 / -113.19 / -113.68 / -114.07 (`rulep.md`) | 0 | the same |
| the same | stock mixer | M16 | c_U rho = **2^-113.21 / -113.30 / -113.83 / -114.27** | proved <= 2^-17.12 | the same to 4 decimals |
| 69,332 / 100,656 / 114,581 (2^17) | rule P_80 | none | 2^-112.58 / -113.17 / -113.54 (TRANSFER) | 0 | the same |
| the same | stock mixer | M16 | c_U rho = **2^-112.65 / -113.28 / -113.68** (TRANSFER) | proved <= 2^-16.87 | the same to 4 decimals |

rho := 1/(2^128 - 1). "Rank statement fails" = rank(V_q G) != rank_U(nc) + 13; on its complement (CV)(q)
holds (Lemma U). So **all eight pinned circuits reach a clear-view rank error below 2^-105 with a cheap
check, on paper**, under either mixer rule, with the hypotheses of section 3.3, at 3,072 pads:
worst case 2^-107.65 (hardware wallet, stock mixer, using only the proved pass rate), 2^-112.65 for the
large circuits. The composed clear-view statement adds eps_pre and the inherited terms (section 5).

---------------------------------------------------------------------------------------------------
## 1. The device / low-memory prover path: what the source says (READ)

* `src/lowmem/mod.rs` l.1: "A small-space Hinoki prover for devices with a few megabytes of RAM."
  l.218-221: `LiveMap`'s 256-line cache "lives on the on-chip stack while the table is in PSRAM".
  `orchard/src/circuit/halo2/recovery/key_switch/hardware_wallet/device.rs` l.133: the key is "about
  0.6 MB"; l.8-15: the firmware supplies the two field multiplications. **No RAM size, no stack size, no
  timing and no device model appears anywhere in `crates/hinoki` or in the orchard key-switch directory**
  (searched for RAM, PSRAM, MB, MiB, KiB, megabyte). So the device budget is unknown to this note; costs
  are given in bytes and field multiplications.
* Build: without `std` only the device prover is built (`lib.rs` l.12-29, feature `device-prover`),
  on `core` + `alloc`. On 32-bit Arm without `std` the field product and the 64-bit carry-less product
  are linked from the firmware (`halo2_hinoki_f128_mul`, `halo2_hinoki_clmul64`, `binary_field.rs`
  l.328-356), expected constant-time. The cost of one multiplication on the device is therefore a
  firmware property that the repository does not state.
* Entry: `DeviceKey::synthesize` then `DeviceKey::prove_with_device(advice, instance, inputs, device)`
  (`lowmem/mod.rs` l.538-573) -> `HinokiKey::prove_with_advice` (`proof/prover.rs` l.58-143), the same
  function as the stock prover; the proof is byte-identical to the stock prover's for the same seeds.
  One device proof at a time (the mode is a program-wide `spin::Mutex` without `std`).
* Randomness: `Device::fill_random(&mut [u8]) -> bool` is the proof's only randomness
  (`pcs/beep/mod.rs` l.453-476, `random_seed`). Each 32-byte seed is
  BLAKE2s(key = seed_key; draw counter || 32 device bytes), seed_key = hash of (key digest, instance,
  advice, input bits) (`lowmem/mod.rs` l.142-160, 575-594). The draw counter lives in the mode and
  starts at 0 in every `prove_with_device` call.
* Streaming / memory behaviour that matters here: in low-memory mode the commitment keeps the message
  (8,192 words = 131,072 bytes at N = 2^13) and the salt seed and regenerates coset subtrees
  (`pcs/commitment.rs` l.124, 178-202, `commit_salted_roots`); the row weights of the opening are kept
  as factors (`proof/prover.rs` l.117-124); BitZ's row-image cache is optional memory lent by the
  device. The mixer selection is never stored: `Layout::visit` regenerates it from the seed stream
  each time (`compact_mask.rs` l.47-81), once in `mask` and once per `extend_weights`.
  `prove_with_advice` drops the Pallas values and the batch before the opening (`prover.rs` l.93,
  112): **a restart after the opening cannot resume inside the function; it is a new
  `synthesize` + `prove_with_device`.**
* Consequences for a retry loop (design remarks from the source, not tested): (i) a retry must draw new
  seeds; a new `prove_with_device` call restarts the draw counter at 0, so with a stuck generator the
  retry reproduces the same transcript and the loop does not terminate. That is a liveness failure only
  (no proof is released), but the loop should be bounded or an attempt counter hashed into the seeds.
  (ii) M13 depends on the mixer seed alone and can be evaluated inside `prepare_message`
  (`beep/mod.rs` l.219-222) before anything is committed: a failure costs one more `visit`.
  (iii) RC13 needs the fold challenges, DEEP points, pins and both position sets, which exist only at
  the end of `Opening::prove`; a failure costs a whole proof. On the measured evidence that never
  happens; the proved bound allows it with probability up to 1 - 2^-8.05 per attempt.
* Reference scale for the cost of RC13 (READ, `commitment.rs` l.204-218 `evaluate_rows`): opening one
  level-0 row costs N = 8,192 products, so the 58 opened rows cost 475,136 products. RC13 costs about
  as much as opening the level-0 rows a second time and a half, and its memory is about twice the
  committed message that the low-memory prover already holds.

---------------------------------------------------------------------------------------------------
## 2. The checks, exactly

Geometry of the hardware-wallet circuit (`rp-ks13.md` section 1, recomputed by `rc13.c`'s row counts):
`Policy::new(13, [4,7], 13, 3, 3692, Some([12,11]))`, `PAD_WORDS` = 3,072; N = 8,192; index
j = 128 k + 16 l' + l; word a = 8k + l'; pads = blocks [0,24), zero blocks [24,35), mixed blocks [35,64);
K_U = the 53 pad and mixed blocks; A_U = its 424 words. S_b = normalised subspace polynomials of the
novel basis, X_n = product of S_b over the bits of n; alpha_p = from_bits(p), beta_q = from_bits(q).
eps_g = (1 + x_g, x_g); e1 = eps_4 (x) eps_5 (x) eps_6 in F^8 (index l', bit h of l' selects eps_{4+h}).

### 2.1 RC13 (positional word-level check, N = 2^13)

Input: x_0..x_6; z_{2,1}, z_{2,2} (first two DEEP points of fold 2); z_{3,i}, z_{4,i}, z_{5,i}, z_{6,i}
(i = 1..5); the two level-1 pins; the 58 level-0 and 33 level-1 positions.

Word-level vectors, all of the form u (x) w with u in F^8 (lanes l') and w in F^53 (blocks of K_U):

| generators of S_w | number | u[l'] | w[k] |
|---|---|---|---|
| final words | 53 | e1[l'] | [k = k0] |
| opened level-1 lanes | 33 x 8 | [l' = l'0] | X_k(beta_q) |
| opened level-0 word slices | 58 | X_{l'}(alpha_p) | X_{8k}(alpha_p) |
| fold-3 word slices, level-1 pins | 5 + 2 | X_{l'}(z) | X_{8k}(z) |
| DEEP rows of fold 4 + g (g = 0, 1, 2), b = 0, 1 | 3 x 5 x 2 | [bit_g(l') = b] eq_g(l' mod 2^g) X_{l' >> (g+1)}(z) | X_{k << (2-g)}(z) |

eq_g(c) := product over h < g of eps_{4+h}[bit_h(c)].

| targets | number | u[l'] | w[k] |
|---|---|---|---|
| word slices of z_{2,1}, z_{2,2} | 2 | X_{2 l'}(z) | X_{16k}(z) |
| O_s of z_{3,1}, z_{3,2} (level 4) | 2 | [l' odd] X_{l'-1}(z) | X_{8k}(z) |
| O_s of z_{4,1..3} (level 5) | 3 | [bit_1(l') = 1] eps_4[l' mod 2] X_{(l' >> 1) - 1}(z) | X_{4k}(z) |

(These are the tables of `rp-ks13.md` section 1 and `r3k-rederive.md` section 3; I implemented them from
the tables and from the fold definition, and the result agrees with that line's model in every number
compared, section 6.1.)

Algorithm.
0. If some x_g, g = 0..6, is 0 or 1: reject.
1. B1 := the 33 x 53 matrix (X_k(beta_q)), k in K_U. Reduced row echelon form; r1 := its rank
   (24 <= r1 <= 33); P := pivot blocks, Fr := the nf = 53 - r1 free blocks. For w in F^53 put
   pi_B(w)[j] := w[Fr_j] + sum_i w[P_i] R_i[Fr_j] (R_i the reduced rows): pi_B is onto F^nf with kernel
   the row space of B1.
2. lam(u)[l' - 1] := u[l'] + (e1[l']/e1[0]) u[0], l' = 1..7: onto F^7 with kernel F e1.
3. For each of the 58 + 7 + 30 = 95 remaining generators u (x) w, in any order, form
   lam(u) (x) pi_B(w) in F^(7 nf) (7 + nf r1 + 7 nf products) and add it to an echelon basis.
4. Do the same with the 7 targets. **Pass iff all 7 are independent of what precedes them.**

The generators can be produced one at a time; the working memory is the echelon basis
(at most 102 rows of 7 nf field elements: 102 x 140 x 16 = 228,480 bytes when r1 = 33, at most
102 x 203 x 16 = 331,296 bytes), B1 (33 x 53 x 16 = 27,984 bytes), one row (2,240 to 3,248 bytes), one
generator (1,152 bytes): 259,856 bytes typical. (`rc13.c` holds all 102 generators at once and reports
376,208 bytes; that is a property of the test program.) Multiplications, counted by the program:
674,856 on a uniform instance (mean 675,677 over 200 instances, maximum 676,642), which includes 135
inversions by exponentiation (254 products each); 261,263 on the lowest-positions pair (r1 = 25, where
most generators collapse). Constants needed: the 13 + 13 normalisation constants of the novel basis.
Time on the (loaded) x86 host with PCLMUL: 4 ms.

### 2.2 M13 (matching check on the pad selection, N = 2^13)

Input: pi(c) for the 3,712 mixed coordinates c (from `Layout::visit`). Bipartite graph: left = the 232
mixed words (block 35 + i, lane l') and the 112 pad words a in [80,192); right = the 1,792 pads
[1280, 3072). Mixed word -> the pads pi(c) >= 1280 of its 16 coordinates; pad word a -> its own 16 pads
16a .. 16a + 15. **Pass iff a matching saturates the 344 left vertices** (augmenting paths).
Memory in a direct implementation: the selection as 3,712 16-bit values (7,424 bytes; or regenerate it
from the stream), the matching as 1,792 16-bit values (3,584 bytes), a visit bitmap (224 bytes).
No field arithmetic. Time on the host: below 0.5 ms including drawing the selection.

### 2.3 M16 (matching check, N = 2^16 and 2^17; needs positions and challenges)

nu := 63 (2^16), 64 (2^17); nu7 := 58. R0 := lanes {0, 8..15} of the pad words a < nu and lanes 1..7 of
the pad words a < nu7 (973 / 982 pads). Block slices (functions of the block k): X_{8k}(zh^16) (2 header
pins), X_{8k}(z^8) (fold 0), X_{k << (6-f)}(z) (folds f = 1..6), X_{8k}(pin) (2), X_{8k}(alpha_p) (38),
X_k(beta_q) (28): 108 (2^16), 110 (2^17) vectors (`r3k-rederive.md` section 3).
1. K_mix := the mixed blocks whose column, taken in increasing order after the columns of the blocks
   [0,24), is independent of the previous columns of the slice matrix restricted to K_U (greedy column
   basis; at most 84 / 86 blocks). This is exact arithmetic at the actual challenges.
2. Graph: left = the pad words [nu,192) (own 16 pads), the 8 words of each block of K_mix (the pads of
   their 16 coordinates), one vertex per other mixed block (the pads of its 128 coordinates); right =
   the pads outside R0; an edge only to a pad outside R0. **Pass iff a matching saturates the left side.**
Variant "all" (30,916 data words only): K_mix := all 242 mixed blocks; then the graph depends on the seed
alone (the graph H(seed) of Corollary S, `rs-cross.md`), 2,065 left vertices against 2,099 pads.

---------------------------------------------------------------------------------------------------
## 3. Theorems: passing implies the rank statement, up to a stated residual

Experiment: the product experiment of Proposition IND (`rankstmt.md` 1.2): the scales independent uniform
on F \ {0} and independent of (pi, challenges, positions); the field challenges independent uniform on F
(x_0 on F \ {0}) given the positions; positions distinct within each level. The law of pi is used only
where said.

### 3.1 Lemma Q (RC13 computes the pointwise word-level statement; PROVED)

Assume x_4, x_5, x_6 not in {0,1}. RC13 passes at (positions, challenges) iff the 7 targets are linearly
independent modulo S_w (the span of all 412 generators) as vectors of F^8 (x) F^53 at that point.

Proof. e1[0] = (1 + x_4)(1 + x_5)(1 + x_6) != 0, so lam is defined, onto F^7, with kernel F e1. pi_B is
onto F^nf with kernel B1 := the row space of (X_k(beta_q)). The kernel of lam (x) pi_B on F^8 (x) F^53 is
F e1 (x) F^53 + F^8 (x) B1 (kernel of a tensor product of two surjections). The final words span
F e1 (x) F^53 and the opened level-1 lanes span F^8 (x) B1. Hence a combination of targets lies in S_w
iff its image lies in the span of the images of the other 95 generators. Steps 3-4 test exactly the
independence of the 7 target images modulo those 95 images. QED

MEASURED: RC13 against the unreduced 419 x 424 elimination (`direct` in `rc13.c`): same verdict and
same number of independent targets on every instance where both ran (section 6).

### 3.2 Theorem RC (N = 2^13; PROVED modulo the INHERITED items of 3.3)

Let (pi, s, challenges, positions) be a public datum of the key-switch authorization geometry at 3,072
pads, pi any pad selection that `Layout::visit` can output (stock or rule P_80). Define the challenge
events (all nonzero-polynomial conditions for every set of distinct positions):
(A_80) the 80 stage-1 slice vectors are independent on the pad words [0,80) (degree 3,318);
(C_lo) the 15 one-value conditions of `rp-ks13.md` section 3; (C') the 44 one-value / low-degree
conditions of Proposition C at this profile ((D2) 15, (D3) 18, D_s 9, G_5 and g' 2).

**(i) Pointwise in pi and the positions.** Suppose RC13 passes, (A_80), (C_lo) hold, and there is a
partial transversal Sigma (coordinates in pairwise distinct pad clusters) that contains the pad
coordinates of the words [0,80) and one coordinate of each of the 112 pad words [80,192) and of each of
the 232 mixed words. Then r_T(Sigma) = r_T(U) = rank_U(nc) + 13.

**(ii) With M13.** If M13 passes for pi, such a Sigma exists. Hence for every pair of position sets,
every pi and every fixed q:

    Pr_{s, challenges}[ RC13 passes and M13(pi) passes and rank(V_q G) != rank_U(nc) + 13 ]
        <=  (3,318 + 15 + 44 + 1,343 + 13) rho  =  4,733 rho  =  2^-115.79,

and on {both pass} minus that event (CV)(q) holds. **No law of the pad selection is used**: the bound is
over the scales and the challenges only.

**(iii) Rule P_80 without M13.** Under the ideal law of rule P_80 (with the real sampler: factor
1 + 2^-41), for every pair of position sets and every fixed q:

    Pr_{pi, s, challenges}[ RC13 passes and rank(V_q G) != rank_U(nc) + 13 ]  <=  4,733 rho + (1 + 2^-41) 2^-319.956  =  2^-115.79.

Proof. (i) System (W) of `rp-ks13.md` section 4: if f in T vanishes on Sigma then, by (A_80) on the words
a < 80 and (N), f = e0 (x) g on U with g a word-level functional of the form (3.1) of that note, and g
vanishes on every word that has a coordinate in Sigma, i.e. on all of A_U; so f = 0 on U and
r_T(Sigma) = r_T(U). Lemma S1' of `rp-ks13.md` (under (N), (A_80), (C_lo)): a relation
sum c_s O_s + nu = 0 on F^U has c_s = 0 for the six sources of levels 0, 1, 2 and yields a word-level
relation (3.1) among the 7 targets modulo S_w with c_s = t_i (x_3 + (1 + x_3) z_i) for the two fold-2
sources. RC13 passed, so by Lemma Q the 7 targets are independent modulo S_w at this point: all
coefficients vanish, the 13 O_s are independent modulo span(nc) on F^U, r_T(U) = rank_U(nc) + 13.
(ii) A saturating matching assigns to the 344 groups distinct pads >= 1280; take for a pad word its
matched pad coordinate and for a mixed word a coordinate whose selected pad is the matched pad; with the
1,280 pad coordinates of the words [0,80) these lie in pairwise distinct clusters. Chain:
rank(V G) <= rank_U(nc) + 13 (Lemma U, all values); rank(V G) >= rank(T G) outside Proposition C's event
(13 rho, given (C')); rank(T G) >= r_T(Sigma) outside a scale event of probability <= 1,343 rho given
everything else (Theorem R+; Sigma is a function of (pi, positions, challenges), not of the scales);
r_T(Sigma) = rank_U(nc) + 13 by (i). (N) is part of RC13. Union: 3,318 + 15 + 44 + 13 + 1,343.
Equality gives (CV)(q) by Lemma U. (iii) Under rule P_80 every mixed coordinate selects a pad >= 1280;
Theorem P (29 blocks, kmax = 29) gives the saturating matching outside probability
(1 + 2^-41) 2^-319.956 (`rulep.md` 2.2, bridges B1-B3). QED

What Theorem RC does not say: nothing for every q simultaneously (Proposition C's event depends on q);
nothing if RC13 is evaluated at other values than the transcript's; nothing at 2,048 pads; nothing for
another Policy. RC13 rejecting does not mean (CV) fails (`rp-ks13.md` 5.4: on failing sets the rank
statement held on the instances computed).

### 3.3 Hypotheses of Theorem RC, all of them

| | hypothesis | status |
|---|---|---|
| R1 | the Policy and layout of section 2; `PAD_WORDS` = 3,072; pi obeys the two rules of `visit` (injective per final lane, pad not congruent to the lane); for (iii) rule P_80 as in `rulep.md` section 1 | definition; 3,072 pads and the rule exist as scratch diffs only |
| R2 | product experiment (Proposition IND) | INHERITED, not re-derived |
| R3 | row model: tensor table of the rows; T = span(nc) + span(O_s); nc rows factor through F^U; claim chain | INHERITED (`r3k-rederive.md` sections 2-3); pad side compared with the executing prover by earlier lines; my own word-level and U-level implementation of the table agrees with `ks13.c` on every number compared |
| R4 | Lemma S1' and system (W) of `rp-ks13.md`; (A_80) is a nonzero polynomial of degree <= 3,318 for every set of distinct positions; (C_lo) | INHERITED, PAPER (one author, read by the reviewer of that round). Re-read here; supported by the exact U-level ranks of section 6 (RC13 verdict = [rank_U(T) = rank_U(nc) + 13] on every instance) |
| R5 | Proposition C at this profile and its 44 conditions; statement 5.1 (upper bound); Theorem R+ | INHERITED (`r3k-rederive.md`; "read for this profile, not re-derived" in `rp-ks13.md`) |
| R6 | Lemma U (equality implies (CV)(q)) | INHERITED; machine-checked in abstract form (`RuleP.lemmaU`, `rowCV_imp_CV`) |
| R7 | for (iii) only: Theorem P at 29 blocks with bridges B1-B3 | INHERITED (`PrivateReserve.theoremP_P80_319` abstract; bridges PAPER) |

### 3.4 Theorem MU (seven large circuits, stock mixer or any mixer, with M16; PROVED modulo INHERITED)

N = 2^16 or 2^17, 3,072 pads, any of the seven data sizes, pi any selection `visit` can output. For every
pair of position sets and every fixed q:

    Pr_{s, challenges}[ M16(pi, positions, challenges) passes and rank(V_q G) != rank_U(nc) + 13 ]  <=  c_U rho,

c_U = 28,263 / 26,583 / 18,423 / 13,563 (2^16) and 41,731 / 27,031 / 20,491 (2^17): 2^-113.21 / -113.30 /
-113.83 / -114.27 and 2^-112.65 / -113.28 / -113.68 (the three of 2^17 with the TRANSFER of Lemma 5.1 and
Proposition C). On {pass} minus that event (CV)(q) holds.

Proof. It is the proof of Theorem U (`rankstmt.md` 3.2, `rs-geoms.md` section 5) with its only
probabilistic statement about pi (the matching exists outside p_fix) replaced by the check. The greedy
K_mix makes K1 := [0,24) u K_mix a set of blocks on which the span D1 of all block slices restricts
injectively (exactly, at the actual challenges). A saturating matching gives Sigma := R0 u {the matched
coordinates}, a partial transversal that contains R0, covers every word of every block of K1 (pad words
below nu through R0, the others and the words of K_mix through the matching) and one word of every
block of K_U. Theorem F (under (N), (A), (A7)): r_T(Sigma) = r_T(U). Lemma 5.1: r_T(U) = rank_U(nc) + 13
outside E_ch. Theorem R+ (n - 1) rho, Proposition C 13/2^128, Lemma U. The constant c_U is the one of
Theorem U (c_E + deg (A7) + n - 1 + 13). QED

Hypotheses: R2, R3, R5, R6 as above for these geometries, Theorem F, Lemma 5.1 and the degree counts of
`rankstmt.md` (INHERITED; TRANSFER at N = 2^17), the Policies of `rankstmt.md` 1.1.

Retry rate (PROVED, INHERITED from Theorem U): the greedy K_mix is a function of (positions,
challenges), independent of pi, so Pr_pi[M16 fails] <= (1 + beta) p_fix = 2^-17.12 (2^16), 2^-16.87
(2^17) for every position pair and challenge value.

Variant "all" at 30,916: Corollary S (`rs-cross.md`): residual 184,642 rho = 2^-110.50, retry <= 2^-15.57,
seed-only. M16 with the greedy K_mix is better in both numbers but needs the transcript.

---------------------------------------------------------------------------------------------------
## 4. Retry rates

### 4.1 Lemma PASS (a proved lower bound on the pass probability of RC13)

For honest positions (uniform distinct in [0, 2^13) at each level) and challenges as in the product
experiment:

    Pr[ RC13 passes ]  >=  prod_{i<58} (1 - 511/(8192 - i)) * prod_{i<33} (1 - 441/(8192 - i)) * (1 - 12,045 rho) - 13 rho  =  2^-8.0487.

Proof. Let M' be the 381 x 424 matrix with rows: the 53 final words; lanes l' = 1..7 of the 33 opened
level-1 rows (231); the 58 level-0 slices; the 7 fold-3 slices and pins; the b = 0 rows of the fold-6
points and both rows of the fold-4 and fold-5 points (25); the 7 targets. Its entries are polynomials in
the challenges and in the points alpha_1..alpha_58, beta_1..beta_33 regarded as indeterminates
(X_a(alpha) has degree a). At the point of instance seed = 1 of `logs/known_cert.log` M' has rank 381
(MEASURED once, exact: the 374 rows of S_w' are independent and the 7 targets add 7), so some 381-minor
P is a nonzero polynomial. alpha_p occurs in one row, with entries of degree <= 8 * 63 + 7 = 511;
beta_q occurs in 7 rows with entries of degree <= 63. Zippel's bound with sampling without
replacement (fix the variables one at a time: a nonzero polynomial of degree d in the current variable
stays nonzero for all but d of the remaining values) gives Pr_positions[P(positions, .) is a nonzero
polynomial in the challenges] >= the two products; then Schwartz-Zippel in the challenges (total
degree <= 12,045, the row-degree count of `rp-ks13.md` section 3, INHERITED). Where P != 0 the 7 targets are
independent modulo the span S_w' of the 374 kept rows. Under (N), S_w' = S_w: lane 0 of an opened
level-1 row q equals e1[0]^-1 (sum_k X_k(beta_q) (final word k) - sum_{l' >= 1} e1[l'] (lane l')), and the
b = 1 row of a fold-6 point z equals x_6^-1 (sum_k X_k(z) (final word k) - (1 + x_6) (its b = 0 row))
(the identities (L1) and (D6) at word level). Then RC13 passes by Lemma Q. (N) fails with probability
<= 13 rho. QED

MEASURED: dim S_w' = dim S_w on every instance where both were computed (section 6).

This bound is weak because a single level-0 point enters with degree 511 against 8,192 sample points.
Nothing better is proved. The failing sets known (section 6.3) have honest probability at most
2^-278.49 + 2^-408.86; there is no bound on the probability of the set of all failing pairs.

### 4.2 M13 under the stock mixer (PROVED for the ideal law; factor 1 + 2^-40.5 for the real sampler)

    Pr_pi[ M13 fails ]  <=  sum over (i, j), tau := i + j - 1, 16 i <= tau, 2 tau - 16 i <= 16 j, of
                            C(112, i) C(232, j) C(1792 - 16 i, tau - 16 i) min(1, ((1270 + tau)/3048)^(16 j))  =  2^-12.10.

Leading term (i, j) = (0, 1), one dead word: 232 (1270/3048)^16 = 2^-12.3506 (exact).
Proof. A minimal Hall violator S (i pad words, j mixed words) has |N(S)| = |S| - 1 = tau and every pad
of N(S) has two neighbours in S. N(S) contains the 16 i own pads of its pad words (16 i <= tau); an own
pad needs at least one edge from a mixed word of S and any other pad of N(S) at least two, so
16 i + 2 (tau - 16 i) <= 16 j. All 16 j coordinates of the mixed words of S select pads in
[0,1280) u N(S). Per final lane the selection is a uniform injection into 3,048 candidates of which
exactly 1,270 are below 1,280 (10 of the 1,280 are congruent to the lane); the coordinates of S in one
lane land in a set of at most 1,270 + tau candidates with probability at most ((1270 + tau)/3048)^m;
lanes are independent; union over (S, N(S)). QED (float log-sum over the full index set with outward
rounding, `probs.py`; the leading term is an exact rational.)

Under rule P_80 M13 fails with probability at most (1 + 2^-41) 2^-319.956 (Theorem P).

### 4.3 Measured retry rates

See section 6: RC13 0 of 7,000 uniform pairs; M13 stock 184 of 1,000,000 ideal-law selections
(2^-12.41), each with a dead word; M13 rule P 0 of 100,000; M16: section 6.5.

---------------------------------------------------------------------------------------------------
## 5. From "check passes" to clear-view zero knowledge with a retrying prover

Prover P^chk: run the honest prover; evaluate the check on the public datum omega of the produced
proof; release the proof if it passes, otherwise discard everything and start again with fresh seeds.
Simulator S^chk: run S_int of `clearview.md` 3.2, evaluate the same check on its omega, repeat on
failure. RC13, M13 and M16 are functions of omega = (mixer seed; challenges; positions) only (they do
not involve the claim vector q), so the simulator can evaluate them.

**Proposition RET (PAPER; uses Theorem RED's ingredients as INHERITED).** In G_int, with p := Pr[check
passes] (the same in both worlds by Lemma PC) and delta := sup_q Pr_omega[check passes and (CV)(omega, q)
fails]:

    SD( output of P^chk , output of S^chk )  <=  eps_pre + delta / p.

Proof. One attempt of the hybrid H_1 of Theorem RED shares (pre-opening part, omega) with the real
attempt and, conditionally on (inner masks, pre-opening coins, omega), has the same law of the opening
view whenever (CV)(omega, q) holds; couple the two views to be equal there. The check has the same
value on both. So Pr[the attempts differ and the check passes] <= delta, and conditioning on passing
gives delta/p. omega is independent of the pre-opening part in G_int, so conditioning on a function of
omega does not change the law of the pre-opening part, and replacing it by S_pre's costs eps_pre as in
Theorem RED. The released proof is the first passing attempt, whose law is the conditional law. QED

Remarks. (1) Discarded attempts are never output. The number of attempts is a function of the omegas
of the failed attempts, whose law does not depend on the witness (Lemma PC), so in G_int a timing
observer learns nothing from it; in the real protocol this inherits Proposition IND. (2) delta is the
joint residual of section 3; p is bounded below in section 4. Numbers:
hardware wallet, rule P_80 + RC13: delta/p <= 2^-115.79 / 2^-8.05 = **2^-107.74**; stock + M13 + RC13:
p >= 2^-8.0487 - 2^-12.10 = 2^-8.14, delta/p <= **2^-107.65**; with the measured p (no failure in 7,000 +
6,000 uniform pairs) the figure is 2^-115.79, but that is MEASURED, not proved: the hypothesis
"p >= 1/2" would be rejected by the observed runs only in the statistical sense (if p < 1/2, 7,000
passes in 7,000 independent trials has probability below 2^-7000). Large circuits, stock + M16:
p >= 1 - 2^-16.87, delta/p = c_U rho to four decimals.
(3) eps_pre <= n_P 2^-260.99 and the passage from G_int to the proof string are INHERITED
(`clearview.md` 3.3, 3.4, 4).

So with the checks, **clear-view zero knowledge error <= 2^-100 holds on paper for all eight pinned
circuits at 3,072 pads** in the ideal-transcript game, modulo: Theorem RED, Theorem L, Proposition IND,
and the inherited algebra R3-R7; TRANSFER at N = 2^17.

---------------------------------------------------------------------------------------------------
## 6. Computations (own code; exact GF(2^128); every run starts with a self-test of the multiplier
against a bit-serial reference, of the inverse, and of S_b(t^b) = 1, S_c(t^b) = 0 for c > b)

### 6.1 The models

`rc13.c`: (a) RC13 as in 2.1; (b) `direct`: the 412 generators and 7 targets on the 424 words, and the
variant S_w' (374 rows); (c) `ranks_U`: exact rank_U(nc) and rank_U(T) of the full 1,330 + 13 rows on the
6,784 coordinates of U, own implementation of the tensor table of `r3k-rederive.md` section 3. (c) is
exact, not sampled: span(nc) contains F^16 (x) E (E = span of the 58 level-0 word slices), so
rank_U(X) = 16 dim E + rank of the other 402 + 13 rows in F^16 (x) (F^424/E), and an invertible change of
the lane coordinates puts the rows e0 (x) g on one block of columns (0.14 s per instance).
Agreement with the earlier line's model `ks13.c` (which was validated entry by entry against the
executing prover): identical position sets for identical seeds; dim S_w = 374 and "targets add 7" on
uniform instances; on the failing pair 934: dim S_w = 372, targets add 6, rank_U(nc) = 1,279,
rank_U(T) = 1,291; lowest positions at both levels: rank_U(nc) = 1,167. All equal to the numbers of
`rp-ks13.md` 5.1 / 6.2.

### 6.2 Uniform position pairs (the rank equality of Lemma 5.1 on accepted pairs)

Uniform distinct positions at both levels, uniform challenges, one challenge point per pair:

| log | seeds | pairs | RC13 passes | rank_U(T) = rank_U(nc) + 13 among the accepted | RC13 verdict != U-level verdict | reduced vs direct |
|---|---|---|---|---|---|---|
| `logs/rand_a.log` | 500000..500999 | 1,000 | 1,000 | 1,000 | 0 | 0 disagreements (direct run on all) |
| `logs/rand_b.log` | 510000..512999 | 3,000 | 3,000 | 3,000 | 0 | not run |
| `logs/rand_c.log` | 520000..522999 | 3,000 | 3,000 | 3,000 | 0 | not run |

**7,000 accepted uniform pairs, all 7,000 satisfy the rank equality of Lemma 5.1 on U, exactly**; no
uniform pair was rejected. (The program prints one line per non-passing or inconsistent instance and a
summary; the logs contain only the summaries.) This is the device-T statement on U; it does not
involve the mixer, the scales or the data side.

### 6.3 Known failing pairs, structured families, and a new failing family

* All 25 known failing pairs (20 of `rp-ks13.md`, 5 of the reviewer's grid), each at its original
  challenge point and at 3 fresh ones: **100 of 100 rejected** by RC13; in all 100 the direct test gives
  "targets add 6" and the U-level ranks give rank_U(T) = rank_U(nc) + 12 (`logs/known_failing.log`).
* Structured families (the 22 x 21 family grid of `rp/ks13/fam.sh`, fresh seeds 810000.., 924 pairs):
  914 pass, 10 rejected; **in all 924 the three computations agree**: RC13 verdict = direct verdict,
  dim S_w' = dim S_w, and RC13 passes iff rank_U(T) = rank_U(nc) + 13, with defect
  13 - (rank_U(T) - rank_U(nc)) = 7 - (targets added) (`logs/fam.log`). These include the non-general
  sets (rank_U(nc) down to 1,167).
* **New failing family (MEASURED).** Of the 10 rejections, 3 have the level-1 set uniform random or an
  8-point range: pos0 = 58 random points of [0,64) with pos1 = rand (seed 810378, rejected at 4
  challenge points, rank_U(T) = rank_U(nc) + 12). Probe with uniform level-1 sets, 60 pairs per row
  (`logs/probe_l1rand.log`), then 100 per row (`logs/probe_l1rand2.log`):

  | level-0 set (level-1 set uniform) | rejected |
  |---|---|
  | 58 / 57 / 56 / 55 / 54 random points of [0,64), the rest uniform | 19 / 15 / 13 / 5 / 3 of 60 |
  | 53 / 52 / 50 / 48 / 40 random points of [0,64), the rest uniform | 0 of 100 each |
  | the 58 lowest positions [0,58) | 0 of 60 |
  | 58, 57, 56 random points of [0,128); 58, 57 of [0,256); 58 of [0,512); 58 of [0,1024) | 0 of 60 each |
  | 58 multiples of 2; 58 multiples of 8; 58 points of a random 6- or 7-dimensional affine subspace | 0 of 60 each (and 0 of 100 each for multiples of 8, of 128, affine 6 and 7) |
  | [0,32) + 26 uniform (two runs); 30 / 28 random points of [0,32) + uniform; [0,16) + 42 uniform; [0,48) + 10 uniform; [64,122); [4032,4090); the 58 highest | 0 of 100 each |

  Note the third row against the first: the interval [0,58) passes while a random 58-subset of [0,64)
  fails about one time in three. The failing condition is not "many low positions".

  So W51 fails for a constant fraction of uniform level-1 sets once at least 54 of the 58 level-0
  positions lie in [0,64): Pr = 2^-408.86 for that level-0 event (exact). Every failing pair known now
  lies in {at least 56 level-0 positions below 256} (2^-278.49) or in {at least 54 below 64} (2^-408.86).
  This corrects the reading of `rp-ks13.md` 5.2 and `rulep.md` 2.2 that the failing pairs found all
  have 56 positions below 256, and shows that the level-1 condition (ii) there is not necessary.
  It is not a classification, and nothing bounds the probability of the failing set.

### 6.4 The executing prover (replay harness builds of the impl line; I ran them, did not build them)

`run_dumps.sh`: `mode=x5-run`, key-switch authorization geometry, q = 0, fresh seeds 28129910.., one
transcript per seed from the rule-P build (`rp/impl/tgt-hp`) and one from the stock 3,072-pad build
(`rp/impl/tgt-h3072`). For each dump `rc13 mode=dump` reads the prover's pad selection, challenges and
positions and its 1,344 x 3,072 pad matrix:

| build | transcripts | least selected pad | M13 | RC13 | direct | rank_U(nc), rank_U(T) | rank of the prover's own 1,344 x 3,072 pad matrix (harness / my elimination) |
|---|---|---|---|---|---|---|---|
| rule P_80 | 6 | 1,280 or 1,281 | 344 of 344 matched, pass | pass, targets add 7 | agrees | 1,281, 1,294 | 1,294 / 1,294 = n - k* |
| stock, 3,072 pads | 6 | 0 or 1 | 344 of 344 matched, pass | pass, targets add 7 | agrees | 1,281, 1,294 | 1,294 / 1,294 |

12 of 12: both checks pass and the prover's matrix has the full rank n - k* = rank_U(nc) + 13
(`logs/dumps.log`). This confirms that my reading of the dump (challenge order, positions) feeds the
checks with the transcript's values and that on these transcripts "checks pass" and "rank statement
holds" coincide. It is a sample of 12 honest transcripts; no rejected transcript of the executing
prover was produced (dumps deleted after use).

### 6.5 Matching checks (`match.c`; pad selections drawn from the ideal per-lane law with my generator)

| run | result |
|---|---|
| M13, stock law, 1,000,000 selections (`logs/match.log`) | 184 without a saturating matching (2^-12.41; proved bound 2^-12.10, dead-word term 2^-12.35); all 184 have a dead word; **0 failures without a dead word** |
| M13, stock law, forced dead word (`logs/match2.log`) | rejected |
| M13, rule P_80 law, 100,000 selections | 0 failures |
| M16 greedy, each of the seven circuits, 10 (positions, challenges) sets x 1,000 selections | 0 failures in 10,000 for each circuit; K_mix = 84 blocks at 2^16 (83 in 2 of the 10 sets at 34,525 and in 1 of 10 at 51,931), 86 at 2^17; left vertices at most 959 / 987 / 1,123 / 1,204 / 1,272 / 1,517 / 1,626 against 2,099 (2,090) pads |
| M16 greedy, forced dead word of a K_mix block (30,916; 62,280; 114,581) | rejected |
| M16 variant "all", 30,916, 50,000 selections | 1 failure, with a dead word (2^-15.6; Corollary S bound 2^-15.57) |

The M16 failure probability 2^-17 is not resolvable with 10,000 samples; these runs test the
implementation and the graph sizes, not the bound.

---------------------------------------------------------------------------------------------------
## 7. The three questions of the task

**(a) Rule P_80, N = 2^13.** The gap W51(pos) is closed for the released proof by RC13: passing it is
the hypothesis of Theorem KS13 at the transcript's own challenge point, so no positional lemma and no
degree-12,045 minor is needed. Joint residual 2^-115.79 for every position pair; conditional error
proved <= 2^-107.74. Retry rate: proved <= 1 - 2^-8.05 (weak), measured 0 of 7,000. A combinatorial
predicate implying W51(pos) was not found (section 0, item 1).

**(b) Stock mixer.** N = 2^13: M13 (seed-only, kilobytes, no field arithmetic) + RC13: joint residual
2^-115.79 with no assumption on the law of the selection; retry of M13 proved <= 2^-12.10 (measured
2^-12.4), paid before the commitment; conditional error proved <= 2^-107.65. This removes the
per-position-set obstruction of `rankstmt.md` 6.1 (a dead word is exactly a left vertex without an
edge, so the SH(b) configurations are rejected by M13). Seven large circuits: M16; residual
2^-112.65 .. 2^-114.27, retry proved <= 2^-17.12 / 2^-16.87; the graph needs positions and challenges
(a seed-only graph exists for 30,916 only: Corollary S, 2^-110.50, retry <= 2^-15.57).

**(c) Seven large circuits.** Under rule P_80: no check is needed (2^-112.58 .. 2^-114.07 on paper,
`rulep.md`). Under the stock mixer: M16.

Comparison of the two routes.

| | rule P_80 (+ RC13 for the wallet) | stock mixer + matching check (+ RC13 for the wallet) |
|---|---|---|
| verifier / proof format | changed (every proof; must be bound into frame or key digest, `rulep.md`) | unchanged |
| checks on the device | RC13 (0.26 MB, 0.68 M multiplications, after the proof) | RC13 + M13 (11 kB, before the commitment) |
| checks for the large circuits | none | M16 after the proof (estimated 0.2 MB, about 10^7 multiplications at the largest size) |
| retries | wallet: RC13 only | wallet: M13 about 1 in 5,000 before committing; large: about 2^-17 after the proof |
| proved error, wallet | 2^-107.74 (2^-115.79 at the measured pass rate) | 2^-107.65 (2^-115.79) |
| proved error, large | 2^-112.58 .. 2^-114.07 | 2^-112.65 .. 2^-114.27 |
| reliance on a law of the mixer | Theorem P (machine-checked abstract, 3 paper bridges) | none: the matching is verified for the seed in hand |
| known leak families under the rule | pad collapses, <= 2^-6672 | dead-word / capture families are rejected by the matching check when they kill a matching; the others are inside the residual |

Both routes need 3,072 pads. The stock route keeps the verifier and proof format, which is what the
task fixed ("the verifier and the proof format do not change"); under that constraint the stock route
with M13 + RC13 (wallet) and M16 (large circuits) is the one that applies, and rule P_80 would be a
format change. M13 is worth adding even under rule P (it replaces Theorem P and its bridges by a
verified matching at the cost of 11 kB).

---------------------------------------------------------------------------------------------------
## 8. What the exact check costs, for comparison

Exact kernel check on the view (`clearview.md` section 9): one elimination of 1,344 x 3,076 field
elements, about 66 MB, of the order of 1,344^2 x 3,076 / 2 = 2.8 x 10^9 multiplications at N = 2^13.
RC13: 0.26 MB and 6.8 x 10^5 multiplications: about 250 times less memory and 4,000 times fewer
multiplications; it proves less (a sufficient condition through the device T) and can reject
transcripts for which (CV) holds.

---------------------------------------------------------------------------------------------------
## 9. 2,048 pads (the crate constant): RC13 cannot be used (MEASURED; an observation outside the task)

With `PAD_WORDS` = 2,048 the key-switch authorization layout keeps N = 2^13 and the mixed blocks
[35,64), but the pads are the blocks [0,16): K_U has 45 blocks and 360 words. The word-level generators
number 366 after the 38 identities, more than 360. `rc13.c` recompiled for that layout
(`rc13_2048`, 3 uniform instances, `logs/pads2048_probe.log`): dim S_w = 360 (everything), the 7
targets add 0, rank_U(nc) = 1,267 and rank_U(T) = 1,273 = rank_U(nc) + 6. So at 2,048 pads the device T
and the statement "rank(V G) = rank_U(nc) + 13" are not available for this circuit, whatever the
positions; RC13 would reject every proof. One real-prover transcript at 2,048 pads (stock build of the
impl line, `logs/pads2048_prover.log`): pad rank 1,274, leak dimension 0. I did not analyse this
further (it is one transcript and a model without coefficient rows); it is recorded because it means
the cheap check for the hardware wallet presupposes 3,072 pads.

---------------------------------------------------------------------------------------------------
## 10. Limits

* One author, no review. Nothing machine-checked. No Rust implementation, no integration into a scratch
  copy of the crate, no device or emulator run.
* The residual bounds are paper theorems resting on R2-R7; I re-derived Lemma Q, Lemma PASS, the M13
  Hall bound, Proposition RET and the way the checks enter the chains, and re-read (not re-derived)
  Lemma S1', system (W), Theorem F and Theorem U's proof. Proposition C at N = 2^13 and its constant 44
  are inherited as in `rp-ks13.md`.
* Lemma PASS is weak (2^-8.05); the true pass rate of RC13 is not bounded better by any proof.
* The U-level ranks are for the device T only (no coefficient rows, no mixer, no data side). "RC13
  passes => (CV)" is checked end to end only on the 12 real-prover transcripts of 6.4 (rank 1,294 =
  n - k*), which is a sample of honest transcripts.
* M16's K_mix code uses my own block-slice formulas for N = 2^16 / 2^17 (taken from the table of
  `r3k-rederive.md`); they were not compared with a prover dump. The matching statistics depend on K_mix
  only through its size; Theorem MU needs the slices to be the right ones.
* The pad selections of section 6.5 are drawn from the ideal law, not from `Layout::visit` (the 12
  dumps of 6.4 are real selections).
* Everything is at 3,072 pads.

---------------------------------------------------------------------------------------------------
## 11. Files (`/tmp/claude-0/s/819529963963/scratchpad/rc/cheap/`)

| file | content |
|---|---|
| `gf.h` | GF(2^128), novel basis, echelon basis (own code) |
| `rc13.c` (binary `rc13`) | RC13, the direct word-level test, exact ranks on U, dump reader; `mode=pos`, `mode=cost`, `mode=dump` |
| `match.c` (binary `match`) | M13 (`mode=m13`), M16 (`mode=m16`, `kmix=greedy` or `all`), forced dead words (`force=1`) |
| `probs.py`, `logs/probs.log` | every probability and constant of this note |
| `known_failing.txt`, `run_known.sh`, `logs/known_failing.log` | the 25 known failing pairs, 4 challenge points each |
| `fam.sh`, `logs/fam.log` | structured families |
| `logs/rand_a.log`, `rand_b.log`, `rand_c.log` | uniform pairs |
| `logs/probe_l1rand.log`, `probe2.sh`, `logs/probe_l1rand2.log` | the new failing family |
| `run_dumps.sh`, `logs/dumps.log`, `logs/pdump_*.log` | executing prover |
| `run_match.sh`, `logs/match.log`, `run_match2.sh`, `logs/match2.log` | matching checks (the M16 lines of `run_match.sh` were run from `run_match2.sh` with smaller sizes) |
| `logs/cost.log` | multiplication counts of RC13 |
| `rc13_var.c`, `rc13_2048`, `logs/pads2048_probe.log`, `logs/pads2048_prover.log` | section 9 |
| `logs/known_cert.log` | the certificate instance of Lemma PASS |
