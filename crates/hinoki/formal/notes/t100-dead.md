# Dead words and slack: an adaptive reserve for the level-1 matching, and the d >= 2 criterion

Scope: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, current layout (2,048 pads).
Builds on `level1.md` (Theorems A, B, C, D, P, F', Proposition A', matching tail p'_r, Theorem L1),
`k0.md` (Corollary 7.1) and `row-condition.md` (Theorem 5.1, matching lemma). Notation is theirs.
No Rust, Lean or doc file was changed; nothing committed. Scripts and logs:
`/tmp/claude-0/s/819529963963/scratchpad/t100/dead/`.

Status words as in `level1.md`: PROVED, PROVED+EXH, PROVED-MOD, MEASURED, OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**Not proved / negative results first.**

1. **The d >= 2 criterion cannot reach 2^-100 for the level-1 tree at any pad count.** With probability
   >= 2^-65.55 over the opened positions (H-pos), level-1 row 0 or row 1 is unopened and has >= 6 opened
   level-0 positions in its octet; such a row has pad-rank excess d_x^gen <= 1 for every pad selection and
   all scales (PROVED, section 6; outside the challenge event E_e1). That it is then not class S is Theorem P
   at gamma_0 = 0 on U (outside E_GP') and MEASURED (d_U = 1 exactly, `level1.md` section 9 and 15), not
   proved for the transcript's own b' - b. This is a property of d_x^U, which does not depend on pi or on
   the number of pads. Likewise rows with d <= 2 occur with probability 2^-52.55 and d <= 3 with 2^-40.28.
   So "every non-S unopened row keeps >= 2 free field elements except with probability 2^-100" is false
   for this profile; the floor is about 2^-65.5, and it is set by the alias rows 0 and 1, not by dead words.
2. Under d >= 2 the best PROVED level-1 bound is Pr[E_GP'] = 2^-42.97: on E_GP' nothing is known about
   d_x^U, so the matching (and any improvement of it) does not enter at all.
3. The dead-word factor is shrunk, not removed: 2^-15.15 -> 2^-28.90 (r = 1). "A dead word costs no rank"
   in general is still OPEN; what is proved is that a dead word can be repaired by an exchange unless one
   of three explicit events of probability about 2^-30 each occurs (section 4).
4. Option (iii), K1 varying with pi, was examined and is blocked by the open general-position problem
   (section 7): after removing a dead block k from K1 the kernel is D1 n F delta_k, and "delta_k not in
   span(b(O), c(Q1), c(x)) on K" is a mixed general-position statement of the GC-high kind.
5. The new matching tail p''_r was derived by one author; no adversarial review. The union bound is summed
   in float64 logs as before.

**Proved.**

| statement | status | number |
|---|---|---|
| Theorem X (fold-through with exchanged reserve pads, one per lane l in L*) | PROVED (uses Theorem F', Prop. A', (N)) | |
| Lemma Y (the exchanged lane keeps an information set unless a whole shell of level-0 positions is opened) | PROVED+EXH (EXH-M: 6 dual bases, all entries nonzero) | Pr[E_Sh] = 2^-95.50 (H-pos) |
| adaptive matching tail p''_r = Pr[t'' >= r], r = 1..6 | PROVED, numbers by script | 2^-28.90, -43.82, -59.40, -75.37, -91.62, -108.12 (old: -15.15, -31.29, -48.02, -65.17, -82.64, -100.37) |
| **level 1, criterion d >= 1 (class B)** | PROVED-MOD D_int, H-ind, H-pos, inherited results of `level1.md` section 1 | **<= 2^-71.87** (was 2^-58.12) = p''_1 * Pr[E_GP'] |
| same, alias/shell line alone | same | 2^-93.94 (was 2^-80.38) |
| same, if E_GP' were reduced to its rho = 0 part (NOT proved) | conditional | 2^-90.16, i.e. the challenge events 2^-90.51 dominate |
| level 1, criterion d >= 2 | PROVED-MOD same | <= 2^-42.97 (= Pr[E_GP']); with the rho = 0 part only (NOT proved) 2^-63.60; true value >= 2^-65.55 |
| level 0, criterion d >= 1 | INHERITED `k0.md` Cor. 7.1 | <= 2^-98.63 (needs t >= 15: 2^-127.44) |
| level 0, criterion d >= 2 | PROVED-MOD same hypotheses (Theorem 5.1 with t >= 14) | <= 2^-98.63 (matching 2^-117.78; total unchanged, E_D and Theorem R dominate) |

---------------------------------------------------------------------------------------------------
## 1. Setting

R := Sigma_0 pads of Theorem F' (662): words a < 37 all 16 lanes; words 37..50 lanes {0,1,2,4,8}.
L* := {3,5,6,7,9,10,11,12,13,14,15}, the 11 lanes that carry no equation at the extra words.
Cand := {(a,l) : 8 <= a < 37, l in L*}, 319 pads of R ("candidate pads").
NC := R \ Cand, 343 pads (lanes {0,1,2,4,8} of words < 51: 255; lanes L* of words < 8: 88).
col(l) := {(a',l) : 37 <= a' < 101}, 64 pads, none in R (l in L*). A1 := [37,101).
ev_p := (X_a(alpha_p))_a, the slice vector of opened level-0 position p; V := (X_a(alpha_p))_{a<37, p in Q0},
invertible (deg X_a = a, 37 distinct points).
For a0 < 37 let t^(a0) := the solution of sum_p t_p X_a(alpha_p) = delta_{a,a0} (a < 37) and
u_{a0} := sum_p t^(a0)_p ev_p (a vector over all words; u_{a0} = delta_{a0} on [0,37)).
Shells of level-0 positions / words: shell(a) = [2^s, 2^(s+1)) for 2^s <= a < 2^(s+1).
E_Sh := {Q0 contains all of [8,16), or all of [16,32), or all of [32,64)}.
Pr[E_Sh] = sum_{n in {8,16,32}} C(2^17 - n, 37 - n)/C(2^17, 37) = 2^-95.50 under H-pos (`compose.log`).

---------------------------------------------------------------------------------------------------
## 2. Theorem X: fold-through after exchanging reserve pads (PROVED)

**Theorem X.** Let T be as in Theorem F' (type-0 members = the 646 type-0 rows of T_0). Assume (N) and
(a') (i.e. not E'_D). Let X = {(a_i, l_i) : i = 1..m} with a_i < 37, l_i in L* pairwise distinct, and
u_{a_i} restricted to A1 nonzero for every i. Let Sigma be a set of U-coordinates with

  (x1) Sigma contains Sigma_0 \ X;
  (x2) Sigma contains (a', l_i) for every a' in A1 and every i;
  (x3) every word a' in [51,101) has a coordinate (a', lambda) in Sigma with lambda not in {l_1..l_m};
  (b), (c) of Theorem F' (K1 with every word covered and D1 -> F^K1 injective; every nonzero block has a
  covered word).

Then every f in span(T) that vanishes on Sigma vanishes on U: rank(T|Sigma) = rank_U(T).

Proof. Write f = f_0 + e0 (x) g_1 with f_0 in the span of the type-0 rows. Let eps_X be eps with the m
coordinates (l_i, a_i) deleted. Every remaining equation d_l(f)(a) uses the coordinates (a,l), (a,0) with
(a,l) not in X, and (a,0) is never in X (0 is not in L*); so eps_X(f) = 0, and eps_X(e0 (x) g_1) = 0, hence
eps_X(f_0) = 0.
phi_i := sum_p t^(a_i)_p (lane l_i of opened row p) is in the span of the type-0 rows, and as a functional
phi_i(a,l) = [l = l_i] u_{a_i}(a). Since l_i >= 1, d_l(phi_i)(a) = e0[0] [l = l_i] u_{a_i}(a) for l = 1..15
and all words a. The equations of eps in lane l_i exist only at words a < 37 (l_i is not in {1,2,4,8}),
where u_{a_i} = delta_{a_i}; so eps(phi_i) = e0[0] e_{(l_i,a_i)}. Hence
ker eps_X = {f : eps(f) in span of the deleted coordinate vectors} = ker eps + span(phi_1..phi_m), and
ker eps = ker delta by (a'). So f_0 = sum_i c_i phi_i + f_0' with d(f_0') = 0, and for all words a in A_U,
l = 1..15:

    (2.1)   d_l(f)(a) = e0[0] sum_i c_i [l = l_i] u_{a_i}(a).

Fix a' in A1. Some (a', lambda) with lambda not in {l_i} is in Sigma: lambda = 0 for a' in [37,51) (Sigma_0),
and by (x3) otherwise. If lambda >= 1, (2.1) gives 0 = d_lambda(f)(a') = e0[0] f(a',lambda) + e0[lambda] f(a',0)
= e0[lambda] f(a',0), so f(a',0) = 0 by (N); if lambda = 0 this is given. Then by (x2)
d_{l_i}(f)(a') = e0[0] f(a',l_i) + e0[l_i] f(a',0) = 0, and (2.1) gives c_i u_{a_i}(a') = 0 for every i and
every a' in A1. As u_{a_i} is not zero on A1, c_i = 0. So d(f_0) = 0, d(f) = 0, and the proof of Theorem F'
continues unchanged from "f(a,l) = e0[l] g(a) on U" (every word a_i is still covered: its other 15 lanes
are in Sigma). QED

No new challenge event: only (N) and E'_D, which do not depend on X, on x or on pi.

**Lemma Y (PROVED+EXH).** If 2 <= a0 < 37 and u_{a0} vanishes on A1 = [37,101), then shell(a0) is contained
in Q0. Hence for Q0 outside E_Sh, u_a restricted to A1 is nonzero for every a in [8,37).

Proof. Let t = t^(a0), u = u_{a0}. On the words 64 + j, j < 37: X_{64+j}(alpha_p) = W_6(alpha_p) X_j(alpha_p),
so sum_p (t_p W_6(alpha_p)) X_j(alpha_p) = 0 for j < 37, and V invertible gives t_p W_6(alpha_p) = 0 for all
p; by (F4) t_p = 0 for p >= 64. The remaining p < 64 have ev_p = 0 on [64,128), and u = delta_{a0} on [0,64)
(given on [0,37), assumed on [37,64)). Let 2^s <= a0 < 2^(s+1) (1 <= s <= 5). Downward induction on
sigma = 5, .., s: suppose t is supported on p < 2^(sigma+1). On the words 2^sigma + j, j < 2^sigma:
X_{2^sigma+j}(alpha_p) = W_sigma(alpha_p) X_j(alpha_p), which is 0 for p < 2^sigma and X_j(alpha_p) for p in
shell sigma ((F4)). So sum_{p in Q0 n shell sigma} t_p X_j(alpha_p) = delta_{2^sigma + j, a0} for j < 2^sigma.
For sigma > s the right side is 0 and the <= 2^sigma vectors (X_j(y))_{j<2^sigma} at distinct points are
independent, so t = 0 on shell sigma. For sigma = s, t extended by 0 to the whole shell is the unique
solution tau of M_s tau = delta_{a0 - 2^s}, M_s := (X_j(y))_{j < 2^s, y in shell s}.
EXH-M (`exh_shell.py`, `exh_shell.log`; own field and basis code `gf.py`): for s = 1..6, M_s is invertible
and every entry of every column of its inverse is nonzero (0 zero entries among 4 + 16 + 64 + 256 + 1,024 +
4,096). So t_y != 0 for every y in shell s, i.e. shell s is contained in Q0. QED

Sharpness / checks (MEASURED).
* `lemY.py`, `lemY.log`: 17 position sets, all a0 < 37: the set of a0 with u_{a0}|A1 = 0 is contained in
  {a0 : shell(a0) in Q0} in every case (0 violations); it is nonempty exactly in the cases built to contain
  full shells (e.g. Q0 containing 0..15: a0 = 0..15; Q0 = 0..36: a0 = 0..31).
* Full view model, `rsx.c` (= `l1/match/rs.c` with an option `-X a0 l0` that deletes coordinate (a0,l0),
  adds col(l0) and keeps every other single-coordinate word out of the exchange lanes), rank of
  T_0 + lanes(x) on Sigma, K1 = pad blocks + 92 mixed blocks (`x1.log` .. `x4.log`):
  - random positions (seed 42): base 1133; one exchange (20,7): 1133; negative control (same without
    col): 1132; three exchanges (20,7), (9,13), (30,3): 1133; negative control: 1130;
    A1 replaced by [64,101) or by [37,64): 1133 (either half suffices generically).
  - alias sets with reduced rows (positions 32-38,40-46, rows 4,5 opened, x = 6; positions 17-23, row 3,
    x = 2; positions 8-13, x = 1 with d = 1): exchanges restore the base rank (1126, 1126, 1127).
  - predicted failures occur: positions 0..15 opened and exchange (9,7): 1130 against base 1131, with or
    without col (shell [8,16) in Q0); positions 0..36 and exchange (20,7): 1121 against 1122; in both sets
    an exchange at a word whose shell is not fully opened ((20,7) resp. (33,7)) restores the base rank.
  So the hypothesis of Lemma Y is not an artefact, and E_Sh has to be excluded.
* A full-U reference (32,256 coordinates) for seed 42 was started and had not finished when this note was
  written; the base value 1133 = 1126 + 7 agrees with the full-U ranks recorded in `level1.md` 8.2.

Remark (MEASURED lead, not used). Deleting a pad of R in a lane of {0,1,2,4,8} (e.g. (20,4), (12,0), (40,2))
did not lower the rank even without any column: the extra words 37..50 carry those lanes. Proving this
would make all 662 pads exchangeable; it needs u_{a0} != 0 on [37,51), which is positional (14 words, no
shell argument), and for lanes 1,2,4,8 an extension of Proposition A'.

---------------------------------------------------------------------------------------------------
## 3. The adaptive scheme and Theorem 5.2''

Base graph M'(pi, K1) as in `level1.md` 8.3 (right side: the 1,386 pads outside R). A mixed word is *dead*
if all its 16 pads are in R. For a dead word w, a *candidate coordinate* is a coordinate c of w with
pi(c) in Cand; its lane is the lane l of the pad. Exchange configuration (w, c, l): reserve
R' = (R \ {pi(c)}) u col(l); Sigma contains R', the coordinate c (it covers w), and one matched coordinate
for every other left vertex, where the right side is now the pads outside R u col(l) and a pad word may
not use its own pad in lane l (it keeps >= 15 own pads). Pads of Sigma are pairwise distinct, so after
deleting the coordinates of unmatched vertices Sigma is a partial transversal of the pad clusters.

t''(pi) := the smallest number of unmatched left vertices over the base configuration and all
single-exchange configurations, maximised over all K_mix of at most 92 mixed blocks. It is a function of
pi alone (Cand is fixed). t'' <= t'_max.

**Theorem 5.2'' (PROVED-MOD the inherited Lemma L, Lemma 4.2).** Assume (N), all batching scalars nonzero,
not E'_D, Q0 not in E_Sh. For every unopened level-1 row x: d_x^gen >= d_x^U - kappa_0 - t''(pi).
Proof. As Theorem 5.2' of `level1.md`, with Theorem X (m = 1; its hypothesis u_{a}|A1 != 0 holds for the
exchanged word a in [8,37) by Lemma Y) in place of Theorem F' when the configuration is an exchange:
Sigma* := the configuration's reserve, the coordinate c, the matched coordinate of every matched vertex and
an arbitrary coordinate (for a pad word: one outside lane l) of every unmatched vertex satisfies (x1)-(x3),
(b), (c); deleting the t'' coordinates of the unmatched vertices leaves a partial transversal and lowers
the rank by at most t''. QED

---------------------------------------------------------------------------------------------------
## 4. The tail of t'' (PROVED; numbers `mbx.py`, `compose.py`)

Notation: W = 1,888 mixed words. pd_k := C(W,k) (658/2032)^(16k) >= Pr[at least k dead words] (658 = max
number of pads of R allowed in a final lane; draws within a lane are without replacement, so the joint
probability is at most the product). q_t := the union bound of `level1.md` 8.3 for deficiency >= t with
the single term (i,j,h) = (0,t,0), T empty ("t dead words") removed, and the denominator of bound B lowered
from 2032 to 2024 (conditioning on up to 8 other words). Column graph G_l: reserve R u col(l) (at most
662 + 64 - 4 = 722 pads allowed in a final lane), 1,322 right vertices, pad words with >= 15 own pads;
q_col := its union bound for deficiency >= 1, q_col^beta := the same without the single-word term.

    t        1        2        3        4        5        6        7
    pd_t    -15.15   -31.29   -48.02   -65.17   -82.64   -100.37  -118.33     (log2)
    q_t     -30.40   -45.79   -61.93   -78.56   -95.55   -112.82  -130.32
    q_col = 2^-13.00 (a word with all pads in R u col(l)),  q_col^beta = 2^-26.45

(The script reproduces the table p'_t of `level1.md` 8.3 to all printed digits, `mbx.log`.)

**Lemma 4.1.** For r >= 1,

    Pr[t'' >= r] <= pd_{r+1} + sum_{t=1..r} pd_{r-t} q_t + pd_{r-1} rho,      rho := rho_0 + rho_1 + rho_2,
    rho_0 := W (343/2024)^16                           = 2^-30.09   (a dead word with no candidate coordinate)
    rho_1 := 11 W (372/2024)^16 q_col                  = 2^-37.76   (candidate coordinates in one lane only, and it fails)
    rho_2 := W (658/2032)^16 (11 q_col^beta + 55 (W (722/2024)^16)^2)  = 2^-35.01   (two candidate lanes both fail)

(times 1 + 2^-38 for the modulo bias). Values:

    r                 1        2        3        4        5        6
    p''_r            -28.90   -43.82   -59.40   -75.37   -91.62   -108.12     (log2)
    old p'_r         -15.15   -31.29   -48.02   -65.17   -82.64   -100.37

Proof. Let D be the set of dead words, d = |D|, G^- the base graph without the vertices of D, and t^- its
largest deficiency over K_mix. The base configuration leaves at most t^- + d vertices unmatched, so
t'' >= r forces t^- + d >= r.
(i) d >= r + 1: probability <= pd_{r+1}.
(ii) t^- >= 1 and d <= r: put t := min(t^-, r); then t^- >= t and d >= r - t. A minimal violator of
deficiency t in G^- contains no dead word, so it is not of the removed shape. Union bound over the
(r-t)-sets D' of words and the pairs (S,T): Pr[D' dead] <= (658/2032)^(16(r-t)) and, conditionally on the
pads of D' (all in R; in each final lane at most r - t pads are removed from R and from the lane's pool),
the bounds A and B of `row-condition.md` section 6 hold with the denominator of B lowered by at most r - t
(bound A, ((RES + |T|)/2032)^E, is unchanged because (z-k)/(2032-k) <= z/2032). Sum: pd_{r-t} q_t.
(iii) t^- = 0 and d = r. Let w be a dead word. If w has a candidate coordinate with lane l such that
G^- with the pads of col(l) deleted has no violator (for every K_mix), the exchange configuration (w, c, l)
matches every vertex except the other r - 1 dead words, so t'' <= r - 1. Hence one of:
  - w has no candidate coordinate: all 16 pads in NC. Given the other dead words, <= (343/2024)^16.
  - all candidate coordinates of w have the same lane l (pads in NC u (Cand n lane l), 343 + 29 = 372 pads)
    and G_l has a violator: <= 11 (372/2024)^16 q_col.
  - w has candidate lanes l1 < l2 (the two smallest) and both G_{l1}, G_{l2} have violators (in graphs
    without dead words). Either one of them has a violator that is not a single word
    (<= 11 q_col^beta over the lanes), or there are words w1, w2, not dead, with all pads of w_i in
    R u col(l_i); w1 != w2 because col(l1) n col(l2) is empty and a common word would be dead. For fixed
    (l1, l2, w1, w2) the probability is <= ((722/2024)^16)^2; there are 55 lane pairs.
Summing over w and over the (r-1)-sets of other dead words gives pd_{r-1} rho. QED

What limits p''_1 = 2^-28.90: three terms of equal order: two dead words (2^-31.29; one could be repaired
twice with Theorem X, m = 2), violators that are not dead words, mostly two words sharing their only free
pad (q_1 = 2^-30.40; repairable in principle by the same exchange, but the union bound for it is not
written), and dead words whose pads all lie in NC (rho_0 = 2^-30.09; lowered to 2^-37 if lanes {0,1,2,4,8}
and words < 8 were exchangeable). None of the three was pursued; each would give about one bit until all
three are done, and then p''_1 would be near 2^-35.

---------------------------------------------------------------------------------------------------
## 5. Level-1 joint bound, both criteria (PROVED-MOD D_int, H-ind, H-pos, inherited results)

G as in `level1.md` section 9 (Pr[not G] + Theorem R <= 2^-90.51). On G, for Q0 outside E_Sh:
d_x^gen >= d_x^U - t''(pi) (Theorem 5.2''), and for Q0 in E_Sh use t'_max (Theorem 5.2'). t'', t'_max are
functions of pi; n_max, E_GP', E_L1, E_Sh functions of (Q0, Q1); independent by D_int.

**Criterion d >= 1 (class B).** A gen-B row needs 1 <= d_x^U <= t. Exactly as in `level1.md` section 9:

    Pr <= p''_7 + sum_{j=1..6} Pr[n_max >= j] p''_{7-j} + p''_1 (Pr[E_GP'] + Pr[E_L1]) + Pr[E_Sh] p'_1 + 2^-90.51

    (p''_7 := p'_7 = 2^-118.33)
    j                       1        2        3        4        5        6
    Pr[n_max >= j] p''_{7-j} -115.91  -109.44  -104.05  -99.66   -96.33   -94.29      (log2)
    alias/shell line                                   = 2^-93.94   (was 2^-80.38)
    p''_1 (Pr[E_GP'] + Pr[E_L1])  (2^-28.90 * 2^-42.97)  = 2^-71.87   (was 2^-58.12)
    Pr[E_Sh] p'_1                                      = 2^-110.64
    challenge and scale events                         <= 2^-90.51
    **total                                            <= 2^-71.87**

If E_GP' were replaced by its rho = 0 part (2^-64.10 + Pr[L_0]; NOT proved): 2^-90.16, of which 2^-90.51
is the challenge events ((K_x) union over rows) and 2^-93.9 the alias line. So with the adaptive reserve
the matching is no longer what stands between level 1 and the challenge-event floor; E_GP' is.

**Criterion d >= 2.** The bad event is: some unopened row is not class S and has d_x^gen <= 1. On G a row
with d_x^U = 0 is class S; otherwise the bad row has 1 <= d_x^U <= 1 + t. Outside E_GP' u E_L1,
d_x^U >= 7 - n(x), so t >= 6 - n_max, and for n_max >= 6 nothing is required of t. On E_GP' u E_L1 nothing is
known about d_x^U, so the event must be charged in full:

    Pr <= p''_6 + sum_{j=1..5} Pr[n_max >= j] p''_{6-j} + Pr[n_max >= 6] + Pr[E_GP'] + Pr[E_L1] + Pr[E_Sh] p'_1 + 2^-90.51

    p''_6 = -108.12;  j = 1..5: -99.41, -93.18, -88.08, -84.08, -81.41;  Pr[n_max >= 6] = -65.39     (log2)
    Pr[E_GP'] = 2^-42.97
    **total <= 2^-42.97**   (old fixed reserve: the same 2^-42.97)
    with the rho = 0 part of E_GP' only (NOT proved): 2^-63.60 (= 2^-64.10 + 2^-65.39)

(`compose.py`, `compose.log`; Pr[n_max >= j] recomputed there in exact rationals and equal to
`l1numbers.log`; Pr[E_GP'] = 2^-42.97 quoted from it.)

---------------------------------------------------------------------------------------------------
## 6. The floor for d >= 2: alias rows (PROVED upper bound on d; lower bound on the probability)

**Proposition 6.1 (PROVED).** For all positions, challenges, pad selections and scales, and every unopened
level-1 row x: d_x^gen <= 7 - k_pos(x). If x in {0,1}, x is unopened and n of the level-0 positions
8x..8x+7 are opened (n <= 7), then outside E_e1, k_pos(x) >= n, so d_x^gen <= 7 - n.

Proof. Theorem A (i) of `level1.md`: for every theta in Theta_x (dimension >= 1 + k_pos) the functional
e0 (x) theta (x) c(x) equals a combination of nc rows on F^U. Messages vanish on the zero region, so this is
an identity between functionals of (pads, data) for all scales and gamma_0, and it survives composition
with the pad map G. So at most 8 - (1 + k_pos) lanes of x are independent modulo the view on pad space.
For x in {0,1}: c(x) = b(x) on K ((F4), the aliases), so vbar (x) c(x) = sum_p t_p abar(p) (x) b(x) is solved
by vbar = sum_p t_p abar(p) over the n opened positions p of octet x; outside E_e1 these abar(p) are
independent, so k_pos >= n. QED

Under H-pos, Pr[row 0 or row 1 unopened with >= 6 opened positions in its octet] >= 2^-65.55 (exact
hypergeometric, `compose.log`; exactly 6: 2^-65.55, since 7 and 8 are far rarer). For n = 6 Theorem P gives
d_x^U = 1 outside E_GP' u E_L1 and the challenge events, and the full model has d_U = 1 at positions 8..13
with row 1 unopened (`level1.md` section 9; base rank 1127 = 1126 + 1 in `x4.log` here). So such a row is,
as far as is proved and measured, a class-H row with exactly one free field element: guessing probability
2^-128 per hash query for that row, not 2^-238. Not proved: that the row is not class S in the transcript's
own sense (b' = b at the actual gamma_0 and scales); d_U = 1 is a statement at gamma_0 = 0 on F^U.

Consequences for the two-tier criterion.
* The event "some unopened row is neither class S nor has d >= 2" has probability >= about 2^-65.5 for the
  level-1 tree. More pads do not change it (d_x^gen <= 7 - k_pos is free of pi).
* Thresholds: d <= 1: 2^-65.55; d <= 2: 2^-52.55; d <= 3: 2^-40.28; d <= 6 (any opened position below 16):
  2^-7.79 (`level1.md` section 9 table).
* What could restore a 2^-100 tier 1 with d >= 2 (none of it done here): treat the alias rows 0 and 1 (and
  the shell rows x < 16 with all shell-mates opened) as a separate, explicitly enumerated class with the
  weaker per-query term |F|^-1 = 2^-128; or change the protocol so that the event cannot occur (e.g. always
  open level-1 rows 0 and 1, or exclude level-0 positions < 16; either changes the query distribution and
  was not analysed); or a leaf hash bound to the position does not help here, since the issue is the
  entropy of a single row.
* Level 0 has no such rows: the lane lemma gives d_x^U >= 15 for every position set outside E_D.

---------------------------------------------------------------------------------------------------
## 7. Options examined and not adopted

* (iii) K1 adaptive (drop the dead block from K1). For a dead word (k*, l'*) with l'* != 0 only lane' l'* of
  block k* is lost, and the argument of Theorem F' goes through with a lane'-dependent block set provided
  D1 is still injective on K1 \ {k*} + (a replacement), i.e. provided D1 n F delta_{k*} = 0 on K. With the
  challenge slices generic this is "delta_k not in span(b(O), c(Q1), c(x)) on K" for all unopened x: a
  mixed general-position statement with up to 37 octet vectors and 29 level-1 vectors. It is false for
  special low position sets (the b(P), c(y) with P, y < 64 span F^[0,64)), and outside them it is the open
  GC-high problem; the counting argument of Lemma 7.2 gives nothing because x is adversarial. Blocked.
* (i) a reserve whose 37 full words move with pi. Each lane l needs 37 words on which the ev_p are
  independent. The only position-free such set I found among the pad words is the prefix [0,37); the alternatives
  (64 + [0,37): needs no position < 64; even or odd words: needs no sibling pair) fail exactly on clustered
  position sets, which is where E_GP' lives, so they cannot be multiplied with Pr[E_GP']. Theorem X is the
  position-free form of this idea: prefix minus one word plus the column 37..100, valid outside E_Sh.
* The 14 extra words are freely movable (Lemma 4.4 of `k0.md` only needs distinct degrees), but the dead
  probability is dominated by the 592 pads of the full words: gain 2.5 bits, as noted in `l1-match.md`.
* A static enlargement of the reserve by columns for some lanes is worse than the fixed reserve (a column
  costs 64 pads, the lane frees 29 candidate pads).

---------------------------------------------------------------------------------------------------
## 8. Level 0 under both criteria

Theorem 5.1 of `row-condition.md` with kappa_0 = 0: d_x^gen >= 15 - t(pi, K1) (reserve 992 pads, Theorem F).
* d >= 1: needs t >= 15: 2^-127.44. Total (K0 2^-111.1, E_D 2^-99.9, Theorem R 2^-99.4): 2^-98.63 (`k0.md`).
* d >= 2: needs t >= 14: 2^-117.78 (`consolidate/matchbound_t.log`). Total 2^-98.63, unchanged to two
  decimals. The criterion costs nothing at level 0.
Theorem X was not applied to level 0 (not needed: the matching term is 2^-117.8 against 2^-99.4).

---------------------------------------------------------------------------------------------------
## 9. Hypotheses, gaps, files

Hypotheses of the new bounds: D_int (pi independent of positions and challenges: used for every product
above and for treating Cand and the exchange as fixed when the challenge event E'_D is bounded), H-ind,
H-pos (now also for Pr[E_Sh]); inherited: everything listed in `level1.md` section 1.

Gaps.
1. Sections 2-5 have one author and no adversarial review. The case analysis of Lemma 4.1 and the
   conditional use of bounds A/B (denominator 2024) should be re-derived by a second reader.
2. Theorem X was checked in the exact model only on Sigma (about 1,700 columns) against the base Sigma, not
   against a fresh full-U rank; 5 position sets, 12 exchange configurations, 5 negative controls.
3. p''_r for r >= 2 uses a single repair; the scheme with several simultaneous exchanges (Theorem X covers
   m <= 11 distinct lanes) has no tail bound.
4. E_GP' (2^-42.97) now carries the whole level-1 figure under both criteria. Under d >= 2 it enters
   undiluted.
5. The statement "the n = 6 alias row is not class S" is Theorem P at gamma_0 = 0 plus measurement.
6. Float64 summation of the union bounds; exact rationals only for the position probabilities.
7. Larger pad regions (2,560 / 3,072 / 4,096) were not analysed: every count here (662, 658, 1,386, 77, the
   zero region, K) depends on the layout. The alias floor of section 6 does not depend on it.

Files (`/tmp/claude-0/s/819529963963/scratchpad/t100/dead/`):
`gf.py` (own GF(2^128), novel basis), `exh_shell.py`/`.log` (EXH-M), `lemY.py`/`.log` (Lemma Y on 17 sets),
`rsx.c` (full view model with exchanges; binary `rsx2`), `x1.log`..`x4.log`, `mbx.py`/`.log`/`mbx.json`
(q_t, q_col), `compose.py`/`.log` (p''_r, both criteria, lower bound, level 0).
