# l1-review: adversarial review of the four level-1 notes

Scope: `l1-rank.md`, `l1-alt.md`, `l1-match.md`, `l1-lab.md` (same directory as this file). Profile: Recovery
stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only; level-1 tree (8 lanes, 2^16 rows, 28
opened), level-0 tree (16 lanes, 2^17 rows, 37 opened). Read in full for this review: `row-condition.md`,
`k0.md`, the four notes; `hall-exceptional.md` was read for its statements (E1, E2, hypotheses), not
re-audited. Code read: `commitment.rs` l.204-219 (`evaluate_rows`), l.266-304 (`NovelBasis`),
`binary_field.rs` l.14, 245-250 (field), `compact_mask.rs` l.37-78 (`Layout::visit`), `mod.rs` l.715-721
(`positions`). The Rust was read, not run. No Rust, Lean, doc or repo file was changed; nothing committed.

Everything of mine is in `/tmp/claude-0/s/819529963963/scratchpad/l1/review/` (file list in section 8).

Verdict words, per claimed statement: CORRECT (re-derived, no error found, and where the proof contains a
finite computation I repeated it with my own program), CORRECT WITH REPAIR (true after the stated
change), WRONG. "Re-derived" means I went through the argument line by line on paper; "recomputed" means
an independent exact computation of mine, not a re-run of the author's script.

---------------------------------------------------------------------------------------------------
## 0. Outcome

**I did not break any of the claimed theorems.** Every proof step I attacked held, and every exhaustive
computation that a proof rests on came out the same in my own implementation. The defects found are in
labelling, in stated gaps that another of the four notes already closes, and in bookkeeping (section 6).

**The four notes, taken together, prove more than any one of them states.** `l1-rank.md` gives the
positional lower bound on d_x^U (with the old matching tail); `l1-match.md` gives a much smaller matching
tail (with no positional input). They compose directly (section 5):

    Pr[some unopened level-1 row is class B]  <=  3.2e-18  =  2^-58.1     (PROVED-MOD, hypotheses below)

against 2^-48.6 (`l1-rank`), 2^-34.1 (`l1-alt`), 2^-15.1 (`l1-match`) individually. Hypotheses, all of them:
D_int (pi and the scales independent of positions and challenges; mixer law), H-ind (challenges uniform
and independent given the positions), H-pos (Q0 a uniform 37-subset of [2^17], Q1 an independent uniform
28-subset of [2^16]), and the inherited results that none of the four notes and not this review
re-audited: Theorem R, Lemma L, Lemma 4.2 of `row-condition.md`, and (K_x) for all 2^16 level-1 rows
(`k0.md` Corollary 5.1, one proof). This figure is my composition of two reviewed notes; it has had no
review of its own.

The 2^-58.1 is still a proof artefact: 2^-15.15 (one dead word, new reserve) times 2^-42.97 (the event
E_GP' of `l1-rank`, which is dominated by the weak counting Lemma 6.2: 2^-10.6 per level-1 point). If
"r = 0 outside an explicit low-region event" were proved, the same composition would give about 2^-77.7
(2^-78.3 from the alias and shell rows plus 2^-79.3 from the rho = 0 part of E_GP').

What is NOT established by this review: H-ind, H-pos, D_int (assumed everywhere); the inherited results
above; agreement of any model with the executing Rust prover (I ran none); the lab's 652-run
measurements as such (I ran 13 full-U transcripts with 30 probe rows and 5,100 positional sets of my own
instead).

---------------------------------------------------------------------------------------------------
## 1. Independent computations (all exact, GF(2^128))

Own field and basis code `gf.h`, written from `binary_field.rs` l.245-250 (t^128 = 0x87) and
`commitment.rs` l.271-300; shares no code with the four notes. Self-test: field axioms on samples,
x^128 = 0x87, and exhaustively for all y < 2^17, b <= 10: W_b(y) depends only on y >> b, is 0 iff y >> b = 0
and 1 iff y >> b = 1 (0 violations). This is fact (F4) of `l1-rank` on the whole domain.

| what | where it is used | my result (`exh.log`, `lab.log`) |
|---|---|---|
| F_2-rank of (y,P) -> (W_b(y) + W_{b+3}(8P))_{b=5,6,7} on F_2^16 x F_2^14 | `l1-rank` Thm C | rank 19, kernel dimension 11, kernel = low 5 bits of y, low 5 bits of P, and (bit 5 of y + bit 5 of P). As claimed |
| Theta_c, c = 1..6, by linear solve (not by the product formula) | Thm C, C2, D | b(P) = sum Theta_c[P][y] c(y) on all 256 coordinates: 0 violations; equals prod_{b<c}(1 + W_b(y) + W_{b+3}(8P)): 0 mismatches; zero entries: 0 for every c |
| all 2x2 minors of Theta_5, Theta_6 | Thm C2 (EXH-2) | 246,016 and 4,064,256 minors, 0 vanish |
| class triples (y>>5, P1>>5 <= P2>>5): w_+(y) in span(w'_+(P1), w'_+(P2)) | Thm C2 (EXH-1) | 268,959,744 triples; memberships 131,842 = 131,328 (y < 32) + 512 (y in [32,64), some P_i in [32,64)) + 2 (y in [64,128), classes {2,3}); other: 0. As claimed |
| relation space N on rows [16,32): all 4x4 minors | Thm D | 1,820, 0 vanish |
| N + Theta_4[P], P in [16,32): all 5x5 minors | Thm D | 69,888, 0 vanish |
| b-version of N on octets [16,32): all 4x4 minors | Lemma 6.1 | 1,820, 0 vanish |
| all C(32,12) maximal minors of the 32 shell-4 points mod span(delta_0..3) | `l1-lab` Prop. X2 | 225,792,840, 0 vanish; negative control 10,015,005 = C(29,9), the number `l1-lab` reports |
| pairs of points equal on K | `l1-lab` 6.3, `l1-alt` section 2 | candidates (octet,row) = (0,0), (1,1), (2,278), (3,279); equal on K: the first two only |
| dependent triples on K among rows < 32, octets < 32 | `l1-lab` 6.3 (see 4.3) | 41,664 triples; 128 dependent = 124 containing an alias pair + the 4 triples of {c2,c3,b2,b3} |

Positional tester `kp.c` (own code): for a position set and e1 it computes k_pos(x) (= n_Spec(x)) exactly
from the definition for every unopened row x whose cbar(x) lies in span(bbar), and compares with
(R) `l1-rank` Theorems B+D (outside E_GP' u E_L1: k_pos(x) <= n(x)) and (A) `l1-alt` Theorem D
(k_pos <= min over Good P* with beta != 0 of n_{P*} + n_Bad; k_pos = 0 when cbar(x) is outside the span).
Seven families (uniform; dense low-index with capped octets; shell saturation; one crowded octet; very
dense; low single octets with many low rows; shared indices). 5,100 sets; counts in section 7. Violations of (R): 0.
Violations of (A): 0. In every non-exceptional row checked, k_pos(x) = min(7, n(x)) (equality).

Full model `krv.c`: row builder taken from `k0/review/kr.c` (the k0 reviewer's builder; it is NOT one of
the four authors' models for `l1-match`, `l1-alt`, `l1-lab`, but `l1-rank`'s `krx.c` is a copy of the same
file, so for `l1-rank` only my positional code is independent). New main: echelon form of T_0 on all
32,256 coordinates of U, d_nc and d_U for probe rows, (a') of `l1-match` directly, and Theorem F' end to
end against the rank on all of U. 13 transcripts (`bat_full.log`), 30 probe rows:

* d_nc = d_U in every probe ((K_x) = 13), and d_U = 7 - k_pos(x) with k_pos from `kp.c` in every probe:
  values 7, 6, 5, 3, 2, 1, 0 all occur (positions 0-4: 2; 0-5: 1; 16-19,24-27: 6 at rows 2, 3; 17,25 + row 2:
  5; 32-38,40-45 + rows 4,5: 1; 8,9 + row 0: 5; single positions in octets 0..36 + rows 4,5,6: 3 at row 7,
  6 at rows 0, 1; rows 16..31 opened: 0 at rows 0..3; rows 0..27 opened: 0 at rows 28, 29;
  64-70,72-74 + rows 8..14: 0 at row 15).
* rank(T'|Sigma*) = rank_U(T') on all of U in 30 of 30 (row, transcript) pairs, with Sigma* the minimal set
  of Theorem F' (1,619 coordinates; covering lane random, always 0, or always 15; K_mix the first 92 mixed
  blocks or 92 random ones; hypothesis (b) checked explicitly each time: D1' has the same rank on K1 as on
  K). `l1-match` had this comparison only against the old Theorem-F column set; this is the full-U check
  that its gap list says was abandoned.
* (a'): rank eps = 603 = rank delta in 27 of 27 position sets (`bat_full.log`, `aprime.log`; consecutive low,
  consecutive high, octet-packed, multiples of 8 and of 2048, powers of two, two-cluster sets, random).
  Negative controls reproduce `l1-match` 4.5: 13 extra words give 602, 36 full words give 592.

Arithmetic: `mbr.py` (my own implementation of the matching union bound from the text of
`row-condition.md` section 6) and `prob_r.py` (exact rationals for all position laws). Every number of the
three bounds reproduces (section 7).

---------------------------------------------------------------------------------------------------
## 2. `l1-rank.md`

| statement | verdict |
|---|---|
| (F1)-(F4) | CORRECT. (F3): W_{3+i} = g_i o W_3 with g_i linearised of degree 2^i, so X_{8k} has degree exactly k in zeta = W_3; re-derived. (F4) recomputed exhaustively |
| Theorem A (d_x^nc <= 7 - k_pos always; equality under (A), (B_x); d_x^U = d_x^nc under (K_x)) | CORRECT. Both directions re-derived from the row table of `k0.md`; stage 1 uses (A) exactly as `k0.md` 4.3, stage 2 works modulo the constant space P_x, so the Lemma 4.4 argument is in the safe direction. Measured equality in my 30 probes |
| (B_x) is a nonzero polynomial of degree <= 255,765 for every (Q0,Q1,x); 2^-94.0 over all rows under H-ind | CORRECT (255 * 1003; 1003 recounted) |
| E_e1 <= C(37,7)*3/2^128 | CORRECT |
| Theorem B (tensor lemma, both forms of the exception) | CORRECT. Re-derived in full, including the refinement (E = F^{T_1} (+) E', no weight-1 vector in E', weight 2 handled by C2, else minimum distance >= 3 and puncturing at a largest octet). No violation in `kp.c` |
| Flattening; Theorem C | CORRECT; the F_2 kernel and the Theta_5 entries recomputed |
| Theorem C2 | CORRECT; case analysis re-derived ((i-a), (i-b), (ii)); EXH-1 and EXH-2 recomputed |
| Theorem D (Al(x) and the count n(x)) | CORRECT; both MDS checks recomputed, Theta entries nonzero for shells 1..4 recomputed (needed for "shell(P) contained in Q1 u {x}") |
| Lemma 6.1 | CORRECT; b-version MDS recomputed |
| Lemma 6.2 | CORRECT (at most dim S^+ <= 41 + j rows have c(y) in S^+, by (F1) on all 256 coordinates). Needs Q1 uniform and independent of Q0 |
| Lemma 6.3, Corollary 6.4 (Pr[E_GP'] <= 2^-42.97) | CORRECT; 6,630 profiles, total exactly 1, all three rows of the table and the sum recomputed. The step Pr[A_{r_1}] <= sum_rho Pr[r_1 >= rho] Pr[A_rho] is valid because A_rho is increasing in rho and depends on Q0 only |
| Final bound 2.405e-15 = 2^-48.56 | CORRECT WITH REPAIR (labels only, R1 and R2 below); number recomputed: 2^-48.56 |

Repairs.

* R1 (hypothesis label). The note puts "Q0 uniform 37-subset, Q1 independent uniform 28-subset" inside
  D_int. D_int of `row-condition.md` section 2 says nothing about the law of the positions. It is a separate
  hypothesis (H-pos of `l1-alt`), used in Lemma 6.2, Corollary 6.4 and the hypergeometric tables. The
  theorem must list it by name.
* R2 (E_D). For a level-1 row the lanes are type 1, so D has only the 61 slice vectors of the view and
  hypothesis (a) of Theorem F is implied by (A) of `k0.md` (7,140 / 2^128, no union over rows). The line
  "E_D ... 2^-99.9 INHERITED" and gap 1 of the note are therefore not needed; the bound is unchanged.
* R3 (cosmetic). Pr[n_max >= 7] = 2^-78.7 is charged in full although such rows have k_pos = 7, d = 0 and are
  class S. Harmless at this level; it becomes the leading "alias" term after the composition of section 5.

Things I tried that did not break it: position sets with many relations (r up to 7) but small octets;
rows whose cbar(x) lies in the span through three or more octets; the regime N_{r+2} >= 8 without two low
octets; sets with 10 opened rows in [16,32) (the E_L1 boundary); the forced set 16-19, 24-27 (inside the
exception, k_pos = 1 at rows 2, 3 with n = 0, as the note says).

---------------------------------------------------------------------------------------------------
## 3. `l1-alt.md`

| statement | verdict |
|---|---|
| Twist fact, <g, b(P)> = (tau g)(gamma_P) with deg(tau g) = max index of g | CORRECT (same as (F3)) |
| Theorem D, cases (A), (B0), (B1) | CORRECT. Re-derived: step 0 ((K_x) and the claim relation), the necessary condition (*), the contraction functional phi (exists by CH_x because B_G u {s_i} (u {c(x)}) is independent). No violation of the bound in 23,641 rows of `kp.c`, including sets with Bad octets |
| Pr[CH_x fails for some row] <= 2^-94.0 | CORRECT (same polynomial as (B_x) of `l1-rank`) |
| Lemma P1 (#Bad <= a_b + m_c; n_{P*} + n_Bad <= 1 + a_b + m_c + c) | CORRECT |
| Lemma P2 (4 new octets, 7(j-1) collisions, 41 rows per step) | CORRECT; root counts re-derived (deg <= s + 4 because K omits 16..19) |
| Tails of a_b + c + m_c | CORRECT; recomputed in exact rationals: 2^-4.05, -9.10, -14.76, -20.86, -27.31, -34.05 |
| tau_f (fixed K1, 91 mixed blocks) | CORRECT; my `mbr.py` gives the same six values to all printed digits |
| One K1^0 admissible for all exceptional rows | CORRECT (c(x)|K in S_pos, so D1' = D1 on K) |
| Theorem L1: 5.47e-11 = 2^-34.09 | CORRECT (recomputed 2^-34.09). Superseded by section 5 |
| Corollary 5.1: 2^-5.82 with no assumption on the positions | CORRECT. Superseded by `l1-match` 6.3 (same argument, smaller reserve: 2^-15.1) |
| Section 8, family with 1 <= d <= 2 of probability about 2^-52.6 | CORRECT as stated (upper bound d <= 7 - n proved; equality measured; I measured d = 2 and d = 1 on positions 0-4 and 0-5 on all of U) |

No repair needed. Remark: with `l1-match`'s reserve in place of tau_f the same theorem gives 2^-42.45
(`prob_r.log`), still worse than section 5, because Lemma P charges N_{rho+1} >= 6 where `l1-rank`'s
Theorem B needs N'_{rho+2} >= 8.

---------------------------------------------------------------------------------------------------
## 4. `l1-match.md` and `l1-lab.md`

### 4.1 `l1-match.md`

| statement | verdict |
|---|---|
| Matching lemma of `row-condition.md` section 6 (minimal violator, bounds A and B, union over all K_mix) | CORRECT; re-derived, including the multi-edge point (edge slots into T >= 2|T| - 16 i) and D = 2032 - min(j+h,236) + 1. Table recomputed by my own program: 2^-5.825, -12.655, -20.069, -27.899, -36.050, -44.463, -53.097 |
| Theorem F' | CORRECT. Re-derived in full (class map d, (P1), (P2), reduction to g, block stage with D1, (c)). Confirmed on all of U in 30 of 30 probes with an independent builder |
| rank delta <= 603 for all challenges (43 formal relations) | CORRECT |
| Proposition A' | CORRECT. The semicontinuity is in the safe direction: a 603-minor of eps nonzero at the specialised witness point is a nonzero polynomial, and rank delta <= 603 everywhere, so no "rank modulo a varying space" is involved. Steps 1-4 and the four sets B_0..B_3 re-derived (8 + 14 + 14 + 12; the 3x3 alternant; 37 + 14 = 51). I did not recount the degree 19,216 term by term; any bound below 2^20 gives < 2^-108 |
| Matching tail, new reserve | CORRECT. Constant 658 re-derived (every residue class mod 128 meets the reserve in >= 4 pads). Recomputed: 2.7596e-5, 3.8057e-10, 3.4970e-15, 2.4087e-20, 1.3266e-25, 6.0854e-31, 2.3914e-36 |
| Theorem 5.2' and the joint formula | CORRECT (uses only pi independent of (positions, challenges)) |
| Level-1 bound 2^-15.1 with nothing assumed about d_x^U | CORRECT |
| "Conditional on E2: about 2^-80.3" | Correctly labelled CONDITIONAL. It should now be replaced by the proved composition of section 5 (2^-58.1); the gap "no proved upper bound on Pr[E_r]" is closed by `l1-rank` at the price of E_GP' |

### 4.2 `l1-lab.md`

| statement | verdict |
|---|---|
| Proposition P1 (rank of the lanes modulo Spec is 7 - n_Spec; d_x^U <= 7 - n_Spec) | CORRECT. The inequality is also `l1-rank` Theorem A first part, which I re-derived without `hall-exceptional.md` E1 |
| Proposition P2 (support formula) | CORRECT |
| <= 128 high points of one kind are independent on K | CORRECT |
| Proposition X (rows 16..31 opened: rows 0..3 are class S; E2 is not an "iff") | CORRECT; measured d = 0 at rows 0..3 on all of U (`bat_full.log`, seed 17). Consistent with `l1-rank`: this set lies in E_L1 |
| Proposition X2 and its consequence (>= 13 shell-4 points) | CORRECT; recomputed |
| Triple reduction (conics, slope argument) | CORRECT; see 4.3 for a proof that does not need the 2^31 evaluations |
| GC minors for shells 4..7, GC2 for all octet pairs, quadruple windows, the 652 runs | NOT re-verified here. None of them enters any bound |

### 4.3 Gaps stated in one note that another note closes

* `l1-lab` section 3 / 7: "the missing half, d_x^U >= 7 - n_Spec(x), is GR for level-1 rows (measured, not
  proved)". It is PROVED by `l1-rank` Theorem A outside the challenge events (K_x), (A), (B_x)
  (total < 2^-90.4 over all rows under H-ind): k_pos = n_Spec by definition. Equivalently `l1-alt` (*).
* `l1-lab` 6.3: "the cheapest unverified configuration is a 4-circuit {c(x), c(y1), c(y2), b(P)}".
  Excluded for ALL position sets by `l1-rank` Theorem C (one octet against <= 29 rows forces P < 32 and
  support in [0,32)); {c, c, b, b} is excluded by Theorem C2. More generally every dependency on K with at
  most two octets and at most 29 rows lives in rows < 32, octets < 32; that region is finite and I
  enumerated its triples (section 1). So the first open circuits are those with three or more octets.
* `l1-match` gap 1: "no proved upper bound on Pr[E_r]". Closed by `l1-rank` (section 5).
* `l1-alt` section 9: "general position ... I found no route". `l1-rank` Theorems C, C2, D are that route
  for up to two octets.
* Same objects under different names: k_pos (`l1-rank`) = n_Spec (`l1-lab`); r_1 (`l1-rank` Lemma 6.2) = m_c
  (`l1-alt` Lemma P, with B exposed first); outside L_0, a_b = r_0 = 0 by `l1-rank` Lemma 6.1, which is sharper
  than `l1-alt` Lemma P2(i).

---------------------------------------------------------------------------------------------------
## 5. Composition (mine; not in any of the four notes)

Inputs: `l1-match` Theorem 5.2' (d_x^gen >= d_x^U - kappa_0 - t' for every admissible K1, outside E'_D, not-N,
zero batching scalars) and its tail p'_r; `l1-rank` Theorems A, B, D (outside (K_x), (A), (B_x), E_e1 and
outside E_GP' u E_L1: c(x)|K in C_1, hence d_x^U = 0 and class S, or d_x^U >= 7 - n(x)); Theorem R.

They are compatible: both are statements about the same d_x^U; t'_max is a function of pi alone; n_max,
E_GP', E_L1 are functions of (Q0,Q1); D_int gives the product. Exactly as `l1-rank` section 7 with tau
replaced by p':

    Pr[some unopened level-1 row is class B]
      <=  p'_7 + sum_{j=1..6} Pr[n_max >= j] p'_{7-j} + Pr[n_max >= 7]          = 2^-78.32
        + p'_1 (Pr[E_GP'] + Pr[E_L1])                                           = 2^-58.12
        + challenge and scale events ((K_x) 2^-90.6, (B_x) 2^-94.0, Theorem R 2^-99.4, E_e1 2^-103.1,
          E'_D 2^-113.7, (A) 2^-115, not-N, zero scalars)                       = 2^-90.5
      <=  3.2e-18 = 2^-58.1                                                     (`prob_r.log`)

Hypotheses: D_int, H-ind, H-pos; inherited Theorem R, Lemma L, Lemma 4.2, (K_x) of `k0.md`.

Where the rest of the gap is: Pr[E_GP'] = 2^-42.97 is the sum of five terms of about 2^-45 each
(rho = 2..5 and the tail rho >= 6 of Lemma 6.2). Three independent ways to lower it, none done:
(a) prove r = 0 outside an explicit low-region event (three or more octets against the opened rows):
    about 2^-77.7 = 2^-78.3 (alias and shell rows, of which 2^-78.7 is the removable Pr[n_max >= 7] of R3)
    + 2^-79.3 (p'_1 times the rho = 0 part of E_GP', 2^-64.1).
(b) a graded exception in Theorem B. Available only for r = 0, where it is `l1-lab` Proposition P2 with
    E_e1: if cbar(x) = sum mu_P bbar(P) with at least two nonzero mu_P, then k_pos <= max(0, n_P + n_P' - 7) for
    any two of them (both n <= 7), because every solution is v (x) mu with v in the intersection of the S_P. A version for r >= 1 (k_pos bounded by
    N_{r+2} - 7 instead of "nothing") would let the exception be charged against p'_5 or p'_6 instead of
    p'_1; I did not find a complete proof.
(c) the movable-reserve leads of `l1-match` section 7 (about 2.5 bits per unit).

---------------------------------------------------------------------------------------------------
## 6. Checklist of the failure modes I was asked to look for

* Row descriptions against the code: `basis.at(log, from_bits(position))` for both trees
  (`commitment.rs` l.208), normalised subspace polynomials (l.271-300), mixing from block 20
  (`compact_mask.rs` l.47-48: start = 2668, first_block = 2560), pads excluded by `i % 128 != lane` (l.59),
  distinct positions by `BTreeSet` (`mod.rs` l.715-721). K = [0,16) u [20,256) is right. The DEEP, pin and
  coefficient rows I took from `k0.md` section 1 (audited there) and from `kr.c`; I did not re-read
  `mod.rs` l.797-997 line by line.
* Hidden generic-position assumptions on positions: none found. Every positional statement in `l1-rank`
  and `l1-alt` is for all position sets, or excludes E_GP', E_L1, L_0 with a computed probability. The only
  "generic" arguments are in the challenges (Lemma 4.4 of `k0.md`, alternants in `l1-match` 4.3), and the
  spaces they are taken modulo are constant in the challenges or defined over F.
* Region boundaries: the role of the missing blocks 16..19 (4-dimensional relation spaces; degree s + 4 in
  `l1-alt` Lemma P2; merge of shells -1, 0, 1, 4 in `l1-lab`) is handled consistently in all four notes.
* Semicontinuity: (B_x), CH_x use a minor containing a basis of a constant space; Proposition A' uses an
  absolute rank with a proved upper bound; no measured rank is used as a bound.
* Probabilities without a count: none. Lemma 6.2 / Lemma P2 are real counts; they are weak, not wrong.
* Union bounds that silently use independence: the product "position event times matching tail" uses
  pi independent of positions (D_int; stated). Corollary 6.4 and Lemma P use Q1 independent of Q0 and
  uniform (H-pos; stated in `l1-alt`, mislabelled as D_int in `l1-rank`, R1). Challenge events are union
  bounds over fixed rows under H-ind.
* Conditional results presented as unconditional: `l1-match`'s "unconditional in the positions" is
  PROVED-MOD D_int, H-ind and inherited results and says so; its 2^-80.3 is marked CONDITIONAL. The phrase
  "unconditional" should not be quoted without those hypotheses.

---------------------------------------------------------------------------------------------------
## 7. Numbers recomputed (`prob_r.log`, `mbr_*.log`, `kp_a.log`, `kp_b.log`)

    Pr[n_max >= j], j = 1..7 (log2):  -7.79  -17.81  -28.68  -40.26  -52.51  -65.39  -78.72
    Pr[E_L1] = 2^-114.3     Pr[L_0] = 2^-99.2
    m                         2        3        4        5        6        7
    Pr[N_m >= 8]            -54.86   -37.37   -24.58   -17.41   -10.77   -4.84
    Pr[N'_m >= 8]           -86.58   -56.45   -32.73   -24.88   -17.55   -10.82
    Pr[N_m >= 8, E_2low]    -64.10   -46.51   -33.63   -26.38   -19.66   -13.65
    Pr[E_GP'] <= 2^-42.97 (unrefined 2^-36.19); terms rho = 0..5: -64.10 -52.35 -44.83 -44.69 -45.50 -47.25; tail -45.33
    matching, old reserve, t = 1..7:   -5.825 -12.655 -20.069 -27.899 -36.050 -44.463 -53.097
    matching, new reserve, r = 1..7:   -15.145 -31.291 -48.023 -65.170 -82.640 -100.374 -118.332
    fixed K1 (91 blocks), old reserve: 6.7788e-3 2.2926e-5 5.1626e-8 8.7090e-11 1.1740e-13 1.3176e-16
    l1-rank total 2^-48.56;  l1-alt total 2^-34.09;  l1-match 2^-15.1;  composition 2^-58.12

`kp.c` (12 batches; a further batch list was stopped by me before it finished and is not counted):
    5,100 position sets, of which 4,346 outside E_GP' u E_L1; 2,171 sets with r > 0 (equivalently with a Bad octet).
    (R) `l1-rank` B+D: 14,862 rows with cbar(x) in span(bbar), cbar(x) != 0, in non-exceptional sets: 0 violations,
        and k_pos(x) = min(7, n(x)) in all 14,862.
    (A) `l1-alt` D: 23,641 rows (all sets): 0 violations.  k_pos != 0 with cbar(x) outside span(bbar): 0.
    Uniform sets (300) contained no row with cbar(x) in span(bbar) at all.

---------------------------------------------------------------------------------------------------
## 8. Files (`/tmp/claude-0/s/819529963963/scratchpad/l1/review/`)

| file | content |
|---|---|
| `gf.h` | own field, novel basis, c / b / a vectors, small echelon |
| `exh.c`, `exh.log` | exhaustive checks behind `l1-rank` Theorems C, C2, D, Lemma 6.1 |
| `lab.c`, `lab.log`, `lab_neg.log` | `l1-lab` Prop. X2 (with negative control), pairs, low-region triples |
| `kp.c`, `kp_a.log`, `kp_b.log` | positional tester of `l1-rank` B+D and `l1-alt` D |
| `krv.c`, `bat_full.sh`, `bat_full.log`, `aprime.log` | full model on U: d_nc, d_U, (K_x), (a'), Theorem F' end to end |
| `mbr.py`, `mbr_old.log`, `mbr_new.log`, `mbr_oldfixed.log`, `mbr_newfixed.log` | matching union bound, own implementation |
| `prob_r.py`, `prob_r.log` | all position probabilities and the three totals plus the composition |

---------------------------------------------------------------------------------------------------
## 9. Limits of this review

1. One reviewer, paper re-derivations, nothing machine-checked.
2. My full model reuses the `kr.c` row builder; it is independent of `rk.c` / `rk2.c` / `exc.c` but not of
   `l1-rank`'s `krx.c`. No model was compared with the executing Rust prover.
3. Not re-audited: Theorem R, Lemma L, Lemma 4.2, (K_x) of `k0.md` (one proof), `hall-exceptional.md` E1.
   D_int, H-ind, H-pos are assumptions.
4. Not recomputed: the lab's GC minors for shells 4..7, GC2 over all octet pairs, the quadruple windows,
   its 652 runs; the Monte Carlo of `l1-match`; the degree count 19,216.
5. The composition of section 5 is new and unreviewed.
6. One profile and one data size throughout.
