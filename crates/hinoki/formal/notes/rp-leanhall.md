# rp-leanhall: Theorem P (rule P_80, "private reserve") machine-checked in Lean

File: `/home/user/common/crates/hinoki/formal/HinokiZK/PrivateReserve.lean` (1,299 lines; namespace
`HinokiZK.PrivateReserve`). One import line added to `HinokiZK.lean`. `lake build` (whole project, including
the sibling file `RuleP.lean`): "Build completed successfully (6727 jobs)"; `PrivateReserve` itself takes
about 2 minutes (kernel certificates). No `sorry`, `admit`, `native_decide`, no new axiom. `#print axioms` on
23 theorems: 22 depend on `[propext, Classical.choice, Quot.sound]` only, `candList_length_P80` on none
(log: `rp/leanhall/lean/Ax.lean`). Numeric certificates use `decide +kernel` (kernel evaluation of closed
natural-number inequalities, no compiler trust).

Nothing under `crates/hinoki/src` was touched. The rule is still NOT in the code; nothing here was compiled
or run against the Rust prover.

## 0. Verdict

**Machine-checked (Lean 4 + Mathlib).** For the abstract model of section 2 below, under the ideal law of
rule P (for every final lane an independent uniform injection of its NMB positions into that lane's
candidates, all candidates being non-reserved pads):

    Pr[ some family Gr in Adm has no saturating matching into the non-reserved pads ]  <=  pPriv        (`theoremP`)

for every number n of non-reserved pad words, every NMB, kmax, and every CAND with 0 < CAND <= (number of
candidates of each lane); and for rule P_80 (n = 112, SP = 1792, CAND = 1778)

    C(8 NMB, 2) * 1792 / 1778^32  <=  pPriv  <=  C(8 NMB, 2) * 1792 / 1778^32 + 113 (8 kmax + 1)(NMB + 1) / 2^400

whenever (NMB <= 487 and kmax <= 128) or (NMB <= 896 and kmax <= 96) (upper bound; the lower bound needs
kmax >= 1). Consequences, all machine-checked: failure probability <= 2^-310 for every NMB <= 896, kmax <= 96
(the three sizes of N = 2^17, and N = 2^13); <= 2^-311 for every NMB <= 487, kmax <= 128 (the four sizes of
N = 2^16); <= 2^-319 for NMB <= 29, kmax <= 96 (N = 2^13); and the eight table entries to three decimals as
upper bounds: 2^-319.956, -313.828, -313.512, -312.335, -311.810, -311.501, -310.425, -310.051.

**The four items of this task are machine-checked for the abstract model under the ideal law**, including
the numerics: no part of the sum p_priv is left to a script. (Wording repaired after review, `rp-review.md`
repair 1: "Theorem P is machine-checked" means exactly this. Three bridges to Hinoki are paper only:
(B1) the patched `visit` realises the model, i.e. a per-lane uniform injection into the 1,778 candidates;
Part 0 gives only the range of the selected pads and the list length, distinctness and uniformity are
hypotheses of the model. (B2) "not `Bad`" yields the hypothesis `IsSatMatching` of `RuleP.eps_cv_le`; no
Lean lemma connects the two files. (B3) the real sampler factor and the uniformity of the seed's stream.
The hypotheses `p <= 1/2^310`, `1/2^311`, `1/2^319` of `RuleP.headline_*` are met by `table_114581`,
`table_62280`, `table_3692` times (1 + 2^-36); that product is a paper remark. The model has exactly 128
final lanes; 256-lane layouts are outside. The sum is void (log2 > 0) at (NMB, kmax) = (896, 128),
(896, 896), (487, 487), (1000, 96): the bound needs 112 + 8 kmax + (NMB - kmax) - 1 < 1,778.) What remains outside Lean is listed in section 5; the main items are (a) the
correspondence between the abstract model and the Rust code / the notes' objects (by inspection), (b) the
real sampler (`u64 % remaining`), (c) everything downstream of the matching (Lemma 1, Lemma 2, requirement
systems, Corollaries P, P16, P17, P13), which this file does not touch.

**Findings about the paper statement** (none invalidates it):

1. Six of the eight table entries of rs-mixer 5.1, column rw = 80, are round-to-nearest values that are NOT
   upper bounds as printed: p_priv >= its leading term (machine-checked, `lead_le_pPriv`), and the leading
   terms are 2^-313.82893, -313.51295, -312.33568, -311.81073, -311.50195, -310.42570, which exceed
   2^-313.829, -313.513, -312.336, -311.811, -311.502, -310.426. The entries -319.956 and -310.051 are valid
   upper bounds. Every use in the notes (2^-310, 2^-311.8, 2^-319.9, "<= 2^-310.05") is on the safe side.
2. The pairwise disjointness of the groups is not needed for the counting inequality 2 tau - 16 i <= E (it
   holds with |N(g)| <= group size alone). It is needed only for |coordinates of J u H| = E in the
   probability step; there the Lean proof uses exactly "no block of H contains a word of J".
3. The theorem is uniform in the row: the bound holds for every NMB and kmax below the dominating row, so a
   change of circuit size inside those ranges needs no new certificate.
4. Hypothesis on the class that the paper leaves implicit: kmax is a bound on the number of blocks that
   contain a mixed word of the family (j <= 8 kmax is derived from it). With kmax = 128 and NMB = 896 the sum
   p_priv is astronomically large (tau can exceed CAND), so the 2^17 rows really need kmax <= 96 as stated;
   the Lean certificates split accordingly into the two classes above.

## 1. The split, exactly

| item of Theorem P (rs-mixer 5.1) | status | where |
|---|---|---|
| under rule P no mixed coordinate has its pad in the reserve | machine-checked for the abstract visit model (`fyPick_candList_reserve`); model = code by inspection | Part 0 |
| CAND = 1,778 candidates per final lane | machine-checked for the list `(1280..3072).filter(p % 128 != lane)`, all 128 lanes (`candList_length_P80`) | Part 5 |
| Hall => minimal violator, \|N(S)\| = \|S\| - 1, every pad of N(S) has two neighbours | machine-checked (`exists_minimal_violator`; Hall from Mathlib) | Part 1 |
| counting inequality 2 tau - 16 i <= E, T contains the 16 i own pads, tau = i + j + h - 1, all E coordinates into T | machine-checked (`two_mul_card_biUnion_le`, `bad_imp_viol`) | Parts 1, 3 |
| one lane: Pr = prod (tau' - c)/(CAND - c) <= (tau/CAND)^m | machine-checked (`lane_exact`, `lane_bound`) | Part 2 |
| independence across lanes: (tau/CAND)^E | machine-checked as a product of counts (`card_into_le`) | Part 3 |
| number of (I, J, H, T), union bound, the sum p_priv | machine-checked (`theoremP`; `card_supersets_le`, `sum_H_le`, `sum_J_le`) | Part 4 |
| tau = 0 contributes 0 | machine-checked (inside `term_le_eps`: the term is 0) | Part 5 |
| numerics: p_priv <= 2^-310 (eight rows), "sum = largest term to 3 decimals" | machine-checked (`pPriv_le_lead`, `lead_le_pPriv`, `pPriv_le_310/311/319`, `table_*`) | Part 5 |
| the Lean sum `pPriv` = the paper's p_priv | paper (term-by-term identical; exact script check on 7 small parameter sets, `cmp_formula.py`) | section 4 |
| ideal law = law of the Rust sampler up to 1 + 2^-36 | NOT here (paper, rs-mixer 5.1) | - |
| column rw = 64 of the table | NOT here (the generic `theoremP` covers it; no numeric certificate was made) | - |
| Corollary P (rank through the mixer), P16, P17, P13 | NOT here | - |

## 2. The model (what the Lean objects are)

* `PW`: a finite type, the pad words outside the reserve (112 for rule P_80). `Pad PW := PW x Fin 16`: the
  selectable pads (SP = 16 * |PW| = 1,792). Reserved pads do not exist in the model: "the selection map has
  range in the non-reserved pads" is built into the type of the mixer. This is the structural consequence of
  the rule (no dead word); for the visit model it is `fyPick_candList_reserve`.
* `B`: a finite type, the mixed blocks (NMB). `Lane := Fin 8 x Fin 16`: the 128 final lanes, (word in the
  block l', lane in the word l), i.e. final lane 16 l' + l. Mixed coordinate = (block, lane); mixed word =
  (block, l') = its 16 coordinates; block = its 128 coordinates.
* `cand : Lane -> Finset (Pad PW)`: the candidate set of each lane; arbitrary. Hypothesis of the theorem:
  `CAND <= |cand lam|` for all lanes (for Hinoki: equality, 1,778). "pad mod 128 != lane" is NOT used.
* `Mixer B cand := forall lam, B ↪ cand lam`: one injection of the blocks into the candidates per lane.
  The ideal law is the uniform law on this finite product; probabilities are ratios of `Nat.card`.
  `mixPad ω b lam` is the pad of coordinate (b, lam).
* `Grp PW B := PW ⊕ ((B x Fin 8) ⊕ B)`: a group is a non-reserved pad word (neighbours: its 16 own pads), a
  mixed word (the pads of its 16 coordinates), or a mixed block (the pads of its 128 coordinates): `nbr`.
* `Admissible kmax Gr` (the class Adm): Gr is a finite set of groups such that no block of Gr contains a
  mixed word of Gr, and the mixed words of Gr lie in at most kmax blocks. (Pad words: any. Groups of a
  set are automatically pairwise disjoint as coordinate sets under the first condition.)
* `Bad kmax ω`: there is an admissible Gr with no injective f : Gr -> Pad PW with f g in nbr g for all g
  (no saturating matching into the non-reserved pads).
* `pPriv n NMB kmax CAND` (rationals) := sum over i <= n, j <= 8 kmax, h <= NMB of
  C(n,i) C(8 NMB, j) C(NMB - ceil(j/8), h) * [1 <= i+j+h, 16 i <= tau, 2 tau <= 16 i + E] *
  C(16 n - 16 i, tau - 16 i) * min(1, (tau/CAND)^E), tau = i + j + h - 1, E = 16 j + 128 h (natural-number
  subtraction; `ceil(j/8)` is `(j + 7) / 8`). Equal to the paper's sum: the paper's conditions tau <= SP and
  h <= NMB - ceil(j/8) are enforced by vanishing binomials, (i,j,h) != 0 by 1 <= i + j + h.

Model = Hinoki, by inspection (not machine-checked): pad 1280 + 16 w + x <-> (w, x); mixed position
first_block + 128 k + 16 l' + l <-> (k, (l', l)); `first_block` is a multiple of `final_lanes` = 128 and
`words` is a power of two, so every final lane has exactly NMB positions; the per-lane loop of
`Layout::visit` produces distinct elements of that lane's candidate list.

## 3. The Lean theorems: statement in words, and what each discharges

Part 0.
* `fyPick ds L`: the abstract per-lane loop: for each draw d, with the current suffix a :: l of the
  candidate array, output element number d mod (length) of the suffix, put a in its place, continue on the
  tail (this is `available.swap(i, i + r)` seen from position i). Stops when draws or candidates run out.
* `fyPick_subset`: every output of `fyPick ds L` is an element of L. `fyPick_length_le`: at most one output
  per draw.
* `candList R P lanes lane` := `(R..P).filter(p % lanes != lane)`; `mem_candList`: membership iff
  R <= p < P and p mod lanes != lane. `candList_nodup`.
* `fyPick_candList_reserve`: every pad output from the candidate list of the rule satisfies R <= p < P and
  p mod lanes != lane. With R = 1280: no mixed coordinate maps to a pad below 1,280. Says nothing about the
  byte stream, the scales, or `u64 % remaining`. Does NOT prove distinctness of the outputs (true for the
  swap loop; in the theorem it is part of the hypothesis "injection").
* `candList_length_P80`: for every lane < 128 the list `candList 1280 3072 128 lane` has length 1,778.

Part 1 (any finite family Gr of groups with neighbour sets N g in any type).
* `exists_minimal_violator`: if there is no injective f on Gr with f g in N g, then there is S inside Gr,
  nonempty, with |N(S)| + 1 = |S|, such that every t in N(S) lies in N g1 and N g2 for two distinct g1, g2
  in S. (Hall: `Finset.all_card_le_biUnion_card_iff_exists_injective`; S = a violator of minimal size.)
  Discharges "a minimal one has |N(S)| = |S| - 1 and every pad of N(S) has two neighbours in S".
* `two_mul_card_biUnion_le`: under that two-neighbour property, 2 |N(S)| <= sum over g in S of |N g|.

Part 2 (one lane; α candidates, β positions, A a set of positions, T' a set of candidates).
* `lane_counts`: #(β ↪ α) = N^(m↓) c and #{f : f(A) inside T'} = t^(m↓) c with N = |α|, m = |A|, t = |T'|,
  the same c = (N - m)^((|β| - m)↓); x^(m↓) the falling factorial.
* `lane_exact`: #{f : f(A) inside T'} * N^(m↓) = t^(m↓) * #(β ↪ α), i.e. Pr = prod_{c<m} (t - c)/(N - c).
* `descFactorial_mul_pow_le`: t^(m↓) N^m <= t^m N^(m↓) for t <= N.
* `lane_bound`: #{f : f(A) inside T'} * CAND^m <= τ^m * #(β ↪ α) whenever CAND <= N and t <= τ.
  (So Pr <= (τ/CAND)^m, with no case distinction τ <= CAND.)

Part 3 (the model).
* `card_coords`: if no block of H contains a word of J, the coordinates of J u H number 16 |J| + 128 |H|.
* `bad_imp_viol` (deterministic core): if `Bad kmax ω` then there are a set I of pad words, a set J of mixed
  words, a set H of blocks and a set T of pads with: the words of J lie in at most kmax blocks; no block of
  H contains a word of J; T contains the 16 |I| own pads of I; |T| + 1 = |I| + |J| + |H|;
  2 |T| <= 16 |I| + 16 |J| + 128 |H| (i.e. 2 tau - 16 i <= E); every coordinate of J u H is mixed into T.
  (`Viol`, `Into`.) No probability.
* `card_into_le`: for every set X of mixed coordinates and every pad set T,
  #{ω : all coordinates of X are mixed into T} * CAND^|X| <= |T|^|X| * #{ω}, if CAND <= |cand lam| for all
  lanes. (Product over the lanes of `lane_bound`: independence across lanes as a product of counts.)

Part 4.
* `into_ratio_le`: for a violator datum, the fraction of mixers is <= min(1, (tau/CAND)^E).
* `card_bad_le`: #{ω : Bad} <= sum over all (I, J, H, T) satisfying `Viol` of #{ω : Into}. (Union bound.)
* `card_supersets_le`: the tau-sets containing a given set A number at most C(|universe| - |A|, tau - |A|).
* `sum_T_le`, `sum_H_le`, `sum_J_le`, `sum_finset_card`: the counts C(SP - 16 i, tau - 16 i),
  C(NMB - ceil(j/8), h) (J occupies at least ceil(j/8) blocks: `card_le_eight_mul_blocks`), C(8 NMB, j) with
  j <= 8 kmax, C(n, i).
* **`theoremP`**: for all finite PW, B, all cand, CAND > 0 with CAND <= |cand lam| for all lanes, all kmax:
  #{ω : Bad kmax ω} / #{ω} <= pPriv |PW| |B| kmax CAND. This is Theorem P for the ideal law, for every rw
  (n = 192 - rw) and every geometry; no number is used.

Part 5 (rule P_80: n = 112, CAND = 1778).
* `closing`, `choose_le_choose_half`: arithmetic helpers.
* `term_le_eps`: for a dominating row (NMB0, J0 = 8 kmax0) satisfying three closed numeric conditions, every
  term of pPriv with NMB <= NMB0, j <= J0 other than (i,j,h) = (0,2,0) is <= 2^-400. Method: tau = 0: the
  term is 0; tau = 1: <= (8 NMB0)^2 1792 / 1778^144; 2 <= tau <= 300: binomials <= powers,
  exponent >= 16 (tau + 1 - floor(tau/16)); tau > 300: C(112,i) <= 2^112, C(SP - 16 i, .) <= 2^1792,
  C(NMB - .., h) <= 2^NMB0, C(8 NMB, j) <= C(8 NMB0, J0) <= (8 NMB0)^J0 / J0!, exponent
  >= 16 s + 112 (s - J0), s = tau + 1 - floor(tau/16); tau <= taumax < CAND follows from the index
  constraints (omega).
* `fac768`, `fac1024`, `chk0_A/B`, `chk1_A/B`, `chk2_A/B`: the closed conditions for the two dominating rows
  A = (NMB0 487, kmax0 128, taumax 1474) and B = (896, 96, 1671): about 3,100 inequalities between integers
  of up to 1.2 million bits, evaluated by the Lean kernel.
* `term_lead`: the term (0,2,0) equals C(8 NMB, 2) * 1792 / 1778^32.
* `pPriv_le_lead`, `pPriv_le_A`, `pPriv_le_B`: pPriv 112 NMB kmax 1778 <= C(8 NMB,2) 1792/1778^32 +
  113 (8 kmax + 1)(NMB + 1)/2^400 for NMB <= 487, kmax <= 128, resp. NMB <= 896, kmax <= 96.
* `lead_le_pPriv`: C(8 NMB,2) 1792/1778^32 <= pPriv 112 NMB kmax 1778 for kmax >= 1.
* `pPriv_le_319` (NMB <= 29, kmax <= 96), `pPriv_le_311` (NMB <= 487, kmax <= 128), `pPriv_le_310`
  (NMB <= 896, kmax <= 96): pPriv <= 1/2^319, 1/2^311, 1/2^310.
* `table_3692`, `table_30916`, `table_34525`, `table_51931`, `table_62280`, `table_69332`, `table_100656`,
  `table_114581`: pPriv(row)^1000 <= 1/2^k, k = 319956, 313828, 313512, 312335, 311810, 311501, 310425,
  310051, for (NMB, kmax) = (29,29), (242,128), (270,128), (406,128), (487,128), (542,96), (787,96), (896,96).
* **`theoremP_P80_310`, `theoremP_P80_311`, `theoremP_P80_319`**: for every model with |PW| = 112 and
  >= 1,778 candidates in every lane: #{Bad}/#{mixers} <= 1/2^310 if |B| <= 896, kmax <= 96; <= 1/2^311 if
  |B| <= 487, kmax <= 128; <= 1/2^319 if |B| <= 29, kmax <= 96. These are the three hypotheses
  `p <= 1/2^310`, `1/2^311`, `1/2^319` of the `headline_*` theorems of the sibling file `RuleP.lean`, for the
  ideal law (the factor 1 + 2^-36 of the real sampler is not included: 2^-310.051 (1 + 2^-36) < 2^-310,
  2^-311.810 (1 + 2^-36) < 2^-311, by the table theorems, on paper).
* `bad_nonvacuous`: sanity; with one block and a mixer sending everything to one pad, two mixed words form an
  admissible family without matching (the event is not empty by a modelling accident).

## 4. Own numeric checks (scripts, exact integers / fractions)

Directory `/tmp/claude-0/s/819529963963/scratchpad/rp/leanhall/`.
* `chk_dom.py`, `chk_dom.log`: the domination inequalities of `chk1_*`, `chk2_*` re-evaluated with Python
  integers before the Lean run: all hold; smallest margin 10.17 bits (tau = 2, row B) and 12.81 bits (row A)
  for the small-tau family, 3,492 bits (tau = 1671, row B) and 5,308 bits (row A) for the large-tau family.
  taumax = 1474 / 1671 recomputed by enumeration.
* `rows.py`, `rows.log`: leading terms as exact fractions: log2 = -319.95618, -313.82893, -313.51295,
  -312.33568, -311.81073, -311.50195, -310.42570, -310.05140; the Lean upper bounds differ from them by less
  than 2^-50 relative.
* `cmp_formula.py`, `cmp_formula.log`: the paper's index set and the Lean definition of pPriv give the same
  exact rational on 7 small parameter sets (including kmax > NMB and tau > CAND).
* `lean/`: the development in pieces (A..G, S), build logs, `Ax.lean` (axiom audit).

## 5. Gaps and limits (what the Lean theorems do NOT say)

1. They are about the abstract model. That `Layout::visit` with the patched candidate list realises a
   `Mixer` (per-lane injections into the 1,778 candidates, 128 final lanes, NMB positions per lane) is by
   inspection of the code and of `fyPick`; `fyPick` itself is a model written by me, and its outputs are
   proved to be elements of the list but not proved distinct.
2. Ideal law only. The real sampler (`u64 % remaining`) costs the factor <= exp(114,688 * 2,032 / 2^64)
   < 1 + 2^-36 claimed in rs-mixer 5.1: not formalised, not re-derived here.
3. The mixer seed is public and per proof; the theorem is a statement about a uniformly random mixer. That
   the seed-derived stream behaves as uniform randomness (random oracle / XOF) is outside.
4. Only the matching. That a saturating matching gives full generic rank (Lemma 2, Lemma 1 (a), Theorem R+,
   requirement systems (F), (W)), i.e. Corollary P and everything in P16 / P17 / P13, is not in this file.
   In particular the open hypothesis H51 at N = 2^13 is untouched.
5. Column rw = 64 (n = 128, SP = 2048, CAND = 2032): `theoremP` applies verbatim, but no numeric
   certificate was produced.
6. Pad words of a family are any non-reserved pad words; reserved pad words (below 80) cannot be groups in
   the model. For system (F) at N = 2^16/2^17 (reserve R = words [0,64)) the pad words [64,80) are therefore
   not groups; rs-mixer treats them as singleton clusters put into Sigma. That step is outside this file.
7. In this line the rule was not implemented and nothing was run against the prover. (Another line of the
   round did both on scratch copies, `rp-impl.md`; the reviewer compared the patched `visit` with an own
   implementation of the rule, 27 cases, 0 mismatches, `rp-review.md` section 2. The rule is still not
   in the crate.)
