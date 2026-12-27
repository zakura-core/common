# r3k-rederive: tier 1 of the hybrid for the pinned Recovery circuit at 3,072 pads, re-derived

Independent re-derivation. I did not start from `hyb-scope.md` section 4; I read it at the end (section 12).
Proof skeleton: that of Theorem L0+ (`t100-lvl0.md`), which I re-proved lemma by lemma for the geometry
below; every lemma is written out here with its proof, so nothing is "transferred by re-reading".

Not changed: anything under `crates/hinoki/src`, other crates, Lean, docs. `PAD_WORDS = 3072` exists only in
a scratch copy. Nothing committed. Everything of mine: `/tmp/claude-0/s/819529963963/scratchpad/r3k/rederive/`
(section 13).

Status words. PROVED: complete argument in this note from the stated model. PROVED-MOD: complete except for
the named inherited hypothesis. READ: read in the code. RUN: executed. MEASURED: exact computation on
finitely many transcripts; evidence, used in no proof. INHERITED: taken from another note, not re-derived.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**Not proved / not done, first.**

1. Every probability below is in the **product experiment** of Proposition IND (pad selection, scales,
   positions and field challenges independent; section 2). Proposition IND itself (that the honest prover's
   public datum is within eps_coll of that experiment in the ideal-hash model) is INHERITED from
   `t100-indep.md`; I did not re-derive it and did not recount its constants (number of finalisations, 138
   field challenges instead of 135) for N = 2^16.
2. `data_words = 30,916` for the pinned Recovery circuit is INHERITED from the log of another agent
   (`models/hyb/scope/orchard_tests.log`: the repository's key generation with one debug line). I did not
   re-run the orchard key generation. What I verified in the code is the caller's profile and the fixture
   assertion `packed_words == 2^16`. The theorem is stated with the layout as its hypothesis, so a different
   data size changes only two integers (section 10.4).
3. Nothing is machine-checked. The matching tail is a float sum with explicit outward margins over tables
   computed at 50 decimal digits (section 9.3); it is not an exact rational sum.
4. (D3) is a nonzero polynomial because it is nonzero at sample points (50 of 50; that is a proof of
   "nonzero polynomial", but its degree bound 18 is a count by hand).
5. The model-against-prover comparison (section 11) covers the BEEP layer for 4 transcripts of this
   geometry; the direct replay of the executing prover covers 6 pad columns and one random pad vector of one
   transcript. It validates the row model; it proves nothing about probabilities.
6. Only level 0, only tier 1. Tier 2, A4, the implementation, the other pinned circuits (numbers for the
   three other N = 2^16 data sizes are a by-product of the same proof, section 10.4, not separately
   model-checked), N = 2^17 and the key-switch authorization circuit (N = 2^13): not treated here.

**Proved (PROVED-MOD Proposition IND).** Geometry G16 := `Policy::new(15,[6,8],18,3,30916,Some([14,10]))`
with `PAD_WORDS = 3072` (the code turns the first argument into packed_log = 16). In the product
experiment, for every position set of both trees:

    Pr[E_0] = Pr[some unopened level-0 row has d_x <= 1]  <=  28,769/(2^128 - 1) + 2^-184.1  <  2^-113.18
    Pr[some unopened level-0 row has d_x <= 2]            <=  28,769/(2^128 - 1) + 2^-166.2  <  2^-113.18

(exact value of the formula 2^-113.1878 in both cases). With the substitution of section 6.3 the constant
28,769 becomes 24,305 and both bounds are 2^-113.43. The same number holds for every criterion up to
d_x >= 8; d_x >= 9 gives 2^-112.28, d_x >= 10 gives 2^-96.1 (table in 10.3). For the real honest prover
add eps_coll of Proposition IND (inherited: <= 2^-217 for the stand-in).

The whole bound is the challenge event E_ch: two determinants, (A) of degree 7,502 and (B7) of degree
21,180. The matching, which is what fails at 2,048 pads, contributes 2^-184 (p_11) at 3,072 pads. The
E_D bound is not needed for the criteria d_x >= 1..5 at 3,072 pads (section 10.2, "simple form").

**Comparison with `hyb-scope.md`** (section 12): its transfer is confirmed. Same geometry, same 63 / 108
counts, same degrees 7,502 and 21,180, same Pr[E_D] and Q_1; its c_P is 28,770 (it counts (N) as 14, I get
13), its total 2^-113.19 is mine. Differences are in the matching sum (K_mix cap 108 there, 84 here; min(A,B)
in float64 there, bound A alone with outward rounding here: p_11 2^-184.14 against 2^-184.12, p_14 2^-238.58
against 2^-238.57), in the bias factor (1 + 2^-35 there, 1 + 2^-37.5 here), and one wrong figure in
`hybrid.md` (zero region "32,512 words" at 3,072 pads; it is 31,488). No discrepancy changes a conclusion.

---------------------------------------------------------------------------------------------------
## 1. Geometry, from the code

### 1.1 The Policy of the pinned Recovery circuit (READ)

* Caller: `crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs` l.44-50,
  `PROFILE = OpeningProfile { ladder: "beep-mask-pallas-compact:6-8~14-10", recursive_k: 3,
  query_grinding: 18, row_log: Some(16), final_log: 0 }`; l.74 compiles the pinned key with it.
* `crates/hinoki/src/proof/keygen.rs` l.148-187 (`opening_policy`): the ladder string parses to rates
  [6, 8] and slacks Some([14, 10]); the call is
  `Policy::new(shape.log_packed_len(), [6, 8], 18, 3, binary_masks.committed_words(), Some([14, 10]))`.
* `shape.log_packed_len()` = log - 7 with log = max(arity(bits), 20) (`keygen.rs` l.137-146, `pcs/mod.rs`
  l.67). For the pinned circuit the inherited log line gives log_packed_len = 15 and committed_words =
  30,916.
* `Policy::new` (`beep/mod.rs` l.89-90): packed_log = max(15, ceil_log2(30,916 + PAD_WORDS)). With
  PAD_WORDS = 2,048: 32,964 > 2^15, so 16. With PAD_WORDS = 3,072: 33,988, so 16. **N = 2^16 for both pad
  counts.**
* Fixture: `.../ironwood_join_split/tests/fixtures.rs` l.19 `RECOVERY_PACKED_WORDS = (1 << 23)/128 =
  65,536`, l.62 `assert_eq!(key.packed_words(), RECOVERY_PACKED_WORDS)`. READ.

So G16 is `Policy::new(15, [6,8], 18, 3, 30916, Some([14,10]))` = the same Policy as with first argument 16.

### 1.2 What the real code computes for G16 with PAD_WORDS = 3072 (RUN)

Scratch copy of the crate sources, constant patched by the harness' build script
(`HINOKI_X4_PAD_WORDS=3072`; check: the copied `compact_mask.rs` l.18 reads `PAD_WORDS: usize = 3072`),
`mode=x4-policy packed_log=15 data_words=30916`, i.e. the crate's own `Policy::new`, `security`,
`view_count`, `mask_layout` (`logs/../policy.log`):

    packed_log 16, words 65,536, final_lanes 128, final words 512, frame [d0, 12, 04, 76, 03, 38]
    start 34,620, first_block 34,560, zero words 31,488, mixed blocks 242
    level 0: lanes 16, rows 262,144, queries 38, list 5,736
    level 1: lanes  8, rows 131,072, queries 28, list 456
    header pins 2, DEEP points per fold [6, 6, 6, 5 | 5, 5, 5], level-1 pins 2, view_count 1,410 <= 3,072

`Policy::new` accepts (l.128-135: hidden pads per lane 3,072 - 24 = 3,048 >= ceil(30,916/128) = 242;
view_count 1,410 <= 3,072). `PAD_WORDS` occurs in `beep/mod.rs` l.90, 130, 132 and `compact_mask.rs`
only (grep over `crates/hinoki/src`).

Difference to the stand-in that matters: **fold 2 has 6 DEEP points** (stand-in: 5) and there are 38
level-0 queries (37). So 25 challenge slice vectors (24) and 63 slice vectors in all (61).

### 1.3 `Layout::visit` for G16 (READ `compact_mask.rs` l.44-96; checked on 4 real mixer lists)

Layout { words 65,536, active 30,916, final_lanes 128 }. start = 65,536 - 30,916 = 34,620 = 270 * 128 + 60;
first_block = 34,560 >= 3,072, so `visit` runs.

| region | coordinates | words a = j >> 4 | blocks k = j >> 7 | content (`mask`, l.83-96) |
|---|---|---|---|---|
| pads P | [0, 3,072) | [0, 192) | [0, 24) | `random_fields(3072)`: r_j |
| zero region | [3,072, 34,560) | [192, 2,160) | [24, 270) | 0 (31,488 coordinates, 246 blocks) |
| mixed M | [34,560, 65,536) | [2,160, 4,096) | [270, 512) | m[pos] = word + s(pos) r_{pi(pos)}; `word` = 0 on the 60 filler positions [34,560, 34,620), data elsewhere |

U := P u M, |U| = 3,072 + 30,976 = 34,048; U is a union of whole blocks K_U := [0,24) u [270,512) (266
blocks) and of whole words A_U := [0,192) u [2,160, 4,096).

Mixer, for each final lane lam in [0,128): candidate set C_lam := {pad in [0,3072): pad mod 128 != lam},
|C_lam| = 3,048 (each residue class has 24 pads). The positions of the lane are first_block + lam + 128 i,
i = 0..241 (242 of them: one per mixed block, in increasing order). Position i gets
`available[i + (u64 % (3048 - i))]` after a swap: a partial Fisher-Yates draw. In the ideal law (exact
uniform draws) the map i -> pad is a uniform injection of the 242 positions into C_lam, independently
across the 128 lanes; the restriction of a uniform injection to a subset of positions is a uniform
injection. Real law: each draw has probability at most (1/rem)(1 + rem/2^64); 30,976 draws with rem <=
3,048 give a likelihood ratio <= exp(30,976 * 3,048 / 2^64) = 1 + 2^-37.51 against the ideal law. Scale: the
first nonzero 16-byte output, uniform on F \ {0}, one per mixed position (filler positions included).

G := the linear part of pads -> message: (G r)[j] = r_j on P, s(pos) r_{pi(pos)} on M, 0 on the zero
region. Cluster of pad j := {j} u pi^-1(j). `extend_weights` (l.99-113): ext[start + i] = q[i],
ext[pad] += s(pos) q[pos - start] for pos >= start; in characteristic 2, <ext, G r> = 0 for all r.

MEASURED on 4 real mixer lists (`model.c`, line "mixer:"): 30,976 triples, all positions in [34,560, 65,536)
exactly once, pad mod 128 != pos mod 128, injective per final lane, scales nonzero.

### 1.4 Trees and folds

Message index j = 128 k + 16 l' + l (l < 16 level-0 lane, l' < 8 level-1 lane, k < 512 final word / block),
word a = 8k + l' < 4,096. Folds: m_{f+1}[i] = (1 + x_f) m_f[2i] + x_f m_f[2i+1] (`bind_low` l.742-747),
f = 0..6; folds 0..3 belong to level 0 (lanes_log 4), folds 4..6 to level 1 (lanes_log 3). m_4 has 4,096
entries (index a), m_7 has 512 (index k). eps_g := (1 + x_g, x_g); e0 := eps_0 (x) eps_1 (x) eps_2 (x) eps_3
in F^16 (bit g of l selects the entry of eps_g), e1 := eps_4 (x) eps_5 (x) eps_6 in F^8 (`equality_table`).
A functional u on m_f is the functional u[j >> f] eq_f(j mod 2^f) on m_0. x_0 = 0 is rejected (l.867).

Level-0 tree: code {message_log 16, lanes 16, inverse rate 2^6}: 2^18 rows; row p has lanes
sum_a m_0[16a + l] X_a(alpha_p), alpha_p = from_bits(p) (`evaluate_rows`, basis of log 12). 38 rows opened,
distinct (`BTreeSet`, l.715-721). n_un := 262,144 - 38 = 262,106 unopened rows.
Level-1 tree: code {12, 8, 2^8}: 2^17 rows; row q has lanes sum_k m_4[8k + l'] X_k(beta_q), basis of log 9;
28 rows opened, distinct.

Novel basis (`commitment.rs` `NovelBasis`): X_n = product over the set bits b of n of S_b, S_b the
normalised subspace polynomial of degree 2^b; deg X_n = n; X_{u+v} = X_u X_v for disjoint bit sets;
X_1(z) = z.

### 1.5 The verifier's linear view (READ `mod.rs` l.769-1005; row model validated in section 11)

Every field element the prover sends in the BEEP opening, as a functional of m = m_0:

| element | number | weight at (l, l', k), a = 8k + l' |
|---|---|---|
| header binding values, point z | 2 | z^l X_a(z^16) |
| DEEP pairs of fold 0, point z, b = 0/1 | 2 x 6 | [l mod 2 = b] z^(l >> 1) X_a(z^8) |
| DEEP pairs of fold f = 1, 2, 3, point z | 2 x (6, 6, 5) | eq_f(l mod 2^f) [bit_f(l) = b] X_{l >> (f+1)}(z) X_{2^(3-f) a}(z) |
| fold coefficients c0_f, c1_f, f = 0..6 | 14 | <even m_f, even w_f>, <even m_f + odd m_f, even w_f + odd w_f> |
| level-1 pin values, point z | 2 | e0(l) X_a(z) |
| opened level-0 rows, row p, lane l0 | 38 x 16 = 608 | [l = l0] X_a(alpha_p) |
| DEEP pairs of fold f = 4, 5, 6, point z | 2 x (5, 5, 5) | e0(l) eq'_{f-4}(l' mod 2^(f-4)) [bit_{f-4}(l') = b] X_{l' >> (f-3)}(z) X_{2^(6-f) k}(z) |
| final message, word k0 | 512 | e0(l) e1(l') [k = k0] |
| opened level-1 rows, row q, lane l'0 | 28 x 8 = 224 (7 on the wire, the eighth reconstructed, l.634-672) | e0(l) [l' = l'0] X_k(beta_q) |

2 + 46 + 14 + 2 + 608 + 30 + 512 + 224 = **1,438 rows** in the 8-lane form = `view_count` 1,410 + 28. The
1,424 rows other than the 14 fold coefficients are "nc". Everything else on the wire (18 nonces, the
level-1 root, siblings, salts) is not a linear function of m. Only the 14 coefficient rows depend on the
scales, on q and on any batching scalar; the nc rows depend on the DEEP / pin points, the fold challenges
and the positions only.

Weights (l.797-811, 873-896, 981-997): w_0 = gamma_0 ext_s(q) + d_1 pin_1 + d_2 pin_2 (gamma_0, d_1, d_2 :=
gamma[0..2] of l.801). After fold f: w <- bind_low(w, x_f), then w <- G_f w + sum_i gamma^(f)[1+i] (DEEP
weight vector of point i on m_{f+1}), G_f := gamma^(f)[0] of l.880. After fold 3 in addition w <- g' w +
(2 level-1 pin vectors) + (38 vectors basis.at(12, alpha_p)), g' := gamma[0] of l.983.

Field challenges of one opening, in transcript order: 2 header points, 3 scalars; per fold f: its DEEP
points, x_f, 1 + (number of points) scalars; after fold 3: 2 level-1 pin points and 41 scalars. Total
2 + 3 + (2 * 38 + 14) + 2 + 41 = 138 (RUN: the replayed challenge log has 138 entries).

---------------------------------------------------------------------------------------------------
## 2. Model, definitions, the events

F = GF(2^128), rho := 1/(2^128 - 1).

**Product experiment (the conclusion of Proposition IND; INHERITED).** (i) pi has the law of
`Layout::visit` (within the factor 1 + 2^-37 of the ideal law of 1.3) and is independent of everything
else; (ii) the 30,976 scales are independent, uniform on F \ {0}, independent of everything else; (iii)
given the two position sets, the 138 field challenges are independent and uniform on F, except x_0 which
is uniform on F \ {0}. What the proof uses of (iii) is said at each use.

V := the 1,438 view rows; a := rank(V G); for an unopened level-0 row x with lanes R_x (16 functionals):
a'_x := rank[V G; R_x G], d_x := a'_x - a. E_0 := {some unopened level-0 row has d_x <= 1}.
rank_U := rank as functionals on F^U.

**Sources.** A source s of level L is a vector u_s on m_L that enters the weights with its own batching
scalar d_s: the 2 header pins (L = 0; u[16a + l] = z^l X_a(z^16)); the DEEP points of fold f (L = f + 1;
fold 0: u[8a + c] = z^c X_a(z^8) on m_1; f >= 1: `basis.at(15 - f, z)` on m_{f+1}); the level-1 pins and the
38 opened positions (L = 4). For every source, odd(u_s) = z_s even(u_s) at its own level (X_{2i+1} = X_1
X_{2i}, X_1(z) = z; interleaved vectors: consecutive powers of z).

**Chosen sources S\*** (13): the 2 header pins (level 0); the first two DEEP points of folds 0, 1, 2, 3
(levels 1, 2, 3, 4); the first three DEEP points of fold 4 (level 5). Their scalars: gamma[1], gamma[2] of
l.801; gamma[1], gamma[2] of l.880 at folds 0..3; gamma[1..3] of l.880 at fold 4.

O_s := <odd m_L, even u_s> (L = lvl(s)), a functional of m. T := span(nc) + span{O_s : s in S*};
T''_x := T + span(R_x). Both are free of the scales, of q and of every batching scalar.

**Challenge conditions** (all free of x, of pi, of the scales and of the 13 chosen scalars):

* (N) x_g not in {0, 1} for g = 0..6 (every entry of e0 and e1 is nonzero).
* (A) the 63 slice vectors (section 6) are linearly independent on the words a < 63.
* (B7) on K' := [0,24) u [270,354) (the first 108 blocks of K_U), the 7 block slices of section 7 are
  independent modulo S'.
* (C) for s in S* with point z: lvl 0: x_1 != (1 + x_1) z^2; lvl 1: x_2 != (1 + x_2) z^2; lvl 2:
  x_3 != (1 + x_3) X_2(z); lvl 3: x_4 != (1 + x_4) X_2(z); lvl 4: x_5 != (1 + x_5) X_2(z); lvl 5:
  D_s := x_6 + (1 + x_6) X_2(z) != 0. 13 conditions.
* (D2) for each level L = 0..4 with chosen points z, z': (z + z')(1 + z z') != 0.
* (D3) for the three chosen fold-4 points: det[ z_s D_s ; B_s D_s ; (1 + rho6_s) A_s ]_s != 0, with
  B_s := (1 + z_s)^2, A_s := z_s + x_5 (1 + x_5) B_s, rho6_s := X_2(z_s).
* G_5 != 0, g' != 0.

E_ch := the event that one of them fails.

---------------------------------------------------------------------------------------------------
## 3. Tensor form of the rows (READ / derived; validated entrywise, section 11)

Pair index of m_f for f <= 3: (16a + l) >> (f + 1) = 2^(3-f) a + (l >> (f+1)); for 4 <= f <= 6:
a >> (f - 3) = 2^(6-f) k + (l' >> (f-3)). With X_{u+v} = X_u X_v this gives the table of 1.5 and:

Stage 1 (lanes l; slice over the words a). (1, t) denotes a vector of F^2; X_1, X_2 are evaluated at the
point of the row.

| point | number | slice vector v(a) | lane space Lambda of its nc rows | lane vector mu_s of O_s (chosen sources) |
|---|---|---|---|---|
| header z | 2 | X_a(z^16) | F (1,z)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8) | (0,1)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8) [lvl 0] |
| fold-0 z | 6 | X_a(z^8) | F^2 (x)(1,z)(x)(1,z^2)(x)(1,z^4) | eps_0 (x)(0,1)(x)(1,z^2)(x)(1,z^4) [lvl 1] |
| fold-1 z | 6 | X_{4a}(z) | eps_0 (x) F^2 (x)(1,X_1)(x)(1,X_2) | eps_0 (x) eps_1 (x)(0,1)(x)(1,X_2) [lvl 2] |
| fold-2 z | 6 | X_{2a}(z) | eps_0 (x) eps_1 (x) F^2 (x)(1,X_1) | eps_0 (x) eps_1 (x) eps_2 (x)(0,1) [lvl 3] |
| fold-3 z | 5 | X_a(z) | eps_0 (x) eps_1 (x) eps_2 (x) F^2 (contains e0) | none at stage 1 |
| opened p | 38 | X_a(alpha_p) | F^16 | none |

25 challenge + 38 positional = **63 slice vectors** v_1..v_63. Every other nc row, and O_s for lvl(s) >= 4,
is e0 (x) (a functional of m_4) ("type 1"; final words: e0 (x) e1 (x) delta_k, "type 2").

Stage 2 (functionals of m_4: lanes l'; block slice over k):

| point | number | block slice b(k) | lane' vectors of the nc rows | lane' vector mu'_s of O_s |
|---|---|---|---|---|
| the 25 stage-1 points | 2, 6, 6, 6, 5 | X_{8k}(z^16); X_{8k}(z^8); X_{32k}(z); X_{16k}(z); X_{8k}(z) | v(8k + l') = (lane' factor)(l') b(k) with factor X_{l'}(z^16), X_{l'}(z^8), X_{4l'}(z), X_{2l'}(z), X_{l'}(z) | fold-3 points, chosen (lvl 4): (0,1)(x)(1,X_2)(x)(1,X_4) |
| level-1 pin z | 2 | X_{8k}(z) | F (1,X_1)(x)(1,X_2)(x)(1,X_4) | |
| fold-4 z | 5 | X_{4k}(z) | F^2 (x)(1,X_1)(x)(1,X_2) | chosen (lvl 5): eps_4 (x)(0,1)(x)(1,X_2) |
| fold-5 z, fold-6 z | 5, 5 | X_{2k}(z), X_k(z) | eps_4 (x) F^2 (x)(1,X_1); eps_4 (x) eps_5 (x) F^2 | not used |
| opened level-0 p; opened level-1 q | 38; 28 | X_{8k}(alpha_p); X_k(beta_q) | positional | |

25 + 2 + 15 = **42 challenge block slices**, 38 + 28 = **66 positional**: 108 block-slice vectors.

Derivation of the O_s column (the only part not in 1.5). O_s has weight u_s[i - 1] at the odd indices i of
m_L. L = 0: weight [l odd] z^(l-1) X_a(z^16). L = 1: index 8a + c of m_1, c = l >> 1 odd: z^(c-1) X_a(z^8),
times eps_0(l mod 2). L = 2, 3: index 2^(4-L) a + (l >> L) odd: X_{2^(4-L) a}(z) X_{(l >> L) - 1}(z), times
eq_L(l mod 2^L). L = 4: index a = 8k + l', l' odd: X_{8k}(z) X_{l' - 1}(z), times e0(l). L = 5: index
4k + (l' >> 1) odd: X_{4k}(z) X_{(l' >> 1) - 1}(z), times e0(l) eps_4(l' mod 2). These are the entries of
the table. MEASURED: definition against table on all 34,048 coordinates of U, 13 sources, 0 mismatches, 4
transcripts.

---------------------------------------------------------------------------------------------------
## 4. Three lemmas on rank loss (PROVED; no dependence on the geometry)

**Lemma P.** W a fixed k x k matrix over a field, m_1..m_k independent random field elements, each taking
any single value with probability <= r. Then Pr[corank(W + diag(m)) >= d] <= C(k, d) r^d for all d >= 0.

Proof. M_n := leading n x n block, p_n(d) := Pr[corank M_n >= d]. rank M_n >= rank M_{n-1}, so corank M_n <=
corank M_{n-1} + 1, and corank M_n >= d forces corank M_{n-1} >= d, or corank M_{n-1} = d - 1 and rank M_n =
rank M_{n-1}. Write M_n = [[M_{n-1}, b], [c^T, w + m_n]]. If rank M_n = rank M_{n-1} then b = M_{n-1} beta,
c^T = gamma^T M_{n-1}, and the Schur complement w + m_n - c^T beta (well defined) vanishes: one value of
m_n, which is independent of M_{n-1}. So p_n(d) <= p_{n-1}(d) + r p_{n-1}(d - 1), and Pascal's rule gives the
claim by induction on n. QED

**Lemma T.** X a vector space, R a subspace, u_1..u_k in X independent modulo R, m_1..m_k independent with
point probabilities <= r, rows v_i = w_i + m_i u_i with w_i a function of (m_1..m_{i-1}) and of quantities
independent of (m_i..m_k). Then Pr[rank(v_1..v_k mod R) <= k - d] <= C(k, d) r^d.

Proof. L: X/R -> F^k linear with L u_i = e_i. The matrix with rows L v_i is W + diag(m), where row i of W
depends on m_1..m_{i-1} only. At step n of the induction of Lemma P the block M_{n-1}, the column b (entries
of rows 1..n-1) and the row c^T, w (row n of W) depend on m_1..m_{n-1} only; condition on them. QED

**Theorem R+.** T'' a space of functionals on F^U not depending on the scales; pi fixed; Sigma a partial
transversal of the pad clusters (at most one coordinate per cluster); k := rank(T'' restricted to Sigma).
If the scales are independent and uniform on F \ {0}: Pr_s[rank(T'' G(s)) <= k - d] <= C(k, d) rho^d.

Proof. Phi a matrix whose rows span T''. Column j of Phi G(s) is Phi[:, j] + sum_{pos in pi^-1(j)} s(pos)
Phi[:, pos] (1.3): a function of the scales of cluster j only. Choose sigma_1..sigma_k in Sigma with
independent columns u_i = Phi[:, sigma_i], in distinct clusters j_1..j_k, and L with L u_i = e_i. Column j_i
is y_i + s(sigma_i) u_i if sigma_i is a mixed position (y_i a function of the other scales of the cluster),
and u_i + sum s(pos) Phi[:, pos] if sigma_i is the pad j_i. In the second case multiply the column by an
auxiliary mu_i uniform on F \ {0}: (mu_i, mu_i s) has the law of (mu_i, s') with s' uniform and
independent of mu_i, and the rank is unchanged. In both cases the column is y'_i + m_i u_i with
m_1..m_k independent, uniform on F \ {0}, independent of the y'. The k x k matrix (L y'_i + m_i e_i)_i has
rank <= rank(T'' G); condition on the y' and apply Lemma P with r = rho. QED

Own exhaustive check (`num/small.py`): Lemma P over F_2 (k <= 3 all W, k = 4 random), F_3, F_5, F_7, m
uniform on F^k and on (F \ {0})^k: 4,562 inequalities, 0 violations, 25 equalities; Lemma T with adaptive
random w_i: 1,360, 0 violations.

---------------------------------------------------------------------------------------------------
## 5. The coefficient rows

### 5.1 Upper bound (PROVED; all challenge values, all scales, all q, all gamma_0)

**a <= rank_U(nc) + 13.** Proof. L_f := <m_f, w_f>. Pair by pair in characteristic 2,
<bind m_f, bind w_f> = c0_f + x_f (L_f + (x_f + 1) c1_f) =: H_f (this is the claim update l.873). The weight
update gives L_{f+1} = G_f H_f + (a combination of nc rows): the batched DEEP values, each
(1 + x_f) even-row + x_f odd-row of its point (l.883), and after fold 3 (l.985-987) g' times the previous,
plus the pin values and the e0-combinations of the opened level-0 lanes. L_0 = gamma_0 <ext_s(q), m> +
(2 header rows). H_6 = <m_7, bind w_6> is a combination of final words. Hence c0_6 lies in span(nc, the
other 13 coefficient rows, ext_s(q)) with coefficient 1 on c0_6, for every value of every challenge.
ext_s(q) G = 0. So rank(V G) <= rank(nc G) + 13 <= rank_U(nc) + 13. QED

### 5.2 Identities (PROVED)

For a source s of level L, T := even(u_s), z := z_s: E := <even m_L, T>, O_s = <odd m_L, T>,
l_{L,s} := <m_L, u_s> = E + z O_s, kappa_{L,s} := <even m_L + odd m_L, even u_s + odd u_s> = (1 + z)(E + O_s).

* (I0) l_{L,s} in span(nc): the pin row itself; or (1 + x_{L-1}) even-row + x_{L-1} odd-row of its DEEP point;
  or sum_l e0(l) (opened lane l).
* (I2) kappa_{L,s} = B_s O_s + (1 + z) l_{L,s}, B_s = (1 + z)^2. (Substitute E = l + z O.)
* (I1) l_{L+1,s} := <bind m_L, bind u_s> = (1 + x + x z)((1 + x) E + x O_s) = A_s O_s + (1 + x + x z)(1 + x) l_{L,s},
  x = x_L, A_s = z + x (1 + x)(1 + z)^2. (Expansion: (1 + x + xz)((1 + x) z + x) = z + x + x^2 + x z^2 + x^2 z^2.)
* (I3) for L = 5: u_s^(6) := bind(u_s) = (1 + x_5 + x_5 z) T has odd(T) = rho6 even(T), rho6 = X_2(z). With
  E_6, O_6 the even / odd pairings of m_6 with even(T): l_{6,s} = (1 + x_5 + x_5 z)(E_6 + rho6 O_6),
  kappa_{6,s} = (1 + x_5 + x_5 z)(1 + rho6)(E_6 + O_6), and
  D_s (E_6 + O_6) + (E_6 + rho6 O_6) = (1 + rho6)((1 + x_6) E_6 + x_6 O_6) = (1 + rho6) <m_7, even T>,
  D_s = x_6 + (1 + x_6) rho6. So D_s kappa_{6,s} = (1 + rho6) l_{6,s} + (final words).

Hence modulo span(nc), as functionals of m in F^N: E_{L,s} = z_s O_s, kappa_{L,s} = B_s O_s; for L = 5 also
l_{6,s} = A_s O_s (A_s with x_5) and D_s kappa_{6,s} = (1 + rho6_s) A_s O_s.

Scalar identities checked over GF(2^128) at 50 random points with own arithmetic (`small.py`).

### 5.3 Structure and Proposition C (PROVED-MOD product experiment (iii))

w_L = sum over sources s' of level <= L of C_{s',L} u_{s'}^(L) + (the ext term, a multiple of gamma_0).
For lvl(s) = L: C_{s,L} = d_s, except L = 4 where C_{s,4} = d_s g' (the fold-3 batching l.880 precedes the
multiplication by gamma[0] of l.983-988); for lvl(s) = 5 also C_{s,6} = d_s G_5. Both rows of fold L are
linear in w_L. So, modulo span(nc), with s, s' the two chosen sources of a level L <= 4:

    (c0_L, c1_L)^T = K_L (c d_s O_s, c d_s' O_s')^T + (rest_L),    K_L = [[z_s, z_s'], [B_s, B_s']],  c = 1 (g' if L = 4),

and for the three chosen sources of level 5:

    (c0_5, c1_5, c1_6)^T = K_5 (d_s O_s)_s + (rest_5),    K_5 = columns (z_s, B_s, G_5 (1 + rho6_s) A_s / D_s).

rest_L collects the sources of lower levels, the non-chosen sources of all levels (including the level-6
sources in c1_6) and the ext terms: **it does not depend on the scalars d of the chosen sources of level
>= L**, and it is fixed once gamma_0, q, the scales, the points, the fold challenges and the non-chosen
scalars are fixed. det K_L = (z_s + z_s')(1 + z_s z_s') (condition (D2)). K_5 is invertible iff G_5 != 0,
D_s != 0 for the three s, and (D3) (multiply column s by D_s; A_s - z_s is a multiple of B_s, so row
(A_s D_s) can replace (z_s D_s)).

**Proposition C.** Assume (D2) for levels 0..4, (D3), D_s != 0 for the level-5 chosen sources, G_5 != 0,
g' != 0. Fix everything except the 13 scalars d_s, s in S*. For an unopened row x let
delta_d(x) := max(0, rank(T''_x G) - a'_x). Then Pr[delta_d(x) >= b] <= C(13, b) 2^(-128 b) for all b >= 0.

Proof. R := row space of (span(nc) + R_x) G; it contains nc G. Let I be a maximal subset of S* with
(O_s G)_{s in I} independent modulo R; |I| = rank(T''_x G) - dim R. Order I by level. By the display, with
K_L^-1 applied, the row space of (coef) G + R contains for each s in I a row
r_s = w_s + (c_s d_s) O_s G, c_s in {1, g'} nonzero, where w_s is a function of the d of chosen sources of
lower level and of fixed quantities (the identities hold modulo span(nc) as functionals of m, hence modulo
nc G after composition with G). The 13 scalars are independent and uniform on F (iii), so c_s d_s has
point probabilities 2^-128. Lemma T: rank((coef) G mod R) >= |I| - (loss with tail C(|I|, b) 2^(-128 b)),
and a'_x = dim R + rank((coef) G mod R). QED

No condition on gamma_0 or q. MEASURED by finite differences on the real coefficient rows (section 11).

---------------------------------------------------------------------------------------------------
## 6. The slice space D, condition (A), the event E_D

### 6.1 D and its dimension

D := span of the lane slices of the type-0 generators of T (table of section 3): D = span(v_1..v_63),
dim D <= 63 (25 challenge + 38 positional). The lanes of an unopened row x add ev_x := (X_a(alpha_x))_a.
"Untwisted" vectors: (X_a(zeta))_a with zeta = z^16 (header), z^8 (fold 0), z (fold 3), alpha_p: 2 + 6 + 5 +
38 = 51. "Twisted": X_{4a}(z) (6 fold-1 points), X_{2a}(z) (6 fold-2 points): 12.

**Lemma 4.4** (PROVED). S a proper subspace of E^n (E any field), b(z) = (p_1(z), .., p_n(z)) with
polynomials p_i in E[z] of pairwise distinct degrees. Then for every nonzero functional phi vanishing on S,
phi(b(z)) is a nonzero polynomial of degree <= max deg p_i. (Proof: phi(b(z)) = sum phi_i p_i(z); among the
i with phi_i != 0 the largest degree occurs once and does not cancel.)

### 6.2 (A) is a nonzero polynomial condition, for every position set (PROVED)

The 38 positional columns (X_a(alpha_p))_{a<63} are independent: on the rows a < 38 the matrix is
(alpha_p^i)_{i<38} times an invertible triangular matrix (deg X_a = a), and the alpha_p are distinct. Add
the 25 challenge columns one at a time over the field generated by the earlier points: the entries
X_{2^c a}(z^e), a < 63, have pairwise distinct degrees e 2^c a, and the span so far has dimension <= 62 <
63; Lemma 4.4. So Delta_A := the 63 x 63 determinant is a nonzero polynomial in the 25 points, of degree at
most 62 (2 * 16 + 6 * 8 + 6 * 4 + 6 * 2 + 5) = 62 * 121 = **7,502**. Under (iii) (the 25 points uniform and
independent given the positions): Pr[not (A)] <= 7,502/2^128.

### 6.3 Substitution (PROVED; optional)

z -> z^16 and z -> z^8 are bijections of F (powers of Frobenius), so zeta = z^16 and z^8 are uniform and
independent as well, and (A) is a condition on them. In these variables the header and fold-0 columns have
degree <= 62: degree of Delta_A <= 62 (2 + 6 + 24 + 12 + 5) = 62 * 49 = **3,038**.

### 6.4 E_D (PROVED-MOD (iii); needed only for the refined form of 10.2)

A0 := the words [0, 64). E_D(x) := {ev_x restricted to A0 lies in span(v_i restricted to A0)}; E_D := the
union over the unopened x. If the 52 untwisted values (13 challenge values, 38 alpha_p, alpha_x) are
pairwise distinct, the 52 untwisted vectors are independent on a < 64; adding the 12 twisted columns with
Lemma 4.4 (degrees 4a resp. 2a, a < 64; span so far <= 63 < 64) gives a nonzero 64 x 64 determinant of
degree <= 63 (6 * 4 + 6 * 2) = 2,268 in the twisted points, which stay uniform given the untwisted ones.
The 13 untwisted challenge values are uniform; one of them equals one of the 2^18 row points with
probability <= 13 * 2^18/2^128, two coincide with probability <= 78/2^128. So

    Pr[E_D] <= (262,106 * 2,268 + 13 * 2^18 + 78)/2^128 = 2^-98.8448.

---------------------------------------------------------------------------------------------------
## 7. Lemma 5.1: rank_U(nc + O) = rank_U(nc) + 13 (PROVED, under (A), (B7), (C))

**(B7).** K' := [0,24) u [270,354): 108 blocks of K_U, largest index 353. The 7 block slices: X_{16k}(z)
for the 2 chosen fold-2 points, X_{8k}(z) for the 2 chosen fold-3 points, X_{4k}(z) for the 3 chosen fold-4
points. S' := span of the other 42 - 7 = 35 challenge block slices and the 66 positional ones, restricted
to K'; dim S' <= 101. (B7): the 7 are independent modulo S' on K'.

(B7) is a nonzero polynomial condition in the 7 points **for every value of all other points and every
position set**: add the 7 rows one at a time to S' with Lemma 4.4 over the field generated by the earlier
ones (entries X_{2^c k}(z), k in K', pairwise distinct degrees 2^c k; span so far of dimension <= 101 + 6 =
107 < 108 = |K'|). Some (dim S' + 7)-minor of [basis of S'; 7 rows] is then a nonzero polynomial; point j
occurs in one row; degree <= 353 (2 * 16 + 2 * 8 + 3 * 4) = 353 * 60 = **21,180**. Under (iii), conditionally
on the positions and the other points: Pr[not (B7)] <= 21,180/2^128.

Why 353 and not less: K_U has only 24 blocks below 270; 108 columns are needed (101 + 7), so at least 84
come from the mixed region, which starts at block 270. This is the one place where the zero region costs.

**Lemma 5.1.** Under (A), (B7), (C) the 13 functionals O_s, s in S*, are linearly independent modulo
span(nc) on F^U.

Proof. Let sum_{s in S*} c_s O_s + nu = 0 on F^U, nu in span(nc).

Stage 1. Restrict to [16] x A_U and group by slice vector (table of section 3):

    sum_p lam_p (x) ev_p + sum_i tau_i (x) v_i + e0 (x) g = 0   on [16] x A_U,

lam_p in F^16; i runs over the 25 challenge points, tau_i = lam_i + c_s mu_s with lam_i in Lambda_i and the
term c_s mu_s present iff point i carries a chosen source of level 0..3; g a vector over A_U collecting the
type-1/2 part of nu and sum_{lvl(s) >= 4} c_s O_s. By (A) the 63 vectors ev_p, v_i are independent on
[0,63), a subset of A_U. Extend them to a basis of F^(A_U), expand g, compare F^16-valued coefficients:
lam_p = t_p e0, tau_i = t_i e0 for scalars, and

    (7.1)  g = sum_p t_p ev_p + sum_i t_i v_i   on A_U.

- lvl 0 (header z): tau_i = (lam (1,z) + c_s (0,1)) (x) (1,z^2)(x)(1,z^4)(x)(1,z^8). If t_i != 0, comparison
  with e0 = eps_0 (x) eps_1 (x) eps_2 (x) eps_3 forces eps_1 proportional to (1, z^2), i.e. x_1 = (1 + x_1) z^2,
  excluded by (C). So t_i = 0, lam (1,z) + c_s (0,1) = 0, c_s = 0.
- lvl 1 (fold-0 z): tau_i = (y (x) (1,z) + c_s eps_0 (x) (0,1)) (x) (1,z^2)(x)(1,z^4), y in F^2. t_i != 0 forces
  eps_2 proportional to (1, z^2): excluded. Then y (x) (1,z) = c_s eps_0 (x) (0,1) gives c_s = 0.
- lvl 2 (fold-1 z): tau_i = eps_0 (x) (y (x) (1,X_1) + c_s eps_1 (x) (0,1)) (x) (1,X_2). t_i != 0 forces eps_3
  proportional to (1, X_2(z)): excluded. Then c_s = 0.
- lvl 3 (fold-2 z): keep tau_i = lam_i + c_s mu_s = t_i e0.

Stage 2. (7.1) is an identity between functionals of m_4 on [8] x K_U. Restrict to K' and reduce modulo
F^8 (x) S'. Every positional term and every challenge block slice other than the 7 disappears:

    sum_{j in the 7} tau'_j (x) b_j + e1 (x) h = 0   in F^8 (x) (F^K' / S'),

h from the final words. By (B7) the 7 b_j are independent in F^K'/S'; expanding h gives tau'_j in F e1.
- chosen fold-2 point (lvl 3): tau' = t_i (1,X_2)(x)(1,X_4)(x)(1,X_8) (the lane' factor X_{2l'}(z)). A nonzero
  multiple of e1 = eps_4 (x) eps_5 (x) eps_6 forces eps_4 proportional to (1, X_2(z)): excluded by (C). So
  t_i = 0 and lam_i + c_s mu_s = 0 with lam_i in eps_0 (x) eps_1 (x) F^2 (x) (1,X_1), mu_s = eps_0 (x) eps_1 (x)
  eps_2 (x) (0,1): c_s = 0.
- chosen fold-3 point (lvl 4): tau' = (t (1,X_1) + c_s (0,1)) (x) (1,X_2)(x)(1,X_4) (t from stage 1; no
  level-1 nc row has this point). Nonzero multiple of e1 forces eps_5 proportional to (1, X_2(z)): excluded.
  So t = c_s = 0.
- chosen fold-4 point (lvl 5): tau' = (y (x) (1,X_1) + c_s eps_4 (x) (0,1)) (x) (1,X_2). Nonzero multiple of
  e1 forces eps_6 proportional to (1, X_2(z)), i.e. D_s = 0: excluded. So c_s = 0.
All 13 c_s vanish. QED

Each use of (C) is exactly one of its 13 conditions. The positions enter through (A) and through S' only.

---------------------------------------------------------------------------------------------------
## 8. Fold-through, the coordinate set Sigma*, the lane lemma

D1 := span of the 108 block-slice vectors of section 3, restricted to K_U. It contains the block slices
k -> u(8k + l') of every u in D (each v_i(8k + l') is a lane' factor times its block slice) and the block
slices of all type-1 generators of T (the O_s of level 4, 5 have the block slices of their own points).
dim D1 <= 108.

**Theorem F** (PROVED; for every position set, no property of pi). Assume (N). Let Sigma* be a set of
U-coordinates with (a) a word set A0, all 16 lanes of each of its words in Sigma*, such that no nonzero
element of D vanishes on A0; (b) a block set K1 with every word of K1 covered (some lane in Sigma*) and
D1 -> F^K1 injective; (c) every block of K_U has a covered word. Then every f in T vanishing on Sigma*
vanishes on U: rank(T restricted to Sigma*) = rank_U(T).

Proof. f = f0 + e0 (x) g1, f0 a combination of type-0 generators (lane slices in D). d_l := e0[0] f(.,l) -
e0[l] f(.,0) = e0[0] f0(.,l) - e0[l] f0(.,0) lies in D and vanishes on A0, so d_l = 0: f0(.,l) = e0[l] u,
u := f0(.,0)/e0[0] in D ((N): e0[0] != 0). So f = e0 (x) g, g = u + g1, a functional of m_4. A covered word
a has e0[l] g(a) = 0 for some l, so g(a) = 0. g = g' + e1 (x) h with the block slices of g' in D1.
d'_l' := e1[0] g(.,l') - e1[l'] g(.,0) lies in D1 and vanishes on K1: d' = 0 on K_U, g = e1 (x) t on K_U,
and (c) gives t = 0 on K_U. QED

**The set Sigma\* for G16.** Reserve: A0 = words [0,64) = the pads [0,1024), all in Sigma*. (a) holds under
(A) (D is spanned by 63 vectors independent on [0,63)). K1: the 28 vectors (X_k(beta_q))_{k<24} at 28
distinct points have rank 24, so the 24 pad-block columns of D1 are independent and extend to a column
basis K1 = [0,24) u K_mix with |K_mix| = dim D1 - 24 <= **84** mixed blocks; D1 -> F^K1 is injective. K1
depends on positions and challenges, not on pi, the scales or x. Left vertices: the 128 pad words
a in [64,192); the 8 words of each K_mix block; one vertex per mixed block outside K_mix. Sigma* := the
1,024 reserve pads plus one coordinate for each left vertex (the matched coordinate of section 9 if there
is one, any coordinate of the vertex otherwise). (b), (c) hold by construction (blocks [0,8) are covered
by A0).

**Lemma 5.2 (lane lemma).** Assume (N), (A). x an unopened level-0 row,
Lam_x := {lambda in F^16 : (lambda . R_x) restricted to Sigma* lies in T restricted to Sigma*}. Then
(i) outside E_D(x): Lam_x is contained in F e0; (ii) always: dim Lam_x <= 4.
Consequently rank(T''_x restricted to Sigma*) = rank_U(T) + 16 - dim Lam_x.

Proof. Let lambda . R_x - tau vanish on Sigma*, tau in T. On the words of A0: tau = sum_i lam_i (x) v_i +
e0 (x) g with lam_i in Lambda_i^T := (lane space of the nc rows of v_i) + (F mu_s if point i carries a
chosen source of level <= 3); lane l of x has slice ev_x in lane l only. eta: F^16 -> F^15,
eta(mu)_l := e0[0] mu_l + e0[l] mu_0, ker eta = F e0 by (N). Applying eta lane-wise kills e0 (x) g:

    eta(lambda) (x) ev_x = sum_i eta(lam_i) (x) v_i   on A0.

(i) ev_x not in span(v_i) on A0: eta(lambda) = 0. (ii) Otherwise ev_x = sum c_i v_i on A0 with unique c
((A)), and c_i eta(lambda) = eta(lam_i) for all i. The 39 vectors ev_p, ev_x at distinct points are
independent on 64 words, so some challenge index i has c_i != 0; then lambda lies in Lambda_i^T + F e0, of
dimension <= (1 + 1) + 1 (header), (2 + 1) + 1 (folds 0, 1, 2), 2 (fold 3; contains e0). The last
sentence: Theorem F for T, and the 16 lanes modulo T on Sigma*. QED

---------------------------------------------------------------------------------------------------
## 9. The matching lemma

### 9.1 Why matching deficiency bounds rank loss (PROVED)

Graph M(pi, K1): left vertices as in section 8; right: the 2,048 spendable pads [1024, 3072). A pad word
is joined to its own 16 pads; a word of a K_mix block to pi(j) for each of its 16 coordinates j with
pi(j) >= 1024; a block vertex likewise for its 128 coordinates. A matching selects for each matched left
vertex one coordinate, in pairwise distinct clusters, none of them a reserve cluster (a mixed coordinate
with pi(j) < 1024 is not an edge). Sigma := Sigma* minus the coordinates of the t(pi, K1) unmatched left
vertices is therefore a partial transversal, and rank(T''_x restricted to Sigma) >= rank(T''_x restricted
to Sigma*) - t(pi, K1). t(pi) := max over all K_mix with <= 84 blocks of the deficiency of a maximum
matching (a function of pi alone).

### 9.2 The union bound (PROVED; ideal law of pi)

Deficiency >= t iff some left set S has |N(S)| <= |S| - t. For an inclusion-minimal such S: |N(S)| =
|S| - t (else remove any vertex), and every vertex of N(S) has >= 2 neighbours in S (else remove its only
neighbour). (Brute force on 4,000 random small graphs: `small.py`.) Let S have i pad words, j word vertices
(set J), h block vertices (set H), T := N(S), tau := |T| = i + j + h - t. Then: T contains the 16 i own pads
of the pad words (tau >= 16 i); all E := 16 j + 128 h mixed coordinates of S land in the reserve or in T;
counting adjacencies, at least 2 tau - 16 i of them land in T (so 2 tau - 16 i <= E). The coordinates of S
in one final lane are at most 242, they receive a uniform injection into the 3,048 candidates of the lane,
independently across lanes; a lane has 1,024 - 8 = 1,016 reserved candidates. For s <= n,
prod_{c<m} (s - c)/(n - c) <= (s/n)^m. So for fixed (S, T)

    Pr[all mixed coordinates of S land in reserve or T]  <=  A := min(1, ((1,016 + tau)/3,048)^E).

Union over all (S, T) that can occur in M(pi, K1) for some K_mix: the blocks holding J belong to K_mix
(j <= 8 * 84 = 672) and H avoids them (h <= 242 - ceil(j/8)); T is the 16 i own pads plus tau - 16 i of
the other 2,048 - 16 i spendable pads:

    p_t := sum over 0 <= i <= 128, 0 <= j <= 672, 0 <= h <= 242 - ceil(j/8), (i,j,h) != 0,
                    16 i <= tau <= 2,048, 2 tau - 16 i <= E
           of  C(128, i) C(1,936, j) C(242 - ceil(j/8), h) C(2,048 - 16 i, tau - 16 i) A.

Pr_ideal[t(pi) >= t] <= p_t, with no independence between pi and anything else (the union is over all
K_mix). Only bound A is used; the sharper bound B of `row-condition.md` is not needed here.

### 9.3 Numbers (`num/match.py`, `num/match_3072_B242.log`)

Tables of log2 n and log2 n! from `decimal` at 50 digits (correctly rounded ln), converted to floats with
outward margin 1e-9 and spot-checked against exact integer factorials; every term's log2 is an upper bound
plus 1e-7; the sum is taken relative to the largest term, multiplied by 1 + 1e-9, and terms below 2^-1000
of the largest are added as count * 2^-1000. About 3.7 * 10^6 terms per t.

    t            1        2        3        4        5        6         7         8
    log2 p_t <= -14.3725 -29.8356 -45.8736 -62.3229 -79.0928 -96.1251 -113.3799 -130.8275
    t            9         10        11        12        13        14        15        16
    log2 p_t <= -148.4454 -166.2157 -184.1242 -202.1587 -220.3094 -238.5676 -256.9260 -275.3783

The largest term is always "t dead words" (i = h = 0, T empty, j = t): C(1,936, t) (1,016/3,048)^(16 t) =
C(1,936, t) 3^(-16 t), exact rationals 2^-14.4405 (t = 1), 2^-184.1375 (t = 11), 2^-238.5787 (t = 14); it is
95% to 99% of p_t. A dead word is a mixed word whose 16 pads all fall in the reserve: probability about
3^-16 = 2^-25.4 per word here, against (985/2,032)^16 = 2^-16.7 at 2,048 pads with the 992-pad reserve.
Sanity check of the script on the stand-in parameters (reserve 992, 985 per lane, 236 blocks, cap 92,
bound A only): p_14 <= 2^-115.87, consistent with the published 2^-117.78 obtained with min(A, B).

---------------------------------------------------------------------------------------------------
## 10. Composition

### 10.1 Deterministic chain (PROVED)

**Proposition.** G16. For every position set, every pi, all scales, every q and gamma_0, and all challenge
values outside E_ch, every unopened level-0 row x satisfies

    d_x >= 16 - dim Lam_x - t(pi) - delta_s(x) - delta_d(x),

delta_s(x) := max(0, rank(T''_x restricted to Sigma) - rank(T''_x G)), delta_d(x) as in Proposition C,
dim Lam_x <= 4, and dim Lam_x <= 1 outside E_D(x).

Proof.
    a    <= rank_U(nc) + 13                                                      (5.1)
    a'_x >= rank(T''_x G) - delta_d(x)                                           (definition)
         >= rank(T''_x restricted to Sigma) - delta_s(x) - delta_d(x)            (definition)
         >= rank(T''_x restricted to Sigma*) - t - delta_s - delta_d             (9.1)
         =  rank_U(T) + 16 - dim Lam_x - t - delta_s - delta_d                   (Theorem F, Lemma 5.2; (N), (A))
         =  rank_U(nc) + 13 + 16 - dim Lam_x - t - delta_s - delta_d             (Lemma 5.1; (A), (B7), (C)).
Subtract. QED

### 10.2 Probabilities (PROVED-MOD product experiment)

* Pr[E_ch] <= c_P rho, c_P = 13 + 7,502 + 21,180 + 39 + 15 + 18 + 1 + 1 = **28,769**:
  (N): x_0 uniform on F \ {0}, so Pr[x_0 = 1] = rho; x_1..x_6: 2/2^128 each; 13 in all.
  (A) 7,502 (6.2). (B7) 21,180, conditionally on the other points (section 7). (C): 13 nonzero polynomials
  of degree 3 in one point and one of x_1..x_6: 39. (D2): 5 of degree 3: 15. (D3): entries of degree 4, 5, 6
  (z D: 1 + 3; B D: 2 + 3; (1 + rho6) A: 2 + 4), so degree <= 15 <= 18; nonzero polynomial (nonzero at 50 of 50
  random points, `small.py`; nonzero at the fold-4 points of the 4 real transcripts). G_5, g': 1 each.
  With 6.3: c_P = 24,305.
* delta_s: T''_x is scale-free and Sigma is a function of (pi, positions, challenges). Theorem R+ with
  k = rank(T''_x restricted to Sigma) <= 1,424 + 13 + 16 = 1,453: Pr[delta_s(x) >= a | pi, positions,
  challenges] <= C(1,453, a) rho^a.
* delta_d: Proposition C, given everything but the 13 scalars, on the complement of E_ch (E_ch does not
  involve the 13 scalars).
* Jointly, for every x, given (pi, positions, all challenges except the 13 scalars) outside E_ch:
  Pr[delta_s + delta_d >= j] <= sum_{a+b=j} C(1,453, a) C(13, b) rho^j = C(1,466, j) rho^j. Union over the
  262,106 rows: Q_j := 262,106 C(1,466, j) rho^j (Q_0 := 1; Q_1 = 2^-99.483, Q_2 = 2^-217.966).
* t(pi) is a function of pi, independent of (positions, challenges, scales): Pr[t >= t0] <= (1 + 2^-37) p_{t0}.
* E_D is a function of (positions, points).

**Theorem (G16, 3,072 pads; PROVED-MOD Proposition IND).** For the criterion d_x >= Dc (bad event: some
unopened level-0 row has d_x <= Dc - 1), in the product experiment, for every position set:

simple form (no E_D; uses dim Lam_x <= 4 only), thE := 13 - Dc:

    Pr[bad] <= c_P rho + (1 + 2^-37) sum_{j=0..thE} p_{thE - j} Q_j ;

refined form, th := 16 - Dc:

    Pr[bad] <= c_P rho + (1 + 2^-37) ( sum_{j=0..th} p_{th-j} Q_j + Pr[E_D] p_thE + sum_{j=1..thE} p_{thE-j} Q_j ),

with p_0 := 1.

Proof. Outside E_ch a bad row has t + delta_s(x) + delta_d(x) >= 12 - Dc + 1 = thE (always), and >= th
outside E_D(x). {exists x: t + delta(x) >= n} is contained in the union over j = 0..n of {t >= n - j} n
{exists x: delta(x) >= j}; the first event is pi-measurable and the bound Q_j holds conditionally on pi, so
each term is at most (1 + 2^-37) p_{n-j} Q_j. Refined: rows outside E_D(x) with n = th; rows in E_D(x) with
n = thE, where the term j = 0 is {E_D} n {t >= thE}, of probability Pr[E_D] (1 + 2^-37) p_thE by independence
of pi and (positions, points). QED

### 10.3 Numbers (`num/totals.py`, exact rationals; `num/totals.log`)

c_P rho = 28,769/(2^128 - 1) = 2^-113.1878. Pr[E_D] <= 2^-98.8448.

| criterion | bound (log2) | simple form: matching part | refined form: matching part; Pr[E_D] p_thE | with 6.3 (c_P = 24,305) |
|---|---|---|---|---|
| d_x >= 1 | -113.188 | -202.16 | -256.93; -301.0 | -113.431 |
| **d_x >= 2** (E_0) | **-113.188** | p_11: -184.12 | p_14: -238.57; -283.0 | -113.431 |
| **d_x >= 3** | **-113.188** | p_10: -166.21 | p_13: -220.31; -265.1 | -113.431 |
| d_x >= 4 | -113.188 | -148.45 | -202.16; -247.3 | -113.431 |
| d_x >= 5 | -113.188 | -130.83 | -184.12; -229.7 | -113.431 |
| d_x >= 6 | -113.188 | -113.38 (total -112.28) | -166.21; -212.2 | -113.431 |
| d_x >= 7 | -113.188 | -96.12 | -148.45; -195.0 | -113.431 |
| d_x >= 8 | -113.188 | -79.09 | p_8: -130.83; -177.9 | -113.431 |
| d_x >= 9 | -112.281 | | p_7: -113.38; -161.2 | -112.405 |
| d_x >= 10 | -96.125 | | p_6: -96.12 | -96.125 |
| d_x >= 11 | -79.093 | | p_5: -79.09 | -79.093 |
| d_x >= 12 | -62.322 | | p_4: -62.32 | -62.322 |

Column 2 is the better of the two forms. For d_x >= 2 and d_x >= 3 the simple form already gives the full
number, so **the E_D bound, the reserve word 64 and case (i) of the lane lemma are not needed** for the
user's criterion at 3,072 pads; they are needed from d_x >= 6 on.

Reading: the slack that was thin at 2,048 pads (each unit of rank cost 9 to 10 bits of matching tail, and
d_x >= 4 missed 2^-100) is real at 3,072 pads: each unit costs 17 to 18 bits and the criterion can be raised
to d_x >= 8 without changing the bound.

### 10.4 Dependence on the data size (same proof; by-product, not separately model-checked)

Within N = 2^16 and 3,072 pads every statement of sections 3-9 uses the data size only through
first_block: K_U = [0,24) u [kb, 512), kb := first_block/128, B := 512 - kb mixed blocks (needs
B >= 84), K' = [0,24) u [kb, kb + 84), degree of (B7) = 60 (kb + 83), and the matching sum with B in place
of 242. All sample counts are functions of (packed_log, rates, slacks) only. With the data sizes of
`hyb-scope.md` (INHERITED, not checked by me):

| data words | kb, B | deg (B7) | c_P | p_11 (simple, d_x >= 2) | bound for d_x >= 2 and d_x >= 3 |
|---|---|---|---|---|---|
| 30,916 (pinned Recovery) | 270, 242 | 21,180 | 28,769 | 2^-184.12 | 2^-113.188 |
| 34,525 | 242, 270 | 19,500 | 27,089 | 2^-182.38 | 2^-113.275 |
| 51,931 | 106, 406 | 11,340 | 18,929 | 2^-175.89 | 2^-113.792 |
| 62,280 | 25, 487 | 6,480 | 14,069 | 2^-172.99 | 2^-114.220 |

N = 2^17 (fold samples [6,6,6,6,6,5,5], 1,024 final words) and N = 2^13 have other counts; not derived here.

---------------------------------------------------------------------------------------------------
## 11. Exact computations and comparison with the executing prover

All under `/tmp/claude-0/s/819529963963/scratchpad/r3k/rederive/`.

**Real prover at 3,072 pads.** `hinoki/` is a copy of `crates/hinoki/src` and of the harness
`formal/experiments/rank`; built with `HINOKI_X4_PAD_WORDS=3072 HINOKI_X4_REPLAY=1` (the build script copies
the crate sources verbatim and patches the one constant). `mode=x4-dump packed_log=15 data_words=30916`
runs the crate's `commit_salted`, `bind`, `prove`, `verify` and dumps the public datum, the matrix V G and
probe rows. 4 transcripts (seeds 7101, 7102 x 2, 7103): proofs of 49,6xx bytes, 1,438 functionals, 138
challenges, pad-rank 1,158, all 262,106 unopened level-0 rows d = 16, all 131,044 unopened level-1 rows
d = 7 (harness verdicts; `logs/dump_*.log`).

**Replay of the executing prover** (seed 7103, `logs/dump_7103_replay.log`): the crate's prover re-run with
the recorded sampled strings on iota(D) and on G e_j + iota(D) for 6 pad columns, and on one random pad
vector: view entries 1,438 x 6: 0 mismatches against the harness matrix; committed probe rows 52 x 16 x 6:
0; linearity on the random vector: 0; all 262,144 committed level-0 rows of `Oracle::rows` against the
harness encoder: 0 (the last line compares two code paths of the crate).

**Own model** `c/model.c`, `c/gf.h` (own GF(2^128) with a bit-serial self test, own novel basis, rows built
from the closed forms of sections 1.5 and 3, coefficient rows from the weight recursion of 1.5; it shares
no code with `mx.c`, `rk.c`, `kr.c` or `model.c` of earlier rounds; it reads the harness dump format).
Per transcript:

| check (4 real 3,072-pad transcripts: 7101, 7102 t0, 7102 t1, 7103-replay) | result on each |
|---|---|
| mixer list | 30,976 triples, injective per lane, pad mod 128 != lane, nonzero scales |
| 1,424 nc rows from the closed forms, composed with G, against the harness matrix (1,424 x 3,072 entries) | 0 mismatches |
| 14 coefficient rows from the weight recursion (actual gamma_0, q, scales) | 0 mismatches |
| lanes of 56 (52) unopened level-0 probe rows | 0 mismatches |
| 13 chosen O_s: definition against the table of section 3, all of U | 0 mismatches |
| rank_U(nc) | 1,145 (279 identities among the 1,424 rows) |
| finite differences d_s -> d_s + 1 for the 13 chosen scalars: rows of lower folds unchanged; (c0_L, c1_L) move by c (z_s, B_s) O_s modulo span_U(nc); c1_6 by G_5 (1 + rho6) A_s/D_s O_s (99 checks) | 0 failures |
| Lemma 5.1: rank_U(nc + O) - rank_U(nc) | 13 |
| (A): rank of the 63 slice vectors on a < 63 | 63 |
| D1: rank of the 108 block slices on K_U; pad blocks in the column basis; K_mix | 108; 24 of 24; 84 blocks (270..353; with the columns taken from the top, 428..511) |
| (B7) on K' = [0,24) u [270,354): rank S'; the 7 add | 101; 7 |
| matching M(pi, K1): left 958 = 128 + 672 + 158, right 2,048 | deficiency 0; no dead mixed word in the whole message |
| Theorem F: rank(T restricted to Sigma*) against rank_U(T), |Sigma*| = 1,982 | 1,158 = 1,158 |
| a = rank(V G); rank(nc G); bound rank_U(nc) + 13 | 1,158; 1,145; 1,158 (equal to the harness pad-rank) |
| probe rows (3, 3, 3, 2): dim Lam_x, a', d_x, rank(T''_x G), chain of 10.1 | 0; 1,174; 16; 1,174; holds with t = delta_s = delta_d = 0 |
| (N), (C) x 13, (D2) x 5, G_5, g', (D3) at the actual challenges | all hold |

Forced case (ii) of the lane lemma (seed 7101; one challenge value moved onto the point of the unopened row
x = 131,072; nc rows, coefficient rows and all ranks recomputed by the model; no prover transcript):

| modification | (A) | E_D(x) | dim Lam_x | a' - a = d_x | second probe (x = 255) |
|---|---|---|---|---|---|
| non-chosen fold-3 point = alpha_x | 63 | yes | 2 | 14 | 0, 16 |
| header point with z^16 = alpha_x | 63 | yes | 2 | 15 | 0, 16 |
| fold-0 point with z^8 = alpha_x | 63 | yes | 3 | 14 | 0, 16 |
| chosen fold-3 point = alpha_x | 63 | yes | 2 | 14 | 0, 16 |
| fold-0 point and fold-3 point both onto alpha_x | 62: (A) fails | yes | 4 | 12 | 0, 16 |

In the first four lines dim Lam_x <= 3 <= the bound of Lemma 5.2 (ii) for that kind of point and the chain
of 10.1 holds; in every line rank_U(nc + O) - rank_U(nc) = 13 and Theorem F's equality holds. The last line
is inside E_ch (two equal slice vectors), so the Proposition says nothing there; the row still has d_x = 12.
These lines show that dim Lam_x >= 2 does occur on E_D(x), i.e. that case (ii) is not vacuous.

**Small exact checks** `num/small.py` (`small.log`): Lemma P 4,562 inequalities, Lemma T 1,360, 0
violations; minimal Hall violators 7,177 cases, 0 failures; (I1), det K_L, the (D3) row operation at 50
random points of GF(2^128); (D3) nonzero at 50 of 50.

---------------------------------------------------------------------------------------------------
## 12. Comparison with `hyb-scope.md` (read after sections 1-11 were derived)

Agreement: N = 2^16, rows 262,144 / 131,072, queries 38 / 28, fold samples [6,6,6,5,5,5,5], first_block
34,560, 242 mixed blocks; nu = 63 slice vectors, A0 = [0,64), reserve 1,024, spendable 2,048; 108 block
slices; (A) 7,502; K' = [0,24) u [270,354), (B7) 21,180; E_D degree 2,268 per row, Pr[E_D] <= 2^-98.84;
k + 13 = 1,466, Q_1 = 2^-99.48; total 2^-113.19; measured ranks 1,145 / 13 / 1,158 and d_x = 16.

Discrepancies, all of them:

| # | `hyb-scope.md` / `hybrid.md` | here | effect |
|---|---|---|---|
| 1 | c_P = 28,770 with (N) counted 14 | 28,769: x_0 is never 0, so (N) costs rho + 12/2^128 <= 13 rho | none (2^-113.1877 against 2^-113.1878) |
| 2 | K_mix "at most del = 108 mixed blocks (no claim about the rank of D1 on the pad blocks)" | <= 84: the 28 level-1 points give rank 24 on the 24 pad blocks (section 8) | its union is over more sets; both tails are far below the challenge term |
| 3 | p_11 = 2^-184.14, p_14 = 2^-238.58 (`mbp.py`: min(A, B), float64, cap 108) | 2^-184.12, 2^-238.57 (bound A only, cap 84, outward rounding) | none. Mine are slightly larger because bound B is not used |
| 4 | bias factor 1 + 2^-35 "((1 + 2^-52)^(mixed positions))" | 1 + 2^-37.51 (exp(30,976 * 3,048/2^64)) | none |
| 5 | `hybrid.md` section 10 item 2: "(B7) with a zero region of 32,512 words" in the 3,072-pad item | the zero region at 3,072 pads is 31,488 words ([3,072, 34,560)); 32,512 is the 2,048-pad figure (`hyb-scope.md` l.202 uses it correctly for 2,048 pads) | none: the degree of (B7) depends on K' = [0,24) u [270,354), which `hyb-scope.md` 4.2 has right |
| 6 | formula always with the E_D term and thresholds 14 / 11 | at 3,072 pads the simple form (threshold 11, no E_D) gives the same number for d_x >= 1..5 | simplification: three fewer ingredients for the user's criterion |
| 7 | no number for d_x >= 3 at 3,072 pads | 2^-113.188 (same as d_x >= 2), unchanged up to d_x >= 8 | new |
| 8 | (A) in the variables z | also in zeta = z^16, z^8: 3,038, total 2^-113.43 | optional tightening (`hyb-inherit.md` 5.3 has it for the stand-in) |
| 9 | Policy written as N = 2^16 | the caller passes log_packed_len = 15; `Policy::new` raises it to 16 because 30,916 + PAD_WORDS > 2^15, for 2,048 and for 3,072 | none; `hyb-scope.md` l.19 says the same |
| 10 | the transfer rests on re-reading which lemmas depend on N | every lemma re-proved here for G16; row tables validated by an own model against 4 real 3,072-pad transcripts | this note is the independent verification that `hybrid.md` section 10 item 2 asks for, for the pinned Recovery circuit |

I found no error in the transfer for the pinned Recovery circuit.

---------------------------------------------------------------------------------------------------
## 13. Gaps

1. Proposition IND for N = 2^16 (138 challenges, the finalisation count, eps_coll): INHERITED, not
   re-derived. The theorem of 10.2 is a statement about the product experiment.
2. data_words = 30,916: INHERITED measurement (item 2 of section 0). The theorem's hypothesis is the layout
   (first_block 34,560); 10.4 shows how the number moves with it.
3. Paper proofs, one author (this note), written after reading `t100-lvl0.md`, `k0.md`,
   `row-condition.md`, `hall-specialize.md`, `hyb-inherit.md`. Independent of `hyb-scope.md` 4, not
   independent of the proof idea of Theorem L0+. Nothing machine-checked.
4. The matching tail: outward-rounded float sum (9.3). It enters at 2^-184 against 2^-113, so an error of 70
   bits in it would not change the result.
5. The degree of (D3) (15, counted 18) is a hand count; it enters as 18/2^128.
6. `PAD_WORDS = 3072` is hypothetical: the crate constant is 2,048. Prover, verifier, key digests and
   fixtures change with it; nothing of that was examined beyond `Policy::new` accepting the profile and the
   scratch prover producing verifying proofs.
7. N = 2^17 circuits and the key-switch authorization circuit: not treated. For N = 2^13 the chain cannot
   start as written: K' needs |K_U| >= dim D1 + (what is needed for (B7)).
8. Lower-bound side not studied: the true probability of E_0 is presumably far below 2^-113; the bound is
   two determinant degrees.

---------------------------------------------------------------------------------------------------
## 14. Files (`/tmp/claude-0/s/819529963963/scratchpad/r3k/rederive/`)

| file | content |
|---|---|
| `policy.log` | the crate's `Policy::new` at PAD_WORDS = 3072 for the pinned data sizes (x4-policy) |
| `hinoki/` , `target3072/` | scratch copy of the crate sources and harness; build with the patched constant |
| `dump/`, `dump_replay/`, `logs/dump_*.log` | 4 real 3,072-pad transcripts of G16; replay log |
| `c/gf.h`, `c/model.c`, `run_models.sh`, `logs/model_*.log` | own model and its runs (4 transcripts; 5 forced-collision variants of seed 7101) |
| `num/match.py`, `num/match_3072_B{242,270,406,487}.log`, `num/match_test2048.log` | matching tails |
| `num/totals.py`, `num/totals.log` | every number of section 10 in exact rationals |
| `num/small.py`, `num/small.log` | small exact checks |
