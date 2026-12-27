# hyb-inherit: what Theorem L0+ inherits, re-derived against the code

Scope: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, 2,048 pad words (the code as it
is), level-0 tree only (16 lanes, 2^17 rows, 37 opened). Task: re-derive, as an adversary and with own
computations, everything `t100-lvl0.md` Theorem L0+ rests on, then recompute the level-0 bound for the
criteria d_x >= 2, >= 3, >= 8 and replace the floating-point matching sums by a certificate.

I wrote none of the notes examined. Code read for this note, in full: `src/pcs/beep/compact_mask.rs`,
`src/pcs/beep/mod.rs`; `src/pcs/commitment.rs` l.1-330 (rows, `NovelBasis`); `src/binary_field.rs`
(`reduce`, `interpolate`, `equality_table`); `src/pcs/mod.rs` l.236-283, 330-400 (who receives the masked
message). No Rust, Lean, doc or repository file was changed. Everything of mine is under
`/tmp/claude-0/s/819529963963/scratchpad/hyb/inherit/` (section 9).

Status words: CORRECT (re-derived here, no change), CORRECT WITH REPAIR (the result holds; the statement
or its proof needed the correction named), WRONG (none found), plus PROVED / MEASURED / NOT DONE as usual.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**No inherited result is wrong. Theorem L0+ stands, with the number 2^-114.13, under the hypotheses
listed in 0.3. Two statements needed a repair of their text (not of any number), and one sentence of the
note is misleading about the slack.**

### 0.1 Item by item

| item | where | verdict | remark |
|---|---|---|---|
| row table and the two lane tables | `k0.md` 1, 4.3; `t100-lvl0.md` 1 | CORRECT | re-derived from `mod.rs`; all 1,150 nc rows and 29 O_s rows compared entrywise with (lane) x (slice) on 3 REAL proofs, 0 mismatches |
| view is complete (1,164 elements; nothing linear in the pads is omitted) | `row-condition.md` 2 | CORRECT | own row model reproduces all 1,164 disclosed field elements of 3 real proofs made by the crate's prover (section 2) |
| identities (I0)-(I3) | `k0.md` 4.1 | CORRECT | algebra redone; 136 identity rows per run reduce to 0 against nc on all of F^U, 20 runs |
| Theorem F (fold-through) | `hall-specialize.md` 2, `row-condition.md` 3 | CORRECT | proof redone; rank(T restricted to Sigma*) = rank_U(T) in 20 of 20 runs, including degenerate ones |
| Lemma L (transversal lower bound) | `row-condition.md` 3 | CORRECT | it is the case d = 1 of Theorem R+; not used by L0+ |
| lane lemma 4.1 | `row-condition.md` 4 | CORRECT | superseded by Lemma 5.2 in L0+ |
| Lemma 4.2 (coefficient rows cost at most 13) | `row-condition.md` 4 | CORRECT WITH REPAIR (already applied in `k0.md` 3 and `t100-lvl0.md` 4) | the hypothesis "all batching scalars nonzero" and the stated reason are wrong; the relation has coefficient 1 on c0_6 for every challenge value |
| matching lemma and its union bound | `row-condition.md` 6, `t100-lvl0.md` 7.2 | CORRECT WITH REPAIR (text) | the written union "over (i,j,h), over S, over T" must carry the constraint h <= 236 - ceil(j/8) (word vertices and block vertices live in different blocks). Without it the sum is 2^+1424, not 2^-5.8. The scripts have the constraint; the notes do not state it. Numbers confirmed (section 6) |
| E_D bound | `t100-lvl0.md` 2.1 | CORRECT | 2,074 per row; total 2^-99.9732 |
| Lemma P, Theorem R+, Lemma T | `t100-lvl0.md` 3 | CORRECT | proofs redone; own exhaustive check, 184,089 exact tests, 0 violations |
| Proposition C | `t100-lvl0.md` 4 | CORRECT | triangular structure verified by finite differences in each of the 13 scalars on the real row builder (29 rows per run, 20 runs, 0 failures) |
| Lemma 5.1 ((O) from (B7)) | `t100-lvl0.md` 5.2 | CORRECT | every case re-derived; rank_U(nc + O) - rank_U(nc) = 13 in every run inside the hypotheses |
| Lemma 5.2 (graded lane lemma) | `t100-lvl0.md` 5.2 | CORRECT | needs (A) in case (ii) (stated); the bounds 15 and 12 are attained or approached in forced runs |
| count 13,768 | `t100-lvl0.md` 6.2 | CORRECT | 14 + 7,140 + 6,540 + 39 + 15 + 18 + 1 + 1; can be lowered to 9,447 (section 5.3; my own tightening, not used in the headline) |
| Theorem L0+ (a), (b), (c) | `t100-lvl0.md` 6 | CORRECT | formula recomputed in exact rationals: 2^-114.131 |
| "13 units of slack" | `t100-lvl0.md` 0, 6.3; `target100.md` 10 item 1(e) | MISLEADING | it is slack in rank, not in probability: every unit costs 9 to 10 bits of the matching tail. At 2,048 pads the same proof gives 2^-108.18 for d >= 3 and 2^-98.71 for d >= 4, which misses 2^-100 (section 7) |

### 0.2 The number I stand behind (2,048 pads, level-0 tree, every position set)

    Pr[some unopened level-0 row has d_x <= 1]  <=  2^-114.13      (criterion d_x >= 2)
    Pr[some unopened level-0 row has d_x <= 2]  <=  2^-108.17      (criterion d_x >= 3)
    Pr[some unopened level-0 row has d_x <= 7]  <=  2^-61.92       (criterion d_x >= 8)

in the product experiment of Proposition IND; add eps_coll <= 2^-217 for the real honest prover. Exact
values of the formula: 2^-114.131, 2^-108.177, 2^-61.922. Full table for d >= 1..8 in section 7.

### 0.3 Hypotheses of that number, all of them

* (M), (A2), (A3-read) and Proposition IND of `target100.md` 1-2 (NOT re-derived here; another task):
  pad selection pi, scales, the 135 field challenges and the positions mutually independent; pi with the
  law of `Layout::visit` up to the factor 1 + 2^-37; scales uniform on F \ {0}; challenges uniform
  (x_0 uniform on F \ {0}). L0+ uses of it exactly: pi independent of (positions, challenges); scales
  independent of (pi, positions, challenges); the 13 batching scalars d_s of section 4 uniform and
  independent given everything else; the 37 DEEP points, 2 header points, 2 level-1 pin points and 7
  fold challenges uniform given the positions. No H-pos.
* The code facts of section 1 (READ here).
* Honest prover, stock path, one proof, this profile and data size (30,100 words; first_block = 2,560).
* Nothing is machine-checked. The matching tail is certified by outward-rounded arithmetic (section 6),
  not by a proof assistant.

---------------------------------------------------------------------------------------------------
## 1. Code facts, re-read

Layout (`compact_mask.rs` l.18, 47-52, 59-78, 83-96, 99-113). `PAD_WORDS = 2048`. start = 2^15 - 30,100 =
2,668; first_block = start - start % 128 = 2,560 (2,668 = 20 * 128 + 108); `visit` refuses
first_block < 2,048. Pads [0, 2048) (`random_fields(PAD_WORDS)`), zero region [2048, 2560), mixed region
[2560, 2^15): 236 blocks of 128; the 108 words [2560, 2668) are mixed with data word 0
(`pos.checked_sub(start)` is `None`). So U = [0,2048) u [2560, 2^15), 32,256 coordinates, whole words
(A_U = [0,128) u [160,2048)) and whole blocks (K_U = [0,16) u [20,256)). **The mixed region starts at
2,560, not 2,668**; every statement below uses 2,560, and the real proofs confirm it (zero-region words
all 0, 30,208 mixer triples all with pos >= 2,560).

Mixer: for each final lane (pos mod 128) the 236 positions get, in order, `available[i + (u64 %
remaining)]` among the 2,032 pads with pad % 128 != lane: a partial Fisher-Yates draw, i.e. a uniform
injection up to modulo bias (each draw has likelihood ratio <= 1 + remaining/2^64; 30,208 draws:
<= 1 + 2^-38.1). Scale: first nonzero 16-byte XOF output. `extend_weights`: ext[start + i] = q[i],
ext[pad] += scale * q[pos - start] for pos >= start; hence <ext, G r> = 0 for every pad vector r
(characteristic 2) and <ext, m> = <q, data>. Checked on the real proofs: ext o G has 0 nonzero entries,
<ext, m> = target.

Opening (`mod.rs` l.769-1005), in transcript order, every prover field element:

| element | number | functional of the message m (j = 128k + 16l' + l, a = 8k + l') |
|---|---|---|
| header binding values (l.276-283, 517-528) | 2 | z^l X_a(z^16) |
| fold f = 0..3: DEEP pairs (l.818-850) | 2(6+6+5+5) = 44 | fold 0: [l mod 2 = b] z^(l>>1) X_a(z^8); f >= 1: eq_f(l mod 2^f) [bit_f(l) = b] X_{l>>(f+1)}(z) X_{2^(3-f) a}(z) |
| fold f = 0..6: h(0) and quadratic coefficient (l.851-859) | 14 | <even m_f, even w_f>, <even m_f + odd m_f, even w_f + odd w_f> |
| level-1 pin values (l.915-923) | 2 | e0(l) X_a(z) |
| opened level-0 rows (l.938-947) | 37 * 16 | [l = l0] X_a(alpha_p), alpha_p = from_bits(p) |
| fold f = 4..6: DEEP pairs | 30 | e0(l) eq_{f-4}(l' mod 2^(f-4)) [bit_{f-4}(l') = b] X_{l'>>(f-3)}(z) X_{2^(6-f) k}(z) |
| final message (l.900-901) | 256 | e0(l) e1(l') [k = k0] |
| opened level-1 rows (l.634-672, 943) | 28 * 8 (7 on the wire, the eighth reconstructed) | e0(l) [l' = l'0] X_k(beta_q) |

2 + 44 + 14 + 2 + 592 + 30 + 256 + 224 = 1,164 = `view_count` 1,136 + 28. Everything else the verifier
receives is not a linear function of the message: 18 grinding nonces (functions of the transcript state),
the level-1 root, Merkle siblings of both trees, salts. The public claim `target` is <ext_s(q), m>, a
function of the data only. So the linear view used in all notes (1,150 "nc" rows + 14 coefficient rows)
omits nothing: final words, level-1 openings, header, DEEP values and sumcheck coefficients are all in
it. In the hybrid the level-1 siblings and salts are hashes of salted leaves and fresh XOF outputs; they
add no linear functional of the pads.

Who sees the pads (`pcs/mod.rs` l.248-283, 341-394, READ): `CommittedWitness::new` builds the data
(witness words + binary masks), `prepare_message` adds the 2,048 pads; the masked message and its oracle
are passed to exactly three places: `oracle.root()`, `policy.bind` (the 2 header values) and
`beep::prove`. `bitz::reduce`, `masked_binary_claim` and `ring_switch::reduce_masked` receive `witness`,
`padded` and `binary_masks` only. So every pre-BEEP message is a function of the data and the transcript
(the inherited fact (A3-read) of `target100.md`), as far as the argument lists show; the bodies of
`bitz` and `ring_switch` were not read.

Weights (l.797-811, 873-896, 981-997). w_0 = gamma[0] ext_s(q) + gamma[1] pin_1 + gamma[2] pin_2. After
fold f: w <- bind_low(w, x_f); w <- gamma^(f)[0] w + sum_i gamma^(f)[1+i] (DEEP row i on m_{f+1}). After
fold 3 also w <- g' w + (2 level-1 pin rows) + (37 rows basis.at(11, alpha_p)), g' = gamma[0] of l.983.
Claim update l.873: claim <- h(0) + x (claim + (x+1) c1), which is <bind m, bind w> expanded
(recomputed: (m0 + x(m0+m1))(w0 + x(w0+w1)) = m0 w0 + x(L + c1) + x^2 c1 pair by pair).

---------------------------------------------------------------------------------------------------
## 2. Own row model, validated against the executing prover (new)

`rsdump/` is a copy of the build scaffold of `formal/experiments/rank` (verbatim copies of the crate's
sources into OUT_DIR, one child module) with a dump module of mine: it runs the crate's own
`Layout::mask`, `commit_salted`, `bind`, `prove`, `verify`, replays the proof with the harness's `trace`
and writes the mixer triples, the masked message, q, the 135 challenges, both position sets and the
1,164 disclosed elements. `c/model.c` (own field arithmetic with PCLMUL, own novel basis, own row
builder written from `mod.rs`) rebuilds every functional from the challenges alone and compares
<row, m> with the proof.

    3 real proofs (42,256 / 42,768 / 41,776 bytes): 1,164 of 1,164 elements reproduced, 0 mismatches each.

This is the first comparison of an independently written row model with the running prover (the notes'
models `rk.c`, `k0alt.c`, `kr.c` were compared with each other only). It validates: the field and basis,
the fold order, the weight recursion including the level switch, ext_s(q), the coefficient rows at the
ACTUAL gamma_0 and q, the 8-lane form of the level-1 rows. All rank computations below use this builder;
the synthetic runs replace challenges, positions, scales and q by values of my choosing and keep the real
pad selection.

Tensor tables (`c/model_t.c`, `tensor.log`): each of the 1,150 nc rows and the O_s of all 29 sources of
levels 0..5 was compared entrywise, on all 32,768 coordinates, with (lane vector) (x) (slice) resp.
e0 (x) (lane' vector) (x) (block slice) as tabulated in `k0.md` 4.3: 1,179 rows per proof, 0 mismatches,
3 proofs. In particular (the facts Lemma 5.1, Lemma 5.2 and dim D1 <= 106 use):

| point | slice over words a | nc lane space | lane vector of O_s | block slice |
|---|---|---|---|---|
| header z (2) | X_a(z^16) | F (1,z)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8) | (0,1)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8) | X_{8k}(z^16) |
| fold 0 (6) | X_a(z^8) | F^2 (x)(1,z)(x)(1,z^2)(x)(1,z^4) | eps_0 (x)(0,1)(x)(1,z^2)(x)(1,z^4) | X_{8k}(z^8) |
| fold 1 (6) | X_{4a}(z) | eps_0 (x) F^2 (x)(1,X_1)(x)(1,X_2) | eps_0 (x) eps_1 (x)(0,1)(x)(1,X_2) | X_{32k}(z) |
| fold 2 (5) | X_{2a}(z) | eps_0 (x) eps_1 (x) F^2 (x)(1,X_1) | eps_0 (x) eps_1 (x) eps_2 (x)(0,1) | X_{16k}(z) |
| fold 3 (5) | X_a(z) | eps_0 (x) eps_1 (x) eps_2 (x) F^2 | type 1: e0 (x) ((0,1)(x)(1,X_2)(x)(1,X_4)) | X_{8k}(z) |
| level-1 pins (2) | type 1 | e0 (x) ((1,X_1)(x)(1,X_2)(x)(1,X_4)) | | X_{8k}(z) |
| fold 4 (5) | type 1 | e0 (x) (F^2 (x)(1,X_1)(x)(1,X_2)) | e0 (x) (eps_4 (x)(0,1)(x)(1,X_2)) | X_{4k}(z) |
| fold 5, 6 (5, 5) | type 1 | e0 (x) (eps_4 (x) F^2 (x)(1,X_1)), e0 (x) (eps_4 (x) eps_5 (x) F^2) | not used | X_{2k}(z), X_k(z) |
| opened level 0 (37) | X_a(alpha_p) | F^16 | | X_{8k}(alpha_p) |
| opened level 1 (28) | type 1 | e0 (x) F^8 | | X_k(beta_q) |

Counts: 24 challenge + 37 positional slice vectors = 61 (dim D(T) <= 61); block slices 24 + 2 + 15 = 41
challenge and 37 + 28 = 65 positional, so dim D1(T) <= 106 for T = nc + O (the O_s add no new slice).
MEASURED: rank of the 106 block slices on K_U = 106 in all runs with generic positions.

---------------------------------------------------------------------------------------------------
## 3. Theorem F, the lane lemmas, and the upper bound, re-derived

Types: 0 (arbitrary; lane slices in D), 1 (e0 (x) g, g a functional of m_4; block slices of g in D1),
2 (e0 (x) e1 (x) delta_k). D1 also contains the block slices k -> u(8k + l') of every u in D.

**Theorem F (CORRECT).** Assume (N): e0[l] != 0, e1[l'] != 0 for all l, l'. Sigma* a set of U-coordinates
with (a) a word set A0, all 16 lanes in Sigma*, D -> F^A0 injective; (b) a block set K1, every word of K1
covered, D1 -> F^K1 injective; (c) every block of K_U has a covered word. Then every f in span(T)
vanishing on Sigma* vanishes on U.
Proof (redone). f = f0 + e0 (x) g1 with f0 a combination of type-0 rows. d_l := e0[0] f(.,l) - e0[l] f(.,0)
= e0[0] f0(.,l) - e0[l] f0(.,0) lies in D and vanishes on A0, so d_l = 0 on A_U: f0(.,l) = e0[l] u with
u = f0(.,0)/e0[0] in D, and f = e0 (x) g on A_U with g = u + g1. A covered word a has g(a) = 0. Write
g = g' + e1 (x) h, g' with block slices in D1 (those of u included, by the definition of D1), h from the
final words. d'_l' := e1[0] g(.,l') - e1[l'] g(.,0) is in D1 and vanishes on K1, so it is 0: g = e1 (x) t
on K_U, and (c) gives t = 0. QED. No transversality, no genericity, no use of the pad selection.

Instance used by L0+: T = nc + O (the 13 functionals O_s of S*). Sigma* = all 16 lanes of the words
A0 = [0,62) (the pads [0,992)), one pad coordinate for each pad word 62..127, one coordinate for each
word of each K_mix block, one coordinate for each other mixed block. (a) holds under (A) (D(T) is
injective on a < 61). (b): the 28 vectors (X_k(beta_q))_{k<16} at 28 distinct points have rank 16, so the
16 pad-block columns of D1 are independent and extend to a column basis by at most 106 - 16 = 90 mixed
blocks (K_mix; 92 is what the matching bound allows). (c) by construction. MEASURED: rank(T restricted
to Sigma*) = rank_U(T) in 20 of 20 runs (1,126 = 1,126 in the generic ones; 1,085 = 1,085 with positions
0..36 / 0..27, three forced collisions and 4 dead words).

**Lemma 5.2 (CORRECT).** x unopened, Lam_x := {lambda in F^16 : lambda . lanes(x) restricted to Sigma* lies
in T restricted to Sigma*}. Under (N), (A): dim Lam_x <= 1 if ev_x restricted to A0 is outside
span(v_1..v_61) restricted to A0 (i.e. outside E_D(x)), and <= 4 always.
Proof (redone). eta: F^16 -> F^15, eta(mu)_l = e0[0] mu_l + e0[l] mu_0, kernel F e0. On the words of A0,
tau = sum_i lam_i (x) v_i + e0 (x) g with lam_i in Lam_i^T; applying eta lanewise:
eta(lambda) (x) ev_x = sum_i eta(lam_i) (x) v_i on A0. (i) immediate. (ii) ev_x = sum c_i v_i with unique c
(by (A)); c_i eta(lambda) = eta(lam_i) for all i; some challenge index has c_i != 0 (38 evaluation vectors at
distinct points are independent on 62 words); lambda in Lam_i^T + F e0, of dimension <= 2 + 1 (header),
3 + 1 (folds 0, 1, 2), 2 (fold 3, contains e0). QED
rank((T + lanes x) restricted to Sigma*) = rank_U(T) + 16 - dim Lam_x follows with Theorem F.
The lane lemma 4.1 of `row-condition.md` is the same computation on U (CORRECT).
MEASURED (d_x at the actual scales and gamma_0; dim Lam_x on Sigma*): generic x: dim Lam_x = 0, d_x = 16
(22 pairs). Level-1 parent of x opened (positions 0..36 and 0..27, x = 37, 38, 44; also x = 0 with the
top positions opened): dim Lam_x = 1, d_x = 15, so case (i) is attained. One challenge value forced equal
to alpha_x (then E_D(x) holds, (A) still holds): fold-3 point: dim Lam_x = 2, d_x = 14 (bound 2);
header point with z^16 = alpha_x: dim Lam_x = 2, d_x = 15 (bound 3); fold-0 point with z^8 = alpha_x:
dim Lam_x = 3, d_x = 14 (bound 4). With all three collisions at once (A) fails and the lemma does not
apply: dim Lam_x = 5, d_x = 12 (two runs). So case (ii) contains real losses, as the note says, the
constant 4 is within one of what occurs, and (A) is a real hypothesis of (ii).

**Upper bound a <= rank_U(nc) + 13 (CORRECT WITH REPAIR, repair already in `k0.md` 3).** L_f := <m_f, w_f>.
L_0 = gamma_0 <ext, m> + (2 header rows). H_f := c0_f + x_f (L_f + (x_f + 1) c1_f) = <m_{f+1}, bind w_f>;
L_{f+1} = G_f H_f + (nc rows) (l.881-883, 985-987: the DEEP interpolants, the level-1 pin values and the
e0-combinations of opened level-0 lanes); H_6 = <m_7, w_7'> is a combination of final words. So c0_6 is in
span(nc, the other 13 coefficient rows, ext) with coefficient 1, for every challenge value, and
ext o G = 0. Lemma 4.2 of `row-condition.md` asserted this "if all batching scalars are nonzero" with the
reason "the coefficient of the first coefficient row of the last fold is a product of batching scalars":
both the hypothesis and the reason are wrong; the conclusion is right. MEASURED: a = rank(nc G) + 13 in
all runs with gamma_0 q != 0; 1,124 = 1,113 + 11 in the two runs with q = 0 and chosen scalars set to 0 (then a' drops by
the same 2 and d_x stays 16).

---------------------------------------------------------------------------------------------------
## 4. Lemma P, Theorem R+, Lemma T, Proposition C

**Lemma P (CORRECT).** corank(M_n) <= corank(M_{n-1}) + 1, and rank M_n = rank M_{n-1} forces the Schur
complement w_nn + m_n - c^T beta to vanish (b = M_{n-1} beta, c^T = gamma^T M_{n-1}; the value c^T beta is
well defined), one value of m_n, which is independent of M_{n-1}. p_n(d) <= p_{n-1}(d) + r p_{n-1}(d-1).

**Theorem R+ (CORRECT).** Column j of Phi G(s) is Phi[:,j] + sum_{pos in pi^-1(j)} s(pos) Phi[:,pos]: it
depends on the scales of cluster j only (m = G r has m[pos] = s(pos) r_{pi(pos)}; READ in `mask`). The
k transversal columns give, after a linear map and (for a pad-type element) a rescaling of the column by
an auxiliary uniform nonzero mu_i, a matrix W + diag(m) with m uniform on (F \ {0})^k independent of W;
(mu, mu s) has the law of (mu, s'), s' uniform, so the rescaling is measure preserving. Lemma P with
r = 1/(2^128 - 1). T'' = nc + O + lanes(x) is free of the scales and of every batching scalar (the O_s
are built from the vectors u_s, not from d_s), so the theorem applies to it.

**Lemma T (CORRECT).** The (n-1) x (n-1) leading block and the off-diagonal parts of row and column n
depend on m_1..m_{n-1} only; condition and run Lemma P's induction.

Own check (`py/lemmas.py`, exact counting): Lemma P for ALL W over F_2 (k <= 3), F_3 (k <= 3), F_5, F_7
(k = 2), random W for F_2 k = 4, F_5/F_7 k = 3, F_3 k = 4, each with m uniform on F^k and on (F \ {0})^k;
Lemma T with random adaptive tables w_i(m_1..m_{i-1}) and an adversarial chain; Theorem R+ in cluster
form with pad-type and mixed-type transversal elements over F_3, F_5, F_7. 184,089 inequalities, 0
violations, equality in 364.

**Structure of the coefficient rows (CORRECT).** For a source s of level f with vector u on m_f:
odd(u) = rho even(u) with rho = z (X_1(z) = z; interleaved rows: consecutive powers of z).
E = <even m_f, even u>, O = <odd m_f, even u>, l = <m_f, u> = E + rho O in span(nc) (I0),
kappa = (1 + rho)(E + O) = (1 + rho)^2 O + (1 + rho) l (I2). (I1): <bind m, bind u> =
(1 + x + x rho)((1 + x) E + x O) and (1 + x + x rho)((1 + x) rho + x) = rho + x(1 + x)(1 + rho)^2 = A_s
(expanded here; the x rho terms cancel). (I3): D_s (E_6 + O_6) + l_6 = (1 + rho6)((1 + x_6) E_6 + x_6 O_6)
= (1 + rho6) <m_7, even u^(6)>, D_s = x_6 + (1 + x_6) rho6, rho6 = X_2(z). Hence modulo nc:

    f = lvl(s) <= 4:  K_f^-1 (c0_f, c1_f)^T = (terms free of the d of level >= f) + (d_s O_s, d_s' O_s')^T   (times g' at f = 4),
    f = 5:            K_5^-1 (c0_5, c1_5, c1_6)^T = (terms free of the d of level 5) + (d_s O_s)_s,

K_f = [[z_s, z_s'], [B_s, B_s']], det = (z_s + z_s')(1 + z_s z_s') (recomputed), K_5 with columns
(z_s, B_s, G_5 (1 + rho6_s) A_s / D_s), invertible iff G_5 != 0, D_s != 0 and (D3). C_{s,4} = d_s g' because
the fold-3 batching (l.880) precedes the multiplication by gamma[0] of l.983-988 (READ).
MEASURED by finite differences on the real row builder: replacing d_s by d_s + 1 for each of the 13
chosen scalars changes no coefficient row of a fold below lvl(s), changes (c0_f, c1_f) by c (z_s, B_s) O_s
modulo span_U(nc), and for level 5 changes c1_6 by G_5 (1 + rho6) A_s / D_s O_s modulo span_U(nc): 29 rows
per run, 20 runs, 0 failures. The (D3) determinant is nonzero at the fold-4 points of the 3 real proofs.

**Proposition C (CORRECT).** R := row space of (nc + lanes x) G(s); I a maximal subset of S* with the O_s G
independent modulo R; order by level; the rows r_s = w_s + d_s c_s O_s G are in span(coef G) + R, w_s a
function of the scalars of lower levels and of fixed quantities (gamma_0, q, scales, points, the G_f, g',
the non-chosen scalars), c_s in {1, g'} nonzero. Lemma T with r = 2^-128. The hypothesis used is exactly:
the 13 scalars gamma[1], gamma[2] of l.801 and gamma[1], gamma[2] (and gamma[3] at fold 4) of l.880 for
folds 0..4 are uniform on F and independent given everything else. No rejection applies to them (only
x_0 = 0 is rejected, l.867).

---------------------------------------------------------------------------------------------------
## 5. Lemma 5.1, the challenge conditions and their degrees

### 5.1 Lemma 5.1 (CORRECT)

sum_s c_s O_s + nu = 0 on F^U, nu in span(nc). Stage 1 on [16] x A_U:
sum_p lam_p (x) ev_p + sum_i tau_i (x) v_i + e0 (x) G = 0, tau_i = lam_i + c_s mu_s. By (A) the 61 slice
vectors are independent on A_U; expanding G in a basis extending them gives lam_p = t_p e0, tau_i = t_i e0,
G = sum t_p ev_p + sum t_i v_i. Levels 0, 1, 2: t_i != 0 would force eps_1 ~ (1, z^2), eps_2 ~ (1, z^2),
eps_3 ~ (1, X_2(z)) respectively, excluded by (C); then c_s = 0 because (0,1) is proportional to neither
(1, z) nor (1, X_1). Stage 2 on [8] x K', modulo F^8 (x) S' (S' = the 65 positional block slices plus the
34 challenge block slices that carry no chosen source of level 3, 4, 5): sum over the 7 remaining slices
of tau'_j (x) b_j + e1 (x) h = 0; (B7) gives tau'_j in F e1. Level 3 (fold-2 point): tau' = t_i (1,X_2)
(x)(1,X_4)(x)(1,X_8), nonzero only if eps_4 ~ (1, X_2(z)); then lam_i + c_s mu_s = 0 gives c_s = 0. Level 4:
tau' = (t (1,X_1) + c_s (0,1)) (x)(1,X_2)(x)(1,X_4), nonzero only if eps_5 ~ (1, X_2(z)). Level 5:
tau' = (y (x)(1,X_1) + c_s eps_4 (x)(0,1)) (x)(1,X_2), nonzero only if eps_6 ~ (1, X_2(z)), i.e. D_s = 0.
The six proportionality conditions are exactly (C). Each of the 41 challenge block slices is carried by
one point, and the term c_s mu'_s sits on the block slice of its own point (tensor tables, section 2).
QED. MEASURED: rank_U(nc + O) - rank_U(nc) = 13 in 18 of 18 runs inside the hypotheses (11 and 12 in the
two runs with three slice vectors forced equal, where (A) fails).

### 5.2 Degrees (all CORRECT)

* (N): x_g not in {0, 1}, g = 0..6: at most 1/(2^128 - 1) + 12/2^128 (x_0 = 0 is rejected). Counted 14.
* (A), 61 x 61 on a < 61: the 37 positional columns are independent on a < 37; each challenge column has
  entries of pairwise distinct degrees and is added with Lemma 4.4 (span so far of dimension <= 60).
  Degree <= 2 * 16 * 60 + 6 * 8 * 60 + 6 * 4 * 60 + 5 * 2 * 60 + 5 * 60 = 7,140.
* (B7) on K' = [0,16) u [20,110) (106 blocks, largest index 109): 7 rows X_{16k}(z) (2), X_{8k}(z) (2),
  X_{4k}(z) (3) added to a space of dimension <= 65 + 34 + 6 = 105 < 106; degree <= 109 * (32 + 16 + 12)
  = 6,540, for every value of the other points and every position set. It is used conditionally on the
  other points, which is legitimate under independence.
* (C): 13 conditions of degree 3 (39). (D2): 5 of degree 3 (15). (D3): entries A_s D_s (degree 7),
  B_s D_s (5), (1 + rho6) A_s (6): degree <= 18; a nonzero polynomial because it is nonzero at sample
  points (3 real transcripts here). G_5 != 0, g' != 0: 1 each.
* Total 14 + 7,140 + 6,540 + 39 + 15 + 18 + 1 + 1 = **13,768**. Pr[E_ch] <= 13,768/(2^128 - 1) = 2^-114.251.

### 5.3 A tightening (mine; PROVED, not reviewed, not used in the headline)

z -> z^16 and z -> z^8 are bijections of F, so the header and fold-0 columns of (A) can be read in the
uniform variables zeta = z^16, z^8, in which the entries X_a(zeta) have degree <= 60: degree of (A)
<= 8 * 60 + 6 * 240 + 5 * 120 + 5 * 60 = 2,820. With (N) = 13: c_P = 9,447, Pr[E_ch] <= 2^-114.794 and
the d >= 2 total becomes 2^-114.623. (`t100-lvl0.md` 2.1 already uses this substitution for E_D.)

### 5.4 E_D (CORRECT)

E_D(x): v_1..v_61, ev_x dependent on a < 62. Given the 51 untwisted values (13 challenge, 37 positions,
alpha_x) pairwise distinct, the 51 untwisted vectors are independent on a < 62; the 11 twisted ones
(X_{4a}(z) six times, X_{2a}(z) five times) are added with Lemma 4.4: a nonzero polynomial of degree
<= 6 * 244 + 5 * 122 = 2,074 in the twisted points, which stay uniform under the conditioning.
Pr[E_D] <= (131,035 * 2,074 + 13 * 2^17 + 78)/2^128 = **2^-99.9732**.
In L0+ it enters only as Pr[E_D] p_11 = 2^-189.3 (independence of challenges and pi). Without any bound
on E_D the d >= 2 total would be p_11 = 2^-89.32 at 2,048 pads.

---------------------------------------------------------------------------------------------------
## 6. The matching lemma, re-derived, with a certificate

### 6.1 Statement, with the missing constraint (CORRECT WITH REPAIR)

Graph M(pi, K1), K1 = 16 pad blocks + K_mix, |K_mix| <= 92. Left: the 66 pad words 62..127 (neighbours
their own 16 pads, all in [992, 2048)); the 8 words of each K_mix block (16 coordinates in 16 different
final lanes, neighbour pi(coordinate) if >= 992); one vertex per mixed block outside K_mix (128
coordinates). Right: the 1,056 pads [992, 2048). t(pi) := the largest deficiency over all K_mix.

Deficiency >= t iff some S has |N(S)| <= |S| - t. For a minimal such S: |N(S)| = |S| - t (else drop any
vertex) and every vertex of N(S) has two neighbours in S (else drop the unique neighbour). With i pad
words, j word vertices, h block vertices, T := N(S), |T| = i + j + h - t >= 16 i, E = 16 j + 128 h mixed
edges: all E land in the reserve or in T, and at least e0 = max(0, 2|T| - 16 i) of them land in T. The
coordinates of S in one final lane (at most min(j + h, 236)) receive a uniform injection into the 2,032
allowed pads, independently across lanes; at most 985 reserved pads are allowed in a lane (992 = 7 * 128
+ 96). Hence, for fixed (S, T),

    Pr <= A := ((985 + |T|)/2032)^E,
    Pr <= B := sum_{e >= e0} C(E, e) (|T|/D)^e (985/D)^(E-e),   D = 2033 - min(j + h, 236),

and e0 > E makes the event impossible. **The union is over word sets J and block sets H that can occur
together in one graph: the blocks holding J belong to K_mix, so H avoids them, h <= 236 - ceil(j/8), and
j <= 736.**

    p_t := sum over i <= 66, j <= 736, h <= 236 - ceil(j/8) of
           C(66, i) C(1888, j) C(236 - ceil(j/8), h) C(1056 - 16 i, |T| - 16 i) min(1, A, B).

The notes state the union as "over (i, j, h), over S, over T and all K_mix" without the constraint on h.
Summed without it the bound is useless: my first run gave "p_1 <= 2^+1424" (largest term at
(i, j, h) = (62, 735, 235), a configuration that exists in no graph). The scripts `matchbound.py`,
`mbp.py` do restrict j <= 8 (236 - h); only the text needs the repair. Everything else in the argument is
right; no independence between pi and the positions is used, because the union is over all K_mix.

### 6.2 Certificate (`match/gen_tables.py`, `match/cert.c`, `cert_2048.log`)

* Tables L2UP[n] >= 2^40 log2 n >= L2DN[n] (integers, n <= 30,400) from `decimal.Decimal.ln` at 60 digits,
  with an assertion that the fractional part is at distance > 10^-30 from an integer (so floor and
  ceiling are exact), and exact integer spot checks n^1024 against powers of 2. Log-factorials are exact
  integer sums of these.
* Every term's log2 is an int64 fixed-point UPPER bound (binomials: LFUP[n] - LFDN[k] - LFDN[n-k]; the
  power A: E (L2UP[985 + |T|] - L2DN[2032])). B is bounded by its first term times den/(den - num) when
  the term ratio num/den = (E - e0)|T| / ((e0 + 1) 985) is below 1, and by 1 otherwise; in a second pass
  every triple within 2^-70 of the total whose ratio is >= 1/2 gets the explicit tail (terms summed
  until the ratio is below 1/2, then geometric).
* Sums in 80-bit long double with outward margins: each exp2l is multiplied by 1 + 10^-15, the total by
  1 + 10^-9 (about 4 * 10^6 positive terms per t), the libm log by 2^-28 bits.
* This is an interval-style certificate with explicit upward rounding. It is rigorous given correct
  int64 arithmetic and libm errors within the stated margins; it is not an exact rational sum of the
  4 * 10^6 terms and it is not machine-verified.

    log2 p_t <=    t = 1      2        3        4        5        6        7        8
    P = 2,048    -5.8255  -12.6548  -20.0693  -27.8987  -36.0497  -44.4629  -53.0972  -61.9220
                   t = 9      10       11       12       13        14        15        16
                 -70.9136  -80.0526  -89.3227  -98.7093  -108.1989  -117.7784  -127.4347  -137.1542

These agree with every published value (2^-5.83, -12.65, -20.07, -27.90, -36.05, -44.46, -53.10, -61.92,
-80.05, -89.32, -98.71, -108.20, -117.78, -127.44) to the printed digits. So the floating-point sums of
the notes are confirmed, with rounding now controlled; the numbers L0+ uses are p_14 <= 2^-117.7784 and
p_11 <= 2^-89.3227.

Exact rationals for the dominant family ("t dead words": i = h = 0, T empty, j = t),
C(1888, t) (985/2032)^(16 t), computed as fractions (`l0numbers.py`): 2^-5.832633 (t = 1), 2^-12.666031
(2), 2^-61.981699 (8), 2^-89.451565 (11), 2^-108.419863 (13), 2^-118.069819 (14), 2^-127.820081 (15). It
is 99.5% of p_1 and 81.7% of p_14; the rest is the certified sum over the other triples. For
orientation, the exact expected number of dead words is 0.017335 (984 or 985 reserved pads allowed per
lane), against p_1 <= 0.017634.

Variant 2,560 pads (98 pad words outside the reserve, 1,568 spendable pads, 2,540 allowed per lane, 236
mixed blocks; `cert_2560.log`): -10.9832, -22.9673, -35.5371, -48.5226, -61.8309, -75.4028, -89.1979,
-103.1863, -117.3453, -131.6569, -146.1066, -160.6823, -175.3739, -190.1728, again equal to the published
values. Only the matching tail was re-derived for 2,560 pads.

---------------------------------------------------------------------------------------------------
## 7. Theorem L0+ recomputed

Deterministic chain, re-derived (sections 3-5): under (N), (A), (B7), (C), (D2), (D3), G_5 != 0, g' != 0,
for every position set, pi, scales, q, gamma_0 and every unopened level-0 row x,

    a   <= rank_U(nc) + 13,
    a'  >= rank((nc + O + lanes x) G(s)) - delta_d(x)                                  (Proposition C)
        >= rank((nc + O + lanes x) restricted to Sigma) - delta_s(x) - delta_d(x)       (Theorem R+)
        >= rank_U(nc + O) + 16 - dim Lam_x - t(pi) - delta_s(x) - delta_d(x)            (Theorem F, Lemma 5.2, t removed coordinates)
        =  rank_U(nc) + 13 + 16 - dim Lam_x - t(pi) - delta_s(x) - delta_d(x)           (Lemma 5.1),

so d_x >= 16 - dim Lam_x - t - delta_s - delta_d. MEASURED: every inequality of the chain holds in 22 of
20 runs, 38 (run, x) pairs, including t = 8 and t = 20 (dead words forced into K_mix), delta_d = 2
(q = 0 with chosen scalars set to 0), dim Lam_x = 1, 2, 3, 5.

Probabilities. delta_s is a function of quantities other than the 13 scalars, and the tail of delta_d
holds given everything but the 13 scalars, so Pr[delta_s + delta_d >= j | pi, positions, points] <=
sum_{a+b=j} C(1179, a) C(13, b) rho^j = C(1192, j) rho^j (rho = 1/(2^128 - 1) >= 2^-128). t is a function of
pi; E_D is a challenge event. For the criterion d_x >= D put th := 16 - D, thE := 13 - D:

    Pr[some unopened level-0 row has d_x <= D - 1]
       <= c_P/(2^128 - 1) + (1 + 2^-37) ( sum_{j=0..th} p_{th-j} Q_j + Pr[E_D] p_{thE} + sum_{j=1..thE} p_{thE-j} Q_j ),
    Q_0 = 1, Q_j = 131,035 C(1192, j) rho^j (Q_1 = 2^-100.781, Q_2 = 2^-219.563), p_0 = 1.

The products are legitimate: {t >= th - j} is pi-measurable and the bound Q_j holds conditionally on pi;
Pr[E_D and t >= thE] = Pr[E_D] p_{thE} by independence of pi and the challenges. D = 2 is the formula of
`t100-lvl0.md` 6.1 (c).

Exact rationals, p_t from the certificate rounded up (`match/l0numbers.py`, `l0numbers.log`), 2,048 pads:

| criterion | total (log2) | challenge c_P = 13,768 | matching p_th | Pr[E_D] p_thE | all second-order terms | with c_P = 9,447 (5.3) | with no bound on E_D |
|---|---|---|---|---|---|---|---|
| d_x >= 1 | -114.251 | -114.251 | p_15: -127.435 | -198.7 | -190.1 | -114.794 | -98.709 |
| **d_x >= 2** | **-114.131** | -114.251 | p_14: -117.778 | -189.3 | -180.8 | -114.623 | -89.323 |
| **d_x >= 3** | **-108.177** | -114.251 | p_13: -108.199 | -180.0 | -171.7 | -108.184 | -80.053 |
| d_x >= 4 | -98.709 | -114.251 | p_12: -98.709 | -170.9 | -162.7 | -98.709 | -70.914 |
| d_x >= 5 | -89.323 | -114.251 | p_11: -89.323 | -161.9 | -153.9 | -89.323 | -61.922 |
| d_x >= 6 | -80.053 | -114.251 | p_10: -80.053 | -153.1 | -145.2 | -80.053 | -53.097 |
| d_x >= 7 | -70.914 | -114.251 | p_9: -70.914 | -144.4 | -136.8 | -70.914 | -44.463 |
| **d_x >= 8** | **-61.922** | -114.251 | p_8: -61.922 | -136.0 | -128.7 | -61.922 | -36.050 |

Reading. (1) The d >= 2 figure 2^-114.13 is confirmed. (2) **The slack is thin in probability.** The
proof leaves 13 units of rank for the matching deficiency, but each unit is worth 9 to 10 bits: one more
required element (d >= 3) costs 6 bits and still meets 2^-100; two more (d >= 4) give 2^-98.71 and miss it;
d >= 8 gives 2^-61.92. This is the artefact of reserving 992 pads for the prefix A0 (a "dead word" is a
mixed word whose 16 pads all fall in the reserve), not a real loss: the true d_x was 16 in every generic
run, including runs with 8 and 20 forced dead words. But as a PROVED statement at 2,048 pads, "d_x >= 2
outside 2^-114" does not extend to "d_x >= 4 outside 2^-100". (3) The d >= 2 figure depends on the E_D
bound (without it: 2^-89.3).

For comparison, the same formula at 2,560 pads (c_P = 13,528; only the matching tail re-derived by me,
the other changes are those listed in `t100-lvl0.md` 7.3): 2^-114.276 for d >= 1..6, 2^-114.114 for
d >= 7, 2^-103.186 for d >= 8. There the slack is real in probability too.

---------------------------------------------------------------------------------------------------
## 8. Adversarial checks that found nothing

* Regions: mixed region from 2,560; A_U, K_U, K' = [0,16) u [20,110); reserve [0,992) = words 0..61; the
  66 pad words 62..127 have all their pads in [992, 2048). No off-by-one found; the real proofs agree.
* Hidden genericity: Theorem F and Lemma 5.2 hold for every position set; Lemma 5.1's conditions are
  nonzero polynomials for every position set and (B7) for every value of the other points; Proposition C
  and the upper bound hold for every q and gamma_0 (q = 0, gamma_0 = 0 and zeroed scalars were run). The
  only places where "generic" could hide are (A), (B7), (C), (D2), (D3), G_5, g', (N), and all are in c_P.
* A view that omits something: section 1; the 1,164 elements are the proof's field elements, checked
  against real proofs. The pads reach the transcript only through root, header and BEEP.
* Unions that assume independence: the only products are p_t Q_j and Pr[E_D] p_11, justified in section
  7 from Proposition IND; no first-order term carries a union over rows; no union over position sets.
* Rows of the level-0 tree with special points (x = 0, 1, 3, 5, 9, 37, 38, 44, 300, 12,345, 70,001,
  99,999, 131,034, 131,071) behaved as the lemmas say.
* The bias factor: 30,208 draws with remaining <= 2,032: likelihood ratio <= 1 + 2^-38.1 <= 1 + 2^-37.

---------------------------------------------------------------------------------------------------
## 9. Files (`/tmp/claude-0/s/819529963963/scratchpad/hyb/inherit/`)

| file | content | result |
|---|---|---|
| `rsdump/` (`build.rs`, `src/experiment.rs`) | dump of real proofs from the crate's own prover (sources copied verbatim at build time, nothing in the repository touched) | `dump1.bin`, `dump2.bin`, `dump3.bin` |
| `c/gf.h` | own GF(2^128), novel basis, incremental echelon | |
| `c/model.c`, `validate.log` | own row builder; comparison with the real proofs | 1,164 / 1,164, three proofs |
| `c/model_t.c`, `tensor.log` | tensor tables entrywise; (D3) | 1,179 rows, 0 mismatches, three proofs |
| `c/battery.sh`, `battery.log`, `ranks_real1.log` | 20 runs (3 real transcripts; 17 synthetic: collisions of a challenge value with alpha_x, clustered positions, q = 0, gamma_0 = 0, zeroed scalars, forced dead words): ranks on all 32,256 coordinates of U, identities, finite differences, pad ranks at the actual scales and gamma_0, K1, matching, Sigma*, Sigma, the chain | 0 identity failures, 0 finite-difference failures, Theorem F equal 20/20, chain holds 20/20 |
| `py/lemmas.py`, `lemmas.log` | Lemma P, Lemma T, Theorem R+ over small fields | 184,089 tests, 0 violations |
| `match/gen_tables.py`, `cert.c`, `cert_2048.log`, `cert_2560.log` | matching-tail certificate | section 6.2 |
| `match/l0numbers.py`, `l0numbers.log` | the bound in exact rationals for d >= 1..8, E_D, Q_j, the dead-word family | section 7 |

Generic values measured with my model: rank_U(nc) = 1,113, rank_U(nc + O) = 1,126, a = 1,126, a' = 1,142,
d_x = 16, |K_mix| = 90, |Sigma*| = 1,924, t = 0. They equal the values in the notes.

---------------------------------------------------------------------------------------------------
## 10. Gaps and what was not done

1. Proposition IND, Lemma K, Theorem 2T, eps_coll: not examined (other tasks). Every probability here
   is in the product experiment.
2. The runs are finitely many transcripts; they test the row model and the inequalities, they prove
   nothing. The proofs are on paper and have now two readers (the reviewer of `t100-review.md` and this
   note); nothing of sections 3-7 is machine-checked.
3. The certificate of 6.2 relies on int64 arithmetic, `decimal` logarithms and libm within stated
   margins; exact rationals only for the dominant family.
4. (D3) is a nonzero polynomial because it is nonzero at sample points; its degree bound 18 is a count.
5. `k0.md` proof 2 ((K_x), triangular route), Theorem R of `beta-research.md`, Theorem F', the level-1
   results and the adaptive reserve are not used by L0+ and were not examined.
6. 2,560 pads and more: only the matching tail was recomputed. N = 2^16, other profiles, other data sizes
   (a different first_block changes K_U, K' and the zero region): nothing.
7. The bodies of `bitz` and `ring_switch` were not read (section 1 relies on the argument lists).
8. The lower-bound side (how small the true probability is) was not studied; the measured d_x = 16 with
   up to 20 dead words says the 2^-98.7 for d >= 4 is an artefact of the reserve, but that is not a proof.
9. The level-0 pair clause (position-free leaf hash) and the hybrid's composition with the salted level-1
   tree are outside this task; nothing here bears on them.
