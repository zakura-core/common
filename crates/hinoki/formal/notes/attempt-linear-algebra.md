# Linear-algebra attempt: the entropy condition (*) for unsalted Hinoki leaves

Status legend: **[P]** proved here (short argument given), **[C]** established by exact computation on
sampled instances (a certificate for that instance, statistical evidence across instances),
**[H]** heuristic / conjectural. Nothing in the repo was modified. Code: `/tmp/claude-0/s/819529963963/scratchpad/la/rank.c`
(C, PCLMUL GF(2^128), OpenMP); raw outputs `main.txt`, `smallA.txt`, `trans.txt` in the same directory.

## 0. Bottom line

* The owner's intuition is **correct as a linear-algebra statement for Recovery-sized messages**, in a stronger form
  than expected: in 20/20 sampled instances (random mixer, challenges, positions; A = 30,100 and 30,720) every unopened
  level-0 leaf keeps **all 16** lane-dimensions free given (clear view, D) (2,048 bits of min-entropy modulo the PRG),
  every unopened level-1 leaf keeps **7 of 8** (896 bits; the 8th is fixed by the clear final message),
  and unopened rows are pairwise distinct as functionals on the residual pad space. No bad-middle-case row was found.
* It is **not** a theorem for all parameters/transcripts. What is proved is (i) the exact conditional law and the
  trichotomy H/S/B, (ii) a Schwartz-Zippel reduction: for fixed combinatorial data (pad selection, opened positions,
  layout) and fixed packed weights q, one good numeric instance implies failure probability <= 2^-90 over scales and
  challenges. What remains unproved is that *every* (or all but a negligible fraction of) combinatorial data
  (pi, Q0, Q1) and the actual circuit-derived q admit a good instance; evidence is 20/20 samples only.
* Two structural effects the intuition misses, both found by the experiment and then explained:
  1. **Domain aliasing between the two trees.** Level-0 positions 0..7 (resp. 8..15) evaluate the folded message at a
     point where the opened row's fold equals a public combination of level-1 row 0 (resp. row 1). Each such opened
     level-0 row removes one dimension from that level-1 leaf (seen: d = 6 at level-1 position 1 when level-0 position
     12 was opened). These are view-computable relations (class S), not the bad case; the enumeration over all
     2^17 x 2^16 position pairs shows these 16 are the only aliases.
  2. **Small messages.** For data_words A <= about 2,816 (<= 22 occupied blocks) the *whole* level-1 message is
     determined by the clear view (all level-1 leaves are view-computable, class S, zero entropy); for A = 3,072 they
     have d = 6; from A = 3,840 up d = 7. So "leaves have lots of entropy" is false for the level-1 tree of small
     circuits, but there the simulator can compute the leaves from the view, which is also fine.
* The statement is inherently query-bounded/computational: pads are a BLAKE2Xs expansion of a 256-bit seed, and the
  ~750 revealed sibling digests carry more bits than the 922 x 128 residual pad bits.

## 1. Model

F = GF(2^128). Physical message (compact_mask.rs:47-97), N = 2^15, PADS = 2,048, FL = 128 final lanes:

    m = G r + iota(D),   r in F^2048 (pads),  D in F^A (packed witness words, sumcheck pads, binary masks)
    m[j] = r[j]                         j < 2048
    m[j] = 0                            2048 <= j < first_block
    m[pos] = D[pos-start] + s(pos) r[pi(pos)]   pos >= first_block   (D-term absent for first_block <= pos < start)

pi, s public (mixer seed); pi injective on each residue class mod 128 and pi(pos) != pos mod 128; s(pos) != 0.
G = [I; 0; S] is injective. Let U = {m : m[2048..first_block] = 0} be the span of all possible messages.

Disclosures (inventory in understand-disclosures-code.md), split by type:

* **Type L (F-linear in m, challenges public):** header binding evaluations (2), DEEP evaluations and the two fold
  coefficients of each of the 7 folds (88), level-1 pins (2), opened rows 37 x 16 and 28 x 8 (7 on the wire), final
  message (256). Stack them as V = V_chi (1,164 functionals on F^N; chi = all challenges and positions; mod.rs:769-1005).
* **Type N (not F-linear), depending on D only, never on r:** every pre-BEEP message (Pallas/fp64/BitZ/GKR/ring-switch;
  XOR-, F_p-, F_q2- or F-additively masked by pad words that live inside D). r does not occur in them.
* **Type Hsh:** R0, R1, sibling digests, and through Fiat-Shamir all challenges, positions and PoW nonces.
  These depend on r only through hash outputs; they are handled by the random-oracle argument (other notes), not here.

Consequently, for fixed challenges, **conditioned on (D, pre-BEEP view, clear BEEP view c = V m) the pads are
uniform on an affine coset r0 + K, K = ker(V G)**, and nothing else in the clear view constrains r. [P]
(r is uniform and independent of D; type-N messages are functions of D and challenges; type L is affine in r.)
Conditioning on the witness and on D is harmless and is the right (worst-case) conditioning, because given
(witness, pre-BEEP transcript) all used pad words of D are pinned.

## 2. Conditional law of an unopened leaf and the condition (*)

For position x at level l let R_x be its lane functionals on F^N (16 at level 0; 8 at level 1, composed with the
4-fold map). **Lemma 1 [P].** Given (D, clear view), the leaf R_x m is uniform on a coset of R_x G K, of F-dimension

    d_x = rank [V G ; R_x G] - rank (V G),

so its conditional min-entropy is exactly 128 d_x bits (information-theoretically, for truly uniform r).
Distinct-row version: for x != y at the same level, Pr[row x = row y | D, view] = 2^(-128 rank((R_x - R_y) G on K)).

**Trichotomy [P].** Work with functionals modulo U-perp.
* (H) d_x >= 1: leaf has >= 128 bits of min-entropy given (view, D). Partial determination of some lane
  combinations is irrelevant, since the whole leaf is hashed.
* (S) R_x in rowspace(V) on U: the leaf is a public linear function of view elements; a simulator computes it.
* (B) d_x = 0 but not (S): then R_x = Lambda V + psi on U with psi G = 0 and psi o iota != 0, i.e.
  leaf = Lambda c + psi(D): a deterministic function of (view, D) with a nontrivial D-part. The unsalted digest is
  then a test oracle for the D-functional psi(D). This is the bad middle case.

**Condition (*)**: for the realised (mixer, challenges, opened sets), every unopened position of both trees is (H) or (S).
Useful strengthening (**): all unopened rows (H) with d_x >= 2 or more, and pairwise distinct on K (needed because the
leaf hash has no position: commitment.rs:607-611).

(*) depends only on public data (mixer seed, challenges, positions, layout, q); it is independent of the witness and
of r. It is therefore a publicly checkable predicate of a transcript (one 1,164 x 2,048 elimination plus one encoding
of a random kernel vector per level; about 10 s on 4 cores with the test program).

Test used (exact, one-sided): draw k uniformly in K, encode G k at both levels. R_x G k != 0 implies d_x >= 1
(certificate). If d_x >= 1 then R_x G k = 0 only with probability 2^-128. With T kernel vectors,
rank[R_x G k_1..k_T] is a lower bound on d_x and equals min(T, d_x) except with probability ~2^-128.

## 3. What is proved

**3.1 Counting [P].** rank(V G) <= 1,136 so dim K >= 912. This alone does not give (*) for any row.

**3.2 Identical dependencies of the view [P, each is an identity in m; counts confirmed C].**
(a) one lane of each opened level-1 row is fixed by the final message (28) (mod.rs:640-672);
(b) final words whose block lies in [2048, first_block) are identically 0 (4 for A = 30,100; 0 for A = 30,720);
(c) the DEEP pairs of the *last* fold are consistent with the clear final message:
    m2(z_i) = (1+x) even(z_i) + x odd(z_i), 5 relations (mod.rs:817-836, 880-886);
(d) <W_final, m2> = claim (1 relation; on pads it is an identity because <ext(q), G k> = 0, compact_mask.rs:99-113);
(e) aliasing (3.5) adds one per opened level-0 position < 16 whose alias level-1 row (0 or 1) is also opened.
Hence rank(V G) = 1,164 - 28 - 4 - 5 - 1 = **1,126** for A = 30,100 (1,130 for A = 30,720) and **dim K = 922** (918).
Measured in every trial. The effective view budget is 1,126, not 1,136.

**3.3 The view itself has no hidden D-leak beyond the claim [C, 1 instance at A = 30,100; also at 6 small A].**
Eliminating the 1,164 view functionals on the full space (2048 pad columns + A data columns), exactly one
combination is pad-free with nonzero data part (the packed claim q.D = t, public); all other pad-dependencies are
identities on the whole message space. So rank_U(V) - rank(V G) = 1. This is the salted-ZK "bad case" check for the
view and is of independent interest for docs/protocol.md section 10.

**3.4 Deterministic bound on bad rows [P].** Any nonzero k in K gives lane polynomials of degree < 2048 vanishing on
all opened and all d_x = 0 rows, so at most 2,047 - 37 unopened level-0 rows have d_x = 0. At level 1, if T K != 0
(T = pads -> m1 map), at most 255 - 28. MDS counting cannot give 0.

**3.5 Aliasing lemma [P + exhaustive C].** For a level-0 position p, <row0(p), e> = sum_{lam<8} B_lam(alpha_p)
sum_{i<256} (prod_j What_{j+3}(alpha_p)^{i_j}) m1[8 i + lam]. If What_{j+3}(alpha_p) = What_j(alpha_p') for all j < 8 then
this equals <row1(p'), (B_lam(alpha_p))_lam>. Exhaustive enumeration over p < 2^17 (python, exact field arithmetic):
the aliases are exactly p in {0..7} -> p' = 0 and p in {8..15} -> p' = 1. Consequences: an opened level-0 row with
p < 16 reveals one public combination of level-1 row 0/1 (d drops by one per such row; with 7 independent ones the
level-1 leaf becomes class S); an opened level-1 row 0/1 fixes the e-fold of level-0 rows 0..7 / 8..15 (d from 16 to 15).
Probability that Q0 meets [0,16): about 37*16/2^17 = 0.45% per proof. Always class-S relations, never (B).

**3.6 Schwartz-Zippel reduction [P, given a certificate].** Fix the combinatorial data Pi = (layout, pi, Q0, Q1) and
the packed weights q. All entries of V G and R_x G are polynomials in theta = (scales s, DEEP/pin points z, fold
challenges x, batching gammas). Let V' be V minus the identically dependent rows of 3.2 (rho rows).
If there is ONE theta* with rank V'G(theta*) = rho and, for an unopened x, a lane functional r_x with
rank [V'G; r_x G](theta*) = rho + 1, then a (rho+1)-minor is a nonzero polynomial P_x and
{d_x(theta) = 0} is contained in {P_x(theta) = 0}. Degree: rows contribute at most
2 x 32,768 (header) + 12 x 16,384 + 12 x 8,193 + 10 x 4,098 + 10 x 2,051 (level-0 DEEP) + 14 x ~32,800 (fold
coefficients, through W) + 2 x 2,052 (pins) + 10 x (1,029 + 518 + 263) (level-1 DEEP) + 592 (rows) + 252 x 8 (final)
+ 196 x 5 + 5 ~ 9.1e5 < 2^19.8. With s uniform on F* and the challenges uniform on F (x_0 on F*), independent
(random-oracle model, honest prover), Pr[d_x = 0] <= 2^19.8 / (2^128 - 1), and by a union bound over the
196,543 unopened rows of both trees

    Pr_theta[ some unopened row has d_x = 0 | Pi, q ]  <=  2^-90.6      whenever (Pi, q) has a certificate.

The same argument with difference rows gives pairwise distinctness: 2^34 pairs x 2^-128 conditional collision
probability, plus the analogous S-Z term (2^35 pairs x 2^-108 = 2^-73 for the *generic* distinctness; this term is
dominated by the pair count and is a weak point if one wants > 2^-73 without position-binding the leaf hash).
Each passing trial of section 4 is a certificate for its (Pi, q): the kernel-vector test shows every unopened row
outside rowspace(V G) and rank(V G) = rho.

Independence caveats: pi and s come from the same XOF stream but are independent by construction; Q0 is drawn after
the level-0 challenges and Q1 after everything, each a fresh oracle output; PoW grinding selects nonces by a predicate
on a different oracle output (assumed not to bias the subsequent challenges; not audited). q is a deterministic
function of pre-BEEP challenges, so it is NOT a S-Z variable; the certificate must be for the actual q.

## 4. Computation [C]

Model fidelity: exact field, exact novel basis (commitment.rs:271-304), exact fold rule (bind_low), exact DEEP
weights (interleaved weights at the first fold, basis.at afterwards), exact fold-coefficient functionals with the
running batched weight vector (ext(q) + pins + DEEP + folded queries), exact layout rule and mixer *structure*
(per-lane partial Fisher-Yates, pad % 128 != lane, nonzero scales). NOT bit-exact: randomness comes from a local PRNG
instead of BLAKE2Xs/Fiat-Shamir, q is uniform random (or 0), sample counts 6,6,5,5 / 5,5,5, pins 2, queries 37/28 are
taken from the reading-phase notes (they reproduce view rows 1,164 = 1,136 + 28). Self-tests passed in every run:
kernel vectors make the final message and all opened rows vanish.

| Run | A | trials | rank(VG) | dim K | level-0 unopened (131,035) | level-1 unopened (65,508) | distinct rows |
|---|---|---|---|---|---|---|---|
| seeds 100-109 | 30,100 | 10 | 1126 | 922 | all rank 2 of T=2 | all 7 of T=8, except seed 109: position 1 has 6 (alias, 3.5) | yes |
| seeds 200-203 | 30,720 | 4 | 1130 | 918 | all rank 2 | all 7 | yes |
| seeds 300-301, positions 0,1 forced open at both levels | 30,100 | 2 | 1124 | 924 | all rank 2 | all 7 | yes |
| seeds 400-401, q = 0 | 30,100 | 2 | 1126 | 922 | all rank 2 | all 7 | yes |
| seed 500, T0 = 16 | 30,100 | 1 | 1126 | 922 | **all rank 16** | all 7 | yes |
| seed 1 (full-space elimination) | 30,100 | 1 | 1126 | 922 | all >= 1 | all >= 1 | yes |

"distinct rows" = after sorting the difference rows of one kernel vector, the only equal rows are the opened ones.
So d_x = 16 at level 0 (seed 500) and d_x = 7 at level 1 (6 under aliasing); (*) and (**) hold in 20/20 instances.
With 0 failures in 20 the 95% upper confidence bound on the fraction of bad (Pi, q) is only about 14%; the experiment
is a certificate per instance and evidence of genericity, not a bound like 2^-64 on bad combinatorial data.

Small-message sweep (full-space elimination with probe rows of 3 unopened positions per level):

| A | occupied blocks | level-1 leaves | class |
|---|---|---|---|
| 128, 1280, 1792, 2560, 2816 | 1..22 | d = 0, all 8 lanes identically view-dependent on pads AND data | S (m1 is fully determined by the view) |
| 3072 | 24 | d = 6 | H |
| 3840 | 30 | d = 7 | H |

In the S regime the e-fold of each level-0 row is also view-determined (d = 15). No PADFREE probe (class B) occurred
in any run; the only pad-free combination with data part is the claim relation.

## 5. Special cases asked for

* **Pad anchors / position 0.** row0(0) = r[0..16] verbatim, row1(0)[lam] = <r[16 lam .. 16 lam+16), e>; both hidden
  unless opened (forced-open trials fine). Position 0 is not excluded from queries; opening it reveals 16 pads directly,
  which is just 16 of the view functionals.
* **Zero block [2048, first_block)** : contributes identically-zero final words and zero coefficients 16..19 of each
  level-1 lane polynomial (m1 has 2,016 nonzero words of 2,048 on K). Harmless.
* **Filler words [first_block, start)** : pure scaled pads; no special role.
* **Lanes with no occupied words** : impossible in the compact layout (every final lane has one word per occupied block).
* **Final message** : fixes exactly one combination (the eq(x_4..x_6)-fold) of every level-1 leaf; hence d <= 7 there.
  Nothing analogous at level 0: the e-fold of a level-0 leaf is NOT revealed (m1 is committed, not sent), d = 16.
* **Small late fold levels** : the last-fold DEEP values are redundant given the final message (3.2c). The level-1
  tree has only 16 pure-pad coefficients per lane (< 28 queries), so its hiding rests entirely on the reused pads
  through S; this is why it collapses to class S for small A and is fine for A >= 3,840.
* **Non-F-linear disclosures depending on committed pads** : they depend on pad words inside D, not on r; given D they
  are constants. Their only effect is to pin D given the witness, which is why everything above conditions on D.

## 6. What stays open / assumptions

1. Genericity over combinatorial data: no proof that all (or all but negligible) (pi, Q0, Q1) admit a certificate.
   A proof would need an explicit good assignment for arbitrary position sets; specialising scales to 0 does not work
   (it makes the level-1 message fully view-determined and can raise/lower both ranks).
2. q is modelled as random or zero; the real q comes from the circuit reductions. A per-proof check with the real q
   needs a harness inside the crate (Layout::visit, NovelBasis::at, prove_or_verify weights).
3. Only the Recovery geometry (15; rates 6/8; 16 and 8 lanes; 37/28 queries) was run. The 2^16 profile
   (view_count 1,496) and the device key-switch profile 4-7~12-11 were not; rank.c has flags for geometry but the
   sample/query counts of those profiles were not extracted.
4. Bit-exact mixer and Fiat-Shamir were not used; the real data_words of Recovery is unknown (<= 30,720).
5. Everything is conditional on pads being fresh uniform per proof (PRG from a 256-bit seed; stuck-RNG device mode
   breaks it) and says nothing about salted clear-view ZK, which remains open (though 3.3 is a positive data point).
6. Entropy statements are about the clear view; turning them into ZK needs the ROM lemma (leaf digests of class-H rows
   replaced by uniform strings, error about Q x 2^-896 at level 1 / PRG-limited 2^-256 in practice, plus row-collision
   terms because the leaf hash has no position/level input).

## 7. Suggested theorem shape

Unsalted-Hinoki ZK error <= eps_salted-clear-view + Pr[(*) fails] + (ROM guessing term) + (row-equality term), with
Pr[(*) fails] <= Pr[(Pi, q) has no certificate] + 2^-90.6 (section 3.6). The first probability is conjectured
negligible and observed 0/20. Cheap hardening that removes the conjecture from the security argument: the prover
(or verifier) evaluates the public predicate (*) per proof and the prover resamples the mixer seed on failure;
and hashing (level, index) into the leaf removes the row-equality term.
