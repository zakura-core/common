# hybrid: Hinoki with the level-0 leaf salts removed and the level-1 salts kept (consolidated)

Consolidation of `hyb-thm.md`, `hyb-pair.md`, `hyb-inherit.md`, `hyb-lean.md`, `hyb-scope.md` after the
adversarial review `hyb-review.md`. Where this note and one of those differ, this note is the corrected
version (section 8 lists every repair and every cut). Decision being examined (the user's): remove the
Merkle leaf salts of the level-0 tree only; keep the 28 salts of the level-1 tree.

**Later round (3,072 pads).** For the pinned circuits this note is superseded by `real3072.md`: with
`PAD_WORDS` = 3,072 the first tier is proved on paper for all eight pinned circuits (sections 0, 6 and 10
below describe the state before that round). In particular "key-switch authorization: none" at 3,072
pads (section 6) is superseded by Theorem KS of `r3k-circuits.md`, the requirement (M2) of section 10 is
stronger than needed, and the pre-BEEP code fact of (A3-read) has since been read in the bodies
(`r3k-tier2.md` section 2). The protocol P_h, the hops and the stand-in results stand.

Changed by this consolidation: `HinokiZK/HybridNumbers.lean` (repair R1), comment text in
`HinokiZK/Hybrid.lean`, `formal/README.md`, `docs/zk-unsalted.md`. No Rust source was changed. The code
change of section 9 is a diff that is NOT applied. Nothing was committed.

Status words. PROVED: complete argument in the cited note, from the stated model and hypotheses, read by
the reviewer. PROVED-MOD: complete except for the named hypotheses and inherited results. LEAN:
machine-checked statement of `formal/HinokiZK/`, used exactly as it stands. INHERITED: taken from an
earlier note; who re-derived it is said. CONDITIONAL: holds only under a hypothesis that is open.
MEASURED: exact computation on sampled transcripts; evidence for those transcripts only. RUN: executed
in a scratch harness. NOT PROVED / OPEN: neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**The user's criterion is NOT met for the deployed circuits. It is met, on paper, for the unit-test
stand-in profile only.**

What is not proved, first:

1. **Tier 1 for every pinned production circuit at the crate's 2,048 pads: no bound.** Every headline
   number of this study (2^-114.13 included) is about `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`,
   N = 2^15 packed words, 37 level-0 queries. That is a unit-test geometry. The pinned Recovery circuit
   (IronwoodJoinSplit<2>, 30,916 data words) has N = 2^16, a level-0 tree of 2^18 rows and **38** level-0
   queries; the repository's own fixture asserts it (`crates/orchard/.../ironwood_join_split/tests/
   fixtures.rs` l.19, l.62: `packed_words == (1 << 23)/128 = 65,536`). For that profile the union bound
   behind Theorem L0+ exceeds 1 (log2 p_14 = +240.5). For circuits with 51,931 data words or more the
   route is impossible by counting. For the small key-switch authorization circuit (N = 2^13) a lemma of
   the proof is false. Measured d_x = 16 on every unopened level-0 row of 24 real-profile transcripts says
   nothing about an event of probability 2^-100.
2. **A4 (clear-view zero knowledge) is OPEN**, for the hybrid exactly as for the salted protocol. The
   absolute form of tier 2 is conditional on it. The relative form (the hybrid leaks nothing a salted
   proof does not) does not use it.
3. **Nothing of the rank theory is machine-checked.** Theorem L0+ is a paper proof with two readers; its
   matching tail is an outward-rounded numerical certificate. The Lean files check the two leaf hops for
   one public datum, an abstract two-tier composition, and arithmetic.
4. **The hybrid is not implemented.** The level-0 leaf without salt exists as an unapplied diff that was
   compiled and tested on a scratch copy, not code-reviewed.
5. Not covered at all: a prover that chooses its seeds, several proofs under one oracle, several openings
   of one commitment, the device and low-memory prover paths, soundness of the changed protocol, BLAKE2s
   as it is rather than as a random function, quantum queries.

What is established, for the stand-in (N = 2^15, 30,100 data words, 2,048 pads), one honest proof, ideal
hashes with a separate domain for the unsalted level-0 leaf:

* **Tier 1** (PROVED-MOD): Pr[E_0] <= 2^-114.13 + 2^-217, where E_0 := {some unopened level-0 row has
  d_x <= 1}. The user's bound is 2^-100.
* **Tier 2, relative** (PROVED-MOD, no A4): outside E_0, a hybrid proof and a converted salted proof of
  the same statement are indistinguishable up to Delta_rel = 2^-170.8 / 2^-134.8 / 2^-106.8 for
  Q = 2^64 / 2^100 / 2^128 hash queries. So the hybrid is zero knowledge whenever the salted protocol is.
* **Tier 2, absolute** (CONDITIONAL on A4): outside E_0, eps_int + 2^-171.9 / 2^-135.9 / 2^-107.9.
* The leaf terms alone are at the level of 32-byte salts or below it (section 7).
* The level-1 floor (two alias rows, 2^-65.7) does not enter: a salted leaf needs no property of its
  row (Lemma S; LEAN `Hybrid.hybrid_guess`).
* The pair clause is not needed (section 5).

**What exactly is missing for the criterion**, in order: (1) a first-tier bound for the real profiles:
either a matching tail that is uniform over the admissible block sets or a position-independent
admissible block set at 2,048 pads (section 10, items M1/M2), or 3,072 pads together with an
independent review of the transfer of Theorem L0+ (2^-113.19 claimed for the pinned Recovery circuit,
one author); for the large circuits at 2,048 pads and for the key-switch authorization circuit another
route altogether; (2) A4, for the absolute form only; (3) the implementation and its review; (4) a
reading of the bodies of the pre-BEEP layers to confirm that they never read the pads.

---------------------------------------------------------------------------------------------------
## 1. The hybrid protocol P_h

P_s := the protocol as coded today (both trees salted). P_h := P_s with these changes and no others
(`hyb-thm.md` section 2; code facts READ there and re-read by the reviewer).

(H1) **Level-0 tree.** No salt seed is drawn. The leaf of row i with lane values v_0..v_15 is

        leaf_0(i, v) = BLAKE2s-256[personalisation "HinokiB1"]( tag(i) || bytes(v) ),
        tag(i) = i as u64 little-endian followed by 24 zero bytes.

     The map (i, v) -> tag(i) || bytes(v) is injective. 288 input bytes, five compressions, as today.
     Nodes as today (`HinokiN1`).
(H2) **Level-1 tree.** Unchanged: seed from `random_seed()`, keyed salt stream, leaf
     `HinokiA1`(salt || row), 28 salts on the wire.
(H3) **Wire.** Level 0: opened rows, siblings, no salts. Level 1 unchanged.
(H4) **Transcript.** Nothing is absorbed in place of the level-0 salts; every other absorption, squeeze
     and grind as today.
(H5) **Verifier.** Level 0: leaf_0(position, row) for each opened row, then the multiproof check.
(H6) **Frame.** One more flag bit in the first frame byte (0xcf -> 0xef for the stand-in), so key
     digests and transcripts of P_s and P_h are disjoint.

Two variants of (H1) are covered by the theorem:

| variant | level-0 leaf | level-0 hop costs (outside E_0) | status of the hop |
|---|---|---|---|
| **position-bound** (the diff of section 9; recommended) | `HinokiB1`(tag(i) \|\| row) | (Q_B + 37)/2^256 | LEAN for one public datum (`Main.unsalted_leaf_hiding_position_bound`, d = 2) |
| position-free, own domain | `HinokiB1`(row) | (Q_B + 37) 131,035/2^256 + delta_0, delta_0 <= 2^-853.6 | LEAN for one public datum with delta_0 explicit (`Main.unsalted_leaf_hiding_weighted`); delta_0 bounded on PAPER (Lemma KP, Theorem PF) |

Required in both: **a personalisation of its own for the unsalted leaf.** The theorems treat the
level-0 leaf oracle H_B as independent of the salted leaf oracle H_A; reusing `HinokiA1` would leave
only the input length to separate them, which fails for lane counts (4, 2) and is not expressed by the
Lean model. Position binding is optional for the two-tier statement (it buys 17 bits in the per-query
coefficient, a hop that is machine-checked as it stands, and robustness for several proofs).

Proof bytes saved: 32 per level-0 query. Stand-in: 37 x 32 = 1,184 (RUN: fixed part of the opening
20,400 -> 19,216 bytes). Pinned Recovery-ladder profiles (38 level-0 queries): **38 x 32 = 1,216**. The
28 x 32 = 896 bytes of level-1 salts stay. The prover also stops generating the level-0 salt stream
(4 MiB at 2^17 rows, 8 MiB at 2^18) and draws one seed fewer.

---------------------------------------------------------------------------------------------------
## 2. Model, hypotheses, definitions (every hypothesis named)

F = GF(2^128). Sizes below are the stand-in's: level-0 tree 2^17 rows of 16 lanes, 37 opened, 131,035
hidden; level-1 tree 2^16 rows of 8 lanes, 28 opened, 65,508 hidden; 2,048 pads.

**(M_h) ideal-hash model.** Independent uniformly random functions: H (BLAKE2s under `HinokiS1`:
transcript finalisations, mixer digest, work hash); X (unkeyed expander; a squeeze is X(H(P))); X_k (one
independent stream per 256-bit key and label: pads, binary masks, BitZ pads, level-1 salts); H_A (salted
leaf, `HinokiA1`); H_B (level-0 leaf of P_h, `HinokiB1`); H_N (node). This is an idealisation of
BLAKE2s/BLAKE2Xs under personalisations and keys, not a statement about them. The distinguisher D knows
statement and witness, queries before and after it receives the proof, at most Q_T times H, Q_X times X
and the X_k together, Q_A, Q_B, Q_N times the others.

**(A2)** The n_seed secret seeds (pads, binary masks, BitZ pads, level-1 salts) and the mixer seed are
uniform, mutually independent, independent of the witness and of the oracles, fresh for the proof.

**(A3-read)** Code facts, READ: every field-valued BEEP disclosure is F-linear in the masked message;
every transcript absorbs the level-0 root R_0 before its first squeeze, at an offset fixed by the label
and the public statement; a squeeze is expand(finalize()); the work hash is over (digest, bits, nonce)
only; the level-1 root is absorbed before the level-0 positions are drawn; opened rows and siblings are
absorbed before the next grind; the only BEEP abort is x_0 = 0; the transcript of P_h has the same
sequence of finalisations as that of P_s. **And one fact that rests on argument lists only**: no
pre-BEEP prover message depends on the pads (`bitz`, `masked_binary_claim`, `ring_switch` receive the
witness, the padded witness and the binary masks; their bodies were read by nobody in this study).

**(A4) clear-view zero knowledge. OPEN.** There is an efficient S_int(statement), with access to the
mixer oracle only, whose output is eps_int-indistinguishable from the clear view (all field messages,
opened rows, raw challenge bytes and nonces; no digest, no salt) of an honest proof, against
distinguishers that know the witness and may run the tree-building and programming procedure Pi_h on
what they receive. The clear view has the same distribution D_int for P_s and P_h, so A4 for P_h is the
statement the salted protocol needs. Used by the absolute form only.

**Proposition IND** (INHERITED; `t100-indep.md` sections 3-5, one adversarial review in the previous
round; not re-derived in this round). In (M_h) under (A2), (A3-read), for the honest prover of one
proof, up to statistical distance eps_coll <= (E[C(n_fin, 2)] + 3)/2^256 <= 2^-217 (n_fin <= 2^20
finalisations): pad selection pi, scales, the 135 field challenges and the positions are mutually
independent; pi has the law of `Layout::visit` up to the factor 1 + 2^-37; the scales are uniform on
F \ {0}; the challenges are uniform given the positions. Its only schedule-dependent ingredient (Lemma
DI: the hash inputs of one proof are pairwise distinct strings) holds for P_h (`hyb-thm.md` 3.2,
checked by the reviewer against `transcript/mod.rs` and `beep/mod.rs`).

**Theorem L0+** (INHERITED from `t100-lvl0.md`; re-derived against the code by a second reader in
`hyb-inherit.md`, with an own row model that reproduces all 1,164 disclosed field elements of 3 real
proofs; formula, constants and the matching tail recomputed by the reviewer and again in
`models/hyb/consolidate/nums.py`; nothing machine-checked). Stand-in, 2,048 pads, in the product
experiment of Proposition IND, for every position set:

    Pr[E_0] <= c_P/(2^128 - 1) + (1 + 2^-37)( p_14 + sum_{j=1..14} p_{14-j} Q_j + Pr[E_D] p_11 + sum_{j=1..11} p_{11-j} Q_j )
            <= 2^-114.131,
    c_P = 13,768 (2^-114.251),  p_14 <= 2^-117.7784,  p_11 <= 2^-89.3227,  Pr[E_D] <= 2^-99.9732,
    Q_j = 131,035 C(1192, j)/(2^128 - 1)^j  (Q_1 = 2^-100.781).

What it inherits (all re-derived in `hyb-inherit.md`, verdict CORRECT or CORRECT WITH REPAIR of text):
row and lane tables, identities (I0)-(I3), Theorem F, Lemma P, Theorem R+, Lemma T, Proposition C,
Lemmas 5.1 and 5.2, the degree counts, the matching union bound, the E_D bound. Not re-derived by the
reviewer: Theorem F, Lemma 5.1, Proposition C, the degree counts 39 / 15 / 18.

**Lemma K** (INHERITED, reviewed in the previous round): for every level-0 row and every pad
selection, E[max_sigma Pr[row = sigma | mixer]] <= 2^-256 (1 + 2^-760). No rank hypothesis.

**Definitions.** omega = public datum (mixer seed, challenges, positions; a function of the proof).
V = V(omega): the matrix of all clear BEEP values, 1,164 rows = 2 + 44 + 14 + 2 + 592 + 30 + 256 + 224
(header, DEEP folds 0-3, fold coefficients, level-1 pins, 37 opened level-0 rows, DEEP folds 4-6, final
words, 28 opened level-1 rows in 8-lane form). G: pads -> message. d_x := rank[VG; R_x G] - rank(VG)
for an unopened level-0 row x with lane functionals R_x.

    E_0(omega) := some unopened level-0 row x has d_x <= 1.

E_0 is a function of omega, computable from a proof in polynomial time. It contains "some unopened
level-0 row is class S or class B" (d_x = 0), so it is slightly larger than the event of the user's
criterion ("not class S and d_x <= 1"); outside E_0 no unopened level-0 row is class S, and the
simulator classifies no row. **Level-1 rows do not occur in E_0.**

**Abort.** All experiments are conditioned on x_0 != 0 (the caller's retry); probability 2^-128 per
attempt, independent of the witness; factor 1/(1 - 2^-128) not written.

---------------------------------------------------------------------------------------------------
## 3. Theorem HYB (the hybrid's two-tier theorem)

Setting: P_h with the position-bound leaf (H1); stand-in profile; 2,048 pads; one proof; honest prover;
stock prover path; model (M_h); hypotheses (A2), (A3-read); Proposition IND, Theorem L0+ and Lemma K as
inherited. Fix (statement, witness) and a distinguisher D with query counts Q_T, Q_X, Q_A, Q_B, Q_N.
n_g = number of grinds of the whole proof (18 in the opening), n_fin = number of finalisations.

**(Tier 1; PROVED-MOD the inherited results.)**

    Pr_real(P_h)[E_0]  <=  eps_bad0 + eps_coll  <=  2^-114.13 + 2^-217.

**(Tier 2, relative; PROVED-MOD the same; A4 NOT used.)** There is an efficient conversion Conv, using
the statement and the proof only, such that for pi_h an honest proof of P_h and pi_s an honest proof of
P_s, each with its oracles,

    | Pr[D(pi_h) = 1 and not E_0] - Pr[D(Conv(pi_s)) = 1 and not E_0] |  <=  Delta_rel,

    Delta_rel := eps_prg + eps_fs^h + eps_salt1 + eps_leaf0              (hybrid side)
               + eps_prg^s + eps_fs^s + eps_conv                          (salted side)

    eps_prg   = n_seed Q_X / 2^256
    eps_fs^h  = Q_B 2^-256 (1 + 2^-760) + ( 17 Q_N + (1 + n_g) Q_T + n_fin (Q_X + 1) ) / 2^256
    eps_salt1 = ( (Q_A + 28) 65,508 + C(65,508, 2) ) / 2^256      = (Q_A + 28) 2^-240.0006 + 2^-225.001
    eps_leaf0 = (Q_B + 37) / 2^256
    eps_prg^s = (n_seed + 1) Q_X / 2^256
    eps_fs^s  = Q_A 2^-256 + ( 17 Q_N + (1 + n_g) Q_T + n_fin (Q_X + 1) ) / 2^256
    eps_conv  = ( 2^17 Q_A + (2^17 - 1) Q_N + Q_T + 2 ) / 2^256.

Consequently, for any simulator S_s of P_s in the programmable model, S_h := Conv o S_s satisfies

    | Pr[D(pi_h) = 1 and not E_0] - Pr[D(S_h) = 1 and not E_0] |  <=  eps_s(D_s) + Delta_rel,

where eps_s(D_s) is the advantage against S_s of the distinguisher D_s = "Conv, then E_0, then D", which
makes at most Q_T + 2 n_fin queries to H, Q_X + n_fin to X, Q_A + 65 to H_A and Q_N + 2^17.6 + 65 x 17 to
H_N. This asserts nothing absolute: it does not say that either protocol is zero knowledge.

**(Tier 2, absolute; CONDITIONAL on A4.)** With S_h := Pi_h o S_int (section 4),

    | Pr_real[D = 1 and not E_0] - Pr_sim[D = 1 and not E_0] |
        <=  Delta_h := eps_int + eps_prg + eps_fs^h + eps_salt1 + eps_leaf0,

eps_int the error of A4 against the distinguisher "Pi_h, then E_0, then D".

**(Unconditional forms.)** Applying tier 2 to D and to its complement,

    | Pr_real[D = 1] - Pr_sim[D = 1] |  <=  Delta + eps_bad0 + eps_coll,

with Delta = Delta_h (absolute, CONDITIONAL on A4) or eps_s + Delta_rel (against Conv o S_s; eps_s the
larger of the two advantages). Only the honest-prover probability of E_0 enters. (The composition step
is LEAN in abstract form, `TwoTier.two_tier_real_le`; `hyb-thm.md` states the weaker eps + 2 Delta.)
Conditional on not E_0: at most 2 Delta/(1 - eps_bad0 - eps_coll) (LEAN abstract:
`TwoTier.two_tier_conditional_le`).

**(Position-free variant.)** With leaf_0 = `HinokiB1`(row): the same statements with the same bad event
E_0 and eps_leaf0 replaced by

    eps_leaf0^pf = (Q_B + 37) 131,035 / 2^256 + delta_0,      delta_0 <= 2^-853.6      (section 5).

In words. Outside an event of probability 2^-114.13, which is a function of public data, the hash
terms of the hybrid are (query count) x (at most 2^17.6 + n_fin)/2^256 plus a constant 2^-225.0. That is
the level of 32-byte salts: the salted protocol's own leaf terms in the same model are
(Q + 65) 2^-238.42 + 2^-221.83.

---------------------------------------------------------------------------------------------------
## 4. Proof (hops; full text in `hyb-thm.md` sections 4-6, each hop checked by the reviewer)

**The procedure Pi_h(z)**, z a clear view. (1) Level 1: draw 28 uniform salts; opened leaves
H_A(salt || row); every unopened leaf a uniform digest; build tree, root R_1, multiproof with H_N.
(2) Level 0: opened leaves H_B(tag(p) || row_p); every unopened leaf a uniform digest; build tree, R_0,
multiproof. (3) Recompute the transcript inputs p'_i; for each finalisation draw a fresh digest g_i and
program H(p'_i) := g_i, X(g_i) := a stream beginning with the recorded answer, and the work-hash values
consistent with the recorded nonces; output the failure symbol if a point is already defined.
(4) Output the proof. It classifies no row and evaluates no rank.

**Tier 1 (Proposition T1).** By Proposition IND the law of omega under the honest prover of P_h is
within eps_coll of its law in the product experiment; the leaf and node oracles do not occur in omega;
Theorem L0+ applies there. Theorem L0+ is about the full linear view: its d_x is taken modulo all 1,164
rows of V, which include the 224 lanes of the opened level-1 rows, the 2 level-1 pins, the DEEP rows of
folds 4-6 and the 256 final words, and it holds for every level-1 position set. Not used: the alias
floor (Proposition FL), E_GP, (K_x), the 662-pad matching, H-pos, Theorems GP7/GP6'.

**Tier 2.** D' := replay the verifier, compute omega, output 0 on E_0, else run D.

| hop | what changes | cost | proved by |
|---|---|---|---|
| G_0 -> G_1 | keyed streams -> uniform strings (pads, masks, level-1 salts) | eps_prg | PROVED in (M_h): D must query a keyed stream at a secret seed |
| G_1 -> G_2 | challenge derivation made private, then programmed (Lemma F) | eps_fs^h | PROVED in (M_h). Path argument from R_0 down to one fixed level-0 leaf (17 nodes), Lemma K for that leaf; X at one of n_fin fresh digests; work inputs contain a fresh digest. The prover's own evaluation of X at the mixer digest counts as one more early query: **Q_X + 1** |
| G_2 -> G_3 | hidden level-1 leaf digests -> uniform (Lemma S) | eps_salt1 | PROVED; instance of LEAN `LeafHiding.leafHiding_abs` with hidden "rows" (salt, row); the guessing bound is 2^-256 because the hidden salt is independent of the view; **no property of the level-1 rows is used**. Joint form LEAN: `Hybrid.hybrid_guess`, `hybrid_leaf_hiding_pr` |
| G_3 -> G_4 | hidden level-0 leaf digests -> uniform (Lemma B), on each omega outside E_0 | eps_leaf0 | LEAN for one public datum: `Main.unsalted_leaf_hiding_position_bound`, d = 2, hypothesis d_x >= 2 = "omega not in E_0"; averaging over omega on PAPER (abstract form LEAN: `TwoTier.averaging_const`) |
| G_4 -> G_5 | clear view from D_int -> clear view from S_int | eps_int | **A4, OPEN** |

**Where the level-1 salts interact with the rest (the question that was open).** Exactly one place.
The level-0 hop conditions on the linear view only, and its reduction may use only randomness
independent of the pads. A hidden salted level-1 digest H_A(s_y, X_{1,y}) depends on the pads through
the row X_{1,y}; for a fixed table of H_A it carries information on the row. So the level-0 hop must
not have the true level-1 digests in its input. Doing the salted hop first removes the dependence:
afterwards the hidden level-1 digests are uniform values independent of the pads, and R_1, the inner
nodes and the siblings are functions of those, the opened rows, the opened salts and H_N. The order
"salted hop, then level-0 hop" is necessary and sufficient (reviewer); one joint application of the leaf
lemma to both families is equivalent and is what `Hybrid.lean` formalises. Everything else of level 1
(opened rows, pins, DEEP values, final words) is linear and already inside V and inside Theorem L0+;
the opened salts are uniform strings from a separate seed; R_1 inside the transcript only changes hash
inputs, whose answers are fresh in D_int whatever the inputs are. The salts enter no other hash and no
other transcript input except as absorbed bytes after which nothing is squeezed.

**Inner nodes.** Both experiments of each leaf hop apply the same procedure (build the tree with H_N,
emit the multiproof) to a vector of leaf digests; node hashes are queries to H_N and do not enter the
leaf hit count. No term. (A lazy simulator that draws sibling digests directly would pay
Q_N 2^17.6/2^256; Lemma N. Not used.)

**Relative form (Theorem REL).** Conv(pi_s): replay the P_s verifier; keep the clear view z, the digests
g_i = H(p_i) and the 28 level-1 salts; discard R_0, R_1, all siblings and the 37 level-0 salts; build
both trees as Pi_h does; program H(p'_i) := g_i at the P_h transcript inputs (X(g_i) and the work
points contain g_i and not the transcript string, so they are shared). Hybrid side: G_0..G_4 above.
Salted side: PRG hop (n_seed + 1 streams), Lemma F for P_s, then a first-hit argument: the only
residue of the salted run is H(p_i) = g_i at inputs containing the discarded salted root R_0, whose
2^17 leaves carry independent uniform salts that occur nowhere else; cost eps_conv. A4 is used nowhere:
both ends are real distributions meeting in the common game G_4 = Pi_h(z), z from D_int (reviewer:
"looked for a hidden use of A4 or of a clear-view simulator; there is none").

---------------------------------------------------------------------------------------------------
## 5. The pair clause: resolved, not assumed

Earlier notes put "two hidden rows of one tree have pair rank <= 1" into the bad event for a
position-free leaf hash and recorded "no bound exists". Resolution (`hyb-pair.md`; re-derived by the
reviewer against `Layout::visit`, `mask`, `evaluate_rows`, `NovelBasis` with own field code):

* The collision term of the leaf lemma is `collCount` = #{prover coins : hidden rows not pairwise
  distinct}, an **unconditional** probability over the pads (read in LEAN `LeafHiding.leafHiding_abs`,
  `Main.unsalted_leaf_hiding_weighted`). The pair rank modulo the view was a sufficient condition, not
  the needed one.
* **Lemma C (PROVED).** For fixed (omega, data), Pr_r[row_x = row_y] is 0 or |F|^-rho_xy with
  rho_xy := rank((R_x + R_y) G), a function of the mixer only.
* **Lemma KP (PROVED; every pair, every pad selection, no positional exception).** With the scales
  independent and uniform on F \ {0}: Pr[rho_xy <= k - 1] <= (k/(2^128 - 1))^floor(16/k), k = 1..16.
  Proof idea: the difference of the evaluation vectors has entry u_1 = from_bits(x xor y) != 0 at word 1
  (X_0 = 1, X_1(alpha) = alpha); the k x k minor on a lane group and the pads of word 1 is u_1^k at
  scales 0, of degree <= k in the scales of that lane group; Schwartz-Zippel on (F \ {0})^n; disjoint
  lane groups have disjoint variables. Hence E|F|^-rho_xy <= 2^-886.63.
* **Theorem PF (PROVED in (M_h), (A2); PAPER, not in Lean).** For a distinguisher that outputs 0 on
  E_0, the position-free level-0 hop costs at most (Q_B + 37) 131,035/2^256 + delta_0,
  delta_0 := Pr[two distinct level-0 rows are equal] <= C(2^17, 2) 2^-886.63 < 2^-853.6. No condition on
  pairs enters the bad event.

So for the hybrid the pair clause is discharged for the level-0 tree, and it never arises for the
level-1 tree (salted). With the position-bound leaf (H1) there is no collision term at all.

Also correct and not needed by any hop (`hyb-pair.md` Theorem PR, `hyb-thm.md` Proposition PAIR; derived
twice independently; counts recomputed by the reviewer; inherits everything Theorem L0+ inherits): the
event "some pair of unopened level-0 rows has pair rank <= 1 modulo the view" has probability
<= 2^-114.13, and its union with E_0 has the same bound.

---------------------------------------------------------------------------------------------------
## 6. Scope: which profiles the theorem is about

The stand-in is `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`: N = 2^15, 37 / 28 queries. No
production circuit found in the repository has this geometry. The pinned circuits (`hyb-scope.md`
section 2; data sizes printed by the repository's own tests on a scratch copy with one debug line; the
first line confirmed by the fixture assertion):

| circuit | data words | N | level-0 rows / queries | tier-1 bound at 2,048 pads (the code) | at 3,072 pads (constant changed; transfer by one author, NOT independently verified) | measured d_x of all unopened level-0 rows (real prover) |
|---|---|---|---|---|---|---|
| **unit-test stand-in** | 30,100 | 2^15 | 2^17 / 37 | **2^-114.13** PROVED-MOD | 2^-113.17 (moves to N = 2^16) | 16 on 22 transcripts |
| **IronwoodJoinSplit<2>, pinned Recovery key** | 30,916 | 2^16 | 2^18 / 38 | **none**: matching union bound > 1 (log2 p_14 = +240.5; re-run by the reviewer) | 2^-113.19 | 16 on 24 (2,048 pads) and 20 (3,072) |
| OrchardRecovery | 34,525 | 2^16 | 2^18 / 38 | none (same reason) | 2^-113.27 | 16 on 4 |
| SaplingRecovery | 51,931 | 2^16 | 2^18 / 38 | none: route impossible (1,114 matched pads needed, 1,024 spendable) | 2^-113.79 | 16 on 4 |
| payment, first key | 62,280 | 2^16 | 2^18 / 38 | none: impossible | 2^-114.22 | 16 on 6 |
| IronwoodJoinSplit<5> | 69,332 | 2^17 | 2^19 / 38 | none: impossible | 2^-112.65 | 16 on 3 |
| payment, second key | 100,656 | 2^17 | 2^19 / 38 | none: impossible | 2^-113.27 | not run |
| key-switch validity | 114,581 | 2^17 | 2^19 / 38 | none: impossible | 2^-113.67 | 16 on 3 |
| key-switch authorization (ladder 4-7~12-11) | 3,692 | 2^13 | 2^13 / 58 | none: Lemma 5.1 of L0+ fails (too few blocks; its conclusion is false on the transcripts computed) | none | 15 on 20 (2,048); 16 on 20 (3,072) |

Why the stand-in's proof does not carry over at 2,048 pads: N = 2^16 has two more slice vectors (63
instead of 61), so the reserve grows from 992 to 1,024 pads and the spendable pads drop from 1,056 to
1,024; the term of the union bound for "all words of a block set land in reserved pads" grows by about
e^+109 per 16 reserved pads. In the stand-in that family sits at e^-114.9 against a dominant e^-81.8; it
is the term that explodes. Control: stand-in reserve with 242 mixed blocks gives 2^-117.26, so the
cause is the reserve, not the block count. The stand-in bound is one slice vector away from the same
failure. "13 units of slack" in the earlier notes is rank slack, not probability slack: the same proof
gives 2^-108.17 for d_x >= 3 and 2^-98.71 for d_x >= 4.

This is a failure of the proof technique, not an observed leak. Every generic conclusion of L0+ is
observed on the real-profile transcripts (MEASURED), and d_x = 16 throughout.

Tier 2 on the real profiles: the hops are profile-free in form. Outside E_0 the same statements hold
with 38 opened level-0 leaves, tree depth 18 or 19 and the hidden-leaf counts of the profile (per query
2^-239.0 and constant 2^-223.0 for the salted level-1 hop at N = 2^16). This is the reviewer's and my
reading of the proofs, **not a re-derivation at N = 2^16 or 2^17**; Lemma KP uses word 1 and the mixer
rule only and reads the same way (delta_0 <= 2^-851.6 at N = 2^16), not re-run there.

Side observation that supports keeping the level-1 salts: on the key-switch authorization profile at
2,048 pads every unopened level-1 row is class S (d = 0, MEASURED). There the level-1 salts are the
only thing hiding those leaves.

---------------------------------------------------------------------------------------------------
## 7. The bound outside the bad event, in numbers

Exact rationals, `models/hyb/consolidate/nums.py` (agrees with `hyb-thm` `hybnum.log` and the reviewer's
`nums.log`). All query counts equal to Q, n_seed = 6, n_g = 64, n_fin = 2^20 (stated, not measured).

Leaf terms alone, stand-in:

| protocol | per leaf-hash query | constant per proof |
|---|---|---|
| salted today (both trees) | 196,608/2^256 = 2^-238.42 | 2^-221.83 |
| hybrid, position-bound level-0 leaf | level 1: 2^-240.00; level 0: 2^-256 | 2^-225.00 |
| hybrid, position-free level-0 leaf, own domain | level 1: 2^-240.00; level 0: 2^-239.00 (sum 2^-238.42) | 2^-225.00 + 2^-853.6 |

Composed, stand-in, position-bound leaf (position-free in brackets):

| Q | hash part of Delta_h (absolute; add eps_int, A4) | Delta_rel (relative; no A4) | leaf terms, hybrid | leaf terms, salted today |
|---|---|---|---|---|
| 2^64 | 2^-171.91 (2^-171.75) | 2^-170.79 (2^-170.71) | 2^-176.00 (2^-174.42) | 2^-174.42 |
| 2^100 | 2^-135.91 (2^-135.75) | 2^-134.79 (2^-134.71) | 2^-140.00 (2^-138.42) | 2^-138.42 |
| 2^128 | 2^-107.91 (2^-107.75) | 2^-106.79 (2^-106.71) | 2^-112.00 (2^-110.42) | 2^-110.42 |

The hash parts are dominated by the Fiat-Shamir term n_fin (Q_X + 1)/2^256 = Q 2^-236 (an early query
to the unkeyed expander at one of 2^20 transcript digests). It is a property of the transcript
construction, is the same with salts, and is not in the last two columns.

For the real N = 2^16 geometry the same formulas (carried over, section 6) give hash part of Delta_h
2^-171.83 / 2^-135.83 / 2^-107.83 and Delta_rel 2^-170.61 / 2^-134.61 / 2^-106.61; **there tier 1 is
not proved, so these are not a two-tier statement.**

---------------------------------------------------------------------------------------------------
## 8. Repairs applied and claims cut

| # | where | defect | action |
|---|---|---|---|
| R1 | Lean `HybridNumbers.tier1_total` | hypothesis `p 14 <= 0.5824 * 2^-117` (3.5053e-36) is violated by the notes' own p_14 (3.5076e-36 logged; certified <= 2^-117.7784 = 3.5089e-36). The theorem could not be applied to the certified tail | **fixed in the repository file**: 0.5832 in `h14`, `hsum`, the `calc`; `exponent_brackets` now proves 2^-117.7784 <= 0.5832 * 2^-117; new `p14_certified_exceeds_5824` records both facts. Conclusion `< 0.9138 * 2^-114` unchanged. `lake build` passes (6703 jobs), 97 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]` |
| R2 | `hyb-thm.md` displays of eps_fs^h, eps_fs^s, Delta_h, Delta_rel | bare Q_X where the proof needs Q_X + 1 (mixer digest) | written n_fin (Q_X + 1) in section 3 here. Numerically invisible |
| R3 | `hyb-thm.md` section 7; header of `Hybrid.lean`; gap list of `hyb-lean.md`; `formal/README.md` | "pair clause OPEN / unbounded / in the bad event" | superseded by Theorem PF: bad event E_0 unchanged, delta_0 <= 2^-853.6 (section 5). Lean comments and README updated. Proposition PAIR / Theorem PR kept as correct but unused |
| R4 | all five notes, the task statement, Lean header, README | "Recovery stand-in" read as the Recovery circuit | every headline here says "unit-test stand-in (N = 2^15)"; real profiles have 38 level-0 queries and save 1,216 bytes, not 1,184; Lean `salt_bytes_real` added |
| R5 | `hyb-scope.md` 1.2 | "all 131,072 committed level-0 rows against the harness encoder" | that line compares two code paths of the crate (direct row evaluation against its own FFT); it is not model against prover. Relabelled in section 11 |
| R6 | `t100-lvl0.md`, `target100.md` | "13 units of slack" | rank slack only (section 6) |
| R7 | `row-condition.md` 6, `t100-lvl0.md` 7.2 (text) | the matching union as written lacks the constraint h <= 236 - ceil(j/8); without it the sum is 2^+1424 | the scripts have the constraint; text repair recorded in `hyb-inherit.md` 6.1; numbers unchanged |

Cut (not claimed anywhere in this note or in the document):

* "The hybrid meets the two-tier criterion" without the qualifier "for the unit-test stand-in".
* Any first-tier number for a pinned circuit at 2,048 pads.
* The 3,072-pad transfers as results: they are one author's re-reading with recomputed constants.
* "The row model was compared with the executing prover" for anything beyond the BEEP-layer map
  pads -> (view, level-0 rows) (section 11).
* A single Lean theorem for the hybrid's mixed coefficient: none exists (`Hybrid.hybrid_position_bound`
  needs both leaf hashes position-bound). The coefficient comes from two existing Lean theorems in two
  hops, instantiated on paper.

---------------------------------------------------------------------------------------------------
## 9. The code change (NOT APPLIED)

`models/hyb/thm/hybrid.clean.diff`; 126 insertions, 47 deletions in `src/pcs/beep/mod.rs`,
`src/pcs/commitment.rs`, `src/pcs/mod.rs`. `git apply --check` passes at the repository root (re-run in
this consolidation). RUN on a scratch copy (`models/hyb/thm/`): `cargo test` of the copied modules 39
passed, 0 failed, 1 ignored; 6 honest hybrid proofs of the stand-in verify; 258 or 259 single-bit
corruptions per proof, truncation and extension by 32 bytes all rejected; the same with the low-memory
commit path forced (2 proofs). Not run: the full crate test suite, the device prover, other crates.
Not reviewed as code.

What it does: `commit_salted` takes `Option<Seed>`; without a seed each leaf hashes a 32-byte position
tag in place of the salt under the new personalisation `HinokiB1`; the level-1 commit still passes a
seed; `prove_or_verify` neither sends nor reads nor absorbs level-0 salts; `accepts_proof_len` counts
salts for levels above 0 only; frame flag 0b1110_0000.

What must follow if it is applied: the pinned frames, the pinned key digests
(`proof/tests/binary_circuit.rs`), the stored proof fixtures (`words.proof`, the Orchard fixtures) and
the size constants of other crates must be regenerated; on the device path the seed draw counter shifts
by one, so byte-for-byte prover comparison tests change on both sides. Soundness of P_h was not
examined beyond the remark that Merkle binding does not use the salt.

```diff
diff -ru a/crates/hinoki/src/pcs/beep/mod.rs b/crates/hinoki/src/pcs/beep/mod.rs
--- a/crates/hinoki/src/pcs/beep/mod.rs
+++ b/crates/hinoki/src/pcs/beep/mod.rs
@@ -23,8 +23,9 @@
 const MIN_SLACK_LOG: u8 = 8;
 const MAX_SLACK_LOG: u8 = 14;
 const FIRST_FOLD_LOG: usize = 4;
-// The transcript frame binds both the masked and compact profile flags.
-const COMPACT_MASK_FLAGS: u8 = 0b1100_0000;
+// The transcript frame binds both the masked and compact profile flags, and
+// the flag for a first tree whose leaves bind positions and carry no salts.
+const COMPACT_MASK_FLAGS: u8 = 0b1110_0000;
 const BINDING_SAMPLES: usize = 2;
 const BINDING_BYTES: usize = BINDING_SAMPLES * size_of::<F>();
 pub(crate) struct Binding {
@@ -172,15 +173,18 @@
         let mut fixed = fields * size_of::<F>()
             + 2 * (folds + levels) * size_of::<u64>()
             + (levels - 1) * size_of::<Hash>();
-        // Each queried row carries a salt. Only the multiproof sibling
-        // count depends on the transcript and is checked exactly in verify.
+        // Each queried row after the first tree carries a salt. Only the
+        // multiproof sibling count depends on the transcript and is checked
+        // exactly in verify.
         let mut min = 0;
         let mut max = 0;
         let mut log = self.packed_log;
         for (level, geometry) in self.levels.iter().enumerate() {
             let security = self.security(&self.params(level, log), level);
             let (lo, hi) = commitment::sibling_bounds(security.queries, security.positions);
-            fixed += security.queries * size_of::<Seed>();
+            if level > 0 {
+                fixed += security.queries * size_of::<Seed>();
+            }
             min += lo;
             max += hi;
             log -= geometry.lanes_log;
@@ -429,8 +433,10 @@
     agreement + 1
 }
 
-pub(super) fn commit(params: Code, message: &[F]) -> Option<Oracle> {
-    Some(params.commit_salted(message, random_seed()?))
+/// Commit to `message`. Only a tree after the first salts its leaves.
+pub(super) fn commit(params: Code, message: &[F], salted: bool) -> Option<Oracle> {
+    let seed = if salted { Some(random_seed()?) } else { None };
+    Some(params.commit_salted(message, seed))
 }
 
 #[cfg(all(test, feature = "device-key"))]
@@ -907,7 +913,7 @@
             let new_params = policy.params(level + 1, log);
             let new_security = policy.security(&new_params, level + 1);
             let new_oracle = match &witness {
-                Some(state) => Some(commit(new_params, &state.message)?),
+                Some(state) => Some(commit(new_params, &state.message, true)?),
                 None => None,
             };
             let new_root =
@@ -950,14 +956,23 @@
         let siblings = transcript.framed_bytes(hash_count, || {
             witness.as_ref().unwrap().oracle().open(&indices)
         })?;
-        let salts = transcript.framed_bytes(indices.len(), || {
-            witness.as_ref().unwrap().oracle().salts(&indices)
-        })?;
-        let leaf_hashes: Vec<_> = opened
-            .chunks_exact(width)
-            .zip(&salts)
-            .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
-            .collect();
+        // The first tree's leaves bind their positions and carry no salts.
+        let leaf_hashes: Vec<_> = if level == 0 {
+            opened
+                .chunks_exact(width)
+                .zip(&indices)
+                .map(|(row, &position)| commitment::hash_bound_leaf(row, position))
+                .collect()
+        } else {
+            let salts = transcript.framed_bytes(indices.len(), || {
+                witness.as_ref().unwrap().oracle().salts(&indices)
+            })?;
+            opened
+                .chunks_exact(width)
+                .zip(&salts)
+                .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
+                .collect()
+        };
         if !commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings) {
             return None;
         }
@@ -1162,8 +1177,8 @@
     fn smaller_compact_profile_counts_distinct_queries_and_mask_views() {
         let default = Policy::new(15, [6, 8], 18, 3, 30_000, None).unwrap();
         let smaller = Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10])).unwrap();
-        assert_eq!(default.frame(), [0xcf, 18, 4, 6, 3, 8]);
-        assert_eq!(smaller.frame(), [0xcf, 18, 4, 0x76, 3, 0x38]);
+        assert_eq!(default.frame(), [0xef, 18, 4, 6, 3, 8]);
+        assert_eq!(smaller.frame(), [0xef, 18, 4, 0x76, 3, 0x38]);
         assert_eq!(smaller.packed_words(), default.packed_words());
         assert_eq!(smaller.final_log(), default.final_log());
         assert_eq!(default.view_count(), 1182);
@@ -1173,8 +1188,9 @@
         let second = smaller.security(&smaller.params(1, 11), 1);
         assert_eq!((first.queries, second.queries), (37, 28));
         // The opening carries 1,134 fields, 18 nonces, one new root and
-        // 65 salts. The two trees need 15..=434 and 12..=312 siblings.
-        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 65 * 32;
+        // the 28 salts of the second tree. The two trees need 15..=434 and
+        // 12..=312 siblings.
+        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 28 * 32;
         let min = fixed + (15 + 12) * size_of::<Hash>();
         let max = fixed + (434 + 312) * size_of::<Hash>();
         assert!(smaller.accepts_proof_len(min));
diff -ru a/crates/hinoki/src/pcs/commitment.rs b/crates/hinoki/src/pcs/commitment.rs
--- a/crates/hinoki/src/pcs/commitment.rs
+++ b/crates/hinoki/src/pcs/commitment.rs
@@ -117,8 +117,9 @@
     }
 
     /// Hash each coset as it is encoded. Keep the message and salt seed so
-    /// sampled rows can be regenerated after the root is bound.
-    pub(super) fn commit_salted(self, message: &[F], seed: Seed) -> Oracle {
+    /// sampled rows can be regenerated after the root is bound. Without a
+    /// seed each leaf binds its position in place of a salt.
+    pub(super) fn commit_salted(self, message: &[F], seed: Option<Seed>) -> Oracle {
         assert_eq!(message.len(), 1 << self.message_log);
         let log = self.message_log - self.lanes_log;
         if crate::lowmem::active() && log > 0 {
@@ -145,10 +146,8 @@
                 &twiddles,
             );
 
-            let mut stream = crate::suite::salts(&seed);
-            stream.set_position((first_row * size_of::<Seed>()) as u64);
-            stream.fill(salts.as_flattened_mut());
-            hash_salted_leaves(block, salts, self.lanes(), leaves);
+            fill_leaf_tags(&seed, first_row, salts);
+            hash_salted_leaves(block, salts, self.lanes(), seed.is_some(), leaves);
         };
         #[cfg(feature = "multicore")]
         leaves
@@ -175,7 +174,7 @@
 
     /// [`Self::commit_salted`] keeping only the tree above the coset roots.
     /// Queried cosets are encoded and hashed again when opened.
-    fn commit_salted_roots(self, message: &[F], seed: Seed) -> Oracle {
+    fn commit_salted_roots(self, message: &[F], seed: Option<Seed>) -> Oracle {
         let log = self.message_log - self.lanes_log;
         let cosets = self.positions() >> log;
         let source = RowSource::Salted {
@@ -450,19 +449,53 @@
 
 const NODE_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiN1";
 const SALTED_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiA1";
+// Leaves that bind their position carry no salt and use their own domain.
+const BOUND_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiB1";
 
 static NODE_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(NODE_PERSONAL));
 #[cfg(test)]
 static LEAF_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(b"HinokiL1"));
 static SALTED_LEAF_HASHER: LazyLock<blake2s_simd::State> =
     LazyLock::new(|| tree_domain(SALTED_LEAF_PERSONAL));
+static BOUND_LEAF_HASHER: LazyLock<blake2s_simd::State> =
+    LazyLock::new(|| tree_domain(BOUND_LEAF_PERSONAL));
+
+/// The 32 bytes hashed before the row at `position` of a tree without salts.
+fn position_tag(position: usize) -> Seed {
+    let mut tag = [0; size_of::<Seed>()];
+    tag[..size_of::<u64>()].copy_from_slice(&(position as u64).to_le_bytes());
+    tag
+}
+
+/// Fill the 32 bytes hashed before each row from `first_row` on: its secret
+/// salt, or without a seed its position.
+fn fill_leaf_tags(seed: &Option<Seed>, first_row: usize, tags: &mut [Seed]) {
+    match seed {
+        Some(seed) => {
+            let mut stream = crate::suite::salts(seed);
+            stream.set_position((first_row * size_of::<Seed>()) as u64);
+            stream.fill(tags.as_flattened_mut());
+        }
+        None => {
+            for (i, tag) in tags.iter_mut().enumerate() {
+                *tag = position_tag(first_row + i);
+            }
+        }
+    }
+}
 
 #[cfg(test)]
 fn hash_leaves(codeword: &[F], lanes: usize) -> Vec<Hash> {
     codeword.par_chunks_exact(lanes).map(hash_leaf).collect()
 }
 
-fn hash_salted_leaves(codeword: &[F], salts: &[Seed], lanes: usize, leaves: &mut [Hash]) {
+fn hash_salted_leaves(
+    codeword: &[F],
+    salts: &[Seed],
+    lanes: usize,
+    salted: bool,
+    leaves: &mut [Hash],
+) {
     #[cfg(any(
         all(
             target_arch = "aarch64",
@@ -475,12 +508,12 @@
         match lanes {
             8 => {
                 return hash_salted_leaves_batched::<8, { padded_leaf_bytes(8) }>(
-                    codeword, salts, leaves,
+                    codeword, salts, salted, leaves,
                 );
             }
             16 => {
                 return hash_salted_leaves_batched::<16, { padded_leaf_bytes(16) }>(
-                    codeword, salts, leaves,
+                    codeword, salts, salted, leaves,
                 );
             }
             _ => (),
@@ -490,7 +523,7 @@
         .par_chunks_exact(lanes)
         .zip(salts)
         .zip(leaves)
-        .for_each(|((row, salt), leaf)| *leaf = hash_salted_leaf(row, salt));
+        .for_each(|((row, salt), leaf)| *leaf = hash_tagged_leaf(row, salt, salted));
 }
 
 #[cfg(any(
@@ -516,8 +549,14 @@
 fn hash_salted_leaves_batched<const LANES: usize, const PADDED: usize>(
     codeword: &[F],
     salts: &[Seed],
+    salted: bool,
     leaves: &mut [Hash],
 ) {
+    let personal = if salted {
+        SALTED_LEAF_PERSONAL
+    } else {
+        BOUND_LEAF_PERSONAL
+    };
     let (rows, row_tail) = codeword
         .as_chunks::<LANES>()
         .0
@@ -543,12 +582,12 @@
             batch::hash_padded(
                 &input,
                 size_of::<Seed>() + LANES * size_of::<F>(),
-                SALTED_LEAF_PERSONAL,
+                personal,
                 out,
             );
         });
     for ((leaf, row), salt) in leaf_tail.iter_mut().zip(row_tail).zip(salt_tail) {
-        *leaf = hash_salted_leaf(row, salt);
+        *leaf = hash_tagged_leaf(row, salt, salted);
     }
 }
 
@@ -605,8 +644,21 @@
 }
 
 pub(super) fn hash_salted_leaf(row: &[F], salt: &Seed) -> Hash {
-    let mut hash = SALTED_LEAF_HASHER.clone();
-    hash.update(salt);
+    hash_tagged_leaf(row, salt, true)
+}
+
+/// The leaf of a tree without salts: the row's position, then the row.
+pub(super) fn hash_bound_leaf(row: &[F], position: usize) -> Hash {
+    hash_tagged_leaf(row, &position_tag(position), false)
+}
+
+fn hash_tagged_leaf(row: &[F], tag: &Seed, salted: bool) -> Hash {
+    let mut hash = if salted {
+        SALTED_LEAF_HASHER.clone()
+    } else {
+        BOUND_LEAF_HASHER.clone()
+    };
+    hash.update(tag);
     hash_row(hash, row)
 }
 
@@ -626,7 +678,7 @@
     Encoded(Vec<F>),
     Salted {
         message: Vec<F>,
-        seed: Seed,
+        seed: Option<Seed>,
     },
 }
 
@@ -661,11 +713,9 @@
         &twiddles,
     );
     let mut salts = vec![[0; size_of::<Seed>()]; rows_per_coset];
-    let mut stream = crate::suite::salts(seed);
-    stream.set_position((first_row * size_of::<Seed>()) as u64);
-    stream.fill(salts.as_flattened_mut());
+    fill_leaf_tags(seed, first_row, &mut salts);
     let mut leaves = vec![[0; size_of::<Hash>()]; rows_per_coset];
-    hash_salted_leaves(&block, &salts, code.lanes(), &mut leaves);
+    hash_salted_leaves(&block, &salts, code.lanes(), seed.is_some(), &mut leaves);
     let mut levels = vec![leaves];
     while levels.last().unwrap().len() > 1 {
         levels.push(hash_parents(levels.last().unwrap()));
@@ -758,9 +808,10 @@
 
     pub(super) fn salts(&self, positions: &[usize]) -> Vec<Seed> {
         let seed = match &self.source {
-            RowSource::Salted { seed, .. } => seed,
-            #[cfg(test)]
-            RowSource::Encoded(_) => unreachable!("salted commitment"),
+            RowSource::Salted {
+                seed: Some(seed), ..
+            } => seed,
+            _ => unreachable!("salted commitment"),
         };
         let mut stream = crate::suite::salts(seed);
         positions
@@ -939,8 +990,20 @@
                     .map(|(row, salt)| hash_salted_leaf(row, salt))
                     .collect();
                 let mut actual = vec![[0; size_of::<Hash>()]; count];
-                hash_salted_leaves(&codeword, &salts, lanes, &mut actual);
+                hash_salted_leaves(&codeword, &salts, lanes, true, &mut actual);
+                assert_eq!(actual, expected);
+                // Without salts the same batches hash position tags.
+                let tags: Vec<_> = (0..count).map(position_tag).collect();
+                let expected: Vec<_> = codeword
+                    .chunks_exact(lanes)
+                    .enumerate()
+                    .map(|(position, row)| hash_bound_leaf(row, position))
+                    .collect();
+                hash_salted_leaves(&codeword, &tags, lanes, false, &mut actual);
                 assert_eq!(actual, expected);
+                if count > 0 {
+                    assert_ne!(expected[0], hash_salted_leaf(&codeword[..lanes], &tags[0]));
+                }
             }
         }
     }
@@ -958,7 +1021,7 @@
                 salts.push(salt);
             }
             let mut actual = vec![[0; size_of::<Hash>()]; salts.len()];
-            hash_salted_leaves(&fields, &salts, lanes, &mut actual);
+            hash_salted_leaves(&fields, &salts, lanes, true, &mut actual);
             let mut expected: Vec<_> = fields.chunks_exact(lanes).zip(&salts)
                 .map(|(row, salt)| hash_salted_leaf(row, salt))
                 .collect();
@@ -1102,7 +1165,7 @@
                     .map(|(row, salt)| hash_salted_leaf(row, salt))
                     .collect();
 
-                let streamed = code.commit_salted(&message, seed);
+                let streamed = code.commit_salted(&message, Some(seed));
                 assert_eq!(streamed.levels[0], expected_leaves);
                 assert_eq!(streamed.rows(&positions), encoded);
                 let scattered = [1, 0, code.positions() - 1, 1, code.positions() / 2];
diff -ru a/crates/hinoki/src/pcs/mod.rs b/crates/hinoki/src/pcs/mod.rs
--- a/crates/hinoki/src/pcs/mod.rs
+++ b/crates/hinoki/src/pcs/mod.rs
@@ -264,7 +264,7 @@
         message.truncate(mask_layout.witness_words);
         message.extend_from_slice(&binary_masks);
         let (message, mixer_seed) = policy.prepare_message(&message)?;
-        let oracle = beep::commit(policy.initial_params(), &message)?;
+        let oracle = beep::commit(policy.initial_params(), &message, false)?;
         Some(Self {
             message,
             oracle,
```

---------------------------------------------------------------------------------------------------
## 10. Remaining gaps, in order of leverage

1. **Tier 1 for the real profiles at 2,048 pads.** NOT PROVED. Either of
   * (M1) a tail bound Pr[matching deficiency >= 14] <= about 2^-101 for reserve [0, 1024), 1,024
     spendable pads, 242 mixed blocks, uniform over the admissible block sets K1 (it is the union over
     all K_mix that diverges);
   * (M2) an admissible K1 that does not depend on the positions: a fixed block set on which D1 is
     injective for every position set outside a challenge event of probability about 2^-101. For one
     fixed K_mix of 92 blocks the existing union bound gives p_14 <= 2^-127.02 and a total of 2^-113.16
     (CONDITIONAL on (M2)). The positional part is a statement about fixed field constants for all
     position sets; no proof and no exhaustive range exists.

   closes it for IronwoodJoinSplit<2> and OrchardRecovery. It does not close the circuits with 51,931
   data words or more (counting obstruction: more nonzero blocks than spendable pads) nor the
   key-switch authorization circuit (Lemma 5.1 false there); those need a different accounting of
   rank(VG).
2. **Or 3,072 pads.** Then Theorem L0+ transfers to every Recovery-ladder profile (2^-112.65 worst
   case, 2^-113.19 for the pinned Recovery circuit) by `hyb-scope.md` section 4: one author, constants
   recomputed by the reviewer, the argument itself (which lemmas depend on N; the degree of (B7) with a
   zero region of 31,488 words [corrected: 32,512 is the 2,048-pad figure]; the K_mix count) NOT
   independently verified [done since: `real3072.md`]. `PAD_WORDS` is a protocol
   constant: prover, verifier, keys and fixtures change with it, and 1,024 more pad words are committed.
   The key-switch authorization circuit still has no bound [superseded: Theorem KS of `real3072.md`
   gives 2^-114.95 at 3,072 pads; at 2,048 pads the same argument gives 2^-28.96 only].
3. **A4.** OPEN. Needed for the absolute form, with or without salts.
4. **Implementation.** The diff is unapplied and unreviewed (section 9).
5. **The pre-BEEP code fact** (no pre-BEEP message depends on the pads) rests on argument lists; the
   bodies of `bitz` and `ring_switch` are unread. Every statement here uses it through Proposition IND
   and through "the view omits nothing".
6. **Machine checking.** Theorem L0+ and everything it inherits, Proposition IND, Lemmas F, K, KP, N,
   Theorem PF, Conv, the instantiation of the Lean hops and the averaging are on paper. The matching
   tail is a numerical certificate with outward rounding (int64 fixed point, 80-bit sums with margins),
   not an exact rational sum and not machine-verified. (D3) is a nonzero polynomial because it is
   nonzero at sample points.
7. **Reviews outstanding.** Proposition IND was not re-derived in this round. Theorem F, Lemma 5.1,
   Proposition C and the degree counts 39 / 15 / 18 have the original author and one re-derivation
   (`hyb-inherit.md`), not the final reviewer. Theorem PR has no review beyond its counts (not needed).
8. **Model versus prover** is established for the BEEP layer of the stand-in only (section 11).
   Outside every comparison: `prepare_message`, the pre-BEEP layers, production claims, N = 2^16 and
   2^17 by replay.
9. **Scope exclusions**: chosen seeds, several proofs, several openings of one commitment, device and
   low-memory paths (the commit path of the diff was RUN in low-memory mode, nothing else), soundness
   of P_h, quantum queries. n_seed, n_g and n_fin <= 2^20 are stated, not measured.

---------------------------------------------------------------------------------------------------
## 11. Model versus the executing prover (what was and was not compared)

Compared, prover against model (not a model against itself):

* Replay of the real prover (`formal/experiments/rank/src/experiment4.rs`, `transcript_replay.rs`): the
  crate's `commit_salted`, `bind`, `prove`, `verify` re-run with the sampled strings frozen and the
  pads set to 0 and to each unit vector; differences of real proof values against the functional-path
  matrix: 1,164 x 2,048 view entries and 128 x 16 x 2,048 symbols of committed probe rows, 0 mismatches
  (one stand-in transcript in full, a second with 8 columns).
* In every trial of every profile the harness asserts functional * message == disclosed proof value
  (94 transcripts over 14 profile / pad-count combinations), and the independent C model `mx.c` (own
  field and basis) equals the harness matrices entry by entry on all 94 ("RESULT AGREE" 94 of 94).
* `hyb-inherit`'s separately written `model.c` reproduces 1,164 of 1,164 disclosed elements on 3 real
  proofs made with the crate's own `Layout::mask`.

Caveats: the line "all 131,072 committed level-0 rows" compares the crate's direct row evaluation with
the crate's own FFT encoder (useful, since leaves hash the FFT rows, but crate against crate); the
harness row functional uses the crate's `NovelBasis::at`; `mx.c` was written from the earlier `rkx.c`
and is not independent of that model family (`model.c` and the reviewer's `kp.py` are); the harness
proves synthetic `PackedClaim`s; no full replay at N = 2^16 or 2^17; no independent-model run at 2^17.

---------------------------------------------------------------------------------------------------
## 12. Files

Notes (copied to `formal/notes/`): `hybrid.md` (this), `hyb-thm.md`, `hyb-pair.md`, `hyb-inherit.md`,
`hyb-lean.md`, `hyb-scope.md`, `hyb-review.md`. The five attack notes are kept as written; read them
with section 8 of this note.

Sources and logs (copied to `formal/experiments/models/hyb/`, see its README): `thm/` (patch builder,
diff, harness, run logs, arithmetic), `pair/` (pair model, batteries, arithmetic), `inherit/` (own row
model, real-proof dumper, matching certificate, exact totals), `lean/` (axiom audit, numerals),
`scope/` (profile logs, replay logs, batch scripts), `review/` (reviewer's scripts and the Lean repair),
`consolidate/` (`nums.py`, `nums.log`: every number of this note; `lake.log`: the build after R1).

Lean: `formal/HinokiZK/TwoTier.lean`, `Hybrid.lean`, `HybridNumbers.lean`. Harness additions of this
round: `formal/experiments/rank/src/experiment4.rs`, `transcript_replay.rs`, `model/mx.c`,
`model/l0plus.py`.
