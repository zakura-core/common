# clearview: clear-view zero knowledge (A4) of the SALTED protocol at 3,072 pads: consolidated statement

Consolidation of `cv-reduce.md`, `cv-layers.md`, `cv-rank.md`, `cv-geoms.md`, `cv-redteam.md` and the
adversarial review `cv-review.md` (same directory). Where this note and one of those differ, this note is
the corrected version; section 12 lists every repair and every cut.

Scope. Hinoki as the crate runs it today (both Merkle trees salted), with the one constant
`PAD_WORDS` raised from 2,048 to 3,072 in scratch copies (the crate constant is 2,048,
`pcs/beep/compact_mask.rs` l.18; nothing under `crates/*/src` was changed). Stock prover path. The eight
pinned circuits: Recovery ladder `beep-mask-pallas-compact:6-8~14-10`, recursive_k 3, query grinding 18
(N = 2^16 and 2^17 message words); key-switch authorization `4-7~12-11`, recursive_k 3, grinding 13
(N = 2^13). 2,048 pads: one paragraph, section 10.

Model, unless a line says otherwise: ONE proof, HONEST prover, HONEST verifier (challenges and positions
are fresh coins), statistical distance against a distinguisher that knows the witness; "ideal-transcript
game" G_int (section 2). The passage to the non-interactive proof in the programmable random-oracle model
is INHERITED from earlier rounds and was not re-derived in this round.

Status words. PAPER: complete argument in the cited note, not machine-checked. LEAN: machine-checked
(`lake build` passes, standard axioms only). READ: read in the source. RUN: exact computation or
execution on finitely many instances, log named in the cited note; evidence for those instances only.
INHERITED: taken from a note of an earlier round, not re-derived in this round. CONDITIONAL: proved
modulo a named, unproved hypothesis. OPEN: neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

### 0.1 Leaks and unresolved attack classes, first

| # | item | what it is | probability / advantage | class |
|---|---|---|---|---|
| L1 | **Malicious verifier, interactive protocol** (`cv-redteam.md` 5.1; reproduced by the reviewer on 7 fresh instances and by the final audit on 4 more, section 14) | A verifier that sends the seven fold challenges (1,1,1,1,1,1,1) and queries level-0 row 0 reads committed data words in the clear: the final word of block b is then the single word m[128 b + 127] = D + s P[pi], and row 0 is P[0..16) verbatim. The code rejects only x_0 = 0 (`beep/mod.rs` l.862-869). | Chosen challenges: at least one 128-bit data word with probability about 1 - exp(-16 B / 3,048) (0.72 at 30,916 data words; measured 5 of 7, then 4 of 4), hundreds of words with rows 0..31. Honest Fiat-Shamir: all seven folds Boolean has probability 2^-890.0, with position 0 about 2^-902.8 (N = 2^16). | **Real break of the interactive protocol against a malicious verifier. Outside the model** (honest verifier / Fiat-Shamir). Not a break of the deployed non-interactive proof. |
| L2 | **(CV) failure for the honest prover** (the opening's pads do not compensate some claim-preserving data direction) | If it happens the proof is still produced and accepted, and it reveals k >= 1 further F-linear functionals of the committed data (witness words and inner masks). By `cv-layers.md` Remark 4 the inner masks are determined by witness and transcript up to a 2^128 fibre and dead bits, so there is no slack: the event is charged in full. | **No instance found** (0 failures in every honest-distribution computation of the round: 209 + 83 + 12 real-prover transcripts, plus 26 in the final audit and more than 100 model and lab instances, section 7). **No cryptographic bound proved**: proved <= 2^-15.57 at one geometry, nothing at the other seven. Conditionally on a certificate for (pad selection, positions): <= 2^-110.27 / 2^-107.19 / 2^-106.18. Advantage on the event: up to 1 for a witness-knowing distinguisher. | **UNRESOLVED as a proof. No leak found.** This is the whole of what (A4) still needs. |
| L3 | For a FIXED public datum, (CV) is false for a suitably chosen claim vector q (`cv-review.md` Remark N1; paper argument, last elimination step not computed) | q could cancel the pad part of the first fold coefficient on all but 17 / 17 / 24 of the 3,072 pads on three real mixers. | Needs q chosen after the mixer scales and the opening's coins. For the honest prover q is fixed before those coins and independent of them in G_int. | Not an attack. It fixes the order of quantifiers: "for every q, for all but a negligible set of data", never "for this datum, every q". |
| L4 | Non-general position sets | A level-0 position below 8 together with level-1 position 0 (or 8..15 with 1) creates one extra relation among view elements. | Probability 2^-11.1 (N = 2^13), 2^-20.9 (2^16), 2^-22.9 (2^17) per proof. Measured: rank deficit 1, **leak 0** in every forced instance. | **Not a leak** (an identity valid for every message). It limits one proof route (section 5.4). |
| L5 | `PAD_WORDS` is not bound in the frame or key digest | Prover and verifier built with different pad counts disagree silently about the layout. | - | Not a zero-knowledge issue; relevant because the constant is about to change. |
| L6 | Repeated or stuck RNG, device / low-memory prover path, side channels, several proofs under one oracle beyond seed provenance | Shared pads between two proofs make the difference of two views pad-free. | - | Outside the model (hypothesis (A2)). Not analysed. |

Nothing else was found. Pre-opening layers: no unmasked function of the witness is sent, no mask is used
twice (section 4). Final words alone: closed (Proposition D, section 6). Sizes, nonces, aborts: functions
of coins only (READ).

### 0.2 Is (A4) proved at 3,072 pads? Per geometry

Composed statement (PAPER; section 3): for every statement and witness, in G_int,

    SD(clear view of the honest proof, S_int(statement))  <=  eps_pre + eps_CV,
    eps_pre <= n_P * 2^-260.99                  (pre-opening layers; n_P = number of Pallas messages),
    eps_CV  := sup over claim vectors q of Pr[(CV) fails]     (opening; over mixer seed, 138 field coins, positions).

In the ideal-hash model add the INHERITED terms of section 3.4. eps_pre is below 2^-253 for the three
circuits run. Everything therefore turns on eps_CV:

| circuit | data words | N | eps_CV PROVED for every position set and every q | eps_CV given a rank certificate for (pad selection, positions) (Theorem SZ', section 5.3) | certificate found on fresh honest samples (q = 0, real prover) | verdict |
|---|---|---|---|---|---|---|
| key-switch authorization | 3,692 | 2^13 | **nothing** | 2^-110.27 | 56 of 56 | **(A4) not proved.** No leak found. |
| IronwoodJoinSplit<2>, recovery (pinned Recovery) | 30,916 | 2^16 | **2^-15.57** (Theorem CV-rank, PAPER, modulo inherited lemmas); 2^-110.48 only on position sets with d_pos >= 7 (hypothesis OPEN) | 2^-107.19 | 40 of 40 | **(A4) proved only with error 2^-15.57**, which is not a cryptographic error. No leak found. |
| OrchardRecovery | 34,525 | 2^16 | nothing | 2^-107.19 | 4 of 4 (final audit only, section 14; before it 5 model transcripts with synthetic q) | not proved. No leak found on 4 transcripts. |
| SaplingRecovery | 51,931 | 2^16 | nothing | 2^-107.19 | 4 of 4 (final audit only, section 14; before it 5 model + 5 lab instances with synthetic q) | not proved. No leak found on 4 transcripts. |
| payment, first key | 62,280 | 2^16 | nothing | 2^-107.19 | 40 of 40 | not proved. No leak found. |
| IronwoodJoinSplit<5>, recovery | 69,332 | 2^17 | **nothing** | 2^-106.18 | 40 of 40 | not proved. No leak found. |
| payment, second key | 100,656 | 2^17 | nothing | 2^-106.18 | 4 of 4 (final audit only, section 14; nothing before it) | not proved. No leak found on 4 transcripts. |
| key-switch validity | 114,581 | 2^17 | **nothing** | 2^-106.18 | 33 of 33 | not proved. No leak found. |

In one formula, for every geometry: **eps_CV <= eps_O' + (D + 1)/(2^128 - 1)**, where eps_O' is the
probability over (mixer seed, position sets) that statement (O') of section 5.4 fails, and D = 216,676 /
1,828,066 / 3,678,448 (N = 2^13 / 2^16 / 2^17). **eps_O' is unknown** (bounded by 2^-15.57 at 30,916 data
words only). That is the exact obstruction.

The 2^-15.57 is a limit of the proof technique (the probability that some mixed word has all its 16 pads
inside a rigid 973-pad reserve chosen by the proof), not a measured failure rate: in the forced instances
of that very event the rank was still correct (`cv-rank.md` 10.4).

### 0.3 Is anything found an actual problem for the protocol as deployed?

* **No break of the deployed (non-interactive, honest-verifier) protocol was found**, by five independent
  lines and one adversarial review, at 3,072 pads.
* **The salted protocol does not have a proved zero-knowledge argument either.** The compact mask reuses
  3,072 pads for 3,692 to 114,581 data words, the standard BCS / BEEP arguments do not cover that, and what
  replaces them is proved only with error 2^-15.57 at one geometry. The measured picture is uniformly
  benign and the counting margin is large (the view uses 1,158 to 1,816 of 3,072 pad dimensions), but
  the user's worry is justified in this precise sense: (A4) is a conjecture supported by exact
  computation on a few hundred transcripts, not a theorem.
* Three design observations follow, none of them an exploit of the deployed proof:
  (i) Hinoki must never be run interactively or with challenges anyone can influence (L1);
  (ii) the verifier rejects only x_0 = 0; rejecting Boolean values at all seven folds costs 14 * 2^-128
  completeness and removes the L1 family (it does not prove (CV));
  (iii) the predicate (CV) is public and decidable by one elimination of about 1,438 x 3,076 over
  GF(2^128) (1,954 rows at 2^17); a prover that evaluates it and restarts on failure makes the opening
  perfectly honest-verifier simulatable, eps_CV = 0 (section 9). Not in the code; a design change.
* Deployed constant (2,048 pads): section 10. Nothing of the rank analysis was done there.

---------------------------------------------------------------------------------------------------
## 1. Objects (READ; `cv-reduce.md` section 1, `cv-layers.md` section 1)

F = GF(2^128). N message words, P = `PAD_WORDS` = 3,072, A = `data_words`, start = N - A,
first_block = start rounded down to a multiple of 128.

Committed data D in F^A: the padded packed witness words W (witness bits, then the BitZ pad regions U1 and
the Pallas masks U2) followed by the binary masks U3 (GKR and binary-circuit masks, ring-switch masks, 128
trace seeds, blind b, b^2). Its law is not uniform on a vector space; no statement below needs it to be.

Compact mask (`compact_mask.rs::Layout::mask`): sigma = public mixer seed (in the proof header); r uniform
in F^P, secret. The mixer stream of sigma gives for every position pos >= first_block a pad index pi(pos)
(distinct within a final lane, pi(pos) mod 128 != pos mod 128) and a nonzero scale s_pos.

    m = iota(D) + G r,   (G r)[p] = r_p (p < P),   (G r)[pos] = s_pos r_{pi(pos)} (pos >= first_block),
                         zero on [P, first_block);  iota(D)[start + i] = D_i.

Message space M := im G + im iota. `extend_weights`: ext(q) with <ext(q), iota(D) + G r> = <q, D> for all
D, r (crate test and harness check; characteristic 2).

Seven fresh 256-bit seeds per proof on the stock path (RUN): BitZ tail, Pallas pads, binary masks, mixer
seed (public), compact pads, level-0 salts, level-1 salts. All streams are keyed BLAKE2Xs.

Geometries (callers' code; `cv-geoms.md` 1.2, `real3072.md` section 1), all with first fold 4,
`second_fold_log` 3, 128 final lanes:

| N | profile | level-0 tree, queries | level-1 tree, queries | final words | DEEP points per fold | view rows n | `view_count` |
|---|---|---|---|---|---|---|---|
| 2^13 | 4-7~12-11, grind 13 | 2^13 rows x 16, 58 | 2^13 rows x 8, 33 | 64 | 5,5,5,5,5,5,5 | 1,344 | 1,311 |
| 2^16 | 6-8~14-10, grind 18 | 2^18 x 16, 38 | 2^17 x 8, 28 | 512 | 6,6,6,5,5,5,5 | 1,438 | 1,410 |
| 2^17 | 6-8~14-10, grind 18 | 2^19 x 16, 38 | 2^18 x 8, 28 | 1,024 | 6,6,6,6,6,5,5 | 1,954 | 1,926 |

Field coins of one opening at N = 2^16: 2 + 3 + (2 * 38 + 14) + 2 + 41 = **138**, binding points included
(`cv-reduce.md` says 140: arithmetic slip, corrected).

---------------------------------------------------------------------------------------------------
## 2. The statement: clear-view zero knowledge (A4)

**Clear view** z of a proof: the statement; every prover message of every layer (header binding values,
Pallas stream, fp64 stream, BitZ reduction stream, opening prefix, and of the BEEP opening the DEEP
evaluations, fold coefficients, level-1 pin claims, opened rows of both trees, final words); every
verifier coin as raw squeezed bytes; every work nonce; the mixer seed. NOT in the clear view: Merkle
digests (roots, siblings) and salts. Complete list in transcript order with emitting call sites:
`cv-reduce.md` section 2 (READ; byte-exact accounting of the pre-opening streams RUN in `cv-layers.md`
section 2).

**Game G_int(x, W)** (`cv-reduce.md` section 3). Sample the inner masks U with the law the code induces,
r uniform in F^P, sigma uniform; run the honest prover with every hash-derived value replaced by fresh
randomness (every squeeze fresh uniform bytes; every work-hash evaluation fresh, first valid nonce; the
mixer stream a fresh uniform stream). Output the clear view; D_int(x, W) is its law given no abort.

**Definition (A4 with error eps).** There is an efficient S_int(statement), with oracle access to the
mixer stream only, such that SD(D_int(x, W), S_int(x)) <= eps for every valid (x, W).

Statistical, so it holds against a distinguisher that knows W, sees raw coin bytes and nonces, and
post-processes the view arbitrarily. Honest-verifier, one proof. Several proofs with fresh randomness: n
eps (stateless simulator; standard, not re-proved). Not covered: L6 of section 0.1.

**Hypotheses.**
* (A2) Seeds uniform, independent, fresh; streams idealised (U with its code-induced law, r uniform, all
  independent of each other, of W and of the coins). For the real prover this costs the PRG / ideal-hash
  term of section 3.4. HYPOTHESIS.
* (COMPL) For valid (x, W) the honest prover aborts only on coin events. READ for the named checks (a
  sacrifice challenge tau = 0, x_0 = 0, a work nonce out of range; the value-dependent exits cannot fire
  for a valid witness by the layout bounds); not every `?` of the three large files was read.
* (H-noread) No prover message before the BEEP proof is a function of r, sigma, the salts or m. READ by
  three readers (`cv-reduce.md` 5.1, `cv-layers.md` section 6, the reviewer in `Opening::prove`), and by
  `r3k-tier2.md` earlier.
* (H-lin) For fixed coins every field element of the opening is an F-linear functional of m. READ
  (`cv-reduce.md` 2.6) and RUN (the harness reproduces every disclosed value as a functional of m on
  every transcript; the two-witness experiment of `cv-geoms.md` section 6 re-runs the real prover).

**Lemma PC (public coin; PAPER, READ; `cv-reduce.md` section 3).** In G_int the sequence of all coins has
a law that depends only on the statement and key and is independent of (W, U, r); the no-abort event is a
function of the coins. Reviewer: CORRECT for the opening (every field challenge is 16 fresh bytes, uniform
on F; positions by rejection of repeats; only x_0 = 0 aborts); the pre-opening loops were not re-read by
the reviewer.

---------------------------------------------------------------------------------------------------
## 3. The reduction and the simulator

### 3.1 The two conditions

**(PRE) with error eps_pre.** There is an efficient S_pre(x) whose output is within eps_pre of the law of
(pre-opening coins, pre-opening messages) under D_int(x, W), for every valid (x, W). Proved: section 4.

**(CV)(omega, q)**, for a claim vector q in F^A and an opening datum omega = (sigma; binding points; all
batching scalars, DEEP points, fold challenges, pin points; both position sets). Let V = V(omega, q) be the
n x N matrix of the opening's linear view (n = 1,344 / 1,438 / 1,954, the reconstructed level-1 lane of
each opened row included). Only the 14 fold-coefficient rows depend on q.

    (CV):   V iota(ker q)  ⊆  V G(F^P).

Every change of the committed data that preserves the claim is compensated, on the whole view, by a
change of the pads.

**Lemma 5.1 (equivalent forms; PAPER; (a)=>(b), (a)<=>(d) LEAN `HinokiZK/ClearView.lean`).**
(a) (CV). (b) Row form: every c with c V G = 0 has c V iota = lam q for some lam in F ("every pad-free
combination of view rows sees the data only through the claim"). (c) rank [V G | V iota B_q] = rank(V G).
(d) For all D_1, D_2 with <q, D_1> = <q, D_2> the laws of V(iota D_1 + G r) and V(iota D_2 + G r), r
uniform, are identical. Lean: `CV.card_fibre_eq`, `cv_of_card_fibre_eq`, `cv_iff_card_fibre_eq`,
`exists_smul_of_ker_le`, `CV.row_form` (axioms propext, Classical.choice, Quot.sound; re-built in this
consolidation, 6,707 jobs). Not in Lean: (b)=>(a) (finite-dimensional duality), the probabilistic wrapper.
Exhaustive check of the four forms on 11,000 small instances over GF(2), GF(4): RUN.

**eps_CV := sup over q in F^A with q_A = 1 of Pr_omega[(CV)(omega, q) fails]**, omega with the law of
Lemma PC. The supremum is needed: q is a function of (W, U, pre-opening coins), not a coin; it is
independent of omega in G_int but not uniform. q_A = 1 always (READ `trace_packing.rs` l.159,
`weights.extend([eta, F::ONE])`).

### 3.2 Simulator S_int(x)

1. (c_pre, a) <- S_pre(x): all pre-opening coins as the honest verifier draws them, every pre-opening
   message uniform on its fixed range (section 4). Compute (q, t) with the verifier's code.
2. sigma uniform; build G from the mixer stream; draw the opening's coins as the honest verifier would
   (resample x_0 if 0, positions by rejection of repeats, nonces as first successes).
3. r' uniform in F^P; m' := iota(t e_A) + G r' (e_A the last unit vector; <ext(q), m'> = t since q_A = 1).
4. Run the honest BEEP prover's field computations on m' with those coins and the claim (q, t). Output
   everything.

Efficient (one honest opening), uses only the mixer oracle, outputs an accepting transcript.

### 3.3 Theorem RED (PAPER; `cv-reduce.md` section 6; same statement as Theorem C of `cv-layers.md`)

Assume (A2), (COMPL), (H-noread), (H-lin), (PRE) with eps_pre, and a bound eps_CV. Then for every valid
(x, W): **SD(D_int(x, W), S_int(x)) <= eps_pre + eps_CV.**

Proof sketch (full proof in the note). H_0 = real. H_1: replace the opening view Y = V(iota D + G r) by
Y' = V(iota(t e_A) + G r'). Conditioning on (U, c_pre) fixes D, q, t with <q, D> = t; the opening's coins
are independent of that (Lemma PC), r and r' are uniform and independent ((A2), (H-noread)); on
(CV)(omega, q), Lemma 5.1(d) makes the two conditional laws identical. So SD(H_0, H_1) <= eps_CV. H_2:
draw (c_pre, a) from S_pre; data processing gives eps_pre.

Reviewer: CORRECT as a reduction (two independent derivations, `cv-reduce.md` and `cv-layers.md`, agree;
claim combination and Lemma 5.3 re-derived against `prove_or_verify`). The theorem uses no property of the
law of U, of the witness encoding or of the geometry; the pad count enters only through eps_CV.

**A (CV) failure is a leak, not a failed proof (Proposition 7.1, PAPER).** For fixed (omega, q), Y is
uniform on the coset V iota D + V G(F^P), and the coset is determined by D exactly through the functionals
Lambda = {c V iota : c V G = 0}. Nothing aborts; the proof verifies; it reveals dim(Lambda + F q) - 1
further F-linear functionals of D. Lemma 1(b) of `cv-geoms.md`: for two data vectors the statistical
distance of the opening views is exactly Pr_omega[V iota(D - D') not in im V G]; so for worst-case data no
simulator does better than eps_CV. A smaller sufficient condition could exist only by using residual
randomness of the inner masks ("(CV-res)" of `cv-reduce.md`); `cv-layers.md` Remark 4 shows there is none
to speak of (given witness and transcript the live masks are determined up to a 2^128 fibre). **eps_CV is
charged in full.**

### 3.4 From G_int to the proof string (INHERITED, not re-derived in this round)

* eps_coll <= (E[C(n_fin, 2)] + 3)/2^256 (<= 2^-215): the honest prover's clear view in the ideal-hash
  model against G_int (Proposition IND, `t100-indep.md`, `r3k-tier2.md`); every transcript absorbs R_0
  before its first squeeze (READ again in `cv-reduce.md`).
* Digests of unopened leaves to uniform (salted-leaf hop), tree building, programming of the oracle at the
  transcript inputs (needs the salted root to be unpredictable), first-valid-nonce programming:
  procedure Pi and the hops of `zk-unsalted.md` section 4 / `hybrid.md` section 5.
* eps_prg: the seven keyed BLAKE2Xs streams against uniform (ideal hash: n_seed Q_X / 2^256).

So no statement here is statistical for the real prover; (A4) itself is the statistical statement about
G_int.

---------------------------------------------------------------------------------------------------
## 4. Layers before the opening: status CLOSED on paper (Theorem L, `cv-layers.md`)

Mechanism (READ): every field element or integer sent before the opening is "clear value + a committed
one-time pad coordinate used as a pad for that message only" (Longfellow / Ligero style padded
transcript; products by a committed Beaver triple plus a sacrificed triple; XOR pads on bounded integers
of exactly the pad's width; trace values s^2 + s + Z with Tr Z = 0; blind). There is no masking
polynomial and no "evaluations versus mask coefficients" count. **No unmasked function of the witness is
sent before the opening**: the terminal evaluations of the Pallas gate sumcheck are masked messages; W(z)
of the fp64 and of the ring-switch sumcheck and the 128 tensor slices are never sent; every check is
deferred into the one linear claim <q, D> = t that the opening proves.

| layer | messages | hiding | status |
|---|---|---|---|
| masked Pallas gate / lookup sumcheck | F_p: linear term, round coefficients, terminal factor values, product operands, sacrifice openings | additive F_p pad each; triple + sacrifice (abort if tau = 0); pad bias 2^-260.99 each | PAPER + READ; RUN |
| masked fp64 bit sumcheck | 25 column sums (XOR on `column_bits`), 2 F_{q^2} per round | one-time XOR / additive pads; round pads uniform by rejection | PAPER + READ; RUN |
| BitZ folds, bridge, prime fingerprints | 2a row folds (XOR on 64 + r bits), 6 quotients (XOR on 24 bits) | clear value < 2^width by key-generation bounds | PAPER + READ; RUN |
| masked GKR | 2 F per round, 2 children + sacrifice per layer | additive words; triple per depth, each depth once | PAPER + READ; RUN |
| masked binary gate sumcheck | as GKR | as GKR | PAPER + READ; RUN |
| batching | none | - | READ |
| masked ring-switch sumcheck | 2 F per round | additive words | PAPER + READ; RUN |
| trace packing | 128 values U_i, A | U_i uniform on the trace-zero hyperplane (2-to-1 map), A uniform through the blind | PAPER + READ; RUN |

**Lemma 1 / 1' (chain of one-time pads; PAPER).** If message j = phi_j(x_j; earlier live coordinates,
everything else) with phi_j(.; ctx) onto a fixed set with equal fibres for every context, the x_j uniform
and independent, and the dependency acyclic, then the message tuple is uniform on the product of the
ranges and independent of everything else.

**Theorem L (PAPER; one author's complete reading; holds for EVERY challenge value).** In the
interactive public-coin model with uniform masks, for any key of the crate on the stock path, any
statement and valid witness, the tuple of all prover messages between the header and the BEEP proof
(nonces excluded) is uniform on

    F_p^{n_P} x [0, 2^cb)^25 x F_{q^2}^{2 lb} x [0, 2^fb)^{2a} x [0, 2^24)^6 x F^{n_F} x H^128 x F

and independent of (witness, coins, compact pads, mixer seed, salts), except on the abort event, which is
a function of coins and messages. With the crate's F_p sampler: **eps_pre <= n_P * 2^-260.99** (n_P = 29,
129, 139 for key-switch authorization, IronwoodJoinSplit<2>, key-switch validity: 2^-256.1, 2^-254.0,
2^-253.9; the other five circuits follow the same formulas and were not measured). So (PRE) holds with
S_pre = "sample every message uniformly on its range".

Evidence on the executing prover (RUN, 3 circuits, N = 2^13 / 2^16 / 2^17): every byte of the four
pre-opening streams is one of the instrumented masked messages or a nonce (850 / 1,110 / 1,376 messages,
as many distinct pad coordinates, 0 duplicate uses); for two different statements with different
witnesses, mask values were solved under which the unmodified prover logic emits the same uniformly
random target bytes for all pre-opening messages, and the resulting complete proofs verify (pinned
transcripts; two witnesses at 2^13 and 2^16, one at 2^17). Red-team smoke test: 2 x 1,000 real proofs for
two witnesses of one statement of a toy circuit under the real ladder, 394,064 bit positions, no
constant-and-different bit, no frequency gap beyond chance.

Review status: Lemma 1, 1', Theorem L, Theorem C CORRECT on paper given the note's reading of the code.
**The reviewer did not re-read** `gkr/`, `binary_sumcheck.rs`, `pallas_gate_sumcheck/`, `masked_pallas.rs`,
`fp64_bit_sumcheck.rs`, `bitz/mod.rs`. Partial second readings exist: `cv-reduce.md` 2.7 (the writers and
their callers; index bookkeeping inside the three large files left as a hypothesis there) and
`cv-redteam.md` 8.1 (mask-reuse and range items; lookup selection, separated-binary bindings, word
additions not read). Not machine-checked.

Consequence (Remark 4 of `cv-layers.md`): given witness and transcript, D is essentially determined. The
inner masks do NOT hide D in the opening; hiding of D there rests on the 3,072 compact pads alone, for a
worst-case D. This is why (A4) cannot be had from the layers and why (CV) quantifies over all data
directions.

---------------------------------------------------------------------------------------------------
## 5. The opening: the rank condition

### 5.1 Structure of the view (PAPER; `cv-rank.md` section 1, `cv-geoms.md` 3.1, `cv-reduce.md` section 8)

Rows of V at N = 2^16 (1,438): 2 header binding values, 46 DEEP values of the level-0 folds, 14 fold
coefficients, 2 level-1 pin claims, 38 x 16 opened level-0 lanes, 30 DEEP values of the level-1 folds, 512
final words, 28 x 8 opened level-1 lanes (196 on the wire). Write nc for the n - 14 rows other than the
fold coefficients (independent of q and of the scales). The target t is NOT a row: it is the one allowed
public direction. Pre-opening messages are not rows (they do not involve r).

Relations that hold for every message of M and every challenge value (each has a view coordinate of its
own, so they are independent):
* (L1) lane reconstruction, one per opened level-1 row (q1 = 28 or 33);
* (D6) last-fold DEEP consistency against the final words, one per DEEP point of the last fold (5);
* (Z) final word of an all-zero block is 0: Z = first_block/128 - 24 of them;
* the claim relation: one combination c0 of view rows with c0 V = lambda ext(q) on all of F^N (lambda a
  product of batching scalars and fold challenges); it is pad-free with data part lambda q.

k* := q1 + 5 + Z + 1. Hence, for every omega: **rank(V G) <= rank_M(nc) + 13 <= n - k***, where rank_M
is the rank restricted to the message space M.

Sufficient direction used throughout (PAPER): **if rank(V G) = rank_M(nc) + 13 then (CV) holds**, the
left kernel of V G being {combinations of nc rows vanishing on M} + F c0, all with data part in F q.
(`cv-rank.md` states an equivalence with the rank on the coordinate space F^U; M is a proper subspace of
F^U when start > first_block, so only this direction is valid in general. Harmless: it is the direction
used.)

| circuit | n | q1 | Z | k* | n - k* = pad rank used (measured on every honest transcript) | free pad dimensions of 3,072 |
|---|---|---|---|---|---|---|
| key-switch authorization, 3,692 | 1,344 | 33 | 11 | 50 | 1,294 | 1,778 |
| IronwoodJoinSplit<2>, 30,916 | 1,438 | 28 | 246 | 280 | 1,158 | 1,914 |
| OrchardRecovery, 34,525 | 1,438 | 28 | 218 | 252 | 1,186 (model; real prover on 4 transcripts in the final audit) | 1,886 |
| SaplingRecovery, 51,931 | 1,438 | 28 | 82 | 116 | 1,322 (model / lab; real prover on 4 transcripts in the final audit) | 1,750 |
| payment first key, 62,280 | 1,438 | 28 | 1 | 35 | 1,403 | 1,669 |
| IronwoodJoinSplit<5>, 69,332 | 1,954 | 28 | 458 | 492 | 1,462 | 1,610 |
| payment second key, 100,656 | 1,954 | 28 | 213 | 247 | 1,707 (arithmetic; real prover on 4 transcripts in the final audit) | 1,365 |
| key-switch validity, 114,581 | 1,954 | 28 | 104 | 138 | 1,816 | 1,256 |

(The earlier summary "view rank 1,158 / 1,462 / 1,816 for N = 2^13 / 2^16 / 2^17" was a mislabel: these
are IronwoodJoinSplit<2> (2^16), IronwoodJoinSplit<5> (2^17), key-switch validity (2^17).)

### 5.2 Theorem CV-rank (PAPER modulo INHERITED lemmas; `cv-rank.md` sections 2-7): the only unconditional bound

Geometry `Policy::new(15, [6,8], 18, 3, 30916, Some([14,10]))` with 3,072 pads (IronwoodJoinSplit<2>,
N = 2^16), product experiment (pad selection with the law of `Layout::visit`, scales uniform nonzero, the
138 field challenges uniform with x_0 != 0, all independent). Fix both position sets; let d_pos be their
positional distance (the least number of mixed blocks that can carry the support of a nonzero combination
of the 38 level-0 block slices X_{8k}(alpha_p) and the 28 level-1 block slices X_k(beta_q); a function of
the positions and the layout only). For 1 <= d <= min(d_pos, 8):

    Pr[ rank(V G) != rank_U(nc) + 13 ]
        <= (24,305 + 2,508 + 443 (352 + d) + 1,437 + 13)/(2^128 - 1) + (1 + 2^-37.5) p_d,

    d                 1        2        3        4        5        6         7         8
    log2 p_d        -15.574  -32.190  -49.387  -66.998  -84.930  -103.126  -121.544  -140.156
    log2 bound      -15.574  -32.190  -49.387  -66.998  -84.930  -103.117  -110.484  -110.482

and on the complement (CV) holds for every q (uniform in q; q = 0 allowed).

* d_pos >= 1 always, so **for every position set and every q: Pr[(CV) fails] <= 2^-15.57.** PAPER modulo
  INHERITED.
* **2^-110.48 holds only for position sets with d_pos >= 7. That hypothesis is OPEN** (section 5.5).
* p_d is the tail of the deficiency of a bipartite matching (129 pad words and 1,936 mixed words against
  the 2,099 pads outside a rigid reserve of 973 pads); its dominant term is "d mixed words with all 16 pads
  in the reserve", C(1,936, d)(966/3,048)^(16 d) (2^-15.6054 at d = 1, 2^-121.5528 at d = 7; exact
  rationals, recomputed here). Float sums with outward slack; two implementations and the reviewer's
  agree to 4 decimals.
* INHERITED and needed: Proposition IND (product experiment); Lemma 5.1, Proposition C, Theorem R+,
  Lemma P/T and the event E_ch (constant 24,305) of `r3k-rederive.md`. The author re-read them and
  re-measured their numeric hypotheses; the reviewer read section 5 of `r3k-rederive.md` for the
  q-dependence only. New in this round and PAPER: Lemma S1 (reserve), Theorem M (all mixed words
  covered; up to d_pos - 1 uncovered words harmless), Proposition W (within one family, a nonzero
  combination of level-1 slices meets at least 7 mixed blocks; of level-0 slices at least 3).
* Not machine-checked. Model check (RUN): the author's row model agrees with the executing prover on all
  1,438 x 3,072 entries of V G for one real transcript; the reviewer recomputed rank 1,158, kernel 280,
  non-coefficient rank 1,145, +13 with independent field arithmetic on three prover-extracted pad maps.

**Cut.** Section 8 of `cv-rank.md` (bounds 2^-16.01 and 2^-110.56 to 2^-111.94 for 34,525 / 51,931 /
62,280 data words) is NOT a theorem: the fixed block set of the design does not give the needed distance
hypothesis even at d = 1 (the note says so), and the design was not exercised by the model. Those
numbers are withdrawn. For these sizes, and for N = 2^13 and 2^17, nothing is proved unconditionally.

### 5.3 Theorem SZ' (PAPER; the reviewer's repair of Theorem SZ of `cv-geoms.md`): one certificate for every q

Why a repair: Theorem SZ fixed q before choosing the minor, and every measurement of the round used a
synthetic q (random, unit, equality table). A minor that is nonzero for one q can vanish identically for
another (L3).

Fact (READ `beep/mod.rs` l.799-808, 880-883, 984-988): the first weight vector is
w_0 = gamma[0] ext(q) + gamma[1] B(z_1) + gamma[2] B(z_2), and later updates multiply the running weights
by a scalar and add q-free vectors. So V_q = V_0 + gamma[0] * (terms depending on q), in the 14 coefficient
rows only; V_0 (the view matrix for q = 0) does not depend on gamma[0].

**Theorem SZ'.** Fix a geometry, a pad selection pi and position sets P. Suppose that at ONE point
(s*, ch*) the exact computation with q = 0 gives rank(V_0 G) = n - k*. Then for EVERY q in F^A, with
scales uniform on F \ {0} and challenges uniform on F (x_0 on F \ {0}), independent of each other and of q:

    Pr_{s, ch}[ (CV)(pi, s, ch, P; q) fails ]  <=  (D + 1)/(2^128 - 1),

D <= 216,676 (N = 2^13), 1,828,066 (2^16), 3,678,448 (2^17): **2^-110.27, 2^-107.19, 2^-106.18**.

Proof. Let Phi_q be the (n - k*)-minor of V_q G on the rows and columns of a minor nonzero at (s*, ch*)
for q = 0; a polynomial of total degree <= D in (s, ch) (row-degree count of `cv-geoms.md` 3.3, no inverse
occurs in prover values). At ch' := ch* with gamma[0] replaced by 0: Phi_q(s*, ch') = Phi_0(s*, ch') =
Phi_0(s*, ch*) != 0. So Phi_q is not the zero polynomial; where it is nonzero, dim leftker(V_q G) <= k*.
The k* - 1 relations (L1), (D6), (Z) are in the kernel and independent for every challenge value, and the
claim relation is in the kernel and independent of them unless one batching scalar vanishes (2^-128);
then the kernel is their span and every element has data part in F q. Schwartz-Zippel on sets of size
>= 2^128 - 1 (every opening challenge is 16 fresh bytes: READ, closes gap G8 of `cv-geoms.md`). QED

Hypotheses: (H-lin); the scales and the opening's challenges are uniform and independent of (pi, P, q)
(product experiment; INHERITED Proposition IND for the honest prover; q is fixed by the transcript before
the opening's coins, and it does not depend on the scales because the pre-opening layers do not read the
mixer seed, (H-noread)); exact arithmetic of the harness (assertions in every run; cross-checked on three
dumps with independent arithmetic).

**General form (PAPER, written in this consolidation; re-derived line by line in the final audit, section 14; no other review).** The same argument without general
position: if for (pi, P) the generic rank over F(s, ch) of V_0 G equals rho := (generic rank of the nc rows
on M) + 13, then for every q, Pr_{s, ch}[(CV) fails] <= (D + 1)/(2^128 - 1). Proof: a rho-minor of V_0 G
that is a nonzero polynomial gives, as above, a nonzero Phi_q, so rank(V_q G) >= rho outside its zero
set; at any point rank_M(nc) is at most its generic value and rank(V_q G) <= rank_M(nc) + 13 (5.1); so
equality holds and the sufficient direction of 5.1 gives (CV) (the claim relation must again be
independent of the nc-only relations: one more event of probability 2^-128). This is what makes statement (O') below sufficient for
ALL position sets, including the non-general ones of L4. How to CERTIFY the hypothesis by computation for
a non-general (pi, P) (a Monte-Carlo evaluation of both generic ranks at a random point) was not
implemented by anyone.

Corrections to `cv-geoms.md`: Lemma T is true for the nc rows or for q = 0 (the coefficient rows contain
ext(q), linear in the scales) and is not used; Theorem SZ is replaced by Theorem SZ'; the measurements of
that note with q != 0 certify their own q only.

### 5.4 The exact obstruction: (O')

**(O')** For the mixer of `Layout::visit` with a uniform seed and the position sets of the transcript:
outside probability eps_O' over (pi, P), the generic rank over F(s, ch) of V_0 G equals the generic rank
of the nc rows on the message space plus 13.

**Given (O'): eps_CV <= eps_O' + (D + 1)/(2^128 - 1)**, for every q (5.3). (O') is a statement about
exponentially many (pi, P) and fixed field constants (the two novel-basis towers); no finite sample proves
it. By Rado's theorem it is a transversal statement: a rank loss needs a set of j pad clusters carrying
more than j independent elements of the row space.

What is known about eps_O':
* 30,916 data words: eps_O' <= 2^-15.57 for every position set; <= 2^-110.5 on {d_pos >= 7} (5.2).
* Everything else: nothing proved. Fresh honest (pi, P) with an exact certificate, 0 exceptions:
  209 with q = 0 (reviewer: 56 / 40 / 40 / 40 / 33 at 3,692 / 30,916 / 62,280 / 69,332 / 114,581 data
  words), which by Theorem SZ' certifies each of those (pi, P) for all q at once; plus 83 with synthetic q
  (`cv-geoms.md`), which have the same rank but are certificates for their own q only. A sample of 33 to
  56 per geometry excludes nothing below 5 to 9 percent at 95% confidence (1.4 percent pooled over the
  209).
* In the form "generic rank = n - k*" (the form that was computed) the statement is FALSE with
  probability 2^-11.1 / 2^-20.9 / 2^-22.9 (N = 2^13 / 2^16 / 2^17): the non-general position sets of L4
  have one more identity, because the two basis towers agree at the bottom (S_3(x^3) = 1 = S_0(1)). So no
  argument through "rank = n - k*" certificates alone can go below these numbers; (O') as stated, with
  rank_M(nc), is the right form. Measured on such sets: deficit 1, leak 0.

Heuristic reason to expect eps_O' to be tiny (bounds nothing): the view uses at most 59% of the pad
dimensions (1,816 of 3,072); for generic challenges the smallest supports in the row space are whole final
blocks (128 words in at least 115 distinct pad clusters, one element); single-word supports need Boolean
fold challenges, probability 2^-127 each.

### 5.5 The open hypothesis d_pos >= 7 (30,916 data words)

Statement about fixed field constants: no nonzero combination of at most 38 level-0 block slices and 28
level-1 block slices is supported on at most 6 mixed blocks, for all position pairs (about 2^1,160).
* PROVED: within one family (Proposition W). d_pos = 7 is ATTAINED (a full 32-coset of level-0 classes
  plus the 16 lowest level-1 positions): the hypothesis is exactly at its edge.
* RUN, not a proof: certified d_pos >= 7 on every set tried by two independent implementations (author:
  8,000 random sets and 18 adversarial families; reviewer: 700 random, 340 structured, and 40 attempts at
  weight 6): nothing below 7 found.
* Why no proof: the two families are evaluation vectors in two different subspace-polynomial towers
  (monomial-basis tower, not a Cantor basis), so no Vandermonde argument spans both. Tried and failed by
  author and reviewer: windows, moments, the lane structure, a direct count over random level-1 positions
  (2^-8.7 per position, useless under the union over block sets). Exhaustive search is impossible.
* Even where the proof fails (as many dead words as d_pos on the support of a short positional codeword,
  forced; all 56 words of those 7 blocks dead, forced), the measured rank was correct (`cv-rank.md` 10.4):
  the obstruction is of the proof technique (fixed reserve, one coordinate per word).
* A flexible reserve (only the 608 pads of words [0, 38) rigid) would improve "every position set" to
  about 2^-26 and would need only d_pos >= 4 for about 2^-107; not done, and d_pos >= 4 is as unproved.

---------------------------------------------------------------------------------------------------
## 6. Attack classes (red team), with the reviewer's classification

| class | status | probability / advantage |
|---|---|---|
| (a) pad reuse, structure of the pad selection (max uses of one pad 9 at 2^13, 26 to 39 at 2^16, 41 to 61 at 2^17; about 1/16 of mixed words use a pad of their own level-0 lane) | UNRESOLVED as a proof ((O')); no leak with generic challenges in any run, all-low position sets included | see eps_CV |
| (b) zero region, layout, bit-valued data | CLOSED given (CV): public zeros only create data-free identities; (CV) gives independence from D, so low entropy of D is irrelevant | - |
| (c) independence of the view from the data | CLOSED given (CV) (Lemma 5.1(d), LEAN) | - |
| (d) final words alone | CLOSED by proof (Proposition D, PAPER): if the block-to-pad graph has a matching saturating the 24 + B blocks, the pad parts of the nonzero final words are independent except with probability B/(2^128 - 1) <= 2^-118.1 over the scales; at Boolean challenges the matching exists for every selection obeying the two mixer rules (their design rationale). The matching for generic challenges was computed for 320 real mixers (all exist); no bound over the mixer seed. Subsumed by (CV), not a separate requirement | <= 2^-118.1 given the matching |
| (e) malicious verifier / chosen challenges | **BROKEN outside the model** (L1). For the non-interactive proof: kind (i) all seven folds Boolean and a low row: 2^-890 times the position event; kind (ii) the four level-0 folds Boolean and essentially all positions low: 2^-508 times a position event below 2^-300 (not rerun by the reviewer). One, two or three Boolean folds: leak 0 with every position set tried | 2^-890 or less under Fiat-Shamir; about 0.72 per attempt for a malicious interactive verifier |
| (f) several proofs, seed provenance | CLOSED by code (stock path), conditional on the OS generator: every seed is a fresh draw, nothing derived from witness or message | outside the model if the generator repeats |
| (g) device / low-memory path | draw structure READ only; residual documented risk with a failing device generator and a guessable witness | outside the model |
| (h) sizes, nonces, grinding | CLOSED by code + RUN: proof length = fixed + 32 x (sibling count), a function of the positions; nonces are first valid nonces | - |
| (i) pre-opening layers | CLOSED on paper by Theorem L (section 4) | eps_pre <= n_P 2^-260.99 |

Who controls the failure event of (CV): omega is a hash output of the honest prover's transcript; only
the prover could bias it (it takes the first valid nonce), and it is honest in zero knowledge. So eps_CV
is a per-proof probability, not a per-query adversarial success probability.

---------------------------------------------------------------------------------------------------
## 7. Evidence at 3,072 pads (RUN; evidence for the listed instances only)

| source | what ran | instances | result |
|---|---|---|---|
| `cv-review.md` 2.2 | real prover, fresh seeds and Fiat-Shamir coins, q = 0, exact left kernel, every kernel vector classified on all data coordinates | 209 (56 / 40 / 40 / 40 / 33) | rank = n - k*, kernel = identities + claim chain, 0 data-seeing directions, all |
| `cv-geoms.md` 4 | real prover; slow path (exact kernel, fully classified) 70, fast path (rank certificate + 4 random claim-preserving directions) 108; 83 honest, 95 with forced positions or challenges | 178 over five geometries | no data-seeing direction other than the claim; honest: rank = n - k*, 83 of 83 |
| `cv-geoms.md` 6 | two-witness experiment on the real prover (replayed coins): solve for a pad adjustment, re-run the prover | 22 claim-equal pairs, 11 controls | all 22: every field element of the proof byte-identical; all 11 controls: no adjustment exists |
| `cv-reduce.md` 11 | real BEEP prover, random-direction test (Lemma RT, one-sided error 2^-128) | 12 at 30,916 words | (CV) holds, kernel 280 |
| `cv-rank.md` 10 | own C model: 1 real transcript, 53 synthetic with random positions (4 data sizes of 2^16), 18 with adversarial position families, 8 with forced dead words | about 80 | (CV) holds in all |
| `cv-redteam.md` 3.2, 5.1 | lab on the real mixer: 35 generic-challenge instances (many with all positions low), 74 with Boolean folds | 109 | generic: leak 0 in 35 of 35; Boolean: leak in 17 (class (e)) |
| `cv-review.md` 2.1, 2.4-2.6 | independent GF(2^128) arithmetic on three prover-extracted pad maps; own d_pos code; Boolean and low-position lab runs | 3; 1,080 position sets; 7 + 2; 4 | agree with the notes; one own prediction corrected by the run (position 8 with level-1 position 1 gives deficit 1, leak 0) |

Limits. (i) The data side V iota exists only in the harness's functional path (validated against the real
prover on the two-witness pairs); the reviewer wrote no independent model of the view rows. (ii) No run
used a q produced by the real ring switch; Theorem SZ' with the q = 0 runs makes that unnecessary for the
209 certified (pi, P). (iii) Before the final audit there was no q = 0 run at 34,525, 51,931 or 100,656 data words and
nothing at all at 100,656; the final audit ran 4 fresh q = 0 transcripts at each (section 14), which is a
sample of 4. (iv) The reviewer's second q = 0 batch was stopped early (16 and 17 transcripts at
2^13 and at 114,581 words; none for 62,280). (v) The lab (`r3-inst`) is the synthetic plan validated in an
earlier round, not re-validated here.

---------------------------------------------------------------------------------------------------
## 8. Margins

Counting: (CV) must fail once rank_M(V) - 1 > 3,072. The view uses 1,158 to 1,816 of 3,072 pad dimensions
(table in 5.1): 38% to 59%.

Synthetic extra opened rows (RUN, `cv-geoms.md` section 5, `cv-reduce.md` section 11): in every family,
structured ones included, the first failure is at the first row that pushes the count over 3,072 and
not one row earlier; each extra level-0 row costs 16 pad dimensions, each level-1 row 7.

| circuit | pad rank | first failure at extra level-0 rows | at extra level-1 rows |
|---|---|---|---|
| key-switch authorization | 1,294 | 116 (exact confirmation: 115 rows rank 3,063 leak 0; 116 rows rank 3,072 leak 6) | never (level 1 saturates at 1,338) |
| IronwoodJoinSplit<2> | 1,158 | 120 | never (saturates at 2,748) |
| payment, first key | 1,403 | 105 | 239 |
| key-switch validity | 1,816 | 79 | not run |

The positive control matters: the test does detect a failure when counting forces one. "No leak before
the first failure" rests on four sampled directions per step, except for the exact confirmation listed.

What the code checks (READ `beep/mod.rs` l.126-135): `Policy::new` rejects iff the per-lane injection of
the mixer cannot exist or `view_count() > PAD_WORDS` (1,311 / 1,410 / 1,926 against 3,072). This is the
counting necessary condition, conservative by 5 + Z + 1 functionals. It is not sufficient for (CV), and
nothing in the code relates the pad selection to the opened positions.

---------------------------------------------------------------------------------------------------
## 9. A runtime route that needs no further theory (design change; not in the code)

The predicate "(CV) holds for this (seed, coins, positions, q)" depends on public data only and is
decidable by one Gaussian elimination over GF(2^128) of a matrix of about 1,438 x 3,076 (1,954 rows at
2^17; one-sided error 2^-128 per random claim-preserving direction, or exact with the full kernel). A
prover that evaluates it before releasing a proof and restarts with fresh randomness on failure makes the
opening perfectly simulatable for an honest verifier: eps_CV = 0, restart probability eps_CV (believed
negligible, at most 2^-15.57 at 30,916 words). Reviewer: CORRECT. Cost: about 20 seconds to 2 minutes per exact
kernel in the harness (unoptimised, shared machine); for the hardware-wallet circuit the
elimination (1,344 x 3,076 field elements, about 66 MB) may not fit the device. The simulator needs the
same check, which is efficient. This converts the open problem (O') into a runtime check; it changes the
prover only, not the verifier or the proof format.

---------------------------------------------------------------------------------------------------
## 10. The deployed constant, 2,048 pads (only what a note established)

* Theorem RED, Lemma 5.1 and Theorem L do not depend on the pad count: at 2,048 pads (A4) reduces to
  eps_pre + eps_CV in exactly the same way, and eps_pre is the same.
* **No rank statement was examined at 2,048 pads in this round.** No Theorem CV-rank, no q = 0
  certificate, no red-team run. `cv-geoms.md` 7.3 notes that the earlier rounds' logs at 2,048 pads report
  no clear-view leak on their transcripts (four random data directions per transcript, synthetic q).
* Counting (`cv-rank.md` section 9): at 30,916 data words `view_count` = 1,410 <= 2,048 and counting still
  leaves 890 pad dimensions. For the largest circuit the same formula gives a pad rank of about 1,808 of
  2,048 (consolidation arithmetic from the layout, not measured): the counting margin is about 240
  dimensions, against 1,256 at 3,072 pads.
* The malicious-verifier leak L1 does not depend on the pad count.

So for the deployed protocol: no break found, no proof, less counting margin than at 3,072 pads, and
strictly less analysis.

---------------------------------------------------------------------------------------------------
## 11. Gaps, in order of leverage

1. **(O') / eps_O'** (section 5.4): the generic rank of the view on the pads for all but a negligible
   set of (mixer seed, position sets), at every pinned geometry. Proved only as 2^-15.57 at 30,916 data
   words. Sub-items: d_pos >= 7 (5.5), which would give 2^-110.48 there; cross-family independence of the
   two basis towers on the mixed blocks; a proof design for N = 2^13 and 2^17 and for the other three
   sizes of 2^16 (nothing exists). Alternative that removes the gap without theory: section 9.
2. **Second complete reading of the pre-opening layers** (Theorem L rests on one author's reading of
   about 5,000 lines; two partial readers; forced-target runs on 3 of 8 circuits). (COMPL) for every `?`
   of the three large files.
3. **INHERITED results not re-derived in this round**: Proposition IND for the real transcript schedule;
   Lemma 5.1, Proposition C, Theorem R+ and E_ch of `r3k-rederive.md` (inside Theorem CV-rank); the
   hash-model wrapper of 3.4 (salted-leaf hop, programming, eps_prg).
4. **Machine checking**: only the linear core of the reduction is in Lean. Lemma PC, the probabilistic
   wrapper, Theorem L, Theorem CV-rank, Theorem SZ' are paper proofs. The general form of Theorem SZ'
   (5.3) was re-derived once, in the final audit.
5. **Measurements missing**: more than 4 q = 0 certificates at 34,525 / 51,931 / 100,656 data words
   (section 14 has 4 each); an independent model of the view rows including the data side; the Monte-Carlo certificate
   for non-general position sets; Remark N1 executed end to end; Boolean-fold runs at N = 2^17 (lost to
   the memory limit; the mechanism does not depend on N).
6. Proposition D: no bound over the mixer seed for the matching (subsumed by (CV)).
7. Outside the model and not analysed: malicious verifier (broken, L1), repeated or stuck RNG, device and
   low-memory prover paths (the key-switch authorization circuit is the one the hardware wallet proves),
   side channels, several proofs under one oracle, BLAKE2s as it is.
8. 2,048 pads: no rank analysis (section 10).

---------------------------------------------------------------------------------------------------
## 12. Repairs applied and statements cut (relative to the five notes)

| note | item | action |
|---|---|---|
| `cv-reduce.md` | 140 field coins | corrected to 138 |
| `cv-reduce.md` | (CV-res) "could only weaken what is needed" | no slack exists (`cv-layers.md` Remark 4); eps_CV charged in full |
| `cv-reduce.md`, `cv-rank.md` | "ranks 1,158 / 1,462 / 1,816 not reproduced" | they are three circuits (5.1); the task summary's labels were wrong |
| `cv-rank.md` | equivalence "(CV) <=> rank(V G) = rank_U(nc) + 13" | only "<=" (the direction used) is valid in general; restated with rank_M in 5.1 |
| `cv-rank.md` | section 8, bounds for 34,525 / 51,931 / 62,280 | CUT: not a theorem |
| `cv-geoms.md` | Lemma T | restricted to the nc rows or q = 0; not used |
| `cv-geoms.md` | Theorem SZ (per q; measured with synthetic q) | replaced by Theorem SZ' (q = 0 certificate, every q); bad event is a vanishing batching scalar; D recomputed (216,676 / 1,828,066 / 3,678,448) |
| `cv-geoms.md` | statement (O) "generic rank = n - k* for general position" | replaced by (O') with rank_M(nc) + 13; the n - k* form fails with probability 2^-11.1 / 2^-20.9 / 2^-22.9 |
| `cv-geoms.md` | gap G8 (sampling sets of the challenges), gap G2 (synthetic q) | closed (READ; Theorem SZ' with the 209 q = 0 runs, per certified (pi, P)) |
| `cv-redteam.md` | degree estimate 2^22.5 / 2^23.8 / 2^19.5 | superseded by the exact count (2^20.8 / 2^21.8 / 2^17.7) |
| `cv-redteam.md` | "2^-896" for all seven folds Boolean | 2^-890.0 (x_0 = 0 is rejected, so x_0 has one Boolean value) |
| `cv-layers.md` | "error at most 2^-253 for the pinned circuits" | n_P measured for 3 of 8 circuits only; stated as n_P 2^-260.99 |
| all | "(A4) proved / closed" in any form | not claimed anywhere in this note beyond the table of 0.2 |

No Lean statement was found wrong; `HinokiZK/ClearView.lean` is unchanged and builds (6,707 jobs; axioms of
`CV.card_fibre_eq`, `cv_iff_card_fibre_eq`, `CV.row_form`: propext, Classical.choice, Quot.sound).

---------------------------------------------------------------------------------------------------
## 13. Reproducibility

Sources and logs (no binaries, no build directories, no crate copies beyond diffs):
`crates/hinoki/formal/experiments/models/cv/` with a README; session originals under
`/tmp/claude-0/s/819529963963/scratchpad/cv/`.

Re-run in this consolidation (`cv/consolidate/check.py`, `check.log`): the dominant matching terms in
exact rationals; the three Schwartz-Zippel bounds; the constants of Theorem CV-rank at d = 1 and d = 7;
the non-general-position probabilities in exact rationals (2^-11.13, 2^-20.95, 2^-22.95); the Fiat-Shamir
probability of seven Boolean folds (2^-890.0; 2^-902.8 with position 0); the coin and row counts; k* and
n - k* for all eight circuits; `lake build` and the axiom lines; the transcript counts of the reviewer's
q = 0 logs (209 STAT lines, 209 with LEAK=0) and the seven Boolean-fold leak dimensions (0,1,1,2,0,4,1).
Read in the source: `PAD_WORDS = 2048` (l.18), the x_0 = 0 rejection (l.862-869), `weights.extend([eta,
F::ONE])`, the `view_count() > PAD_WORDS` guard. NOT re-run here: any rank battery, the forcing runs of
the layers, the lab, the d_pos certificates, the matching sums beyond their dominant term.

---------------------------------------------------------------------------------------------------
## 14. Final audit (a reader who wrote none of the above)

Scripts and logs: `crates/hinoki/formal/experiments/models/cv/final/` (session originals under
`/tmp/claude-0/s/819529963963/scratchpad/cv/final/`). Nothing under `crates/*/src` was touched.

**Result.** No statement of this note was found wrong. No new leak. The verdict of section 0 stands
unchanged: (A4) is proved on paper only with error 2^-15.57 (+ eps_pre) at 30,916 data words, modulo
inherited lemmas, and is unproved at the other seven circuits; the only leak is L1, outside the model.

**Re-derived against the source** (`pcs/beep/mod.rs` l.80-235, 505-1005; `compact_mask.rs`;
`ring_switch/trace_packing.rs`; `pcs/transcript_masks.rs` l.100-230; `commitment.rs` l.288-304;
`binary_field.rs` l.373).
* `Policy::new` raises `packed_log` to ceil_log2(data_words + PAD_WORDS); with 3,072 pads this gives the N of
  section 1 for all eight sizes.
* Row count of the view from `prove_or_verify`: 2 + 46 + 8 + 2 + 608 + 30 + 6 + 512 + 224 = 1,438 (2^16),
  2 + 48 + 8 + 2 + 608 + 32 + 6 + 1,024 + 224 = 1,954 (2^17); `view_count` = n - (level-1 queries). Field
  coins 2 + 3 + 90 + 2 + 41 = 138.
* (H-lin): DEEP values, final words, opened rows and pin claims are linear in the current folded message;
  the two fold coefficients are bilinear in (message, running weights) with public weights.
* Claim chain: h(x) = p0 + x (claim + (x + 1) p1) is <bind(m, x), bind(w, x)> when claim = <m, w>;
  the between-level update and the final check `dot(weights, message) == claim` close it; the coefficient
  of c0 on the constant coefficient of the last fold is the batching scalar drawn after that fold.
  <ext(q), iota(D) + G r> = <q, D> in characteristic 2 from `extend_weights`.
* q enters the running weights only as gamma[0] ext(q) times later leading scalars (the fact behind
  Theorem SZ'); with q = 0 the first weight vector does not involve gamma[0].
* k* = q1 + 5 + Z + 1 and n - k* for all eight circuits (table of 5.1), from the layout.
* Simulator (3.2): m' = iota(t e_A) + G r' has claim value t because the last weight is 1
  (`weights.extend([eta, F::ONE])`); the last data word is the committed square of the blind, which the
  simulator's stand-in vector need not respect, since (CV) is a statement over all of F^A.
* Theorem RED: conditioning on (inner masks, pre-opening coins) fixes (D, q, t); the opening's datum and r
  are independent of that in G_int; the transcript order (header binding values are sent before the layers)
  plays no role in G_int.
* Section 9 (prover-side check): correct because q is a public function of the earlier transcript, so the
  simulator can apply the same rejection; the tilt of the earlier transcript is then the same on both
  sides.
* General form of Theorem SZ' (5.3): correct as written (a rho-minor of V_0 G gives a nonzero Phi_q; at a
  point rank_M(nc) is at most its generic value; rank(V_q G) <= rank_M(nc) + 13 needs the claim chain to
  involve a coefficient row, one event of probability 2^-128).

**Recount, masks against revealed values, for the two layers with no slack by construction.**
* Product gadget of `transcript_masks::State` (one depth): 6 committed words a, b, c, a', b', c' with
  c = ab, c' = a'b' determined; 4 messages (left + a, right + b, a + tau a', b + b'); for tau != 0 the map
  from (a, b, a', b') to the 4 messages is a bijection for every clear value. 4 pads, 4 messages, none left.
* Trace packing: 130 committed words (128 seeds, blind, its square); 129 messages. U_i = s_i^2 + s_i + (terms
  free of s_i) is uniform on the trace-zero hyperplane and consumes 127 of the 128 bits of s_i; A = blind +
  <seeds, delta> consumes the blind. 16,512 mask bits against 16,384 revealed bits: the residue is the
  2^128 fibre of Remark 4 (s_i -> s_i + e_i, blind -> blind + <e, delta>, e in F_2^128), which is not F-linear.
  So these layers hide their own messages and contribute nothing to hiding D in the opening, as stated.
* Opening, thinnest counting margin: key-switch validity, 114,581 data words: 1,954 - (28 + 5 + 104 + 1) =
  1,816 pad dimensions used of 3,072; measured 1,816 on 3 fresh transcripts.
Not re-read: `gkr/`, `binary_sumcheck.rs`, `pallas_gate_sumcheck/`, `masked_pallas.rs`,
`fp64_bit_sumcheck.rs`, `bitz/mod.rs` beyond the two gadgets above. Theorem L still rests on one complete
reading.

**Theorem CV-rank, composition and numbers (`final/pt.py`, `final/logs/pt.log`).** Re-derived: the Hall
defect argument of `cv-rank.md` section 4 (minimal violating set, 2 tau - 16 i <= 16 j, at most 966 reserved
candidates per final lane because every residue class mod 128 holds 7 or 8 reserve pads, (s/n)^m bound,
independence across lanes), and the union of bad events of its section 7. Recomputed with own code:
log2 p_d = -15.5742, -32.1904, -49.3873, -66.9980, -84.9303, -103.1259, -121.5442, -140.1557 (d = 1..8);
dominant term exact -15.6054 (d = 1), -121.5528 (d = 7); challenge constants 184,642 (d = 1), 187,300
(d = 7); bounds 2^-15.574 and 2^-110.484. Schwartz-Zippel: (D + 1)/2^128 = 2^-110.27 / 2^-107.20 / 2^-106.19
(the note's 2^-107.19 and 2^-106.18 are valid upper roundings). NOT re-derived: the inherited statements
(Proposition IND; Lemma 5.1, Proposition C, Theorem R+, the constant 24,305 of E_ch in `r3k-rederive.md`),
Lemma S1 and Theorem M beyond a reading, the degree count D beyond its order of magnitude, d_pos.

**Fresh exact kernel tests (RUN `final/run.sh`, `final/logs/fa_*.log`).** Real prover of the 3,072-pad
scratch build (commit, bind, prove, verify), fresh seeds, honest Fiat-Shamir coins and positions, q = 0,
exact left kernel of V G, every kernel vector applied to all data coordinates:

| circuit | data words | N | transcripts | rank(V G) / kernel | data-seeing directions |
|---|---|---|---|---|---|
| key-switch authorization | 3,692 | 2^13 | 4 | 1,294 / 50 | 0 |
| IronwoodJoinSplit<2> | 30,916 | 2^16 | 4 | 1,158 / 280 | 0 |
| OrchardRecovery | 34,525 | 2^16 | 4 | 1,186 / 252 | 0 |
| SaplingRecovery | 51,931 | 2^16 | 4 | 1,322 / 116 | 0 |
| IronwoodJoinSplit<5> | 69,332 | 2^17 | 3 | 1,462 / 492 | 0 |
| payment, second key | 100,656 | 2^17 | 4 | 1,707 / 247 | 0 |
| key-switch validity | 114,581 | 2^17 | 3 | 1,816 / 138 | 0 |

26 transcripts, rank = n - k* and kernel = structural identities + claim chain in all, the harness's
assertion that every row functional reproduces the proof's value passed in all. By Theorem SZ' each
certifies its own (pad selection, positions) for every q. The three sizes that had no q = 0 run now have 4
each; a sample of 4 bounds nothing. Payment, first key (62,280) was not re-run. Same harness as the
reviewer's (not an independent implementation).

**L1 reproduced (RUN `final/l1.sh`, `final/logs/l1_*.log`).** Lab `r3-inst`, N = 2^16, 30,916 data words,
real mixer, all seven folds 1, level-0 position 0: leak dimension 1, 2, 1, 1 on 4 fresh seeds (4 of 4);
control with generic folds and level-0 position 0: leak 0. Mechanism READ: `interpolate(lo, hi, 1) = hi`;
`NovelBasis::at(log, 0)` is the first unit vector, so level-0 row 0 is m[0..16). Lab only: the real-prover
harness cannot force fold challenges and positions together, so L1 was not reproduced on the executing
prover.

**Lean.** `lake build`: 6,707 jobs, success. `ClearView.lean` read in full: five statements
(`CV.card_fibre_eq`, `cv_of_card_fibre_eq`, `cv_iff_card_fibre_eq`, `exists_smul_of_ker_le`, `CV.row_form`),
abstract linear algebra with a finite pad space; no `sorry`, `admit`, `native_decide` or `axiom` in the file
(the one grep hit is the word "sorry" in its header comment); axioms of the three main theorems: propext,
Classical.choice, Quot.sound. The file proves nothing about the protocol's matrices, the rank condition
or any probability.

**Repository.** `git status`: modified `docs/zk-unsalted.md`, `formal/HinokiZK.lean` (one import line); new
`formal/HinokiZK/ClearView.lean`, `formal/notes/clearview.md`, `formal/notes/cv-*.md`,
`formal/experiments/models/cv/`. Nothing under any `src`. No binary, no target directory, no file above
1 MB among the new files (largest: this note, 64 kB).

**Changes made by the audit** (this note and `docs/zk-unsalted.md` section 1 and 10): the three "not run"
entries of table 0.2 and the three "model / arithmetic only" entries of table 5.1 now cite the 4 fresh
transcripts each; L1 cites the second reproduction; the general form of Theorem SZ' is marked as
re-derived once; the document's summary says "proved on paper, modulo inherited lemmas" where it said
"proved"; this section and `cv/final/` added. No claim was strengthened beyond these measurements.
