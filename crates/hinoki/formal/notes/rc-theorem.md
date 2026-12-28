# rc-theorem: the clear-view zero-knowledge theorem for the prover with a rank check and rejection

Line "theorem" of the round "design and prove the prover-side rank check". It extends Theorem RED of
`clearview.md` (section 3.3) to a prover that evaluates a public predicate Good on the proof it has just
made and discards the attempt when Good fails. Self-contained; it uses `clearview.md`, `rankstmt.md`,
`rulep.md`, `rp-ks13.md`, `cv-reduce.md`, `t100-indep.md`, `r3k-tier2.md` and the crate sources as read on
this date. Nothing under `crates/*/src` was changed, nothing was committed, no Lean file was edited by
this line. Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/rc/theorem/`.

Status words. PAPER: complete argument written here, not machine-checked. TOY-EXACT: every inequality or
equality of the statement was checked by exhaustive enumeration with exact rationals on a finite toy
protocol of the same shape (section 12); evidence that the statement is not mis-derived, not a proof
about Hinoki. READ: read in the crate source by this line. INHERITED: taken from an earlier note, not
re-derived here. MEASURED: exact computation on finitely many real-prover transcripts. OPEN: neither
proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

Negative part first.

1. **Nothing here is machine-checked by this line.** Theorem REJ and its lemmas are PAPER + TOY-EXACT. A
   Lean file `formal/HinokiZK/RankCheck.lean` of the Lean line was being written at the same time; its
   note `rc-lean.md` (which appeared after my text was complete) reports abstract machine-checked forms
   of the same loop statements (`released_cond`, `released_close`, `checked_exact`, ...; uniform finite
   coin spaces, bounds per event of the form n * Delta). I read some of its statements, did not build
   or audit the file, and cite none of it as support; my Lemma LOOP has the extra factor form
   1/max(p, p') and the joint law with T, which I did not compare with the Lean statements.
2. **The theorem is a statement about the ideal-transcript game G_int**, like Theorem RED. Its passage
   to the proof string in the random-oracle model is the INHERITED wrapper of `clearview.md` 3.4, plus
   one new PAPER-sketch step for the discarded attempts (section 7) that nobody re-derived at byte level.
3. **The theorem gives zero knowledge, not liveness.** For key-switch authorization (N = 2^13) there is
   still no proved bound on Pr[not Good] for any mixer and any candidate check, and at 2,048 pads there
   is none for any circuit. The zero-knowledge bound does not need one **provided the retry cap aborts
   (releases nothing)**; with "release the last attempt at the cap" the bound needs Pr[not Good]^R and is
   then unproved for N = 2^13 and for 2,048 pads.
4. **A retry that keeps the inner masks is NOT covered when Good depends on the claim vector q.** In
   Hinoki q depends on prover messages (`cv-reduce.md` 2.5), so the exact check does depend on masked
   messages; keeping the inner masks U across a retry then costs up to Pr[not Good] in statistical
   distance (2^-17 for the stock mixer, i.e. the whole gain is lost), and the toy model shows a real
   leak in that configuration (SD = 1/128 with every other error term equal to 0). The retry must be a
   full restart with all seven seeds fresh.
5. **No earlier layer of the proof can be kept across a retry**: the mixer seed and the root are
   absorbed before the first circuit challenge (READ), so every coin of every layer changes.
6. Outside the model, as before: device / low-memory path with a failing generator (attempts become a
   deterministic function of the witness), timing of the arithmetic, malicious verifier, repeated RNG.
7. Which predicate Good implies (CV) for Hinoki's matrices is NOT proved in this note: the theorem takes
   "Good implies (CV)" (exact version) or the number eps_res (residual version) as input. Section 11
   lists, per candidate check, where that input comes from and its status.

Positive part.

* **Theorem REJ (PAPER, TOY-EXACT).** For the checked prover with a full restart and a cap of R attempts
  that aborts, in G_int, for every valid (x, W), jointly for (number of attempts, released view or
  abort):

      SD( real , simulated )  <=  min( R , 1/max(p_W, p_S) ) * ( eps_pre + eps_res ),

  eps_res := sup_q Pr_omega[ Good and (CV) fails ] (= 0 when Good implies (CV)), p_W, p_S the
  per-attempt acceptance probabilities. No lower bound on Pr[Good] is used in the form R * ( ).
* With the exact check and R = 16: **<= 16 * n_P * 2^-260.99 < 2^-244.9 for all eight pinned circuits**,
  for the stock mixer and for rule P_80, at 3,072 pads **and at 2,048 pads** (the theorem does not
  depend on the pad count or on the mixer; only the retry rate does).
* The number of attempts, the stage at which each discarded attempt failed, and even the complete
  public part (coins, pre-opening messages) of discarded attempts are simulated within the same bound:
  the only thing of a discarded attempt that must stay secret is its opening values Y (and its
  secrets).

---------------------------------------------------------------------------------------------------
## 1. The checked prover

### 1.1 Objects (from `clearview.md` sections 1-3; nothing new)

One attempt of the stock prover (`proof/prover.rs::prove_with_advice`, READ) draws its seeds (seven per
proof on the stock path according to `clearview.md` section 1, RUN there; I read the call sites, every
`random_fields` / `commit` call draws a seed of its own, and did not recount) through
`pcs/beep/mod.rs::random_seed` in this order: BitZ tail and Pallas pads (`opening.pad`), binary
masks (`mask_layout.sample`), **mixer seed sigma** (`Policy::prepare_message`, l.219-222, drawn BEFORE the
message is masked), compact pads r (`Layout::mask` -> `random_fields(PAD_WORDS)`), level-0 salts
(`beep::commit`, l.432), and later the level-1 salts. Then: root R_0, binding (`Policy::bind`: binding
points are a hash of (root, frame, data_words, sigma)), main transcript (absorbs root and binding, i.e.
sigma and the two binding values), nonce, Pallas layer, fp64 layer, reduction and ring-switch layers,
BEEP opening.

Clear view of an attempt: z = (x, c_pre, a, c_B, Y): pre-opening coins, pre-opening messages, the
opening's coins (sigma, binding points, the opening's field challenges, both position sets, nonces), the
opening's field values Y = V(omega, q)(iota D + G_sigma r). pub(z) := (x, c_pre, a, c_B) is "everything
except Y". The claim (q, t) = Claim(x, c_pre, a) is a function of pub(z), computed by the verifier's
code. omega := the opening datum inside c_B. An attempt can also abort ((COMPL): coin events only:
tau = 0, x_0 = 0, a compact nonce out of range); write z = ABORT then.

### 1.2 Definition

**Good.** A predicate Good(pub) of the public part, deterministic or with private coins xi of its own
(Good(pub, xi), xi independent of everything; the random-direction test is of this kind). Good(ABORT) :=
false. Since all coins are recomputed from the proof string by Fiat-Shamir, **Good is a function of
(statement, proof string)**: the prover evaluates it by replaying its own finished proof as the verifier
(what the harness `formal/experiments/rank` does), and anyone can evaluate it on a released proof.
Candidates (section 11): E1 exact (CV)(omega, q); E2 random-direction test; E3 rank certificate;
C0 q = 0 certificate; C1 matching check; C2 word-level check.

**Checked prover P_chk[Good, R].** Compute the witness-side data once (synthesis, `witness_from_advice`,
packing: deterministic functions of (x, W)). For i = 1, ..., R: run one complete attempt with **all
seven seeds fresh** (a full call of the body of `prove_with_advice`); if it aborts or Good fails, erase
the attempt (proof bytes, masks, pads, salts, Merkle trees) and continue; otherwise release the proof
and stop. After R failures return an error and release nothing. T := index of the released attempt.
Observable output: O = (T, z_T), or CAP.

Point of evaluation: after `beep::prove` returns (the positions of level 1 and the last challenges exist
only then). A part of Good that depends on sigma alone may be evaluated inside `prepare_message` before
anything is committed (section 6.4). What is redrawn: everything (section 6 shows why). Retries: a
parameter R; R = 16 is used in the numbers below (any R <= 2^100 keeps the exact-check bound below
2^-144).

**Simulator S_chk[Good, R](x).** The same loop around S_int of `clearview.md` 3.2, with S_int's coin
process run WITHOUT its resampling steps so that an attempt aborts exactly when the honest coins would
(the abort event is a coin event of witness-independent probability alpha, Lemma PC + (COMPL)).
Efficient when Good is.

**Not the checked prover** (variants treated below because an implementation may be tempted):
(V-last) at the cap release the last attempt anyway; (V-keep) keep some secrets across attempts.

---------------------------------------------------------------------------------------------------
## 2. Model and hypotheses

G_int, D_int(x, W) and the hypotheses (A2), (COMPL), (H-noread), (H-lin), (PRE) with eps_pre are those
of `clearview.md` section 2 and 3.1, verbatim. Additional, for the loop:

* (A2-R) the seeds of different attempts are fresh and independent (the idealised streams of different
  attempts are independent). For the stock path this is `SysRng` (READ `random_seed`); HYPOTHESIS.
* (H-pub) Good is a function of pub (and private check coins), never of Y, of the secrets or of timing.
  True by construction for every candidate of section 11.

Attempt laws on Z u {ABORT}: A_W := "ABORT with probability alpha, else D_int(x, W)" (real attempt),
A_S := the same with S_int(x) (simulated attempt). By Lemma PC and (COMPL) this is the law of one real
attempt in G_int.

p_W := A_W[Good], p_S := A_S[Good] (per-attempt acceptance probabilities).
eps_res := sup over q with q_A = 1 of Pr_omega[ Good(omega, q) and not (CV)(omega, q) ], omega with the
law of Lemma PC (for a check that reads more of pub than (omega, q), take the sup over that too).

---------------------------------------------------------------------------------------------------
## 3. Lemmas

**Lemma RED+ (pointwise form of Theorem RED; PAPER; its linear core is the Lean theorem
`ClearView.CV.card_fibre_eq`).** Let H_0 = D_int(x, W) and H_1 the hybrid of the proof of Theorem RED
(Y replaced by Y' = V(iota(t e_A) + G r'), r' fresh). Then
(i) pub has the same law under H_0 and H_1;
(ii) for every view z with (CV)(omega(z), q(z)): H_0(z) = H_1(z).
Proof. (i) Only Y is replaced. (ii) Fix W. H_0(z) = sum over (U, c_pre) consistent with (c_pre, a) of
their weight, times Pr[c_B], times Pr_r[V(iota D + G r) = Y]; c_B is independent of (U, c_pre) by Lemma
PC and r is independent of everything by (A2) and (H-noread). H_1(z) is the same sum with
Pr_r'[V(iota(t e_A) + G r') = Y]. Given (U, c_pre): <q, D> = t = <q, t e_A> (q_A = 1), so under (CV) the
two fibre counts are equal (Lemma 5.1 (a)=>(d)). QED

**Lemma FILTER (PAPER).** F(z) := z if Good(z), else FAIL (also for z = ABORT). Then

    delta_F := SD( F(A_W), F(A_S) )  <=  eps_pre + eps_res,      |p_W - p_S| <= eps_pre.

More generally the same bound holds for F''(z) := z if Good(z), else pub(z) (ABORT stays ABORT).
Proof. Extend H_0, H_1 by the common abort mass alpha. F''(H_0) and F''(H_1): on {not Good} both output
pub, same law by RED+(i) and (H-pub); on {Good and (CV)} they agree pointwise by RED+(ii); the remaining
set B = {Good and not (CV)} is a function of pub, has the same mass beta under both, and
beta = E_q[Pr_omega[Good and not (CV)]] <= eps_res because omega is independent of q (Lemma PC). So
SD(F''(H_0), F''(H_1)) <= beta <= eps_res. H_1 and S_int are the same randomised function of (c_pre, a)
(proof of Theorem RED), and F'' is a function of the view (and of private check coins, independent), so
SD(F''(H_1), F''(A_S)) <= eps_pre by data processing. F is a function of F''. For the acceptance
probabilities: Good is a function of pub, and SD(pub under H_0, pub under S_int) <= eps_pre. QED

**Lemma GEO (the released proof has the conditional law; PAPER; TOY-EXACT by direct enumeration of two
attempts).** Under (A2-R) the attempts of P_chk are i.i.d. with law A_W. Hence for k <= R and z with
Good(z):

    Pr[O = (k, z)] = (1 - p_W)^(k-1) A_W(z),      Pr[O = CAP] = (1 - p_W)^R,

T is truncated geometric with parameter p_W, and given T = k (any k) the released view has the law
A_W( . | Good) = D_int(x, W)( . | Good): the conditional distribution given Good, independent of T.
Proof. Attempt i is a function of (W, x) and of the randomness of attempt i alone (in G_int its coins
are fresh; its seeds are fresh by (A2-R)); the loop releases the first attempt in the set Good. QED
"Discarded after its commitments were hashed" changes nothing in G_int (hash values are fresh coins
there); in the hash model it is the content of section 7.

**Lemma LOOP (two i.i.d. loops; PAPER; TOY-EXACT).** Let mu, nu be laws on a countable set, G a set,
p = mu(G), p' = nu(G), delta_F = SD(F(mu), F(nu)) = (sum_{z in G} |mu(z) - nu(z)| + |p - p'|)/2. Let
O_mu, O_nu be the outputs (T, z_T) or CAP of the loops with cap R in {1, 2, ..., infinity}. Then

    SD(O_mu, O_nu)  <=  min( R , 1/max(p, p') ) * delta_F .

Proof. (a) O is a function of R i.i.d. samples of F(.); hybrid over the R samples: R delta_F (valid for
p = 0 too). (b) Uncapped, p > 0: 2 SD = sum_k sum_{z in G} |(1-p)^(k-1) mu(z) - (1-p')^(k-1) nu(z)|
<= sum_k (1-p)^(k-1) sum_G |mu - nu| + p' sum_k |(1-p)^(k-1) - (1-p')^(k-1)|
= (sum_G |mu - nu|)/p + p' |1/p - 1/p'| = (sum_G |mu - nu| + |p - p'|)/p = 2 delta_F / p (the sign of
(1-p)^(k-1) - (1-p')^(k-1) does not depend on k). By symmetry 1/max(p, p'). The capped output is a
function of the uncapped one. QED
The factor is not an artefact: conditioning on a set of mass p can magnify a difference by 1/p.

---------------------------------------------------------------------------------------------------
## 4. Theorem REJ (clear-view zero knowledge with rejection, in G_int)

**Theorem REJ (PAPER; TOY-EXACT).** Assume (A2), (A2-R), (COMPL), (H-noread), (H-lin), (PRE) with eps_pre,
(H-pub). For every valid (x, W), every R >= 1, with O_W the output of P_chk[Good, R] in G_int and O_S the
output of S_chk[Good, R](x):

    (general)   SD(O_W, O_S)  <=  min( R , 1/max(p_W, p_S) ) * ( eps_pre + eps_res );
    (exact)     if Good implies (CV):  SD(O_W, O_S)  <=  min( R , 1/max(p_W, p_S) ) * eps_pre .

Moreover:
(a) the released view, given that one is released, has law D_int(x, W)( . | Good) (Lemma GEO);
(b) |p_W - p_S| <= eps_pre, so SD(T_W, T_S) <= min(R, 1/max(p_W, p_S)) eps_pre and for two witnesses of
    the same statement SD(T_W, T_W') <= 2 min(R, 1/p_S) eps_pre: **the retry count is witness-independent
    up to eps_pre, whatever eps_res is**;
(c) the same bound holds if the adversary additionally sees, for every discarded attempt, its complete
    public part pub (all coins, nonces, pre-opening messages, hence also the stage at which it failed
    and the time spent grinding) but not its opening values Y;
(d) (V-last) if the last attempt is released at the cap although it failed:
    SD <= min(R, 1/max(p_W, p_S)) (eps_pre + eps_res) + (1 - min(p_W, p_S))^R, and nothing better holds
    in general (a failed attempt is an ordinary proof with a (CV) failure, charged in full);
(e) with eps_pre = 0 and Good implying (CV) the simulation is perfect.
Proof. Lemma GEO for both loops (the simulator's attempts are i.i.d. by construction), Lemma FILTER for
delta_F (with F'' for (c)), Lemma LOOP. (b): T is a function of the acceptance bits; two geometric laws
with parameters p, p' are at distance <= min(R, 1/max) |p - p'|. (d): couple with the aborting loop; they
differ only on CAP. QED

What the theorem does not say. One checked proof. Honest prover, honest verifier (Fiat-Shamir). G_int
only. Nothing about which Good implies (CV) for Hinoki. Nothing about the probability of CAP
(liveness): Pr[CAP] = (1 - p_W)^R, for which bounds exist only where eps_CV is bounded. Nothing for
(V-keep) (section 6).

Remarks.
1. The theorem uses no property of the geometry, of the mixer or of `PAD_WORDS`: Lemma RED+ holds for
   every pad map G (the Lean lemma is for an arbitrary finite pad space), eps_pre is pad-free.
2. Order of quantifiers (L3 of `clearview.md`): Good is evaluated for the q of the attempt, after q is
   fixed; "Good(omega, q)" is the right object. A check that certifies (omega) for all q at once (C0) is
   stronger than needed.
3. A randomised check: carry xi through the proof as part of pub that is never released; eps_res is then
   a probability over (omega, xi).
4. The released proofs all satisfy Good, and Good is publicly checkable on a proof. This is part of the
   simulated distribution, not a leak. (It also means an observer can tell proofs of an unchecked
   prover that fail Good from checked ones.)
5. Soundness is untouched: the verifier is unchanged, and a cheating prover could always retry.

---------------------------------------------------------------------------------------------------
## 5. Item (1): in which model is the datum, hence Good and the retry count, independent of the witness

* **In G_int, exactly, for the opening datum.** omega (sigma and its stream, binding points, the 138 /
  142 / 152 field coins, both position sets, nonces) is independent of (W, U, r) with a law that depends
  on the key only (Lemma PC, PAPER + READ, `cv-reduce.md` section 3).
* **In G_int, up to eps_pre, for q.** q is a function of (x, c_pre, a) and **depends on prover messages**
  (`cv-reduce.md` 2.5: through the announced masked integers that select branch images; I did not
  re-read `Factor::power`). By Theorem L the tuple a is, up to eps_pre <= n_P 2^-260.99, uniform on a
  fixed range and independent of the witness and of the coins. So the law of (omega, q), of the event
  Good and of T is the same for all witnesses up to eps_pre per attempt: Theorem REJ (b). For a check
  that reads omega only (C0 below, or any mixer-only or position-only check) the law of Good and of T is
  EXACTLY witness-independent in G_int.
* **In the ideal-hash model**, up to the collision term: Proposition IND / IND' (INHERITED) gives the
  product experiment for one attempt; for R attempts see section 7.
* For the real hash function: no statement (as everywhere in these notes).

Why discarding does not leak (the precise dependence). An attempt's commitments depend on the witness
and are hashed into its coins; the attempt is discarded on a function of (coins, pre-opening messages).
In G_int the coins are fresh and independent of the commitments, and the pre-opening messages are
one-time-padded by masks that are fresh in the next attempt. Conditioning on "attempt i failed" is
therefore conditioning on an event that is independent of everything attempt i+1 uses: Lemma GEO. The
two places where this could break are exactly (i) hash values that are not fresh across attempts
(section 7) and (ii) masks that are not fresh across attempts (section 6).

---------------------------------------------------------------------------------------------------
## 6. Item (2): what must be redrawn

### 6.1 What depends on the mixer seed (READ)

`CommittedWitness::new` (`pcs/mod.rs` l.249-275): `prepare_message` draws sigma, then `mask` builds
m = iota(D) + G_sigma r; `beep::commit` hashes m into the root; `binding` hashes (root, frame,
data_words, sigma) into the binding points and evaluates m there. `prove_with_advice` (l.75-82) then
absorbs root and binding into the main transcript BEFORE the nonce and before the first circuit
challenge; the two exchange transcripts absorb the context and the root; the opening transcript absorbs
root, frame, data_words, sigma, binding values, context, weights, target (`prove_or_verify` l.792-796).
So **a new sigma gives a new m, a new root, new binding values and new coins in every layer. No prover
message of any layer can be reused.** A retry that "keeps the earlier layers of the proof" does not
exist for this protocol without changing the transcript order, i.e. the verifier.

What a retry can keep is prover-internal and transcript-independent: (i) the deterministic witness-side
data (always kept; not randomness); (ii) secrets: inner masks U (three seeds), compact pads r, salts.

### 6.2 Proposition PART (partial redraws; PAPER; TOY-EXACT)

G_int; sigma and all coins are fresh in every attempt; Good satisfies (H-pub).
(i) **Keeping r, everything else fresh: exactly the law of the full restart.** T and the public parts of
    all attempts are functions of (U_i, coins_i) and do not involve r ((H-noread), (H-pub)); r is
    independent of them; the released Y_T is computed from a uniform r. (Saves 3,072 field elements of
    randomness: nothing. In the hash model the discarded root depends on the same r; not analysed. Do
    not do it.)
(ii) **Keeping U (and r), Good a function of the opening datum omega only: exactly the full restart.**
    T is then a function of coins alone, independent of (U, r).
(iii) **Keeping U, Good depending on q: NOT covered.** Coupling with the full restart on the first
    attempt gives only SD <= [bound of Theorem REJ] + Pr[T >= 2] <= ... + (1 - p_W). This cannot be
    improved in general: in the toy model with q depending on a masked message, eps_pre = 0 and
    Good = (CV), the released (T, view) is at distance exactly 1/128 from the simulator when the inner
    mask is kept, and exactly 0 with a full restart (section 12). Mechanism: the failed attempt's
    message a_1 = clear_1(W) + U decided Good_1; conditioning on the failure tilts U in a
    witness-dependent way, and the released attempt's messages use the same U.
    For Hinoki q does depend on prover messages, so with the exact check E1 (or E2, E3) a retry that
    keeps the inner masks has the proved bound eps_pre-term + Pr[not Good]: 2^-17.12 / 2^-16.87 (stock
    mixer, seven circuits), nothing at N = 2^13. Whether the real dependence of (CV) on q is strong
    enough to matter is OPEN; no leak was computed for Hinoki.
(iv) Salts: not part of the clear view; keeping them is outside G_int and was not analysed. Redraw.

### 6.3 Consequence

**On failure redraw all seven seeds: a full restart of the attempt.** Cost of a retry = one proving
time without synthesis. This is the only variant Theorem REJ covers for a q-dependent check. With an
omega-only check (C0) keeping U would be sound in G_int (PART (ii)) but saves only the three mask
streams, since every layer must be recomputed anyway (6.1).

### 6.4 The one cheap retry that is sound: a mixer-only pre-check

If Good = Good_sigma(sigma) and (later check), the prover can evaluate Good_sigma right after drawing
sigma in `prepare_message` and redraw sigma alone until it holds, before `mask`. At that point nothing
else of the attempt has used sigma, sigma is independent of all other secrets, and nothing was hashed:
the resulting attempt law is exactly "A_W conditioned on Good_sigma" in G_int and in the hash model
alike, and Theorem REJ applies to the remaining late check with attempt law A_W( . | Good_sigma) on both
sides (the simulator applies the same pre-check). Cost per redraw: one `Layout::visit` (0.7 to 8.5 ms
measured for `mask` in `rp-impl.md`). This is rule-P-like behaviour obtained by rejection instead of by
a rule change; the proof format and the verifier do not change, and sigma is then uniform on a public
subset of seeds. Anything that involves positions or challenges cannot be pre-checked.

---------------------------------------------------------------------------------------------------
## 7. From G_int to the proof string, with discarded attempts (PAPER sketch on top of INHERITED)

INHERITED for one proof (`clearview.md` 3.4): eps_coll (Proposition IND / IND', distinct hash inputs
because every transcript absorbs R_0 before its first squeeze), the salted-leaf hop, programming of the
oracle at the transcript inputs, first-valid-nonce programming, eps_prg. Call their sum eps_hash(1).

New for the loop. The checked prover with T attempts is the experiment "T proofs with fresh seeds under
one oracle, of which only the last is released".

* **Proposition IND-R (PAPER sketch; extension of Lemma DI' across attempts).** Inputs of the same
  transcript label in two attempts contain the roots R_0^(i), R_0^(j) at the same offset (READ: main
  transcript: domain, key digest, log_rows, instance, root; exchange transcripts: context, root; binding
  and opening transcripts: root first), the mixer digests take the seeds sigma_i, sigma_j, the work
  hashes take squeezed digests. So the hash inputs of different attempts are pairwise distinct unless
  two of the at most R (2 n_fin + 16) uniform 256-bit strings of the R attempts (digests, squeezed
  seeds, secret seeds, roots) coincide: eps_coll(R) <= E[C(R (2 n_fin + 16), 2)] / 2^256 (<= 2^-207 for
  R = 16, n_fin <= 2^20). Outside that event the R attempts are R independent copies of the ideal
  experiment, i.e. the hypothesis (A2-R) + fresh coins of Lemma GEO. That two roots of independent
  salted trees collide only with probability about 2^-256 is the tree model of the inherited notes; I
  did not re-derive it.
* **Discarded attempts leave oracle points.** A random oracle does not reveal which points were
  queried, but given T = k its values at the inputs of the discarded attempts are conditioned on "not
  Good". A distinguisher sees a difference from the simulation (which runs discarded attempts with
  private coins and programs the oracle only for the released attempt) only if it queries one of those
  inputs. Each contains a 256-bit value that is uniform given the distinguisher's view: the root
  R_0^(i) of a tree whose leaves are salted with a fresh seed, the secret-until-release seed sigma_i, a
  leaf salt, or a squeezed digest. Hence an additional term of at most c (R - 1) Q_H / 2^256 for Q_H
  oracle queries (c the number of distinct offsets at which a root can sit, a small constant). PAPER
  sketch; the min-entropy of every input type was argued, not enumerated byte by byte. With level-0
  salts removed (the hybrid) the discarded leaf digests are hashes of unsalted rows; they are not
  released and the root is still a fresh function of fresh pads, but this line did not analyse the
  hybrid: **the statement here is for the salted protocol.**
* Resulting form (ideal-hash model, programmable for the released attempt, Q_H queries):

      SD-advantage  <=  min(R, 1/max(p, p')) (eps_pre + eps_res)  [Theorem REJ]
                        + E[T] eps_hash(1) + eps_coll(R) + c (R - 1) Q_H / 2^256 ,

  every term after the first INHERITED or sketched. E[T] <= min(R, 1/p).

---------------------------------------------------------------------------------------------------
## 8. Item (3): the abort / retry-count side channel

Inside the model (G_int; ideal-hash model up to section 7):
* T is truncated geometric with parameter p_W, |p_W - p_S| <= eps_pre; exactly witness-independent for
  an omega-only check (Theorem REJ (b), section 5). TOY-EXACT: the witness dependence of T is 0 when
  eps_pre = 0 and at most the bound otherwise (measured 1/640 against a bound of about 1/19 in the toy).
* The stage at which an attempt fails (coin abort, mixer pre-check, late check), the time spent in each
  nonce search and the whole public part of discarded attempts are covered by Theorem REJ (c).
* Aborting at the cap is simulated (probability (1 - p)^R on both sides, within the bound).

Outside the model, not covered:
* **Device path** (`lowmem/mod.rs`, READ): every seed is BLAKE2s keyed by `seed_key` = hash of (key
  digest, instance, advice, inputs) applied to (draw counter, 32 device-random bytes). (i) If the retry
  loop sits INSIDE the `LowMemory::enter_device` scope (inside `prove_with_advice`), the counter `draws`
  keeps increasing, so the seeds of a retry differ even if the device generator repeats itself. If the
  loop instead calls `prove_with_device` again, `draws` restarts at 0 and a repeating generator yields
  the identical attempt: Good fails again, R times, deterministically (a liveness failure; nothing is
  released). Put the loop inside, or add the attempt index to the hashed input. (ii) With a failing
  generator the whole attempt sequence, hence T, is a deterministic function of (witness, statement):
  T is then a (pseudo-random) function of the witness. It equals 1 except with probability about
  Pr[not Good], so it carries at most about h(Pr[not Good]) bits on average, but an observer who can
  enumerate candidate witnesses can test them against T > 1 when that happens. This is the same
  "protects only a witness too large to guess" caveat the source states for the seeds, extended to the
  retry count. (A2-R) is false there; no theorem.
* Running time of the arithmetic on secret data (not known to be constant-time), memory access
  patterns, power: not analysed. The CHECK itself reads public data only (it can be run on the proof
  string), so its own timing is a function of pub and is covered by (c); an implementation that
  evaluates Good from prover-internal state instead must not branch on secrets.
* An adversary who can make the device abort or interrupt attempts, or who observes partial proofs of
  discarded attempts (Y values in a crash dump, a debug channel): outside. Erase discarded attempts.
* `HALO2_BITZ_OPENING_TIMINGS` / `HALO2_FULL_BITZ_TRACE` print per-attempt timings to stderr on std
  builds (READ); these are functions of coins and of the machine, covered only in so far as the
  arithmetic is constant-time.

---------------------------------------------------------------------------------------------------
## 9. Item (4): the check runs only when the transcript is complete; wasted work

Good needs q (after the ring switch), the level-0 positions (after the query grind) and the level-1
positions and last batching scalars (end of `prove_or_verify`). So the late part of every candidate
check runs after the whole proof exists. Expected number of attempts 1/p; expected wasted proving time
per released proof = (1 - p)/p * (T_prove + T_check) ~ Pr[not Good] * T_prove; plus T_check once per
attempt (cost of the checks: the other lines of this round).

| check, mixer, pads | Pr[not Good] per attempt | status of that number | wasted work per proof (x86 medians of `rp-impl.md`: 0.22 s at 2^13, 1.7 to 3.5 s at 2^16) |
|---|---|---|---|
| E1 exact (CV), stock, 3,072, seven large circuits | = eps_CV(q) <= 2^-17.12 (2^16), 2^-16.87 (2^17) | PAPER (Theorem U; TRANSFER at 2^17), product experiment | <= 2^-17.12 * 1.8 s = 1.3e-5 s |
| E1, stock, 3,072, key-switch authorization | no bound; >= 2^-405.27; 0 failures in 56 + 4 honest transcripts | OPEN / MEASURED | unknown, measured 0 |
| E1, rule P_80, 3,072, seven circuits | <= 2^-112.58 .. 2^-114.07 | PAPER, machine-checked skeleton (`rulep.md`) | negligible (the check is then not needed for these seven) |
| E1, rule P_80, key-switch authorization | <= 2^-113.96 + Pr_positions[not W51], second term OPEN | CONDITIONAL | unknown, measured 0 |
| E1, stock, **2,048** pads, any circuit | no bound | OPEN; MEASURED 0 failures on the 19 transcripts of section 12.3 (q = 0) | unknown |
| E3 rank certificate rank(V_q G) = n - k*, 3,072 | Pr[not (CV)] + Pr[non-general positions] = ... + 2^-11.13 (2^13), 2^-20.95 (2^16), 2^-22.95 (2^17) (exact, recomputed) | the second term PROVED (`clearview.md` L4), exact rationals | 2^-11.13 * 0.22 s = 1e-4 s at 2^13 |
| E3 at 2,048 pads, N = 2^13 | 1 (the kernel has 12 more data-free vectors: rank 1,274, k = 70 on 12 of 12 transcripts) | MEASURED: E3 with the 3,072-pad k* is unusable there | - |
| C0 q = 0 certificate (omega only), 3,072 | as E3 | as E3 | as E3 |
| C1 matching check, stock, 3,072, seven circuits | <= (1 + beta) p_fix + part of the challenge terms: <= 2^-17.12 / 2^-16.87 | PAPER (Theorem U) | as E1 |
| C2 word-level check, rule P_80, N = 2^13 | <= 12,045 rho + Pr_positions[not W51] = 2^-114.44 + OPEN | CONDITIONAL (`rp-ks13.md` section 8); 6,000 of 6,000 random position pairs certified | unknown, measured 0 |
| mixer-only pre-check (6.4) | whatever the predicate | - | one `visit` per redraw (ms), no proving time |

Liveness: Pr[CAP] = (1 - p)^R. With R = 16 and Pr[not Good] <= 2^-11: <= 2^-176. For key-switch
authorization and for 2,048 pads this rests on MEASURED rates only.

---------------------------------------------------------------------------------------------------
## 10. Item (5): several proofs

* **G_int.** n proofs of the checked prover with fresh randomness for each attempt of each proof,
  statements and witnesses chosen adaptively from earlier outputs: the simulator is stateless and the
  per-proof bound is a statistical bound for every (x, W), so the hybrid over proofs gives
  n * min(R, 1/p) * (eps_pre + eps_res). PAPER (standard hybrid; not written out beyond this).
* **Hash model.** n checked proofs = at most n R attempts under one oracle; the argument of section 7 is
  already a multi-attempt argument and gives eps_coll(n R) + c (n R) Q_H / 2^256 + n E[T] eps_hash(1),
  with the same caveats (sketch + INHERITED). Note that this is the first place in these notes where
  "several proofs under one oracle" is argued at all (`clearview.md` L6 lists it as not analysed); it is
  a sketch, not a closed item.
* **Not covered:** repeated or stuck RNG across proofs or attempts; the device path with a failing
  generator (two proofs of the same (key, instance, advice, inputs) with repeating device bytes are the
  same proof: harmless; with the attempt index not in the seed derivation see section 8); proofs made
  by an unchecked prover with the same secrets; a malicious verifier (interactive use); concurrency on
  one thread in the device mode (the mode is thread- or program-global, READ); side channels.

---------------------------------------------------------------------------------------------------
## 11. Item (6): absolute statements per circuit

All in G_int, one checked proof, honest prover and verifier, stock prover path, full restart, cap R = 16
aborting, hypotheses (A2), (A2-R), (COMPL), (H-noread), (H-lin), Theorem L (eps_pre <= n_P 2^-260.99;
n_P = 29 / 129 / 139 measured for key-switch authorization, IronwoodJoinSplit<2>, key-switch validity;
for the other five only the crude bound n_P <= proof bytes / 32 < 4,096, i.e. eps_pre < 2^-248.99, which
I state as an assumption on the proof size (< 131,072 bytes; measured proofs are 59 to 72 kB)). Add
section 7 for the proof string.

### 11.1 Exact check (Good implies (CV)); the same for both mixers and for 3,072 and 2,048 pads

    SD( (T, released view or CAP) , simulator )  <=  min(16, 1/p) * n_P * 2^-260.99

| circuit | N | data words | bound with R = 16 (no information on p used) |
|---|---|---|---|
| key-switch authorization | 2^13 | 3,692 | 2^-252.13 |
| IronwoodJoinSplit<2> | 2^16 | 30,916 | 2^-249.98 |
| OrchardRecovery, SaplingRecovery, payment first key | 2^16 | 34,525 / 51,931 / 62,280 | 2^-244.99 (crude n_P) |
| IronwoodJoinSplit<5>, payment second key | 2^17 | 69,332 / 100,656 | 2^-244.99 (crude n_P) |
| key-switch validity | 2^17 | 114,581 | 2^-249.87 |

Where p >= 1 - 2^-16.87 is proved (stock-3,072, seven circuits; rule P_80, seven circuits) the factor 16
can be replaced by 1 + 2^-16.

"Good implies (CV)" for the candidates (inputs to the theorem; this note does not re-prove them):
* **E1** Good := (CV)(omega, q) itself, decided through the row form: compute a basis of the left kernel
  of V_q G and test that every basis vector has data part in F q. Implication: definition + Lemma 5.1
  (b)=>(a) (PAPER, finite-dimensional duality; (a)=>(b) and (a)<=>(d) LEAN). Needs the row model of the
  view to be the prover's ((H-lin); the harness asserts it on every transcript). Exact, residual 0.
* **E2** random-direction test with j directions: Good(pub, xi) := V iota d_i in im V G for j uniform
  d_i in ker q. Residual eps_res <= 2^-128j (Lemma RT of `cv-reduce.md`, PAPER: when (CV) fails the
  passing directions form a proper subspace of ker q). Not exact, but eps_res is far below eps_pre's
  competitor terms for j = 1.
* **E3** Good := [rank(V_q G) = n - k*] and [the claim relation's scalar lambda != 0]. Implication
  (PAPER, from `clearview.md` 5.1): the k* - 1 structural relations (L1), (D6), (Z) vanish on the whole
  message space and c0 V = lambda ext(q); they lie in the left kernel and are independent when
  lambda != 0 (q != 0); if the kernel has dimension k* it is their span, every element has data part in
  F q: row form. Exact, residual 0. Rejects (CV)-good transcripts on non-general position sets
  (2^-11.13 at 2^13). **At 2,048 pads the constant k* of `clearview.md` is wrong for N = 2^13** (MEASURED:
  12 further data-free kernel vectors), so E3 must not be ported by formula; E1 is pad-count-free.
All three need the full n x PAD_WORDS elimination (1,344 x 3,072 field elements at 2^13, about 66 MB):
not affordable on the hardware wallet as they stand (`clearview.md` section 9).

**2,048 pads, stock mixer, exact check E1: the same theorem and the same numbers.** Nothing in sections
3-4 depends on the pad count. What is NOT available at 2,048: any bound on Pr[not Good] (liveness and
wasted work rest on measurements; 0 failures on the 19 transcripts of 12.3), E3 and C0 with the
tabulated k* at N = 2^13, C1 and C2 (their analyses are for 3,072 pads), and the counting margin is thin
for the largest circuit (pad rank 1,808 of 2,048, MEASURED on 3 transcripts).

### 11.2 Cheap sufficient checks: eps_pre + residual

    SD  <=  min(16, 1/p) * ( n_P 2^-260.99 + eps_res )

| check | applies to | eps_res | source and status of eps_res | bound, R = 16, no information on p | bound where p >= 1 - 2^-16 is proved |
|---|---|---|---|---|---|
| C0: rank(V_0 G) = n - k* at the transcript's own scales and challenges (q = 0; a function of omega only) | any mixer, 3,072 pads, all eight | (D + 1) rho = 2^-110.27 (2^13), 2^-107.19 (2^16), 2^-106.18 (2^17) | Theorem SZ' (`clearview.md` 5.3, PAPER, INHERITED; D INHERITED). Passing the check exhibits the certificate point, so Pr[Good and not (CV)] <= sup over certified (pi, P) of Pr_{s,ch}[not (CV)] | 2^-106.27 / 2^-103.19 / 2^-102.18 | 2^-107.19 / 2^-106.18 (seven circuits) |
| C1: a saturating matching exists for system (F) with the reserve R0 and the K_mix of the transcript (bipartite matching, about 10^3 x 2,099) | stock mixer, 3,072 pads, seven large circuits | c_U rho = 2^-113.21 / -113.30 / -113.83 / -114.27 (2^16); 2^-112.65 / -113.27 / -113.67 (2^17) | Theorem U (`rankstmt.md` 3.2): its bound is c_U rho + (1 + beta) p_fix and p_fix is the probability that no matching exists; with the matching checked only c_U rho remains. PAPER (INHERITED; TRANSFER at 2^17); the split "p_fix = exactly the matching event" is my reading of the proof sketch, not re-derived | 2^-109.21 .. 2^-110.27; 2^-108.65 .. 2^-109.68 | 2^-113.21 .. 2^-114.27; 2^-112.65 .. 2^-113.67 |
| C2: the word-level predicate of `rp-ks13.md` section 8 at the actual challenges (424 x 424 field elements, 2.9 MB) | rule P_80, 3,072 pads, key-switch authorization | 4,746 rho + 2^-319.9 = 2^-115.79 | Theorem KS13 with the W51 minor evaluated instead of bounded (`rp-ks13.md` section 8: DESIGN OPTION, one paragraph, not reviewed). CONDITIONAL on that paragraph being a proof | 2^-111.79 | - (p unproved) |
| no check | rule P_80, seven large circuits | eps_CV <= 2^-112.58 .. 2^-114.07 | `rulep.md` 2.1 | Theorem RED directly | |
| cheap check for key-switch authorization under the STOCK mixer | - | - | nothing in the notes I read gives one (dead words: `rankstmt.md` 6.1 shows a mixer-and-position event of probability 2^-35.21 per position set); the cheap line of this round, if it has a result, supersedes this row | - | - |

All bounds of this table are below 2^-100 with R = 16 **without any bound on Pr[Good]**; that is the
reason to fix a cap and abort at it. For key-switch authorization the affordable candidates are C2
(needs rule P_80) or whatever the cheap line proves; the theorem to plug them into is the residual
form above.

(V-last) for comparison: releasing the last attempt at the cap adds (1 - p)^R; to keep 2^-100 one needs
R >= 6 where Pr[not Good] <= 2^-17.12 or 2^-16.87 is proved and R >= 9 at 2^-11.13; where Pr[not Good]
is unproved (N = 2^13, 2,048 pads) (V-last) proves nothing. Abort instead.

---------------------------------------------------------------------------------------------------
## 12. Verification by exact computation (own code)

### 12.1 Toy protocol, exhaustive, exact rationals (`toy.py`, `logs/toy.log`; 16 s per configuration set, 2 minutes in all)

Shape: witness data D in F_2^3 (two witness words and a uniform blind as last word, q_A = 1), one inner
mask bit U with Pr[U = 1] = 1/2 + delta (delta = 0 or 1/64: models eps_pre), pre coins c, pre message
a = D[c_0] + U, claim q = (c_0, a or c_1, 1) (two variants: q depends on a prover message, or on coins
only), t = <q, D>, two compact pads, mixer pi (data word -> pad) and two opened coordinates as the
datum (80 data), view = (c, a, t, omega, Y). (CV) decided by enumeration. Five predicates: none, exact
(= (CV)), strict (inside (CV)), loose (not inside (CV): eps_res = 3/40), qfree (for all q; a function
of omega only). 2 x 2 x 5 configurations, all four witnesses each, caps R = 1, 2, 3, 8.

Asserted in every configuration, all passed:
1. unchecked prover: SD <= eps_pre + eps_CV (Theorem RED);
2. Theorem REJ: SD((T, z)) <= min(R, 1/max(p, p_S)) (eps_pre + eps_res);
3. (V-last): SD <= that + (1 - min(p, p_S))^R;
4. Lemma GEO: the law obtained by enumerating all randomness of two attempts equals the i.i.d. loop law
   exactly (also with the pads r kept: PART (i));
5. PART (iii): keeping U: SD <= bound + (1 - p);
6. |p_W - p_S| <= eps_pre and SD(T_W, T_W') <= 2 min(R, 1/p_S) eps_pre;
7. eps_pre = 0 and Good inside (CV): SD = 0 exactly;
8. eps_pre = 0 and Good a function of omega only: SD = 0 exactly even with U and r kept (PART (ii)).
Observed, not asserted: with eps_pre = 0, Good = (CV), U kept: SD = 0 when q is a function of coins and
**SD = 1/128 (exact check), 21/3200 (strict check) when q depends on a prover message**: the
counterexample behind PART (iii). Unchecked prover in the same toy: SD = 3/10. With delta = 1/64 the
exact check gives 390369/25000000 = 0.0156 at R = 8 against the bound 5/192 = 0.0260 (the bound is
within a factor 1.7; eps_pre = 1/64 = 0.0156, so the factor min(R, 1/p) is not wasted on nothing).

Limits: a toy over GF(2) with 80 data; it checks the probabilistic wrapper, not Hinoki's matrices, not
G_int against the hash model, not Theorem L.

### 12.2 Numbers (`nums.py`, `logs/nums.log`; exact rationals)

eps_pre for n_P = 29 / 129 / 139 / 4,096: 2^-256.13 / -253.98 / -253.87 / -248.99. c_U rho for the seven
sizes; (D + 1) rho: 2^-110.275 / -107.198 / -106.189; 4,746 rho + 2^-319: 2^-115.788; 12,045 rho =
2^-114.444; non-general position probabilities recomputed from scratch by inclusion-exclusion: 2^-11.133
/ -20.945 / -22.945 (agree with `clearview.md` 2^-11.13 / -20.95 / -22.95); all entries of the tables of
section 11; the (V-last) thresholds.

### 12.3 Exact kernel tests at 2,048 pads on the executing prover (MEASURED; `run2048.sh`, `logs/p2048_*.log`)

Harness of the earlier rounds (`cv/geoms/rank`, mode `x6-run`, q = 0, exact left kernel, every kernel
vector applied to all data coordinates), built in this line's scratch directory against the REPOSITORY
sources unchanged (`PAD_WORDS` = 2,048, stock mixer; `HINOKI_SRC=crates/hinoki/src`, no pad override),
fresh seeds, honest Fiat-Shamir coins. The batch was stopped by me after 19 transcripts (the logs are
the record):

| circuit | N | transcripts | rank(V_0 G) / kernel | data-seeing directions (LEAK) | kernel beyond structural identities + claim relation |
|---|---|---|---|---|---|
| key-switch authorization, 3,692 | 2^13 | 12 | 1,274 / 70 | 0 in all | **12 further data-free vectors in all 12** (identities 33 + 5 + 19 = 57; not classified by me) |
| IronwoodJoinSplit<2>, 30,916 | 2^16 | 2 | 1,150 / 288 | 0 | 0 (identities 28 + 5 + 254) |
| payment first key, 62,280 | 2^16 | 2 | 1,395 / 43 | 0 | 0 |
| key-switch validity, 114,581 | 2^17 | 3 | 1,808 / 146 | 0 | 0 (identities 28 + 5 + 112); pad rank 1,808 of 2,048, as `clearview.md` section 10 predicted by counting |

So on these 19 transcripts the exact check E1 passes at 2,048 pads with the stock mixer (the proof
verifies, the replayed values equal the proof, (CV)(q = 0) holds: every left-kernel vector of V_0 G has
zero data part). A sample of 19 bounds nothing about Pr[not Good]. At N = 2^13 the kernel is larger than
the k* formula of `clearview.md` 5.1 by 12, so a check of the form "rank = n - k*" (E3, C0) would reject
every proof there unless k* is re-derived for 2,048 pads; E1 is unaffected. These runs use q = 0, not
the q of a real ring switch; by Theorem SZ' they certify their (pad selection, positions) for every q
up to (D + 1) rho where rank = n - k* holds (the 7 transcripts at 2^16 / 2^17, with D taken from the
3,072-pad count, not recomputed for 2,048) and certify q = 0 only at N = 2^13. Same harness as the
earlier rounds (not an independent implementation of the view rows).

---------------------------------------------------------------------------------------------------
## 13. Gaps, in order of leverage

1. **Good implies (CV)** for the check that will actually be implemented, as a proved statement about
   Hinoki's matrices, including the low / aliased position sets (the theorem takes it as input). For
   E1 this is Lemma 5.1 (b)=>(a) plus the fidelity of the check's row model to the prover; for the cheap
   checks it is the content of the other lines.
2. **Liveness at N = 2^13 and at 2,048 pads**: no bound on Pr[not Good].
3. **Section 7** at byte level: cross-attempt distinctness of hash inputs, min-entropy of every input of
   a discarded attempt, the tree model for root collisions; and the INHERITED wrapper itself.
4. **Machine checking** of Lemma FILTER / GEO / LOOP and of the composition with `ClearView.lean` (the
   Lean line's `RankCheck.lean` aims at this; not audited here). Lemma PC, Theorem L, Proposition IND
   remain PAPER / INHERITED.
5. Whether the dependence of (CV) on q can make a keep-the-masks retry leak for Hinoki (PART (iii)):
   OPEN; avoided by the full restart.
6. Device path: (A2-R) with the keyed seed derivation, the placement of the loop, memory for a second
   attempt, erasure of discarded attempts; nothing was run on a device.
7. eps_pre for five circuits rests on the crude n_P < 4,096; Theorem L rests on one complete reading.

## 14. Files

`/tmp/claude-0/s/819529963963/scratchpad/rc/theorem/toy.py` (toy model), `nums.py`, `run2048.sh`,
`rank2048/` (copy of the earlier rounds' harness sources, unchanged), `logs/toy.log`, `logs/nums.log`,
`logs/p2048_*.log`, `logs/build2048.log`. The build directory `tgt2048/` is disposable.
