# rc-redteam: red team of the checked prover (prover-side rank check with rejection)

Line "redteam" of the round "design and prove the prover-side rank check". Read before writing:
`rulep.md`, `clearview.md`, `rankstmt.md` (sections 0, 6, 8), `rp-ks13.md` (section 8), the crate sources
named below, and `rc-theorem.md` of the sibling line as it stood during this run (its definition of the
checked prover P_chk[Good, R], candidates E1 / E2 / E3 / C0 / C1 / C2, Theorem REJ). The notes of the
lines "exact" and "cheap" did not exist while this was written, and no implementation of the check
existed in `rc/exact/`; nothing below tests their code (section 9 says what is ready for it).

Nothing under `crates/*/src` was changed; nothing was committed. Everything ran on scratch copies under
`/tmp/claude-0/s/819529963963/scratchpad/rc/redteam/` (section 11 lists files and commands).

Status words. READ: read in the crate source, lines given. MEASURED: exact GF(2^128) computation on
finitely many instances; evidence for those instances only. MODEL: the C row model `rf.c` (the reviewer's
`rs/review/rforce.c` with the pad count made a compile-time parameter; I did not write the row model).
PROVER: the replay harness on the executing prover (`rp/impl/tgt-h2048`, built from HEAD sources, i.e.
`PAD_WORDS` = 2,048 and the stock mixer). PAPER: an argument written here, not machine-checked, not
reviewed. INHERITED: taken from an earlier note. OPEN: neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Findings, most serious first

| # | finding | class | status |
|---|---|---|---|
| F1 | **At the deployed constant (2,048 pads) the hardware-wallet circuit is rank-degenerate: every honest transcript has pad rank 1,274 = n - k* - 12, and the whole level-1 codeword is determined by the clear view.** Every check of the form "rank = n - k*" (E3, C0) or "rank = rank_M(nc) + 13" then fails with probability 1: a checked prover with such a check and a cap that aborts NEVER outputs a proof for key-switch authorization at 2,048 pads. Only the kernel form E1 passes. The same holds for every small layout tried and for any circuit of this profile with at most 22 mixed blocks at 3,072 pads | liveness (denial of service with probability 1); also voids every proof route through "rank = rank(nc) + 13" at 2,048 pads | MEASURED: PROVER 5 of 5 transcripts, MODEL 206 of 206; section 5 |
| F2 | **New (CV) failure family at 2,048 pads, N = 2^13: two mixed words whose 32 coordinates all select one pad leak one data functional, for generic positions and challenges.** Honest probability 2^-326.53 (pure mixer-seed event). It is cheaper than every failure known so far (2^-405.27) and, unlike SH, it holds for EVERY position set: at the deployed constant sup over positions of Pr over the mixer of a (CV) failure is >= 2^-326.5. At 3,072 pads the same shape does not leak | lower bound on eps_CV at the deployed constant; a mixer-only pre-check or rule P removes it | MEASURED (MODEL, 5 forced instances and controls) + PAPER argument from F1; section 5.3 |
| F3 | **A check that ignores q (C0, "q = 0 certificate") is not exact: for an honest public datum that passes it there is a claim vector q (q_A = 1) for which (CV)(q) fails.** Remark N1 / L3 of `clearview.md`, which had a paper argument only, executed end to end: 6 of 6 honest data, leak dimension 1. For the honest q the residual is at most 15/2^128 = 2^-124.09 per attempt (Lemma G0 below), sharper than the 2^-106.18 .. 2^-110.27 that `rc-theorem.md` takes from Theorem SZ' and free of the inherited degree count; but it needs gamma_0 uniform and independent of q, and the general-position form of the check | correctness of a candidate check; also a test vector that separates E1 from C0 | MEASURED (MODEL) + PAPER; section 2 |
| F4 | **The verifier accepts any valid work nonce, not only the first.** So there IS a retry that keeps every earlier layer and the commitment: take the next valid query nonce and redraw only the positions (level-1 positions alone with the last nonce; level-0 positions and the whole level-1 half with the level-0 query nonce). `rc-theorem.md` verdict item 5 ("no earlier layer can be kept across a retry") is true for seed redraws only. This is a design option (cheap positional retry for the device), a new case the rejection theorem does not cover, and a covert channel for a malicious device | theorem scope; design; covert channel | READ `transcript/mod.rs` l.99-142, `beep/mod.rs` l.689-707, 937-938; RUN on a scratch prover that always takes the second valid nonce (section 4.3) |
| F5 | **Device path: a retry by calling `prove_with_device` again restarts the seed counter at 0**; with a generator that repeats, the retry is the identical attempt and the loop cannot terminate; and `KeySwitchWitness::prove(self, ..)` consumes the witness, so an outer retry must re-synthesize from the spending key. Inside the loop the low-memory prover has already dropped `values` (and the advice) when the check can first run | liveness; implementation constraint on the device | READ; section 4.1 (found independently by `rc-theorem.md` section 8 for the counter) |
| F6 | **Honest-run testing cannot validate the check**: a check that returns `true` unconditionally passes every honest test with probability >= 1 - 2^-17 per proof. Negative test vectors must be injected at the level of the public datum (forced pad selections, positions, challenges, q); the prover cannot produce them. A set of 11 known-answer instances per pad count is provided, with boundary pairs (leak / no leak one step apart) | trust anchor | section 9 |
| F7 | (CV) failure is **publicly detectable and exploitable offline by anyone**, not only by the verifier at proving time: Good is a function of (statement, proof string). Proofs released by an unchecked prover stay exposed for ever; and the leaked functionals can be computed from the proof by any reader | scope of the damage when the check is absent or wrong | PAPER (immediate from Proposition 7.1 of `clearview.md`); section 1 |
| F8 | No circular dependence was found in the logic of the rejection argument (section 1), no way for the host of the device to influence the datum beyond requesting more proofs (section 4), nothing that changes soundness (section 6) | - | READ + PAPER |

Not found: any honest transcript with a (CV) failure (0 in every honest-distribution run of this line,
section 7); any policy accepted by `Policy::new` in which E1 fails with noticeable probability
(section 7.3); any way the statement or the witness changes Pr[Good] in the model.

---------------------------------------------------------------------------------------------------
## 1. Attack (1): does conditioning on Good bias anything; circularity through q

**What Good reads.** The opening datum omega (mixer seed sigma, hence selection pi and scales s; binding
points; all batching scalars, DEEP points, fold challenges, pin points; both position sets) and, for
E1 / E2 / E3, the claim vector q. READ: q is computed by `ring_switch/trace_packing.rs` l.150-160 from
`claim.word_weights`, `claim.lane_weights`, `claim.sumcheck_weights`, delta, gamma = delta^2, eta, and ends
with `[eta, F::ONE]` (q_A = 1); the claim comes from `proof/mod.rs::open_claim` (l.289-307: `rows`,
`columns`, `terminal.round_weights`, `terminal.bridge_weights`, `pallas.weights`, and announced values).
The verifier computes the same q from the proof string. I did not trace which of these weights depend
on prover MESSAGES rather than on challenges alone; `rc-theorem.md` cites `cv-reduce.md` 2.5 for "q
depends on prover messages" and I take that as given.

**Who knows it.** Everybody who has the proof: Good is a function of (statement, proof string)
(Fiat-Shamir replay; this is what the harness does). Consequences:
* On a released proof of the checked prover Good is true and everyone can see that it is: conditioning
  on Good reveals nothing that is not a public function of the proof.
* F7: on a proof of an UNCHECKED prover anyone can evaluate Good, and when it fails compute the left
  kernel K of V G and read the functionals K V iota(D) off the proof values (Proposition 7.1 of
  `clearview.md`: the view reveals exactly Lambda = {c V iota : c V G = 0}). The event is not "the
  verifier of that session learns something" but "the proof, wherever it is stored or published, carries
  the leak, and a scan finds it". The same public computability lets a wallet, a node or an auditor
  re-run the check on proofs it receives; a deployment can monitor for non-Good proofs.

**Circularity.** In the real prover omega and q are hashes of commitments that depend on (W, U, r), so
"Good" is a function of the secrets through the hash. Three places where this could bite, and what I
found:
1. *Pads.* Theorem RED needs r uniform and independent of (omega, q) given the released view's public
   part. With rejection one conditions on Good(omega, q). In G_int omega is fresh coins and q a function
   of (pre-opening coins, pre-opening messages), none of which reads r ((H-noread), READ by three earlier
   readers; I re-read only `prove_with_advice`, where `commitment` is used for root and binding before
   the opening and the message only inside `opening(..).prove`). So conditioning on Good does not tilt r.
   Correct as claimed by the theorem line.
2. *Inner masks U.* q depends on pre-opening messages a = clear(W) + (pad from U). Conditioning one
   attempt on Good(omega, q(c_pre, a)) tilts the law of a, hence of U given W. For the RELEASED attempt
   this tilt is a function of the released public part and the simulator applies the same rejection
   (checked in the audit of `clearview.md` section 14 and in Theorem REJ). For a DISCARDED attempt the
   tilt stays inside the prover and matters only if U is reused: `rc-theorem.md` Proposition PART (iii)
   states this and its toy model shows a real leak. I agree; see section 4.2 for the code paths that
   would reuse U.
3. *Hash model.* Discarded attempts leave oracle points whose values are conditioned on "not Good".
   A distinguisher needs one of their inputs; each contains a root or a secret seed. `rc-theorem.md`
   section 7 argues this as a sketch for the salted protocol only. Red-team remark: in the hybrid
   (level-0 salts removed) the discarded root is a deterministic function of (W, U, r, sigma) with r
   fresh (3,072 x 128 bits), still unpredictable, but nobody wrote that down; and under F4 (nonce
   re-grind) the discarded coins are public, which is harmless but must be simulated by programming
   the oracle at the skipped nonces as well.

**Does the statement or witness change Pr[Good]?** In G_int the law of omega does not depend on (x, W)
(Lemma PC), and for every fixed q, Pr[(CV)(omega, q) fails] <= Pr[rank(V_0 G) != n - k*] + 15/2^128
(Lemma G0, general position), so no choice of statement, witness or claim vector can raise the retry
rate of E1 above the q-free rate by more than 2^-124. No special public input gives a denial of
service. (At a degenerate layout, F1, the q-free rate of the rank form is 1 for every statement.)

---------------------------------------------------------------------------------------------------
## 2. F3: a q-blind check is not exact; Lemma G0; Remark N1 executed

**Fact (INHERITED, `clearview.md` 5.3, re-checked in the model source `rf.c` l.86-90).** The first
weight vector is w_0 = gamma_0 ext(q) + gamma_1 B(z_1) + gamma_2 B(z_2); later weights are a scalar times
the running weights plus q-free vectors. Hence V_q = V_0 + gamma_0 * Delta(q), Delta(q) supported on the 14
fold-coefficient rows, and V_0 does not involve gamma_0.

**Lemma G0 (PAPER, mine; not reviewed).** Write omega = (omega', gamma_0). Suppose
rank(V_0(omega') G) = rho. Then for every q the number of gamma_0 in F with rank(V_q(omega', gamma_0) G) < rho
is at most 14. If moreover rho = n - k*, then (CV)(omega, q) holds for all but at most 15 values of
gamma_0 (the 14 roots and the at most one value where the claim relation's scalar lambda vanishes
through its gamma_0-factor; the other factors of lambda are public and can be tested exactly).
Proof. Take a rho x rho minor of V_0 G that is nonzero. The same minor of V_q G is a polynomial in gamma_0 of
degree at most 14 (each of the 14 coefficient rows is affine in gamma_0, the other rows do not contain
it) and equals the V_0 minor at gamma_0 = 0. So it has at most 14 roots; elsewhere rank(V_q G) >= rho =
n - k*, the left kernel has dimension at most k*, it contains the k* - 1 structural relations (L1), (D6),
(Z) (data-free, independent for every challenge value: INHERITED 5.1 of `clearview.md`) and the claim
relation c0 with data part lambda q != 0, independent of the data-free ones; so it is their span and every
element has data part in F q: row form of (CV). QED

**Consequence for C0.** With Good_0 := [rank(V_0 G) = n - k*] (a function of omega' only) and gamma_0
uniform on F and independent of (omega', q) (true in G_int: gamma_0 is the first batching scalar of the
opening, drawn after q is fixed),

    eps_res(C0) = sup_q Pr[ Good_0 and not (CV)(omega, q) ]  <=  15/2^128  =  2^-124.09 .

`rc-theorem.md` 11.2 uses (D + 1) rho = 2^-110.27 / 2^-107.19 / 2^-106.18 from Theorem SZ' for the same
check; that is valid but needs the inherited degree count D and the independence of the scales. Lemma
G0 needs neither. Limits: (i) it uses the general-position value n - k*; at a degenerate layout (F1) or
on a non-general position set the kernel of V_0 G contains further data-free identities and I have no
proof that their q-versions stay data-free (measured: yes, section 5.1, q random); (ii) it is void if
the implementation's gamma_0 is not independent of q, e.g. a retry that keeps the prefix up to q and
re-grinds a nonce AFTER gamma_0 was drawn (F4): then gamma_0 is not redrawn and the bound is per prefix.

**The bad gamma_0 exist (MEASURED; Remark N1 of `cv-review.md`, "last elimination step not computed",
now computed).** `rfq.c` option `advq`: for an honest datum (ideal mixer law, uniform positions and
challenges) choose q, q_A = 1, such that (first fold-coefficient row) + sum_i a_i (nc row i) has zero pad
part. For an even pad p the equation is gamma_0 * sum over odd data positions j with pi(j) = p of s_j q_j =
c_p, for an odd pad the same with even j (c_p the q = 0 pad part): one free q_j per pad that has a data
position of the opposite parity; for the 0 to 23 pads without one, 0 to 23 nc rows absorb the residue.

| datum | q = 0 certificate | (CV)(q_adv) | leak dim | same q, gamma_0 redrawn |
|---|---|---|---|---|
| N = 2^16, 30,916 words, 3,072 pads, seeds 4242, 4301, 4302, 4303 | passes (rank 1,158 = n - k*) | **fails** (rank 1,157) | 1 | holds, 9 of 9 |
| N = 2^16, 30,916 words, 2,048 pads, seed 4243 | passes (1,150) | **fails** | 1 | - |
| N = 2^16, 62,280 words, 2,048 pads, seeds 4311, 4312 | passes (1,395) | **fails** (1,394) | 1 | holds, 6 of 6 |
| N = 2^17, 114,581 words, 3,072 pads, seed 4321 | passes (1,816) | **fails** | 1 | holds, 2 of 2 |

(`logs/advq.log`; bad pads 13 / 12 / 21 / 23 at 30,916 words and 3,072 pads, 0 at the others.) So the
quantifier order of L3 is real, the q = 0 certificate at the transcript's own point does not decide
(CV)(q) pointwise, and the event is a root event in gamma_0 exactly as Lemma G0 says. Not an attack on an
honest prover: q is fixed before gamma_0. It IS a test vector: an implementation that claims to be E1
must reject these eight instances; one that is really C0 accepts them (section 9).

Under rule P_80 this construction does not go through (the 640 even private pads have no user and the
nc rows cannot absorb 640 residues); I did not look for another one. At N = 2^13 it does not go through
for the stock mixer either (about half the pads have no data position of the right parity).

---------------------------------------------------------------------------------------------------
## 3. Attack (2): side channels

* **Inputs of the check.** By design (H-pub of `rc-theorem.md`) Good reads public data. Audit criterion
  I propose, because "by design" is not evidence: the check is a function `good(verifier key, instance,
  proof bytes) -> bool` that lives on the verifier side of the crate and replays the proof exactly as
  `verify` does; its signature contains no `CommittedWitness`, message, pad, witness or prover state.
  Then "no secret enters the check" is a property of a type signature, the check can be run by third
  parties, and differential testing against an independent implementation needs only proof strings.
  An implementation that instead evaluates Good from prover-internal buffers (tempting in the
  low-memory prover, which regenerates rather than stores) is not excluded by anything I can test; flag
  it in review. The existing harness (`x6-run`) is NOT such a function: it holds the message and uses
  it for its own assertions; only its matrix and kernel code are public-data computations.
* **Timing and memory access of the check.** Elimination with data-dependent pivoting on V G: a function
  of the public datum; covered by Theorem REJ (c) in the model. On the device the field products are
  linked from the firmware (`halo2_hinoki_clmul64`, `halo2_hinoki_f128_mul`, expected constant-time
  because the prover multiplies secrets with them; `hardware_wallet/device.rs` l.8-15): the check may
  use the same or a faster variable-time product, since it multiplies public values only. No issue.
* **Retry count T.** Visible through total time (and, with F4, through the nonce itself). Its law is
  witness-independent in G_int up to eps_pre (Theorem REJ). Measured rates: section 7. For the
  rank-form checks T > 1 with probability 2^-11.13 at N = 2^13 (non-general positions, INHERITED exact
  value; reproduced on forced sets, section 9): a hardware wallet would visibly take twice as long on
  one proof in 2,240. That reveals a public event.
* **Outside the model (not analysed by anyone, including this line):** time of the proving arithmetic
  on secrets; power; fault injection. A glitch that skips the check releases the current attempt, which
  is bad only with probability Pr[not Good]; the check adds no new fault target beyond that. A fault in
  the mixer or in the position sampling, combined with a skipped check, is a different matter (forced
  bad transcript); out of scope.
* **Residue of discarded attempts.** READ `hardware_wallet/device.rs` l.213-218: "The advice holds `sk`
  too, and Hinoki frees it, like its own working memory, without overwriting it." A discarded attempt's
  proof bytes are the one object of that attempt that must never leave (its opening values Y); they sit
  in a freed `Vec<u8>` unless the loop zeroizes them. Requirement: overwrite the proof buffer, pads and
  inner masks of a discarded attempt before the next attempt allocates.
* `HALO2_FULL_BITZ_TRACE` / `HALO2_BITZ_OPENING_TIMINGS` (std only; `proof/prover.rs` l.160-171,
  `beep/mod.rs` l.1025-1033) print per-stage timings of every attempt, discarded ones included.

---------------------------------------------------------------------------------------------------
## 4. Attacks (3) and (4): the device, its host, restarts, randomness across attempts

### 4.1 What the code does (READ)

* The device proof is non-interactive. `KeySwitchWitness::prove(self, key, device)`
  (`orchard/.../hardware_wallet/device.rs` l.236-252) calls `DeviceKey::prove_with_device`
  (`hinoki/src/lowmem/mod.rs` l.560-575), which runs the ordinary `prove_with_advice` in low-memory mode
  and returns the complete proof bytes at the end. **No challenge and no randomness comes from the
  host.** The host supplies the statement (`first` nullifier, 32-byte message) and receives the proof.
  It sees no intermediate commitment through this API.
* Randomness: `Device::fill_random` is the firmware's generator. Each of the seven seeds of an attempt
  is `device_seed(random)` = BLAKE2s keyed by `seed_key` over (draw counter, 32 generator bytes)
  (`lowmem/mod.rs` l.146-160); `seed_key` = hash of (key digest, instance, advice, inputs) (l.578-594);
  the counter `draws` starts at 0 in `LowMemory::enter_device` (l.180-192), once per call of
  `prove_with_device`. Stock path: every seed is a fresh `SysRng` draw (`beep/mod.rs` l.453-475).
* Draw order of one attempt: BitZ tail and Pallas pads (`opening.pad`), binary masks, mixer seed
  (`prepare_message` l.219-222, BEFORE the mask), compact pads, level-0 salts (`beep::commit` l.432),
  level-1 salts (inside the opening). Seven draws, counter 0..6.
* `prove(self, ..)` consumes the `KeySwitchWitness`; `prove_with_advice` builds `(witness, values,
  operands)` from the advice once, drops `values` after the Pallas reductions (`prover.rs` l.96) and
  `batch` / `arithmetic_witness` after the bit sumcheck (l.117-118).

### 4.2 Consequences for a retry loop

| where the loop is put | seeds of attempt 2, healthy generator | seeds of attempt 2, generator that repeats | what must be kept in memory | verdict |
|---|---|---|---|---|
| firmware calls `prove` again (new `KeySwitchWitness`) | fresh | **identical to attempt 1** (`draws` restarts at 0, same `seed_key`): same proof, same Good: never terminates before the cap | nothing; re-synthesis from sk each time | liveness failure under a stuck generator; no leak (the attempt is the same attempt) |
| inside `prove_with_device`, around `prove_with_advice` | fresh | distinct (`draws` continues at 7) | the advice (now freed "once the prover has built its witness") | works; changes the device's peak memory |
| inside `prove_with_advice`, after `witness_from_advice` | fresh, IF `opening.pad` and `CommittedWitness::new` are inside the loop | distinct | `values` and `operands` (today dropped early to save memory) or a second `witness_from_advice` | works only if the loop starts before `opening.pad`; a loop that starts at `CommittedWitness::new` **reuses the BitZ tail and Pallas pads** (variant V-keep of `rc-theorem.md`: not covered for a q-dependent check) |
| around the opening only | not a valid retry: the mixer seed is drawn before the commitment | - | - | impossible without changing sigma's place |

Requirement, stated once: **all seven seeds of a retry are fresh and independent of every earlier
attempt (A2-R), and nothing of a discarded attempt is observable.** For the device add the attempt
index to the keyed hash of `device_seed` (or keep the loop inside one `enter_device` scope), so that a
repeating generator cannot make two attempts equal or the loop spin.

With a generator that has failed completely the proof and the number of attempts are deterministic
functions of (witness, statement). Then T > 1 is one bit that a host can test candidate witnesses
against; it happens with probability about Pr[not Good]. The source already says the seed hash
"protects only a witness too large to guess" (`lowmem/mod.rs` l.32-36); the retry count inherits that
caveat. No theorem covers a failed generator, with or without the check.

### 4.3 What the host can do

* **Induce a failing transcript?** No lever found. The transcript is a hash of commitments that
  contain the device's fresh pads; the host's inputs (nullifier, message) are absorbed with them. The
  host can only ask for more proofs. Without the check each proof is an independent trial of
  probability eps_CV that the host can recognise from the proof (F7); with the check that route is
  closed. The interactive leak L1 (all fold challenges 1) has no counterpart: the device draws its own
  challenges.
* **What a refusal or a delay tells the host.** That some discarded attempt had Good = false: a
  function of that attempt's public part, which the host does not see. In the model its law does not
  depend on the spending key. At the cap the device returns an error and nothing else (it must not
  return the last attempt, and must not say which predicate failed if several are used with different
  secret-dependent cost; a public stage index is harmless in the model).
* **Abort and restart.** Power-cycling during an attempt is "ask for another proof". It is harmless
  provided no byte of an attempt leaves the device before Good has been evaluated on the complete
  proof. Today the API returns the whole proof at the end, so this holds; a firmware that streams the
  proof to the host as it is produced (the header, the fold values) would release parts of attempts
  that are later discarded. Those parts are rows of the view; a non-Good attempt can leak through a
  subset of its rows. **Requirement: buffer the proof, evaluate Good, then release or erase.**
* **Outsourcing the check to the host** (tempting because the device cannot afford E1, section 8): the
  public part of an attempt may be shown to the host without loss in the model (Theorem REJ (c)), so an
  honest host could compute Good for the device. A malicious host answers "good" for a bad attempt and
  receives the leaking proof. Do not do it unless the device can verify the answer, and I know no
  cheap certificate for "the left kernel is exactly this span" (a rank lower bound needs a nonsingular
  (n - k*) x (n - k*) minor, about 26 MB to check at N = 2^13).

### 4.4 F4: the nonce is a free choice of the prover (READ + RUN)

`Blake2sTranscript::check_work` (`transcript/mod.rs` l.137-142) tests `valid_work` and nothing else;
the prover's `grind` takes `first_nonce`. `beep/mod.rs` l.937-938: `transcript.work(policy.query_work,
Work::Query)?; let indices = transcript.positions(..)`. Order inside the opening (l.800-1000): level-0
folds; level-1 root, pin points, pin claims; **level-0 query nonce, level-0 positions**, rows; switch
batching; level-1 folds; final words; **level-1 query nonce, level-1 positions**, rows. There are 18
nonces in a proof (2 per fold, 2 per level).

RUN (`ws-nonce/`, `second_nonce.diff`: the scratch prover takes the SECOND valid nonce at every
grind; verifier untouched; `logs/nonce_tests.log`): see section 7.4 for the result.

Consequences.
1. *A cheap positional retry exists.* Taking the next valid level-1 query nonce redraws the 33 (28)
   level-1 positions and nothing else; cost 2^13 (2^18) hashes plus the row openings. Taking the next
   valid level-0 query nonce redraws the level-0 positions and everything after (switch batching,
   level-1 folds, final words), but keeps the commitment, the mixer, the pads, every pre-opening layer
   and the level-0 folds. The verifier and the proof format do not change. For the hardware wallet
   under rule P_80 the unproved part of (CV) is positional (W51(pos), `rp-ks13.md`), so this retry
   addresses exactly the unproved event at a small fraction of a proof. It cannot repair a failure
   that is a property of (sigma, earlier challenges) (F2, pad collapses, Boolean fold challenges): the
   loop needs a small cap and then a full restart.
2. *It is outside Theorem REJ as written* (attempts are not independent: they share a prefix).
   PAPER sketch, mine, not reviewed: let the released proof be (prefix, suffix_k) with suffixes
   1..k-1 discarded. The decision to discard suffix_i is a function of (public part of the prefix,
   coins of suffix_i); the prefix's public part is released, the coins of suffix_i are fresh in G_int
   and are recomputable by anyone from the released prefix and the skipped nonces. So T and the
   discarded public parts are functions of released public data and independent coins, r stays uniform
   given all of it, and on Good(prefix, suffix_k) Lemma RED+ applies to the released attempt. The
   keep-U problem of Proposition PART (iii) does not arise because the q that decided the discards IS
   the released q. What must be proved carefully: the simulator's loop (same prefix, re-ground
   suffixes), the opening values of the prefix (DEEP values, fold coefficients, final words for a
   level-1 re-grind) being part of the same (CV) system as the released rows (they are: (CV) is about
   the whole released view), and the hash-model programming at the skipped nonces. Until someone
   writes that theorem, do not ship a nonce re-grind.
3. *Fingerprint.* A re-ground proof carries a non-first nonce; anyone can see T and recompute the
   discarded positions. Public data, but it distinguishes checked from unchecked provers.
4. *Covert channel.* Because the verifier does not insist on the first nonce, a malicious or faulty
   prover can encode about log2(number of acceptable nonces) bits per nonce in a valid proof; 18 nonces.
   This exists today (any randomized prover has a subliminal channel through its coins); the nonce
   makes it trivially cheap. Not a zero-knowledge issue for an honest device. A verifier-side rule
   "the nonce is the first valid one" would close this channel and the re-grind option together; that
   would be a verifier change.

---------------------------------------------------------------------------------------------------
## 5. F1 and F2: the deployed pad count, 2,048

### 5.1 F1: rank degeneracy of key-switch authorization at 2,048 pads (MEASURED)

Policy `Policy::new(13, [4,7], 13, 3, 3692, Some([12,11]))` as in the crate today: N = 2^13, start
4,500, first_block 4,480, 29 mixed blocks, 16 pad blocks, zero blocks 16..34, n = 1,344 view rows,
structural identities 33 + 5 + 19 = 57, k* = 58.

| source | instances | pad rank | left kernel | beyond structural + claim | leak |
|---|---|---|---|---|---|
| PROVER, `x6-run q=zero`, seeds 28120001 (3 trials), 28122001/2 (dumps) | 5 | 1,274 | 70 | **12** | 0 |
| MODEL `rf2048`, honest law, q = 0 | 206 | 1,274 (rank(nc) 1,267: **+7, not +13**) | 70 | 12 | 0 |
| MODEL, q random | 2 + 1 dump | 1,274 | 70 | 12 | 0 |
| PROVER, level-1 tree (`x5-run`, seed 28122001) | 1 | - | - | all 8,159 unopened level-1 rows have d = 0 and are view-computable (S = 8,159, B = 0); level-0 rows d = 15 | - |

Explanation (PAPER count, consistent with every number above). The level-1 message has 8 lanes x
(16 pad blocks + 29 mixed blocks) = 360 nonzero coordinates. The view contains, as functionals of the
level-1 message, 33 x 8 opened lanes + 2 pin claims + 30 DEEP values + 45 nonzero final words = 341,
minus the 33 + 5 structural identities = 303 independent ones, plus the 58 level-0 positions folded by
the first four challenges = **361 > 360**. So the level-1 message is determined by the view, the six
level-1 fold coefficients and further rows become dependent, and "rank(V G) = rank(nc) + 13" (the
equality case of Lemma U, on which every proof of the notes rests) is false for every transcript. At
3,072 pads the same count is 361 against 8 x 53 = 424.

Thresholds for this profile at N = 2^13 (MODEL, one honest instance each; nb := pad blocks + mixed
blocks):

| nb | 2,048 pads: data words | 3,072 pads: data words | extra identities | rank(V) - rank(nc) |
|---|---|---|---|---|
| 45 | 3,585 .. 3,712 (**3,692 is here**) | 2,561 .. 2,688 | 12 | 7 |
| 46 | 3,713 .. 3,840 | 2,689 .. 2,816 | 5 | 8 |
| >= 47 | 3,841 and more | 2,817 and more (3,692: nb = 53) | 0 | 13 |

So at 3,072 pads the hardware-wallet circuit is 6 blocks (768 data words) above the degenerate range;
a smaller circuit of the same profile (at most 2,816 data words) would be degenerate at 3,072 pads too.
Nothing in `Policy::new` or in the notes' admission conditions (a)-(c) excludes it.

Small layouts (PROVER at 2,048 pads, 2 honest transcripts each, q = 0; `logs/T_*.log`): kernel
dimension k against the structural k*:

| policy | N | data words | n | pad rank | k | k* | leak |
|---|---|---|---|---|---|---|---|
| 6-8~14-10 | 2^12 | 1 | 936 | 735 | 201 | 154 | 0 |
| 6-8~14-10 | 2^12 | 1,000 | 936 | 791 | 145 | 42 | 0 |
| 6-8~14-10 | 2^12 | 2,048 | 936 | 855 | 81 | 34 | 0 |
| 4-7~12-11 | 2^12 | 100 | 1,312 | 1,050 | 262 | 54 | 0 |
| 4-7~12-11 | 2^12 | 2,048 | 1,312 | 1,170 | 142 | 39 | 0 |
| 6-8, no slack | 2^12 | 2,048 | 984 | 885 | 99 | - | 0 |
| 6-7, second fold 4 (256 lanes) | 2^12 | 2,048 | 1,284 | 885 | 399 | - | 0 |
| 4-7~12-11 | 2^13 | 2,049 | 1,344 | 1,178 | 166 | 70 | 0 |
| 4-7~12-11 | 2^13 | 6,144 (full) | 1,344 | 1,305 | 39 | 39 | 0 |
| 6-8~14-10 | 2^13 | 6,144 (full) | 968 | 934 | 34 | 34 | 0 |
| 4-7~12-11 | 2^14 | 14,336 (full) | 1,416 | 1,376 | 40 | 40 | 0 |
| 6-8~14-10 | 2^15 | 30,100 (unit-test stand-in) | 1,164 | 1,126 | 38 | 38 | 0 |
| 6-7, second fold 4 | 2^16 | 33,427 (unit-test policy) | 1,530 | 1,373 | 157 | - | 0 |

(k* = q1 + last-fold DEEP points + zero blocks + 1 with q1 = 28 / 33; "-" where I did not derive it.)
Every small layout is degenerate, and so is the crate's own unit-test policy with 256 final lanes.

**Consequences.**
* E3 and C0 ("rank = n - k*") and any check built on Lemma U's equality reject with probability 1 at
  these layouts. With `rc-theorem.md`'s cap R = 16 and abort, the prover returns an error for every
  proof. For the pinned circuits this hits exactly one: key-switch authorization at 2,048 pads, i.e.
  the hardware wallet with today's constant. It also hits most of the crate's small test circuits.
  (`rc-theorem.md` reports the 12 extra kernel vectors as a measurement; the cause and the range are
  new here.)
* E1 (kernel form, actual q) accepts every honest instance above. It is the only candidate that is
  layout-free. If a rank form is wanted for speed it must take its target rank from the layout by a
  proved formula, or compute rank_M and compare; "k* from the table" is a bug waiting for the next
  circuit.
* The cheap word-level check C2 and the positional predicate W51 are statements about the 3,072-pad
  structure with rank(V) = rank(nc) + 13. They have no meaning at 2,048 pads for this circuit.
* For Lemma G0 / Theorem SZ' at a degenerate layout: the q = 0 kernel is larger than "structural +
  claim"; that all its elements stay data-free for q != 0 is MEASURED only (3 instances with random q).

### 5.2 Differential validation of the model at 2,048 pads (new; the models were 3,072-only)

`rf.c` = `rs/review/rforce.c` with `PADS` a compile-time parameter and k* = q1 + f_6 + (kb - PADS/128)
+ 1. Six dumps of the executing 2,048-pad prover (`x5-run dump=1`, seeds 28122001..6), the model
rebuilds every row from the public datum and compares all n x 2,048 entries of V G:

| circuit | N | q | entries | mismatches | prover pad rank | model pad rank | model (CV) |
|---|---|---|---|---|---|---|---|
| key-switch authorization, 3,692 | 2^13 | 0 | 1,344 x 2,048 | 0 | 1,274 | 1,274 | holds |
| the same | 2^13 | random | 1,344 x 2,048 | 0 | 1,274 | 1,274 | holds |
| IronwoodJoinSplit<2>, 30,916 | 2^16 | 0 | 1,438 x 2,048 | 0 | 1,150 | 1,150 | holds |
| payment first key, 62,280 | 2^16 | random | 1,438 x 2,048 | 0 | 1,395 | 1,395 | holds |
| key-switch validity, 114,581 | 2^17 | 0 | 1,954 x 2,048 | 0 | 1,808 | 1,808 | holds |
| IronwoodJoinSplit<5>, 69,332 | 2^17 | random | 1,954 x 2,048 | 0 | 1,454 | 1,454 | holds |

20,623,360 entries, 0 mismatches (`logs/D_validate2048.log`). Pad side only, as in earlier rounds; the
data side of the model was not compared with anything by me.

### 5.3 F2: two words on one pad leak at 2,048 pads, N = 2^13

**Mechanism (PAPER, given F1).** When the level-1 message f_1 is view-determined, f_1[a] = sum_l e0[l]
m[16a + l] is a view functional for every word a (e0 the equality table of the first four fold
challenges). If two mixed words a, b have all 32 coordinates on one pad p, then f_1[a] = <e0, D_a> +
c_a r_p and f_1[b] = <e0, D_b> + c_b r_p with c_a = sum_l e0[l] s_{16a+l}; c_b f_1[a] + c_a f_1[b] is pad-free
with data part c_b <e0, D_a> + c_a <e0, D_b>, which is not a multiple of q unless q is that vector. (CV)
fails for every position set and all challenges and scales with (c_a, c_b) != 0.

**MEASURED (MODEL, `rf2048 n=13 data=3692 tj=2 tt=1 tmode=1 exact=1`, honest random positions and
challenges, seeds 21, 22, 24, 25, 26 (the seeds where the forcing is admissible)):** leak dimension 1,
(CV)(q = 0) fails, 5 of 5. Controls: the same forced selection at 3,072 pads (`rf3072`, same seeds):
holds, 5 of 5; at 2,048 pads and N = 2^16 (30,916; 62,280) and N = 2^17 (114,581): holds. Range: leaks
whenever nb <= 46 (2,048 pads with 3,840 words; 3,072 pads with 2,688 and 2,816 words), holds at nb = 47
(3,072 pads, 2,944 words).

**Probability (exact, ideal mixer law at 2,048 pads: per final lane a uniform injection into 2,032
candidates).** The two words must have different level-1 lanes (disjoint final lanes): C(232, 2) - 8
C(29, 2) = 23,548 pairs; the pad must avoid 32 residues mod 128: 1,536 pads; each of the 32 coordinates
selects it with probability 1/2,032:

    E[number of such (pair, pad)]  =  23,548 * 1,536 / 2,032^32  =  2^-326.53 .

(The filler word below the first data word counts: it reveals r_p up to a scalar.) So, up to the
second-order terms of inclusion-exclusion and the 2^-127 of the scale event:

    eps_CV(2,048 pads, key-switch authorization)  >=  about 2^-326.5 ,  for EVERY position set,

against the cheapest failure known before, 2^-405.27 (family SH, 3,072 pads, needs special positions).
Larger collapses at 2,048 pads leak in proportion: 6 whole blocks on 7 pads leak 41 dimensions and 7 on
8 leak 48 (at 3,072 pads: 0 and 4), i.e. the fitted rule "j words on c pads lose max(0, j - 44 - c)" of
`rulep.md` section 6 becomes j - c: the slack of 44 words is gone.

This does not threaten anything at the 2^-100 level by itself. It matters because (i) it is the
first failure that is a pure function of the mixer seed with generic positions and challenges at a
pinned circuit, so it can be removed by a mixer-only pre-check (section 6.4 of `rc-theorem.md`) and is
removed by nothing positional; (ii) it shows that the 2,048-pad hardware-wallet layout has no slack at
all in the sense of Hall: Theorem P's largest union term, which "loses no rank" at 3,072 pads, is a
real leak here; (iii) any future bound on eps_CV at 2,048 pads for this circuit must go through a
matching statement with deficiency 0, word by word.

---------------------------------------------------------------------------------------------------
## 6. Attack (5): soundness

The verifier, the key, the frame and the proof format are untouched; the checked prover outputs a
proof that the unchecked prover outputs with positive probability; so every accepted proof of the
checked prover is an accepted proof of the existing system and nothing about soundness or knowledge
soundness changes. Two remarks.
* The check is not a soundness mechanism and must not be described as one: a prover that skips it
  produces equally valid proofs. A verifier that ran Good and rejected non-Good proofs would be a
  protocol change with a completeness cost of Pr[not Good]; nobody proposes it.
* Rejection sampling by the honest prover is "grinding on the transcript by a public predicate". A
  malicious prover can already choose among transcripts (seeds, and by F4 nonces); the soundness
  analysis of the crate counts such choices through its query and grinding parameters. The check adds
  no capability.

---------------------------------------------------------------------------------------------------
## 7. Attack (6): denial of service; measured Pr[not Good]

Three predicates evaluated on every instance: G-rank := [rank(V_0 G) = n - k*] (E3 / C0);
G-U := [rank(V_0 G) = rank_M(nc) + 13]; G-CV := [leak dimension 0] (E1 with q = 0, data side through a
256-bucket random sketch, one-sided error about 2^-128).

### 7.1 Honest law, pinned circuits (MODEL; ideal mixer law, uniform distinct positions, uniform challenges)

| circuit (data words) | N | pads / mixer | instances | G-rank fails | G-U fails | G-CV fails |
|---|---|---|---|---|---|---|
| key-switch authorization (3,692) | 2^13 | 2,048 stock | 206 (run stopped at 206 of 600) | **206** | **206** | 0 |
| the same | 2^13 | 3,072 stock | 400 (stopped; 1,000 planned) + 4 | 0 | 0 | 0 |
| the same | 2^13 | 3,072, rule P_80 | 350 (stopped; 1,000 planned) + 3 | 0 | 0 | 0 |
| IronwoodJoinSplit<2> (30,916) | 2^16 | 2,048 stock | 100 | 0 | 0 | 0 |
| IronwoodJoinSplit<2> (30,916) | 2^16 | 3,072 stock | 100 | 0 | 0 | 0 |
| OrchardRecovery (34,525) | 2^16 | 2,048 stock | 60 | 0 | 0 | 0 |
| SaplingRecovery (51,931) | 2^16 | 2,048 stock | 60 | 0 | 0 | 0 |
| payment first key (62,280) | 2^16 | 2,048 stock | 100 | 0 | 0 | 0 |
| payment first key (62,280) | 2^16 | 3,072 stock | 100 | 0 | 0 | 0 |
| IronwoodJoinSplit<5> (69,332) | 2^17 | 2,048 stock | 30 | 0 | 0 | 0 |
| payment, second key (100,656) | 2^17 | 2,048 stock | 30 | 0 | 0 | 0 |
| key-switch validity (114,581) | 2^17 | 2,048 stock | 30 | 0 | 0 | 0 |
| key-switch validity (114,581) | 2^17 | 3,072 stock | 30 | 0 | 0 | 0 |

(`logs/A_*.log`, `.err`. For the two stopped 3,072-pad runs the count is the last progress line; the
machine was shared with four other lines and I stopped my own two long runs. Circuit names for the
data sizes as in `rulep.md`. Not run: 34,525 / 51,931 / 69,332 / 100,656 at 3,072 pads.)

Every instance at the seven large circuits (both pad counts) and at N = 2^13 with 3,072 pads passes all three predicates; no (CV)
failure anywhere. A sample of size m bounds a failure rate only at about 3/m (95%): these numbers say
nothing at the 2^-17 level, let alone 2^-100. What they do establish: G-rank and G-U fail with
frequency 1 for key-switch authorization at 2,048 pads.

### 7.2 Real prover at 2,048 pads (PROVER, q = 0, exact kernel)

Key-switch authorization: 5 transcripts, rank 1,274, k = 70, leak 0. Near capacity and other profiles
(2 transcripts each unless noted): 6-8~14-10, N = 2^16, 62,280 words: rank 1,395, k = 43 = k*, leak 0;
63,488 words (full): 1,404, k = 34, leak 0; N = 2^17, 129,024 words (full, the largest layout
`Policy::new` accepts at 2,048 pads: pad rank **1,920 of 2,048**): k = 34, leak 0 (2 transcripts on the
prover, 6 honest instances in the model, all with the fast certificate); 4-7~12-11 at N = 2^16, full
(63,488 words; view_count 1,770 of 2,048, pad rank 1,764): k = 40, leak 0; the same profile with
62,280 words: rank 1,755, k = 49, leak 0. 4-7~12-11 at N = 2^17 is refused by
`Policy::new` at 2,048 pads (view_count > 2,048).

### 7.3 Worst cases

* **Statements / public inputs:** none (section 1).
* **Layouts:** F1. With E1, 0 failures on every layout tried, including the three at the edge of the
  `view_count <= PAD_WORDS` guard. I found no accepted policy where E1 fails with noticeable
  probability; I did not scan the policy space systematically (N = 2^18, other slacks).
* **Payment first key (184 words of room at 3,072 pads):** at 3,072 pads Z = 1, k* = 35, 300 honest
  model instances pass G-rank (table). The 184 words matter for the layout (one more word doubles N),
  not for the check.
* **Positions:** non-general sets (L4) make G-rank fail and G-CV hold: reproduced (`kat.log`: level-0
  position below 8 with level-1 position 0, and 8..15 with 1: deficit 1, leak 0). Rate 2^-11.13 /
  2^-20.95 / 2^-22.95 (INHERITED exact values). All 58 + 33 lowest positions at N = 2^13: 114 extra
  identities, leak 0.
* **Mixer:** F2 at 2,048 pads; pad collapses and SH / CAP as known.

### 7.4 Retry cap

* Cap with ABORT (release nothing): zero knowledge needs no bound on Pr[not Good] (Theorem REJ).
  Liveness is (Pr[not Good])^R. With E1 and R = 16 that is unmeasurably small on all evidence, but
  note that for key-switch authorization and for 2,048 pads it rests on measurement only.
* At the cap: return an error that the caller cannot turn into "release anyway". For the device the
  user-visible behaviour is "proof failed, try again"; a new call is a fresh sequence of attempts
  (given 4.2). A persistent failure at the cap is a configuration error (F1), not bad luck: 16
  consecutive failures of a predicate with rate 2^-11 have probability 2^-178. **Treat "cap reached" as
  a bug report, and test for it: a unit test that proves once with the check enabled at every pinned
  policy catches F1 immediately.**
* Never fall back to the unchecked prover, and never make the cap configurable to 0 at run time.

### 7.5 Result of the second-nonce run (F4)

`cargo test -p zakura-hinoki --release` on the scratch copy `ws-nonce` (HEAD sources + the 9-line
change of `second_nonce.diff`: `grind` returns the second valid nonce): **208 passed, 1 failed, 1
ignored.** The one failure is `transcript::tests::opening_work_binds_the_nonce_and_difficulty`, which
asserts that the PROVER's nonce is 908 (it is now 5,014); every prove-and-verify test, including the
pinned-proof and prepared-verifier tests, passes. So the unchanged verifier accepts proofs in which
all 18 nonces are non-first. Not tested: the orchard circuits and the device path with this prover.

---------------------------------------------------------------------------------------------------
## 8. The device and the cost of the check (what the source says, and what it does not)

`lowmem/mod.rs` l.1: "A small-space Hinoki prover for devices with a few megabytes of RAM"; the device
key is "about 0.6 MB" (`device.rs` l.133); live tables are in PSRAM (l.219). No number for the RAM of
the target device is in the repository. E1 at N = 2^13 eliminates 1,344 x 2,048 (44 MB) or x 3,072 (66
MB) field elements: not "a few megabytes". So on the device, as the notes already say, only a cheap
sufficient check is possible, and by F1 **there is no candidate at all for the device at 2,048 pads**:
C0 / E3 always fail there, C2 is a 3,072-pad, rule-P statement (2.9 MB, itself not obviously "a few
megabytes" next to the prover's own working set). The device can have a checked prover only together
with 3,072 pads (and, for C2, rule P_80), or with a new check designed for the degenerate layout.

---------------------------------------------------------------------------------------------------
## 9. Attack (7): the check as trust anchor

**Why ordinary testing is void.** Pr[not Good] <= 2^-17 per honest proof (proved for seven circuits,
measured 0 elsewhere). A test suite that runs 10^6 honest proofs sees a rejection with probability
below 1%. `fn good(..) -> bool { true }` passes it. So does a check with the wrong row model, as long
as the wrong model still has full rank. The theorem is "Good implies (CV)"; the only tests that touch
that implication are instances where (CV) is false.

**Negative and boundary known answers (MODEL; `kat.sh`, `logs/kat.log`).** Each is a complete public
datum (layout, forced pad selection obeying both mixer rules, positions, challenges) reproducible from
the command line of `rf.c`; expected verdicts for the three predicates at 3,072 / 2,048 pads:

| instance | what is forced | 3,072 pads: leak, G-rank, G-U | 2,048 pads: leak, G-rank, G-U |
|---|---|---|---|
| SH2_13 | level-1 shell [32,64), level-0 [0,4), one word of block 60 with 16 pads below 64 | **1**, no, no | **1**, no, no |
| SH2_13_control | the same with 15 of 16 coordinates | 0, no (7 extra identities), yes | 0, no, no |
| CAP2_16 | level-0 [0,4), one block with 128 pads below 64 | **1**, no, no | **1**, no, no |
| CAP2_16_127lanes | 127 of 128 lanes | 0, yes, yes | 0, yes, yes |
| TB_13_7on8 | 7 whole blocks on 8 pads, generic positions | **4**, no, no | **48**, no, no |
| TB_13_6on7 | 6 whole blocks on 7 pads | 0, yes, yes | **41**, no, no |
| PAIR_13 (`tj=2 tt=1 tmode=1`) | two words on one pad | 0 (verdicts of the rank forms not recorded) | **1**, no, no |
| L1_allbool_pos0 | all seven fold challenges 1, level-0 position 0 (N = 2^16) | **2**, no, no | **3**, no, no |
| L4_nongeneral_13 (two variants) | level-0 position < 8 with level-1 position 0; 8..15 with 1 | 0, **no**, yes | 0, no, no |
| lowpos_13 | the 58 and 33 lowest positions | 0, **no** (114 extra), yes | 0, no (170 extra), yes |
| honest_13 | nothing | 0, yes, yes | 0, **no**, **no** |
| ADVQ (section 2), 8 instances | honest datum, adversarial q | **1** for the actual q; q = 0 certificate passes | the same |

A correct E1 rejects exactly the bold-leak rows. The rows where G-rank says "no" and the leak is 0 are
false rejections of the rank forms; "honest_13" at 2,048 pads is F1. For G-U at 2,048 pads the rows
with special positions happen to say "yes" (lowpos) or "no": the predicate is not meaningful there.

**What would make the check auditable.**
1. The signature of section 3 (public inputs only), so that the check is testable on proof strings and
   on synthetic public data.
2. A test-only entry point that takes the pad selection and scales explicitly (the prover cannot find
   a seed with a forced selection: the cheapest costs 2^35 seeds, most cost 2^300 and more); the
   production path derives them from sigma through the same `Layout::visit` the verifier uses.
3. The known answers above as fixtures, with the leak dimension, not only the verdict; at least one
   pair differing in a single coordinate (SH2 / control, CAP 128 / 127 lanes, TB 7-on-8 / 6-on-7).
4. A positive control inside the production path: the synthetic extra-row test of `clearview.md`
   section 8 (at N = 2^13 and 3,072 pads, 115 extra level-0 rows hold and 116 leak 6) can be evaluated
   by the same code and must flip exactly there.
5. Two implementations compared on the same data: the Rust check against an independent row model
   (the C models are one lineage: `cv.c` -> `force.c` -> `rforce.c` -> `rf.c`; the harness is a second
   lineage; a third, written from `beep/mod.rs` by someone who has seen neither, does not exist). The
   comparison must be entry by entry on V G AND on V iota: the data side of the row model has never
   been compared with an independent implementation in any round, and E1 depends on it. C0 does not
   (it needs only V_0 G), which is the one structural advantage of the q-blind check: its trusted code
   is the pad side that has been validated on 77.6 million entries (57.0 in `rulep.md` + 20.6 here).
6. For the rank forms: the target rank derived from the layout by code, with F1 as a regression test.
7. Mutation testing: flip one row family of the model (drop the pin claims, drop the reconstructed
   level-1 lane, use q = 0) and require that some fixture changes verdict. With the fixtures above:
   dropping q is caught by ADVQ only; dropping the level-1 rows is caught by SH2; I did not run the
   mutations.

Differential tests run by this line: section 5.2 (model against prover, 2,048 pads), section 2 (E1
against C0), the table above (three predicates on 11 + 11 + 8 instances). Not run: anything against the
implementation of the "exact" line, which did not exist yet.

---------------------------------------------------------------------------------------------------
## 10. What I did not do, and limits

* No device, no emulator, no firmware. Section 4 is a reading of two files.
* I did not trace q's dependence on prover messages; I did not re-read the pre-opening layers.
* The row model is the earlier rounds' code with one parameter generalised; its pad side is validated
  at 2,048 pads on six dumps; its data side is not independently validated. F2 rests on it and on the
  paper mechanism, which in turn rests on F1 (measured on the prover).
* Lemma G0 and the sketch of 4.4 are mine, unreviewed, not machine-checked.
* Honest samples of a few hundred to a thousand per circuit bound nothing below about 2^-8.
* I did not red-team the Lean file or the cheap positional predicate (no note of that line existed).
* The policy space was probed at 19 points, not scanned.

---------------------------------------------------------------------------------------------------
## 11. Files (`/tmp/claude-0/s/819529963963/scratchpad/rc/redteam/`)

| file | content |
|---|---|
| `rf.c`, `gf_force.h` | `rs/review/rforce.c` with `-DPADS_=2048|3072` and the k* formula in PADS; binaries `rf2048`, `rf3072` |
| `rfP.c` | `rp/impl/model/rforceP.c`, same change (`res=1280` = rule P_80); binary `rfP` |
| `rfq.c` | `rf.c` + option `advq=k` (adversarial q, then k - 1 redraws of gamma_0); binaries `rfq2048`, `rfq3072` |
| `batchA.sh`, `batchA2.sh`, `logs/A_*` | honest-law runs of 7.1 |
| `batchT.sh`, `batchT2.sh`, `logs/T_*` | small and near-capacity policies on the 2,048-pad prover |
| `batchD.sh`, `logs/D_*` | dumps of the 2,048-pad prover and the entry-by-entry comparison |
| `kat.sh`, `logs/kat.log` | the known-answer instances |
| `logs/advq.log` | section 2 |
| `logs/h2048_ks13.log` | first three prover transcripts of F1 |
| `second_nonce.diff`, `ws-nonce/`, `logs/nonce_tests.log` | F4: scratch prover taking the second valid nonce |

Commands (examples): `gcc -O3 -march=native -DPADS_=2048 -o rf2048 rf.c`;
`./rf2048 n=13 data=3692 count=5 seed=1` (F1: five NONGEN lines, deficit 12, leak 0);
`./rf2048 n=13 data=3692 seed=21 tj=2 tt=1 tmode=1 exact=1` (F2: leak 1);
`./rfq3072 n=16 data=30916 count=1 seed=4301 advq=4` (F3);
harness: `rp/impl/tgt-h2048/release/hinoki-rank-experiment mode=x6-run packed_log=13 rates=4,7
slacks=12,11 query_work=13 data_words=3692 seed=28120001 trials=3 q=zero force= force_trials=1
full_rank_trials=3` (F1 on the executing prover: a=1274 k=70 LEAK=0).
