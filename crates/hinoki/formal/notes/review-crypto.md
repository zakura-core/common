# review-crypto: adversarial review of the ROM argument (attempt-rom-simulator.md) and of how the other attempts feed it

Reviewer lens: ZK definition, simulator well-definedness, programming, hybrids, the entropy condition,
union bounds, multi-proof composition. I re-derived every bound by hand. Nothing here is machine-checked
and I ran no experiment. Code was read, not executed; no repo file was modified.

Bottom line: I could not refute the structure of the reduction. Lemma 1 / Theorem A / Theorem C are
correct in shape, but I found one real (small, fixable) gap in the bad-event accounting of Lemma 1, one
hypothesis that is literally false for the real protocol unless a PRG hop is made first, and several
places where constants or statements are loose. None of them changes the qualitative conclusion:
"unsalted ZK = clear-view ZK (open) + Condition X (unproved: beta) + query-bounded ROM terms".
The result remains CONDITIONAL; the owner's claim is not proved.

## 1. Code facts I re-checked for the model (crates/hinoki/src, HEAD)

- (FS-i)/(FS-iii) hold as claimed. Main transcript: proof/mod.rs:204-219 absorbs domain, key digest,
  log_rows, instance, then `root`, frame, tag, binding BEFORE anything is squeezed; first squeeze is the
  grind at proof/prover.rs:82. The binding points use a separate transcript
  ("Halo2 BEEP witness binding v1", pcs/beep/mod.rs:252-263) whose first absorbed item is the root.
  So every challenge-derivation input contains R0. The attempt's "not audited" caveat can be dropped
  for the prover entry point (I did not audit lowmem/device paths).
- Challenge = BLAKE2Xs(finalize(running state)), bytes re-absorbed (transcript/mod.rs:75-81); grind hashes
  work-domain || finalize(prefix) || bits || nonce, first valid nonce (transcript/mod.rs:93-135);
  positions via a BTreeSet until `count` distinct (pcs/beep/mod.rs:715-721). Consequence for the
  simulator: the clear view z must contain the RAW sampled byte strings (including duplicate position
  draws and the nonce), not just the resulting set, because the raw bytes are what is programmed.
- Pads and mixer seed are independent OS draws: `prepare_message` draws the mixer seed
  (pcs/beep/mod.rs:219-222) and `mask` draws the 2,048 pads from a separate `random_fields` call
  (compact_mask.rs:83-97; pcs/beep/mod.rs:453-491: one fresh 32-byte seed per call, expanded by keyed
  BLAKE2Xs "Hinoki/S1/field-masks"). The binary masks in D come from yet another seed (pcs/mod.rs:231).
- Level-1 commit is the unmasked fold (pcs/beep/mod.rs:908). Leaf = personal "HinokiA1" over salt||row,
  no position (commitment.rs:451-456, 607-623). Level-0 unsalted leaf preimage would be 256 bytes,
  level-1 128 bytes, node 64 bytes under a different personalisation, so the three are distinct oracle
  domains even without position.

## 2. Is the entropy condition the right one?

Q: is "min-entropy given (clear view z, witness w)" what is needed? Yes, and the attempt has it right.
- Conditioning on w is forced by the ZK definition (the distinguisher is quantified after (x, w)), and
  Proposition N shows it is not an artefact.
- Conditioning on the HASHES is not needed: in the ideal game the only things that depend on the hidden
  rows are absent, so an identical-until-bad argument only ever evaluates Pr[X = sigma | z] (given w).
  This removes the "view contains hashes of the row" circularity. Correct.
- Conditioning on the full data vector D (as the linear-algebra / red-team / rank-experiment attempts
  do) is STRONGER than needed and implies (Xb): max_sigma Pr[X=sigma | z] = max_sigma E_D[Pr[X=sigma | z, D]]
  <= 2^-k. So their d_j computed "given (view, D)" are valid inputs to Condition X. Conversely a class-B
  leaf "determined by (view, D)" is an attack only if its offset psi(D) is a function of (z, w); since
  used pad words of D are pinned by (w, pre-BEEP transcript), that is the generic case.
- Worst case vs average: (Xb) is worst-case over Good z plus a beta tail. Average conditional
  min-entropy (E_z max_sigma) would suffice and gives the same proof. In the linear model the conditional
  law is exactly uniform on a coset whose dimension depends only on public data, so there is no gap
  between the notions. No issue.
- Per leaf vs per node: one designated high-entropy leaf per multiproof sibling node IS enough in the
  ROM (the node hash of a pair with one unpredictable 256-bit half is unpredictable). I tried to break
  this with middle-case leaves next to the designated leaf, correlated leaves, and equal rows; the only
  thing that breaks it is the equality event of section 3.1 below, which the attempt under-counts.

HYPOTHESIS THAT IS LITERALLY FALSE AS STATED (must be reordered, not just "add eps_prg"):
with the real prover the 2,048 pads are a BLAKE2Xs expansion of ONE 256-bit seed, and z contains
~1,126 independent F-linear functionals of them (>= 144,000 bits). So the seed, hence every row, is
information-theoretically DETERMINED by (z, w); (Xb) fails with k = 0 for the real D_int. The theorem
must be stated as: Game -1 -> Game 0 replaces the pad stream (and the D-mask stream) by uniform strings,
cost Q_X/2^256 in the ROM for the XOF (or eps_prg for a bounded distinguisher, the reduction running the
prover and Patch), and Condition X is a statement about the idealised D_int only. Section 7.4 of the
attempt says "add eps_prg" but Condition X/Theorem A as written quantify over the real D_int. Consequence
for the numbers: the hit term is min-capped by the seed: Q*(gamma + 2^-256). With the MEASURED ranks
(d = 16 at level 0, d = 7 at level 1, i.e. k >= 896 bits) the unsalted Merkle term is Q*2^-256-ish,
the same order as salted (salt seed is also 256 bits). The Q*2^-118.5 figure in the attempt's table is a
hypothetical d_min = 1 worst case not supported by any measurement.

## 3. Lemma 1 re-derived

Cleaner proof (single coupling, no factor 2). Fix good z. Let H be the real oracle, Ch the private chains
(designated leaf point X_{j*(v)} and the node points up to v, for every hid v). Define the ideal oracle
H' = H outside Ch and fresh on Ch, and set u_v := H(p_v) (p_v = top point of Ch(v)). Then the real view
(z, g_v = H(p_v), answers of H) and the ideal view (z, u_v, answers of H', honest digests under H')
coincide unless
  Hit: D queries a point of Ch, or
  Coinc: a point of Ch is also evaluated by a VISIBLE computation (pub subtree, another hid node's
         top point), or two hid nodes share p_v.
Pr[bad] is evaluated in the ideal game, where the view is independent of hidden rows given z. Result:
  |Real - Ideal| <= beta + (Q_L + n_pub) * gamma + Pr[Eq*] + (Q_N * m * h_max + N^2) / 2^lambda,
n_pub = number of leaves under pub nodes (0 if class == hid). No factor 2 anywhere.

### 3.1 ERROR in the attempt: the equality event Eq is too narrow (section 2 (Xc), section 3 "Bounding the hits")
The attempt bounds Pr[Hit_N without Hit_L] by Q_N*m*h/2^lambda, claiming the chain digests below v are
"virtual uniform values independent of D's view unless Hit_L happened". That is false when a chain
digest of v equals a VISIBLE digest at a LOWER height than v. Concrete counter-scenario: v is a hid
sibling node of height 1 with leaves j* (designated) and j' (middle case: known to D from (z, w));
a is a leaf-level sibling node elsewhere (hid or pub) with X_a = X_{j*}. Then D knows
H_L(X_{j*}) = g_a from the proof without any leaf query, computes H_L(X_{j'}) itself, makes ONE H_N query
and compares with g_v: real accepts, ideal rejects. This is neither Hit_L (no query at X_{j*}) nor the
attempt's Eq (a and v have different heights). So (Xc) must range over every chain node c of v, not only
its top:
  Eq* := for some hid v, some chain node c of v (height 0..height(v)), and some node a != c of the same
         height as c with a in Cov (hid OR pub) or a in Path with corresponding leaf unopened: the leaf
         i of a at the offset of j*(v) in c satisfies X_i = X_{j*(v)}.
Count: per (v, height) at most 2*max|I| visible nodes, so
  delta* <= m * h_max * 2 * max|I| * 2^-min(k, k2)   (Recovery: 746 * 17 * 74 ~ 2^19.9, so 2^-108 at k2 = 128).
This is a factor <= h_max = 17 (4.1 bits) more than the attempt's 2^-112, still negligible, and it is
covered by the experiments' "all unopened rows pairwise distinct on K" checks (pair-rank >= 1 for ALL
pairs in the sampled instances). It is a proof gap, not an attack on Hinoki. With position-bound leaves
it disappears together with delta.

### 3.2 Constant in the attempt's own game chain
In the attempt G2 is called "Ideal" but G2 still answers Ch-points freshly; G2 vs Ideal costs another
Pr[Hit]. The stated Lemma-1 bound "beta + Q_L*gamma + delta + eps_hash" is therefore short by a factor 2
on Q_L*gamma (and it says itself delta should read 2*delta). Theorem A's "2(...)" absorbs this, so the
theorem statement is fine; the coupling proof above shows no factor is actually needed.

### 3.3 Things I tried to break and could not
- X_{j*(v)} equal to an OPENED row or to a row under a pub node: D must query H_L at a point that is a
  function of (z, w); bounded by gamma per query. Correct (count the simulator's/pub hashing as queries).
- X_{j*(v)} equal to a non-designated leaf under the same v that D knows: same, it is a query at a
  (z, w)-determined sigma.
- Adaptive pre-queries: sigma fixed before z; Pr <= E_z gamma(z). Fine.
- gamma <= m*2^-k union over nodes: correct; position-free hashing costs log2(m) = 9.5 bits, not 17.6,
  because only designated leaves of visible nodes matter.

## 4. Theorem A re-derived

H0->H1 (FS resampling): needs the first root fresh w.r.t. pre-queries. Cost
Q_L*2^-k0 + Q_N*h/2^lambda + Q_T/2^lambda. k0: level-0 row 0 is 16 raw pads, so k0 = 2,048 bits ideal
(256 after the PRG cap). Correct.
H1->H2: Lemma 1 with the roots moving; new H_T points fresh up to tau*Q_T/2^lambda. Correct, with
delta replaced by delta* (3.1).
H2->H3: eps_int, with the SAME efficient map applied to z. Correct, PROVIDED eps_int is defined against
distinguishers that (a) know w, (b) have oracle access, (c) see the raw challenge bytes and nonces.
Abort of the simulator: needs the simulated first root to be unpredictable; true if at least one hid
node exists per tree or the opened rows have entropy. Fine.

Corrected statement (single proof, idealised pads):
  eps_u(Q) <= eps_int + beta + (Q_L + n_pub)*gamma + delta* + Q_L*2^-k0
              + (N^2 + Q_N*(m*h_max + h_max) + (1 + tau)*Q_T)/2^256   [+ Q_X/2^256 PRG hop].
The attempt's bound (with its factor 2) is >= this except for the delta* vs delta factor h_max.

Simulator well-definedness issues to state explicitly:
1. S_u is an explicitly-programmable-ROM simulator that programs H_T only; for each grind it must also
   answer all nonces below the recorded one as "invalid" (about 2^18 expected points per 18-bit grind,
   lazily). Fine, but z~ must carry the nonces and S_int's eps_int must include their (geometric) law.
2. If class is not identically hid (small-data profiles: packed_log 15 with data_words <= ~2,800 and the
   log-12 4-7~12-11 device profile, where every level-1 unopened leaf is view-computable), the simulator
   must compute rec(z~, v) = whole level-1 subtrees from the simulated clear view, AFTER fixing the entire
   z~ although the level-1 root precedes the final message in the transcript. This is legitimate for a
   non-interactive simulator, but (Xa) must hold with probability 1 on real transcripts and rec must be
   total on simulated ones. For those profiles "class == hid, failures into beta" gives beta = 1, so the
   pub branch is mandatory there. For Recovery class == hid suffices (alias/cluster events go to beta,
   they have d = 6 not 0 anyway).
3. Good(z) need not be computable (the simulator never evaluates it); only class and rec must be.

## 5. Theorem C (salted => unsalted) re-derived

Chain Real_u ~ I_u ~ T(I_s) ~ T(Real_s) ~ T(S) checked step by step. Correct in shape:
- Real_u ~ I_u uses Condition X (it is NOT a consequence of salted ZK) - correct and necessary.
- I_u ~ T(I_s): only residue is H_T programmed at salted prefixes with the same answers; reaching such a
  point requires the discarded salted root: <= Q_T/2^256 per tree. Correct.
- T(I_s) ~ T(Real_s): salted analogue of H0-H2 (Lemma S). Requires truly independent salts; with the
  code's PRG salts add Q_X/2^256.
- T(Real_s) ~ T(S): wrapper distinguisher with Q + N queries. Correct; requires eps_s to be defined for
  distinguishers knowing w and for the EPRO simulator's oracle to be accessible to T.
Net: eps_u(Q) <= eps_s(Q + N) + beta + (Q_L + n_pub)*gamma + delta* + O((Q*m + N^2 + N*Q)/2^256).
Caveat: this is vacuous until salted ZK (eps_s) is proved; docs/protocol.md section 10 says it is open.

## 6. Proposition N

Correct as a one-query test. Two precision points: (a) the advantage bound is
p - Pr[simulator's digest equals H_L(g(z~, w))] - 2^-256, and a simulator can match if g(z, .) has low
entropy over witnesses consistent with x that it can guess, so "necessary" means "necessary unless the
witness-dependent offset is guessable from x"; (b) for Hinoki class B is defined relative to D, which
contains unused random pad bits; a B-leaf whose offset depends on those bits still has entropy given
(z, w). Neither weakens the warning: Condition X is strictly additional to salted ZK.

## 7. Theorem M (multi-proof)

Sketch is plausible; re-derived terms for T proofs, fresh independent pads per proof:
- hit: Q_L * T * gamma (one position-free, proof-free query is tested against T*m designated leaves);
- equality: delta*_T <= T*delta* + (T*m*h_max) * (2*T*max|I|) * 2^-k (cross-proof pairs have independent
  pads, so k2 = k there); for Recovery about T^2 * 2^-108 at k = 128, negligible at measured k >= 896;
- beta and eps_int scale by T; FS freshness per proof Q_L*T*2^-k0.
Not written out in the attempt: the all-proofs-in-one-game coupling. I see no obstruction (the coupling of
section 3 extends verbatim with Ch the union over proofs). Hard requirement: pads fresh and independent
across proofs. Any pad-seed reuse (stuck device RNG, lowmem/mod.rs:142-160; VM snapshot replay) makes
unsalted digests identical across proofs and rows a deterministic function of w: with salts the same
failure exists only if the salt seed also repeats, which it does in those scenarios, so this is not a
differential weakness, but it must be in the theorem's hypotheses.
Adaptive statements: beta must be a sup over (x, w) because the packed weights q (which enter the
fold-coefficient functionals) depend on the statement and on pre-BEEP challenges.

## 8. How the other attempts plug into Condition X (crypto-relevant checks only)

- Linear model (Lemma 1 of attempt-linear-algebra, "Lemma G"): correct; requires pads uniform and
  independent of (D, mixer seed, all challenges, positions). In D_int this holds after the PRG hop
  (pads, mixer seed, D-masks are separate seeds; challenges are fresh). It yields (Xb) with
  k = 128*d_j exactly and Good(z) a function of public data. Sound.
- Schwartz-Zippel step (attempt-linear-algebra 3.6): the logic is sound: one nonzero (rho+1)-minor per
  unopened row suffices, because rank[V'; r_x] = rows(V') + 1 forces d_x >= 1 even if rank V' drops.
  Degree sum ~9.1e5 < 2^19.8 I re-added (2*32768 + 12*16384 + 12*8193 + 10*4098 + 10*2051 + 14*32800
  + 2*2052 + 10*1810 + 592 + 2016 + 980 + 5 = 9.07e5) and 196,543 * 2^19.8 / 2^128 = 2^-90.6: arithmetic
  correct. It is conditional on a certificate for the SAME (pad selection, positions, q); so
  beta <= Pr[(Pi, q) has no certificate] + 2^-90.6, and the first term is only empirically bounded
  (0 failures in ~20 + 17 + 16 runs across attempts, i.e. no better than a few percent at 95%).
  THIS IS THE REAL GAP: beta is unproven, so no numeric ZK error for unsalted Hinoki is established.
  Using the per-node formulation only <= 746 nodes (not 196,543 rows) and ~2^20 pairs (not 2^35) need
  certificates per transcript, improving the conditional union bounds to about 2^-98.6 and 2^-88.
- Statistical evidence: all three computational attempts agree on rank 1,126 / kernel 922 and
  d = 16 / 7; they are independent implementations (C model, instrumented crate, verbatim sources),
  which is good evidence for the generic rank and nothing more.

## 9. Missing or under-stated hypotheses (collected)

1. PRG/XOF hop first; Condition X is about idealised uniform pads (section 2).
2. BLAKE2s under personalisations (leaf, node "HinokiN1", transcript "HinokiS1" with label prefixes,
   keyed BLAKE2Xs streams, BLAKE2Xs output blocks) modelled as independent monolithic random oracles.
   A production unsalted leaf hasher needs its own personalisation (the test one is "HinokiL1").
3. eps_int: clear-view HVZK with uniform challenges, against distinguishers knowing w, including
   nonces and raw position draws. Open (docs/protocol.md section 10).
4. beta: Pr over mixer seed, challenges, positions that some sibling node is neither hid nor pub,
   sup over statements. Unproven. Equality condition must be Eq* (all chain heights).
5. Pads independent of witness and fresh per proof.
6. Profile-dependent case split (pub branch needed for small-data profiles).
7. Only query-bounded, computational ZK is claimed; BCS-style statistical ZK is impossible unsalted
   (and is already not what salted Hinoki has).
8. Single-proof ZK is what Theorems A/C prove; Theorem M is a sketch.

## 10. Verdict

- Refuted: nothing structural. One concrete proof error (3.1, Eq too narrow; factor <= 17 on a
  negligible term), one mis-ordered hypothesis (PRG, section 2), one constant slip (3.2).
- Confirmed by re-derivation: per-node designated-leaf condition suffices; conditioning on (z, w) is the
  right condition and conditioning on D is a valid stronger one; FS compile has no circularity; Theorem C
  chain; Proposition N; arithmetic of the tables and of the S-Z bound.
- Not established by anyone: beta (hence Condition X) and eps_int. The honest statement to the owner is
  the conditional theorem of section 4/5, with strong but purely empirical support for Condition X on
  the Recovery geometry, and the note that hashing (level, position) into the leaf removes the factor m,
  delta* and the cross-proof T factor on the equality term.
