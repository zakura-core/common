# attempt-rom-simulator: unsalted Merkle hiding in the ROM, with Fiat-Shamir and composition

Status: paper proof (careful, with explicit hybrids and bad events). NOT machine-checked, no Lean, no
numerical experiment. The theorems are GENERAL and CONDITIONAL: they reduce "unsalted Hinoki is ZK" to
(i) ZK of the clear view (open even with salts, docs/protocol.md section 10) and (ii) an explicit
per-cover-node entropy condition ("Condition X") that for Hinoki is a finite rank statement which this
note does NOT establish. Section 9 lists what is and is not proved.

Code facts used (read at HEAD, crates/hinoki/src):
- leaf hash BLAKE2s personal "HinokiA1" over salt||row, node hash personal "HinokiN1" over left||right,
  test-only unsalted leaf personal "HinokiL1": pcs/commitment.rs:451-456, 607-623. No position, level
  or proof tag in the leaf preimage. Rows are fixed-length per tree (16 or 8 words of 16 bytes).
- transcript: ONE running BLAKE2s state, personal "HinokiS1" (suite.rs:20-30), every absorbed item is
  length-prefixed (transcript/mod.rs:32-48); a challenge is BLAKE2Xs-expand of finalize(state over the
  whole prefix) and the sampled bytes are re-absorbed (transcript/mod.rs:75-81); grinding hashes
  domain(WORK) || finalize(prefix) || bits || nonce and takes the FIRST valid nonce
  (transcript/mod.rs:93-135); query positions are drawn until `count` distinct ones are found
  (pcs/beep/mod.rs:715-721).
  Hence every Fiat-Shamir hash input made after a root is absorbed is the whole transcript prefix (or a
  digest of it), which contains that root.

## 0. Summary of results

Let lambda = 256, Q_L / Q_N / Q_T the distinguisher's queries to the leaf / node / transcript oracles,
m the number of sibling digests in all multiproofs of one proof (Hinoki Recovery: m <= 434 + 312 = 746),
N the total number of tree nodes of one proof (Recovery: 2^18 + 2^17 ~ 2^18.6).

- Lemma 1 (static unsalted Merkle hiding). Real sibling digests vs independent uniform strings:
  distance <= beta + Q_L*gamma + delta + eps_hash.
- Theorem A (compile). clear-view HVZK (error eps_int) + Condition X  =>  unsalted FS proof is ZK in the
  programmable ROM with error <= eps_int + 2(Q_L*gamma + beta + delta + eps_hash + Q_L*2^-k0).
- Theorem C (salted => unsalted). If the SALTED non-interactive protocol is ZK with simulator S and
  error eps_s, the unsalted one is ZK with simulator S' = Transform(S), error
  <= eps_s + eps_saltMerkle + [Theorem-A Merkle terms] + eps_residue.
- Proposition N (necessity). If a sibling LEAF digest is a deterministic function of (view, witness) but
  not of the view, there is a 1-query distinguisher against every simulator that does not itself guess
  the witness-dependent value. So Condition X cannot be dropped.
- Theorem M (T proofs, same or different witnesses, fresh prover coins): all terms scale by T, the
  equality term by T^2.
- gamma <= m * 2^-k where k is the min-entropy of ONE designated leaf under each sibling node, given
  (clear view, witness). For Hinoki k = 128*d with d a pad-rank. Salted comparison: the corresponding
  term is Q_L * m * 2^-256 with no condition at all.

Two refinements relative to the reading-phase notes:
1. The right unit is the SIBLING NODE of the multiproof (<= 746 per proof), not the leaf (196,608). A
   sibling subtree is safe as soon as ONE leaf under it has min-entropy k given (view, witness); the
   other leaves under it may even be "dangerous middle case" leaves. The critical nodes are therefore
   the leaf-level siblings (row p^1 of an opened row p when p^1 is not opened: at most 37 + 28) and the
   small subtrees next to opened positions.
2. No conditioning on "the other leaves" is needed. Correlations between hidden rows are harmless
   except for exact equalities visible in the proof (term delta), because the proof is a union bound
   over the first hit.

## 1. Model

Oracles. Three independent random oracles H_L : {0,1}^* -> {0,1}^lambda (leaf), H_N : {0,1}^{2 lambda}
-> {0,1}^lambda (node), H_T (everything the transcript does: challenge XOF, grinding). This idealises
BLAKE2s with distinct personalisations A1/L1, N1, S1 as independent random functions (and ignores the
iterated structure of BLAKE2s on long inputs). The pad/salt expander (keyed BLAKE2Xs) is treated as a
PRG, see 7.4.

Trees. A proof contains trees t = 1..tau (Hinoki: tau = 2), tree t has n_t = 2^{h_t} leaves, leaf j
holds a row X_{t,j} in F^{l_t} with a fixed-length injective encoding. Unsalted: leaf digest
H_L(X_{t,j}); node digest H_N(left || right). Rows of trees with different l_t are different oracle
inputs. Nothing else (position, level, proof) is hashed.

Cover. For an opened set I_t, Cov_t is the set of maximal subtrees containing no opened leaf: exactly
the sibling digests of the multiproof. Path_t = proper ancestors of opened leaves (the digests the
verifier recomputes). Cov = union of Cov_t, m = |Cov|.

Protocol shape (Assumption FS). The honest prover P(x, w; coins):
 (FS-i)  its first message is the root of tree 1, whose rows depend only on (x, w, coins);
 (FS-ii) every later message depends on the oracles only through the answers of H_T to its
         challenge-derivation queries (challenges, grinding checks, position sampling);
 (FS-iii) every H_T query made by prover or verifier is on an input that determines rt_1, and after
         tree t is committed also rt_t (whole-prefix hashing with injective framing; a digest of such
         a prefix counts, at the cost of one more 2^-lambda guessing term).
Hinoki: (FS-i) R0 is absorbed before any challenge (reading notes; pcs/mod.rs:267); (FS-ii) holds by
construction of a Fiat-Shamir prover; (FS-iii) from the running-hash transcript above. I did not audit
that nothing is squeezed before R0 is absorbed beyond the reading-phase statement.

Clear view z. Everything in the proof and its verification EXCEPT digests (and salts): statement,
all clear prover messages, all challenge-derivation answers (challenges, nonces, positions), opened
sets I_t and opened rows X_{t,I_t}. For Hinoki z contains the mixer seed, the binding/DEEP/fold/pin
values, the final message, the 37 + 28 opened rows, all pre-BEEP masked messages.

Interactive distribution D_int(x, w). Run P with all challenge-derivation answers supplied by a fresh
private random function G (so: uniform challenges, geometric first-valid nonces, uniform distinct
positions), no hashing of rows at all; output (z, X) with X all rows of all trees. By (FS-ii) this is
well defined. It is the honest-verifier interactive experiment, and it is THE SAME for the salted and
the unsalted protocol. Condition X and the clear-view ZK hypothesis are statements about D_int only.

## 2. Condition X

Public deterministic polynomial-time maps: Good(z) in {0,1}; class(z, v) in {pub, hid} for v in
Cov(z); rec(z, v) (a list of rows) for pub nodes. For every (x, w) in the relation and
(z, X) <- D_int(x, w) (all probabilities below are over D_int(x, w), i.e. GIVEN THE WITNESS):

(X0) Pr[Good(z) = 0] <= beta.
For every z with Good(z) = 1:
(Xa) simulatable nodes: class(z, v) = pub  =>  the rows under v equal rec(z, v) with probability 1.
(Xb) hidden nodes: class(z, v) = hid  =>  there is a designated leaf j*(v) under v (it may depend on
     z and w and need not be computable) with  max_sigma Pr[X_{j*(v)} = sigma | z] <= 2^-k.
     Define the guessing weight gamma(z) := max_sigma Sum_{v hid} Pr[X_{j*(v)} = sigma | z]  and
     gamma := sup_{good z} gamma(z) <= m * 2^-k.
(Xc) no visible accidental equality: let Eq be the event that for some hid v and some node a != v of
     the same height in a tree with the same row length, a in Cov u Path, the leaf i of a at the same
     relative offset as j*(v) in v is not an opened leaf and X_i = X_{j*(v)}.
     delta := sup_{good z} Pr[Eq | z].   (If i lies under a pub node the pair has probability <= 2^-k
     by (Xb). If every other such pair has Pr[X_i = X_{j*(v)} | z] <= 2^-k2 then
     delta <= m * 2 * max_t|I_t| * 2^-min(k,k2); for Recovery <= 746 * 74 * 2^-k2 < 2^{15.8 - k2}.)
(X1) commit-time entropy: some leaf j0 of tree 1 has max_sigma Pr[X_{1,j0} = sigma] <= 2^-k0
     (unconditional over prover coins, given (x, w)).

Remarks.
- (Xb) conditions on z and (through D_int(x,w)) on w, and on nothing else. Conditioning on more (the
  data vector D, other leaves) gives a sufficient, stronger condition.
- The three cases for a sibling node are: pub (every leaf under it is a public function of z), hid (at
  least one leaf under it has k bits given (z, w)), or NEITHER. "Neither" = every leaf under v is
  determined by (z, w) and at least one is not determined by z alone: this is the dangerous middle
  case, and it must be inside the beta-event. A node mixing one high-entropy leaf with middle-case
  leaves is hid and is fine.
- What case (a) requires of the simulator, exactly: (1) the classification pub/hid must be computable
  from z alone; (2) the full rows under a pub node must be computable from z alone by the same function
  rec that is correct on REAL transcripts with probability 1 (failures go into beta); (3) the simulator
  applies class and rec to its simulated z and hashes rec(z, v) honestly. It never needs j*(v).
  Knowing only part of a row (e.g. Hinoki level 1: the final message fixes one combination of the 8
  words of every row) does not make a leaf pub; such a leaf must be hid.
- Simplest instantiation: class == hid everywhere, Good(z) = "every sibling node has a leaf with
  entropy k". Then the simulator just uses uniform strings for all siblings, and beta absorbs any
  transcript with a view-determined or middle-case sibling node.
- Linear (Hinoki) form, given w: X = A p + a(w), clear view = V_c p + c(w), p uniform in F^2048.
  Leaf j has d_j = rank[V_c; A_j] - rank V_c and min-entropy exactly 128 d_j given (z, w)
  (reading-phase Lemma G). hid(v) iff max_{j under v} d_j >= 1 (k = 128); pub(v) iff every row
  functional under v lies in the row space of the view functionals on the WHOLE message space (pads
  and data), with the public coefficients; these are public rank computations in (mixer seed,
  challenges, positions). Pairs for (Xc): d(A_i - A_j) >= 1 gives k2 = 128.

## 3. Lemma 1 (static unsalted hiding)

Setting. (z, X) is drawn from any joint distribution independent of (H_L, H_N), satisfying (X0)-(Xc).
Real: the distinguisher D gets aux (anything such that the probabilities in Condition X are still
valid given aux, e.g. (x, w)), z and the digests (g_v)_{v in Cov} of the honest unsalted trees.
Ideal: the same, but g_v is replaced by an independent uniform string u_v for every hid v (pub nodes
are hashed honestly from rec(z, v)). D may query H_L, H_N adaptively, before and after.

Claim. |Pr[D = 1 | Real] - Pr[D = 1 | Ideal]| <= beta + Q_L*gamma + delta + eps_hash,
eps_hash := (N^2 + 2 N Q_N) / 2^lambda.

Proof. Oracles are lazily sampled. Fix a good z (bad z costs beta).
Private chain of a hid node v: Ch(v) := the leaf point X_{j*(v)} and the node points (pairs of child
digests) of the nodes on the path from j*(v) up to and including v. Let Ch = union of Ch(v).

G0 = Real.
G1 = G0, except that D's queries at points of Ch are answered with fresh independent values instead of
the values the tree builder used ("privacy by value": the point X_{j*(v)} is private even if another
leaf holds the same row). G0 and G1 are identical until D queries a point of Ch. Let
  Hit_L: D queries H_L at X_{j*(v)} for some hid v;
  Hit_N: D queries H_N at a node point of Ch.
G2 = G1 with g_v := fresh uniform u_v for every hid v, ancestors recomputed honestly. This is Ideal
(the tree builder's evaluations under hid nodes no longer influence anything D sees).

G1 vs G2. In G1, g_v is the oracle value at the top point p_v of Ch(v) (p_v = X_v if v is a leaf),
and D's queries at p_v do not return it. So g_v is a fresh uniform value, independent of everything
else D sees, provided p_v is not also the top point of another node whose digest is visible, i.e. of
a node a in Cov u Path, a != v (other evaluations of the same point by nodes strictly inside another
hid subtree, or inside pub subtrees, feed only into values D obtains via its own queries, which is
Hit). Different heights or oracles give different points unless two distinct points have the same
random value (<= N^2/2^{lambda+1}). For equal height, p_v = p_a means equal child digests, hence, by
induction down the tree and barring value collisions, equal rows leaf by leaf; in particular
X_{j*(v)} = X_i for the corresponding leaf i of a. If i is an opened leaf, then a is in Path and D
obtains a's digest only by its own queries, among them H_L(X_i) = H_L(X_{j*(v)}), which is Hit_L
(bounded below; the bound applies to any query value, including rows D knows from z). If i is not
opened, the event is Eq. Hence Delta(G1, G2) <= delta + N^2/2^{lambda+1}, jointly with (z, X).

Bounding the hits. Pr_{G1}[Hit] <= Pr_{G2}[Hit] + Delta(G1, G2). In G2, D's whole view (aux, z, the
u_v, honest digests of public rows, all oracle answers) is independent of the hidden rows given z. So
each H_L query sigma, including queries made before the digests are seen, satisfies
Pr[sigma in {X_{j*(v)}}] <= Sum_v Pr[X_{j*(v)} = sigma | z] <= gamma: Pr[Hit_L] <= Q_L*gamma.
A node point of Ch contains, as one half, a digest on the chain below v; in G2 these are virtual
uniform lambda-bit values independent of D's view unless Hit_L already happened, so
Pr[Hit_N without Hit_L] <= Q_N * m * h_max / 2^lambda <= Q_N * N / 2^lambda.
Total: |G0 - G2| <= Pr_{G1}[Hit] + Delta(G1, G2) <= Q_L*gamma + 2 delta + (N^2 + N Q_N)/2^lambda.
(The factor 2 on delta is an artifact of bounding Hit in G2; I state the claim with constants absorbed:
read delta as 2 delta if being strict.)                                                        QED

Notes on the lemma.
- Adaptivity is handled by the identical-until-bad structure: up to the first hit, D's view is a
  function of data independent of the hidden rows given z.
- Leaves need not be independent, and need not have entropy given each other.
- Internal sibling nodes are handled directly (chain argument), not by revealing all leaf digests.
  If instead ALL leaf digests are given to D (Zook Lemma B.2 style, zook.txt:5191-5202), the condition
  becomes per leaf and gamma <= n * 2^-k, a 17.6-bit instead of a 9.5-bit union loss for Recovery.
- With position-bound leaves H_L(t, j, X_j) (Zook hashes H(x, f(x))): gamma = 2^-k (a query names one
  position) and Eq cannot occur (delta = 0). Zook Lemma B.2 is then the special case "all leaves hid".
- gamma is usually much smaller than m * 2^-k: for affine rows it is 2^{-128 d} times the maximum
  number of designated cosets through one point, typically 1.

## 4. Lemma S (salted baseline, for comparison)

Leaf digest H_L(s_j || X_j), s_j independent uniform lambda-bit salts, salts of opened leaves revealed.
For ANY joint distribution of (z, X) (no entropy condition, no beta, no delta):
|Real_s - Ideal_s| <= Q_L * m * 2^-lambda + eps_hash + N^2/2^lambda.
Proof: same games with designated leaf = any leaf under v and Hit_L = "D queries a point whose first
lambda bits equal the salt of a designated leaf"; salts are uniform and independent of everything in
the ideal view. Equalities need a salt collision. (W375Salted.saltedBound, n(n-1+q)/2^256, is the
all-leaf-digests version of this.) With PRG-derived salts add eps_prg.
This is the precise sense in which salts "decouple" leaf hiding from the mask argument: Lemma S has
no hypothesis on the rows; Lemma 1 has Condition X.

BCS itself (Lemma 3.4, Theorem 7.1) gets a statistical bound n * 2^{-lambda/4+2} against
query-unbounded distinguishers with 2*lambda-bit salts; neither salted Hinoki (lambda-bit PRG salts)
nor any unsalted variant can meet that notion, see 7.3.

## 5. Theorem A (Fiat-Shamir compile, single proof)

Hypotheses: Assumption FS; Condition X with parameters (beta, gamma, delta, k0); a simulator S_int(x)
whose output z~ satisfies: z~ is eps_int-indistinguishable from the z-marginal of D_int(x, w), for
every (x, w) (statistically, or against the class of distinguishers considered plus the cost of the
patch below).

Simulator S_u(x):
 1. z~ <- S_int(x).
 2. Patch(z~): for every tree, hash the opened rows with H_L; for v in Cov: if class = pub hash
    rec(z~, v) honestly, else g_v <- uniform; compute Path digests and roots with H_N.
 3. Program H_T: at the actual transcript prefixes (now containing the roots of step 2) set the
    challenge-derivation answers to those recorded in z~. For grinding, the points for nonces below
    the recorded first-valid nonce are programmed (lazily) to uniform values conditioned on being
    invalid. Abort if a point is already defined.
 4. Output the proof (z~ parts, roots, sibling digests g_v).
S_u programs only H_T (as the BCS simulator), never H_L or H_N. Its cost is the prover's tree cost.

Theorem A. For every (x, w) (possibly chosen by D after queries) and every D with Q_L, Q_N, Q_T
queries in total (before and after receiving the proof),
  |Pr[D^H(x, w, pi_real) = 1] - Pr[D^{H[S_u]}(x, w, pi_sim) = 1]|
     <= eps_int + 2 (Q_L*gamma + beta + delta + eps_hash') ,
  eps_hash' := Q_L*2^-k0 + (N^2 + 2 N Q_N + 2 tau Q_T) / 2^lambda.

Proof. Games (lazy oracles; D's queries before the proof are "pre-queries").
H0: real unsalted proof.
H1: FS resampling. The prover's challenge-derivation answers come from a fresh private G and are
    written into H_T at the queried points. Identical to H0 unless a point was already defined, i.e. a
    pre-query to H_T embeds rt_1 (FS-iii). rt_1 is the oracle value at the top point of tree 1. That
    point is undefined before the proof unless all of tree 1 was pre-hashed, in particular
    X_{1,j0} is among the pre-queries (<= Q_L*2^-k0 by (X1) and (FS-i): tree-1 rows are independent of
    the oracles), or D guessed a fresh digest (<= 2 N Q_N/2^lambda). If undefined, rt_1 is uniform and
    independent of the pre-queries: <= Q_T/2^lambda. In H1, (z, X) is distributed exactly as
    D_int(x, w) and is independent of H_L, H_N and of D's pre-queries.
H2: apply Lemma 1 (games G1, G2 inside H1, with D's pre-queries counted in Q_L, Q_N; the roots change,
    and the H_T points are re-derived from the new roots with the same G answers; new points are fresh
    except with probability tau Q_T/2^lambda). Cost: beta + Q_L*gamma + 2 delta + eps_hash.
    H2 is exactly: (z, X) <- D_int(x, w); output Patch(z) with H_T programmed as in step 3.
H3: replace the z of D_int(x, w) by S_int(x). H2 and H3 apply the same efficient randomised map
    (Patch + programming, plus running D) to z: cost eps_int.  H3 = simulated experiment.
The factor 2 in the statement covers the strict constants of Lemma 1 and the abort in step 3. QED

What Theorem A says and does not say.
- The ONLY protocol-specific inputs are eps_int (ZK of the clear view, with uniform challenges) and
  Condition X. Salted Hinoki needs exactly the same eps_int (replace Lemma 1 by Lemma S). So:
  unsalted ZK error - salted ZK error <= 2(Q_L*gamma + beta + delta) - Q_L*m*2^-256 (+ tiny terms),
  for the natural proofs of both.
- Fiat-Shamir creates no circularity: the condition is about D_int (clear view with uniform
  challenges), never about "the view including hashes". Query positions are part of z, so the
  condition is automatically about the actual opened set.
- Grinding and position resampling are part of the challenge derivation and are simulated by
  programming; first-valid nonces are geometric and independent of the witness.

## 6. Theorem C (salted protocol ZK  =>  unsalted protocol ZK)

Hypothesis: the SALTED non-interactive protocol Pi_s (uniform independent lambda-bit salts) is ZK in
the programmable ROM with simulator S: for D_s with Q queries, |Real_s - S| <= eps_s(Q).
Plus Assumption FS and Condition X.

Transform T (an efficient oracle procedure): given a salted proof pi_s and oracle O: read its clear
view z (challenges, nonces, positions, clear messages, opened rows; drop roots, siblings, salts); run
Patch(z) with O's H_L, H_N (unsalted leaves are different oracle inputs: different length and/or
personalisation); return the unsalted proof and O with H_T overridden at the unsalted transcript
prefixes as in step 3 of S_u.
Simulator S'_u := T(S(x)).

Theorem C. |Real_u - S'_u| <= eps_s(Q + N) + eps_saltMerkle + eps_unsalted + eps_residue, where
  eps_saltMerkle <= Q_L*m*2^-lambda + (2N^2 + 2NQ_N)/2^lambda           (Lemma S, inside FS)
  eps_unsalted   <= 2 (Q_L*gamma + beta + delta + eps_hash')              (Theorem A, games H0-H2)
  eps_residue    <= (Q_T + Q_N + Q_L) * tau * 2^-lambda * 2.

Proof. Let I_u be game H2 of Theorem A (honest D_int view, unsalted patch, programmed H_T), and I_s
its salted analogue (honest D_int view, salted patch: opened leaves get fresh salts, sibling digests
uniform, H_T programmed at the salted prefixes).
 Real_u ~ I_u            : Theorem A, H0-H2 (eps_unsalted).
 I_u ~ T(I_s)            : T(I_s) has the same z ~ D_int, a fresh unsalted patch and the same
                           programmed answers at the unsalted prefixes. The only difference from I_u
                           is the residue: O still answers consistently at the SALTED prefixes. Those
                           contain the salted root, which T discarded and which is a hash output
                           depending on fresh salts / uniform siblings never shown to D. D sees a
                           difference only by querying a string embedding it, or by recomputing it,
                           which requires an unrevealed lambda-bit value: eps_residue.
 T(I_s) ~ T(Real_s)      : Lemma S inside the FS argument (the salted analogue of H0-H2), with a
                           distinguisher that applies T and emulates the override: eps_saltMerkle.
 T(Real_s) ~ T(S) = S'_u : D_s := "apply T, answer D_u's oracle queries through the override, output
                           D_u's bit" distinguishes Real_s from S with Q + (patch cost <= N) queries:
                           eps_s(Q + N).                                                         QED

So the reduction asked for holds in the form:
  ZK_unsalted(Q) <= ZK_salted(Q + N) + 2(Q_L*gamma + beta + delta) + O((Q m + N^2 + N Q)/2^256)
with S' = S followed by "strip salts and digests, re-commit the opened rows with uniform (or, for pub
nodes, recomputed) siblings, re-program Fiat-Shamir". The extra hypothesis is exactly Condition X; it
is NOT implied by salted ZK (Lemma S needs nothing about rows), and by Proposition N it is essentially
necessary.

## 7. Limits

### 7.1 Proposition N (the middle case is an attack, not a proof artefact)
Suppose that for some (x, w), with probability p over the real proof, some LEAF-level sibling j (the
unopened neighbour of an opened row) satisfies X_j = g(z, w) for a known function g. D (who knows w)
queries H_L(g(z, w)) and compares with the sibling digest in the proof: it accepts with probability
>= p on real proofs. On a simulated proof it accepts only if the simulator's digest equals
H_L(g(z~, w)); for a simulator making Q_S oracle queries this happens with probability at most
Pr[S queried H_L at g(z~, w)] + 2^-lambda. The simulator does not know w, so if g(z, .) is not
constant on the witnesses of x (it is not view-computable), this is at most the probability of
guessing g(z~, w) in Q_S tries. Hence advantage >= p - Pr[S guesses g(z~, w)] - 2^-lambda with ONE
query. For an internal sibling node the same holds when every leaf under it is determined by (z, w).
Operationally: the revealed digest is an offline test predicate for witness-dependent data (dictionary
attack on low-entropy parts of the witness). With salts the same leaf is harmless.

### 7.2 Tightness of Q*gamma
If a designated coset has exactly 2^k points and D knows (z, w), each H_L query tests one point; after
Q queries D has confirmed the row with probability ~ Q*gamma, and real/simulated then differ (the
simulated uniform digest matches nothing). So the Q*m*2^-128-type term is the true order of the
distinguishing advantage when some sibling node has d = 1, up to the multiplicity in gamma. This is a
ZK-distinguishing statement (D already knows w); it is not by itself a witness-recovery attack.

### 7.3 No query-unbounded (BCS-statistical) statement
Unsalted digests are deterministic functions of rows, rows are functions of (w, pads), the pads have
at most 2048*128 bits (256 bits after the PRG). A query-unbounded D that knows w enumerates the pads
consistent with z and checks the digests: real proofs pass, simulated ones (uniform siblings) fail
with overwhelming probability. Only Q-bounded statements are possible. The same is true for salted
Hinoki (256-bit salts from a 256-bit seed), which is why Lemma S, not BCS Lemma 3.4, is the baseline.

### 7.4 Computational entropy
Pads are a keyed-BLAKE2Xs expansion of one 256-bit seed. All min-entropy statements are for the
idealised protocol with uniform pads; add eps_prg (in the ROM for the XOF: <= Q_X/2^256, plus the
cost of Patch for the reduction) to every bound. Device mode with a stuck RNG (lowmem/mod.rs:142-160)
makes pads, hence all rows and digests, deterministic in the witness; nothing here applies then (with
salts the salts are deterministic too, so salted is equally broken in that mode).

## 8. Theorem M (many proofs)

T proofs, statements and witnesses chosen adaptively by D (the same witness allowed), prover coins
fresh and independent per proof, D interleaves Q oracle queries. Run the proof of Theorem A for all
proofs simultaneously (union of all cover nodes; Condition X holds for proof i given all other proofs
because its coins are independent of them). Result:
  eps_T <= T*eps_int + 2 ( Q_L * T * gamma + T*beta + delta_T + eps_hash'(T) ),
  delta_T <= T*delta + (T m)(2 T max|I|) 2^-k2      (equal visible digests across proofs),
  eps_hash'(T): N replaced by T*N, tau by T*tau.
The leaf hash binds neither position nor proof, so ONE query is tested against the designated leaves
of all T proofs: this is the factor T in Q_L*T*gamma (salted: Q_L*T*m*2^-256).
This is a sketch-level extension: I did not rewrite the hybrids with T proofs; the delicate point
(rows of one real proof that are interior, non-visible evaluations of the shared oracle for another
proof) is handled by doing all proofs in one game rather than a proof-by-proof hybrid, as in Lemma 1
where only visible nodes enter Eq.

## 9. Numbers for Hinoki Recovery (conditional on Condition X, which is NOT established here)

m <= 746, max|I| = 37, N ~ 2^18.6, lambda = 256, F = GF(2^128), so k in {128, 256, ...}.

| Quantity | salted | unsalted, d_min = 1 (k = 128) | unsalted, d_min >= 2 | unsalted + (level, position) in leaf hash, d_min = 1 |
|---|---|---|---|---|
| per-query hit term | Q*746*2^-256 ~ Q*2^-246.5 | Q*746*2^-128 ~ Q*2^-118.5 (crude; Q*gamma, possibly ~Q*2^-128) | Q*2^-246.5 | Q*2^-128 |
| equality term (one proof) | ~N^2/2^256 | <= 2^{15.8-128} ~ 2^-112 if pair-rank >= 1 | <= 2^-240 | 0 |
| T proofs, hit | Q*T*2^-246.5 | Q*T*2^-118.5 | Q*T*2^-246.5 | Q*T*2^-128 (Q*2^-128 with a per-proof tag) |
| T proofs, equality | negligible | ~T^2*2^-112 (T = 2^20: 2^-72) | ~T^2*2^-240 | 0 |
| hypothesis on rows | none | Condition X, beta unknown | Condition X with d >= 2 | Condition X |

All columns additionally carry eps_int (clear-view ZK with the compact mask), open per
docs/protocol.md section 10.

Consequences.
- If only d = 1 can be shown for the leaf-level sibling rows, removing salts turns a 2^-246-per-query
  term into a ~2^-118.5-per-query term (2^-128 with position binding), i.e. the Merkle layer drops
  from "256-bit" to "128-bit minus log(m T)" ZK. Whether that is acceptable is a parameter decision,
  not a proof question.
- The level-1 leaf-level siblings are the tightest instances: 8-word rows, one combination fixed by
  the public final message, no fresh randomness in that oracle (beep/mod.rs:910).
- What must be proved or computed to instantiate the theorem, per profile: for D_int-random
  (mixer seed, challenges, positions), (1) every sibling node of both multiproofs contains a row with
  pad-rank d >= 1 beyond the span of the 1,136 view functionals, or is entirely in the view's row
  space over the full message space; (2) pair-rank >= 1 for the O(m * 2 max|I|) relevant pairs;
  (3) a bound beta on the failure probability. Only <= 746 nodes per transcript need checking, and
  the 37 + 28 leaf-level siblings row(p^1) are the critical ones, since
  row(p) + row(p^1) = sum_k B_{2k}(alpha_p) message[lanes(2k+1) + lane] ties each to an opened row.

Protocol tweaks that improve the bound (suggestions, not validated against the SIMD hashing code):
- bind (level, position) into the leaf hash: removes the factor m, the equality term, and the need
  for (Xc). BLAKE2s has an 8-byte salt parameter and node-offset field in its parameter block, so this
  may cost no extra compression (level-0 rows are exactly 4 blocks; any extra payload byte costs a
  fifth compression and most of the speed gain).
- bind a public per-proof tag (e.g. the mixer seed) the same way: removes the factor T.
- keep salts on leaf-level siblings only is NOT possible (positions are chosen after commitment);
  keeping salts on the level-1 tree only is possible and removes the tightest instances.

## 10. What is and is not established

Established (paper proof, this note): Lemma 1, Lemma S (sketch, standard), Theorem A, Theorem C,
Proposition N, the bounds above, in the idealised model of section 1.
Sketch only: Theorem M.
Not established: Condition X for Hinoki (any profile); eps_int; the exact gamma (only gamma <= m 2^-k);
that the classification pub/hid is cheap to compute (not needed if class == hid and failures go to
beta); independence of the three BLAKE2s personalisations as random oracles; Assumption FS beyond the
transcript code cited at the top.
Constants: factors of 2 in Theorem A/C are not optimised and the eps_hash bookkeeping is generous
rather than tight; none of it matters at 2^-200 scale.
