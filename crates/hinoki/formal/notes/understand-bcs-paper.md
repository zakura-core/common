# BCS (Ben-Sasson, Chiesa, Spooner, "Interactive Oracle Proofs") and what it says about dropping Merkle salts

Source: `/tmp/claude-0/s/819529963963/scratchpad/papers/bcs.txt` (line numbers `bcs.txt:N` below).
Repo: `/home/user/common/crates/hinoki`.

Status legend: **[paper]** = read directly in BCS; **[code/doc]** = read directly in the repo;
**[derived]** = my own reasoning, not proved in any source and not machine-checked;
**[estimate]** = rough arithmetic from doc parameters, not verified against code.

---

## 1. What BCS actually constructs and proves

### 1.1 Objects [paper]

- Random oracle `rho <- U(lambda)`, outputs `lambda` bits; split as `rho1(x) = rho(0||x)` (verifier
  randomness) and `rho2(x) = rho(1||x)` (Merkle trees and root chaining). `bcs.txt:1191-1193`.
- Transformation `T` (Section 6, `bcs.txt:1184-1224`). Prover:
  1. `sigma_0 := rho2(x)`.
  2. For `i = 1..k`: `m_i := rho1(x || sigma_{i-1})`; get IOP prover message `f_i`;
     `rt_i := MERKLE.GetRoot^{rho2}(f_i)`; `sigma_i := rho2(rt_i || sigma_{i-1})`.
  3. Query randomness `r := rho1(x || sigma_k)`.
  4. Run the IOP verifier, produce an authentication path per query.
  5. `pi := ((rt_1..rt_k), (ap_1..ap_q), sigma_k)`.
- IOP oracles are bit strings; a query reads **one bit** `f_y[x]` (`bcs.txt:1202-1203`). So a BCS
  leaf value `v_i` is a single bit.

### 1.2 The salted ("private") Merkle tree, Section 3.2 [paper]

`bcs.txt:731-740`:

> "the i-th leaf is not v_i but, instead, is a hiding commitment to v_i. In our case, we will store
> the value rho(v_i || r_i) in the i-th leaf, where r_i in {0,1}^{2 lambda} is drawn uniformly at random"

- Salt length is **2 lambda** bits, twice the hash output length. An authentication path for `v_i`
  additionally includes `r_i`.
- Why (stated motivation, `bcs.txt:483-486`): "the authentication path for a leaf in the Merkle tree
  reveals the sibling leaf, so one must ensure that the sibling leaf does not leak information about
  other values; this follows by letting leaves be commitments to the underlying values."
- What goes wrong unsalted in BCS's own setting: leaf values are bits, so a sibling leaf hash
  `rho(v_j)` reveals `v_j` with one oracle query. The salt is the *only* source of entropy in a
  BCS leaf. This is the degenerate extreme of the "leaf is a deterministic function of (view,
  witness)" hazard. [derived, immediate]

### 1.3 Definition 3.3 / Lemma 3.4: Merkle privacy [paper]

Definition 3.3 (`bcs.txt:743-763`): simulator `S_MERKLE^{rho}(n, (i, v_i)_{i in I})` outputs
`(rt, (ap_i)_{i in I})` that is `z(n,lambda)`-close to the real root and paths, for **every list v
and unbounded distinguisher D**, where D has oracle access to rho and picks `I <- D^rho`.
`bcs.txt:764-765`: "We make no assumption on the power of the distinguisher D ... D may query the
random oracle rho at every input".

Lemma 3.4 (`bcs.txt:770`): `z(n, lambda) = n * 2^{-lambda/4 + 2}`.

Proof structure (`bcs.txt:772-819`):
- Hybrids `W_0 = T'_v` (truncated tree) ... `W_l`. `W_1`: replace every unopened leaf `j notin I`
  by an independent uniform lambda-bit string, mark it, recompute above. `W_{i+1}`: pick a node with
  both children marked, replace by uniform, mark, recompute above.
- **Fact 1** (`bcs.txt:787-792`): for all but a `2^{-lambda}` fraction of rho, `rho(r)` for uniform
  `r in {0,1}^{2 lambda}` is `2^{-lambda/4}`-close to uniform on `{0,1}^lambda` (Chernoff + union
  bound). **This is exactly where the salt length enters**: the 2 lambda bits of salt entropy make
  the leaf hash statistically uniform *for a fixed, fully known oracle*. That is what buys
  security against a distinguisher that queries rho everywhere.
- Fact 2: independence => `n * delta` (hybrid over leaves). Independence of the leaves comes from
  the independence of the salts `r_i`, regardless of how correlated the `v_i` are.
- Internal nodes: `rho(a || b)` with `a, b` already replaced by uniform lambda-bit strings is again
  `rho` on a uniform 2 lambda-bit input, so Fact 1 applies again. Total `<= 2n` steps.
- Simulator (`bcs.txt:809-814`): set unopened values to 0, compute paths honestly but "whenever we
  require the value of a node which is marked in W_l, use a random string". So sibling hashes that
  cover only unopened leaves are **fresh uniform strings**; no oracle programming is used in the
  Merkle part.

### 1.4 ZK notion and theorem [paper]

- NIROP ZK definition (`bcs.txt:619-628`): `z`-statistical ZK in the **explicitly-programmable
  random oracle (EPRO)** model: simulator outputs `(pi, mu)`; **unbounded** distinguisher gets
  `rho[mu]`. No bound on the distinguisher's number of oracle queries appears in the ZK bound.
  (The query bound `m` / round bound `b` in BCS belongs to *soundness*: `s' = s_sr(x,m) + 3(m^2+1)2^{-lambda}`,
  `bcs.txt:1275`; it does not appear in ZK.)
- NPRO ZK is impossible for nontrivial languages (Remark 2.2 `bcs.txt:629-640`, Appendix C).
- IOP requirement: `z`-statistical **honest-verifier** ZK: a PPT `S(x)` whose output is `z(x)`-close
  to `View(V) = (a_1..a_q, r_V)`, i.e. the query answers and verifier randomness (`bcs.txt:882-884`,
  view defined at `bcs.txt:843-844`). No separate "query bound b" parameter: the IOP verifier's own
  `q` queries are the bound. Result is malicious-verifier NIZK because Fiat-Shamir removes the
  verifier (`bcs.txt:334`).
- Theorem 7.1 / Lemma 7.5 (`bcs.txt:1288-1290`, `1542-1543`):
  `z'(x, lambda) = z(x) + p(x) * 2^{-lambda/4 + 2}`, `p(x)` = total proof length in bits = total
  number of leaves over all trees.
- Simulator (`bcs.txt:1549-1559`): (2) `(a_1..a_q, r_V) := S(x)`; (3) run V to get query locations;
  (4) per round: `(rt_i, paths) := S_MERKLE(l_i, opened answers)`, `sigma_i := rho2(rt_i || sigma_{i-1})`,
  program `mu1(x || sigma_{i-1}) := m_i`; (5) output.
- Proof (`bcs.txt:1561-1585`): hybrid simulator `S'` knows `w`, runs the real IOP with random `r_V`
  but still uses `S_MERKLE`. Real vs `S'`: `p(x) 2^{-lambda/4+2}` by Lemma 3.4, and `rho[mu']` is
  identically distributed to `rho`. `S'` vs `S`: `z` by IOP HVZK.

**Key structural point.** BCS factorises ZK as (IOP view is simulatable) + (everything else in the
proof, i.e. roots and sibling hashes, is independent uniform noise). The salt is what makes the
second factor hold *with no condition whatsoever on the IOP oracle contents*. Removing the salt
removes that unconditional factorisation; the unopened oracle contents themselves must then
supply the entropy.

---

## 2. Hinoki versus the BCS template [code/doc]

- Leaf: `BLAKE2s-256(personal "HinokiA1"; salt(32 bytes) || row)`, row = `lanes` field elements of
  16 bytes each. `src/pcs/commitment.rs:607-611` (`hash_salted_leaf`), `:613-622` (`hash_row`),
  `:452` (personalisation), docs `piop.md:495-500`.
- Salt is 32 bytes = lambda, **not** BCS's 2 lambda (`type Seed = [u8; OUTBYTES]`,
  `commitment.rs:62`). Salts are expanded from one per-commitment secret seed
  (`piop.md:129`, `commitment.rs:148-151`, `:759-773`), so they are PRG outputs, not independent
  uniform strings.
- Both the initial and the intermediate BEEP commitment are salted: `beep/mod.rs:432-434`
  (`commit` -> `commit_salted`), used at `beep/mod.rs:910` for the folded message. Opened-row salts
  are sent in the proof: `beep/mod.rs:953-955`.
- No position/index is hashed into the leaf (payload is salt then row, `piop.md:498-500`). In the
  salted scheme the salt separates leaves; unsalted, equal rows give equal leaf hashes.
- Parameters (`docs/protocol.md:288-300`): initial message 32,768 words, rate 1/64, 2,097,152
  codeword symbols, 37 row queries, "A first-level query carries 16 words"; after first 16x fold:
  2,048 words, rate 1/256, 524,288 symbols, 28 queries, "Each final-level query transmits seven
  words" (one of 8 lanes reconstructed); final message 256 words. Field elements are 128 bits.
  [derived from these] level-0 tree: 131,072 rows of 16 words (2,048 bits); level-1 tree: 65,536
  rows of 8 words (1,024 bits).
- Compact mask: 2,048 random pad words in the 32,768-word domain (`docs/protocol.md:349`,
  `piop.md:522-529`).
- `docs/protocol.md:356-363`: "Hinoki's masks require a joint hiding argument for the sampled rows,
  DEEP evaluations, final message, and earlier transcript ... Zero knowledge for the Recovery
  circuit with the compact mask remains open." So the IOP-level HVZK hypothesis of BCS Lemma 7.5 is
  itself unproved for Hinoki, with or without salts.

Consequences already visible [derived]:

1. Hinoki **with** salts does not meet the hypotheses of BCS Lemma 3.4 either: the salt is lambda
   bits, not 2 lambda, and pseudo-random. With a lambda-bit salt, `rho(v || r)` is not
   statistically uniform for a fixed known oracle (the image of `r -> rho(v||r)` covers only about
   a `1 - 1/e` fraction of the range), so a query-unbounded distinguisher gets a nonzero
   statistical signal. Salted Hinoki is therefore naturally a **query-bounded** ZK statement
   (error about `Q * n / 2^256` plus PRG distinguishing), not BCS's query-unbounded statistical ZK.
   Moving to a query-bounded notion for the unsalted variant is thus not a change of notion
   relative to what the salted implementation can actually claim.
2. The leaf values in Hinoki are 2,048-bit / 1,024-bit rows, not bits, so the BCS degenerate attack
   does not apply directly. Whether rows carry enough *conditional* entropy is the whole question.

---

## 3. What generalisation lets one drop the salt

### 3.1 Linear-algebra framing [derived]

Let `F = GF(2^128)`. Let `w` be the witness-dependent part of the message, `u in F^P` the pad
vector (`P = 2048`), uniform. The masked message is `m = A(w) + M u` (M the public mixer map,
including pads stored at their anchors). Everything the prover reveals in the clear at BEEP level
is, for fixed public challenges `c`, an `F`-affine function of `m` (opened rows, DEEP and binding
evaluations, fold/sumcheck messages, final message). Call the stacked functional `V_c`. This
linearity claim must be checked against the code by whoever does the rank analysis; the masked
sumchecks outside BEEP have their own pads and enter `V_c` only through the committed pad words.

For an unopened row `j` at a level, the row is `R_j(m)` (16 or 8 functionals). Conditioned on the
clear disclosures `V_c(m) = y` and on `w`, `u` is uniform on an affine subspace
`U_y = {u : V_c M u = y - V_c A(w)}`, so `R_j(m)` is **uniform on an affine space of F-dimension**

    d_j(c) := rank( [V_c M ; R_j M] ) - rank( V_c M ).

Hence a clean trichotomy, with nothing in between because everything is `F`-linear:

- **(H) hidden**: `d_j >= 1`. Min-entropy of the row given (clear view, w) is exactly `128 d_j`
  bits. It depends only on public data (mixer seed, challenges, query positions), not on values.
- **(S) simulatable**: `R_j` lies in the row space of `V_c` *as functionals on the whole message
  space*. Then the row is a public function of the clear view; the simulator computes the leaf
  hash itself.
- **(B) bad**: `d_j = 0` but `R_j` is not in the row space of `V_c` on message space. Then
  `row_j = g(view) + B w` with `B w` not determined by the view. A distinguisher knowing a
  candidate `w` recomputes the row, hashes it and compares against a revealed sibling hash or
  recomputes a revealed internal node. This is a real witness-guess test: ZK fails.

Unsalted ZK needs "no row in case (B)" (at least no (B) row that influences any revealed hash,
and since the root is revealed and binds every leaf, that means no (B) row at all, unless every
path from it to a revealed node passes through a node that also has an (H) leaf below it; see
3.3).

### 3.2 Candidate lemma (query-bounded, replaces BCS Lemma 3.4) [derived, not proved formally]

**Setting.** Random oracle `rho_leaf` with lambda-bit output for leaves (domain-separated from the
node oracle `rho_node` and from Fiat-Shamir). Rows `X = (X_1..X_n)` jointly distributed with side
information `Z` (the clear, non-hash part of the view together with the witness). `I` = opened
set, determined by Fiat-Shamir. Assume for every `j notin I`, either

- (S) `X_j = g_j(Z_pub)` for a public function of the witness-independent part of `Z`, or
- (H) `E_Z[ max_x Pr[X_j = x | Z] ] <= eps_j`.

Let `eps := sum_{j notin I, j in (H)} eps_j`, and let `delta_eq` bound the probability that two
(H) rows are equal to each other or that an (H) row equals an (S)/opened row
(`<= n^2 max eps_j` in the linear setting, since `X_i - X_j` is also uniform on an affine space;
this needs `d(R_i - R_j) >= 1`, a condition on pairs).

**Claim.** For any distinguisher making at most `Q` queries to `rho_leaf`,
the real `(Z, rt, siblings)` is within

    Q * eps / (1 - Q * max_j eps_j)  +  delta_eq  +  (node-collision terms ~ (Q + n)^2 / 2^lambda)

of the experiment in which each (H) leaf hash is replaced by an independent uniform lambda-bit
string, (S) leaf hashes are computed honestly, and the tree above is recomputed honestly.

Proof idea: identical-until-bad. Bad = D queries `rho_leaf` at `X_j` for some (H) `j`. Until Bad,
the oracle values at the (H) rows are lazily sampled and independent of D's view; each failed
query only removes one point from each row's conditional support, giving the `1/(1 - Q eps)`
correction. The simulator then samples `n` (or lazily only the needed) uniform leaf hashes; the
remaining step "internal sibling covering only (H) leaves is uniform" costs only the probability
of D guessing a uniform lambda-bit child (`Q / 2^lambda` per node), as in BCS's `W_i` hybrids but
query-bounded instead of via Fact 1.

In the Hinoki linear setting `eps_j = 2^{-128 d_j}`, so the Merkle term is

    Q * sum_{j unopened} 2^{-128 d_j(c)}   (summed over both trees),

i.e. about `Q * 2^17 * 2^{-128} = Q * 2^{-111}` if some rows have only `d_j = 1`, and negligible
(`Q * 2^{-239}`) if all `d_j >= 2`. Compare salted: about `Q * n * 2^{-256}`. **The quantitative
regression is concentrated in rows with d_j = 1.** [estimate]

**Conditional theorem shape.** If (i) the clear part of the Hinoki view is simulatable (the open
"joint hiding" statement of `protocol.md:356-363`; equivalently in this framing
`rank(V_c M) = rank(V_c)` on the relevant quotient, with a bad-challenge probability), and (ii)
with probability `>= 1 - beta` over mixer seed and challenges every unopened row at both levels
is (H) or (S), then unsalted Hinoki is ZK against `Q`-query distinguishers in the EPRO model with
error `z_salted-IOP + beta + Q * sum_j 2^{-128 d_j} + delta_eq + O((Q+n)^2 / 2^256)`.
Condition (ii) is a finite rank condition over `F` and is machine-checkable per (seed,
challenges); a Lean statement would be the abstract lemma above over a finite field plus an
abstract random-oracle game. Proving (ii) for all but a `beta` fraction of challenges is the hard
part and is NOT implied by (i): (i) concerns the disclosed functionals only, (ii) concerns every
undisclosed row functional restricted to the 2,048-dimensional pad image.

### 3.3 Why BCS-style *statistical* (query-unbounded) ZK cannot carry over [derived + estimate]

- Single sibling leaf: fine statistically if `128 d_j >> 256` (leftover hash lemma over the
  choice of rho gives distance about `2^{(256 - 128 d_j)/2 - 1}`); useless for `d_j <= 2`.
- Jointly: all hidden rows are functions of at most 2,048 pad words = 262,144 bits, minus what the
  clear view fixes. The proof reveals on the order of 37 * (17 - ~5) + 28 * (16 - ~5) ~ 750
  sibling hashes of 256 bits (~190k bits, upper bound 37*17 + 28*16 = 1,077 hashes = 276k bits),
  while the clear disclosures already consume roughly 37*16 + 256 + 28*7 ~ 1,050 pad dimensions
  plus DEEP/binding/fold values, leaving on the order of 1,000 words = 128k bits. So the revealed
  hashes carry more bits than the residual pad entropy. A query-unbounded distinguisher that knows
  `w` can test consistency of the hash vector with *some* pad assignment; a simulator that does
  not know `w` cannot hit the `w`-consistent set. With BCS salts the leaves have `2 lambda` fresh
  bits each, so this counting obstruction never arises.
  These counts are rough; they were not checked against the code's multiproof sibling counts.
- Conclusion: the unsalted claim can only be **computational in the number of RO queries**
  (statistical against Q-bounded, computationally unbounded distinguishers). That is the same
  flavour as BEEP/hash-based practice and, per section 2, as salted Hinoki in practice, but it is
  strictly weaker than the BCS theorem as stated.

---

## 4. Pitfalls checklist

1. **Leaves determined by (view, witness) but not by view (case B).** Fatal; a single such row
   anywhere under the root gives a witness-guess test if its hash, or a node all of whose other
   descendants are known/guessable, is recomputable. Because rows are F-linear in pads, "low but
   nonzero entropy" does not exist: `d_j in {0,1,2,...}` and each unit is 128 bits.
2. **Conditioning on the view is circular** if the view includes hashes of the hidden rows. State
   the entropy condition relative to the clear (non-hash) part plus the witness, and handle hashes
   with the identical-until-bad game. Do not write "min-entropy given the entire view".
3. **Adaptive RO queries.** Fine with the game argument; bound uses average guessing probability
   and the `1/(1 - Q eps)` correction. Guessing probability must be averaged over the view, which in
   the linear case is view-independent given challenges.
4. **Union over rows.** One query string can match any of `n` hidden rows because the leaf hash
   has no position input: cost `sum_j eps_j`, about a 17-bit loss at `d_j = 1`. Adding the row
   index to the leaf hash would not remove this (a guess for row j still costs one query) but
   would remove cross-row and cross-proof equality leakage (item 6).
5. **Correlated leaves.** BCS uses independence of salts (Fact 2). Unsalted rows are strongly
   correlated (codeword of a <= 2,048-dimensional affine family). The Q-bounded game does not need
   independence, only per-row unpredictability, but the simulator replaces hashes by independent
   uniforms, which is only valid while D has not hit any preimage. Joint statistical uniformity is
   false (3.3).
6. **Equal rows => equal hashes.** Unsalted hashing is deterministic: equality patterns among
   revealed sibling leaf hashes, and across different proofs, are visible. Needs pairwise
   `d(R_i - R_j) >= 1` within a tree, fresh pads per proof, and no pad derivation from the witness
   alone (a deterministic prover would make whole trees repeat across proofs of the same witness;
   harmless only if the whole proof repeats).
7. **Auth-path siblings are internal nodes.** A revealed internal node `rho_node(l || r)` hides its
   subtree only if at least one child is unpredictable. A subtree consisting entirely of (S) rows is
   fine (simulator computes it). A subtree mixing (B) rows is not. With multiproofs most siblings
   are internal nodes over large subtrees, so the binding constraint is on leaf-level siblings and
   small subtrees adjacent to opened rows.
8. **Root and Fiat-Shamir.** The root is in the transcript and all later challenges, query
   positions and grinding nonces are RO outputs on data that includes it. In the ROM these are
   independent of the hidden rows until Bad occurs, so no extra leakage; but the proof-of-work
   nonce search and the "resample until distinct positions" rule (`piop.md:491-493`) must be
   reproduced by the simulator, which programs the FS oracle (EPRO), as in BCS step 4(c).
   Selective opening: query positions are chosen after the root, so the condition must hold for
   the *actual* opened set, i.e. with high probability over positions, not for a fixed set.
9. **Multiple proofs for the same witness.** Each proof gives `Q`-query attackers `n` more targets:
   error scales to `Q * T * sum_j 2^{-128 d_j}` over `T` proofs. Salts make proofs independent for
   free; unsalted independence rests entirely on fresh pads.
10. **Two levels share pads.** The level-1 message is a fold of the level-0 message, so its rows
    are functions of the same 2,048 pads; level-1 clear disclosures (28 rows, final 256 words)
    reduce `d_j` for level-0 rows and vice versa. `V_c` must stack both levels. Level 1 is the
    tighter one: its message is only 2,048 words, of which 256 (final message) plus about 196
    (opened rows) plus DEEP values are disclosed.
11. **Heuristic gap.** BLAKE2s with personalisation is modelled as independent ROs for leaf, node
    and transcript. Removing the salt shortens the leaf payload to the row alone (256 bytes at level 0,
    128 bytes at level 1, derived from 16 and 8 lanes of 16 bytes);
    keep the leaf/node domain separation (`HinokiA1` vs `HinokiN1`, `commitment.rs:451-452`).
12. **What the witness distribution is.** The lemma conditions on `w`, so low-entropy witnesses
    are covered; all entropy must come from pads. The owner's intuition "leaves have lots of
    intrinsic entropy" is true unconditionally (rows are 2,048 bits) but the relevant quantity is
    entropy conditional on `w` and the clear view, which is at most what 2,048 pad words minus
    disclosures can supply.

## 5. Bottom line for the research question

- BCS gives no support for dropping salts by itself: its Merkle privacy lemma derives *all* hiding
  from the 2 lambda-bit salt and is designed to hold for arbitrary (even constant) oracle contents
  against query-unbounded distinguishers.
- A salt-free analogue is available only as a query-bounded statement and only under an explicit
  per-row rank condition (every unopened row is (H) or (S), none (B), plus pairwise distinctness).
  Under that condition the extra error over the salted protocol is about
  `Q * sum_j 2^{-128 d_j}` with a possible ~17-bit union loss at `d_j = 1`.
- The condition is strictly additional to the still-open salted ZK condition. It is plausible
  generically (32,768-dimensional dual space, ~1,000 free pad dimensions, MDS-like row
  functionals) but "generic" is not a proof: the mixer image is a structured 2,048-dimensional
  subspace, and the condition has to hold for every one of 131,072 + 65,536 rows simultaneously.
  It should be verified computationally per seed/challenge sample and, ideally, proved with a
  bad-challenge bound.
