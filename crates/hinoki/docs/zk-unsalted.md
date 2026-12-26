# Zero knowledge of Hinoki without Merkle leaf salts

This document answers one question: does Hinoki stay zero knowledge if the
per-row Merkle leaf salts are removed, so that a leaf digest is $H(\text{row})$
instead of $`H(\text{salt} \,\|\, \text{row})`$?

It is a proof document. Every claim carries one of these status marks:

| Mark | Meaning |
| --- | --- |
| **LEAN** | Machine-checked in Lean 4 with Mathlib, in [`../formal/HinokiZK/`](../formal/HinokiZK). No `sorry`, no added axioms, no `native_decide`. The theorem is named. |
| **PAPER** | Proved in this document or in the notes under [`../formal/notes/`](../formal/notes). Not machine-checked. |
| **CITED** | A published result, used as stated in its source. |
| **READ** | A fact about the implementation, read from the source and cross-checked by at least one independent reader. Not machine-checked. |
| **COMPUTED** | Exact computation on sampled instances by the rank harness in [`../formal/experiments/rank/`](../formal/experiments/rank), with a named log. Evidence for the sampled instances only. |
| **HEURISTIC** | An estimate without proof. |
| **OPEN** | Neither proved nor refuted. |

The unsalted variant is not implemented. No source file was changed for this
analysis.

## 1. Summary and status

**The answer.** It is not proved that unsalted Hinoki is zero knowledge, for
any profile. What exists is a conditional theorem (Section 3), proved on paper
with one step machine-checked, with two hypotheses that remain open:

- **A4, clear-view zero knowledge.** The part of the proof that is not a hash
  must be simulatable. The salted protocol needs the same hypothesis, and
  [`protocol.md` §10](protocol.md#10-zero-knowledge) records it as open.
- **A5, the row condition.** With probability at most $\beta$ over the mixer
  seed, the challenges and the query positions, some unopened Merkle row is
  fixed by the clear view together with the witness data without being fixed
  by the clear view alone ("class B", Section 2.6), or the difference of two
  hidden rows of one tree is fixed by the clear view and the data (pair rank
  0, the pair clause of Section 2.7).
  No bound on $\beta$ is proved. The salted protocol does not need this
  hypothesis.

Under A4 and A5, in the random-oracle model and against a distinguisher that
makes a bounded number $Q$ of hash queries, the theorem gives

```math
\text{ZK error of unsalted Hinoki} \;\le\; \varepsilon_{\mathrm{int}} + \beta
 + (Q_L + n_S + |I|)\,\gamma + \delta + \varepsilon_{\mathrm{fs}} + \varepsilon_{\mathrm{prg}} .
```

Here $`\varepsilon_{\mathrm{int}}`$ is the error of A4, $\beta$ is the failure
probability of A5, and the remaining terms are hash terms. Section 7 evaluates
them for the Recovery parameters, using ranks that were computed on sampled
transcripts and are not proved.

**What removing the salts changes.** Salts make leaf hiding independent of the
row contents. Without them leaf hiding depends on the conditional distribution
of every unopened row given everything else the verifier sees. So removing the
salts replaces an unconditional step by hypothesis A5. Proposition N
(Section 3) shows that A5 cannot be dropped: a class-B row under a visible
sibling digest gives a one-hash test of a witness guess.

**What supports A5.** In 769 honestly generated openings with the Recovery
geometry, no class-B row occurred, and every unopened row kept at least 6 of
its 7 or 15 of its 16 free field dimensions (Section 5.4). The classifier
reports class B on instances built to contain it. This sample bounds the
probability of a transcript with a class-B row at 0.39% with 95% confidence
(the pair clause was checked on 21 transcripts only). It cannot
separate $2^{-10}$ from $2^{-100}$, and a zero-knowledge statement needs the
second kind of number.

**Status table.**

| Item | Status | Where |
| --- | --- | --- |
| Unsalted Hinoki is zero knowledge | **OPEN** | |
| Conditional theorem: A1–A5 imply the bound above | **PAPER**; the leaf-hiding hop for one fixed good public datum is **LEAN** | §3, §4 |
| Conditional law of a row given a linear view (L1) | **LEAN** | `Coset.lean` |
| Classes H / S / B are exhaustive and exclusive (L2) | **LEAN** | `Coset.lean` |
| "Queries + 1" criterion (L3), robustness (L4) | **LEAN** | `Coset.lean` |
| Unsalted leaf hiding in the random-oracle model (L5) | **LEAN** | `LeafHiding.lean` |
| Position-bound leaf hiding (Zook Lemma B.2) | **LEAN** | `PositionBound.lean` |
| Leaf-hiding hop on one fixed public datum that satisfies the row condition (data and clear view real in both experiments) | **LEAN** | `Main.lean` |
| Idealised protocol with dedicated coefficients: unsalted hiding, unconditional (single lane) | **LEAN** | `RandomPoly.lean`, `Main.lean` |
| Schwartz–Zippel bound for rank drops (abstract) | **LEAN** | `RankGeneric.lean` |
| Arithmetic of the Recovery bounds | **LEAN** | `Numbers.lean` |
| Averaging over transcripts (the $+\beta$ term), PRG hop, Fiat–Shamir hop, clear-view hop | **PAPER** | §4 |
| Hinoki fits the linear model (linearity, independence, transcript order) | **READ**, partly asserted by the harness | §2.1 |
| Ranks for the Recovery stand-in: pad-rank 1126, $d = 16$ and $d = 7$ (15 leaves in 8 transcripts with 15 or 6), no class B in 769 openings | **COMPUTED** | §5.4 |
| Reduction of the class-B part of $\beta$ to a scale-free Hall condition, plus $2^{-99.4}$ | **PAPER** | §5.3 |
| A bound on $\beta$ (A5) | **OPEN** | §5, §9 |
| Clear-view zero knowledge (A4) | **OPEN**, also with salts | §9 |
| Lowmem and device prover paths; the real Recovery `data_words` | not examined | §9 |

No statistical zero-knowledge claim is possible, with or without salts: the
pads are an expansion of one 256-bit seed, and a proof carries about 750
sibling digests, which is more bits than the pad seed holds. Both variants
are query-bounded statements. **PAPER**

## 2. Setting, model and definitions

Throughout, $`F = \mathbb{F}_{2^{128}}`$. Source paths are relative to
`crates/hinoki/src`.

### 2.1 Implementation facts used

All rows of this table are **READ**. The stock prover path was read; the
lowmem and device paths were not.

| Fact | Where |
| --- | --- |
| The prover commits two trees, both salted today: $`R_0`$ with 16 lanes and $2^{17}$ rows, $`R_1`$ with 8 lanes and $2^{16}$ rows. The final 256 words are sent in clear. | `pcs/mod.rs:267`, `pcs/beep/mod.rs:899-911` |
| Leaf digest is BLAKE2s under `HinokiA1` of salt ‖ row, with no position, level or length. Node digest is BLAKE2s under `HinokiN1` of left ‖ right. | `pcs/commitment.rs:446-456, 591-622` |
| Masked message: $m = G r + \iota(D)$, with $r$ the 2,048 pad words, $D$ the packed data, $`G = [I_{2048};\, 0;\, S]`$ and $S$ holding one nonzero scale per occupied word. | `pcs/beep/compact_mask.rs:47-97` |
| Only `beep::commit`, `Policy::bind` and `beep::prove` read $m$. Every earlier prover message is a function of $D$ and challenges. | `pcs/mod.rs:267, 281, 394` |
| For fixed challenges, every field-valued BEEP disclosure is $F$-linear in $m$. | `pcs/beep/mod.rs:835-857, 895-896, 913-916, 936-944`; asserted on real proofs by the harness (1,164 values per proof) |
| Pads, data masks, BitZ pads and the mixer seed come from separate OS seeds. | `pcs/beep/mod.rs:219-222, 453-491`, `pcs/mod.rs:231`, `pcs/bitz/mod.rs:166-188` |
| Each transcript absorbs the root $`R_0`$ before its first squeeze. The transcript hash input is the whole absorbed string. | `proof/mod.rs:204-219`, `proof/prover.rs:75-82`, `pcs/beep/mod.rs:252-263, 792-796`, `pcs/mod.rs:330-370`, `transcript/mod.rs` |
| Grinding takes the first valid nonce under a separate domain; the next challenge is a fresh squeeze. | `transcript/mod.rs:74-135` |
| The only BEEP prover abort is a first fold challenge equal to 0. | `pcs/beep/mod.rs:864-869` |
| The mixer stream is an XOF of the public mixer seed, drawn before the root exists. | `pcs/beep/compact_mask.rs:53-57`, `suite.rs:20-35` |
| The only mask-related checks in `Policy::new` are two counts: `view_count() <= 2048`, and the number of occupied blocks is at most the pads available to a final lane. Neither is a rank condition. | `pcs/beep/mod.rs:128-135` |
| Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`: `view_count` 1136, 37 and 28 queries. | `pcs/beep/mod.rs:1161-1199`, executed |

The exact Recovery `data_words` is not in this repository. It is at most
30,720. All numbers for "Recovery" below are for the stand-in value 30,100.

### 2.2 Oracles

The model uses independent random oracles with 256-bit output:

- $`H_L`$: the unsalted leaf hash. Its input is the row bytes. Rows of different
  length are different inputs.
- $`H_N`$: the node hash.
- $`H_T`$: all transcript hashing, that is, challenge sampling, grinding and
  position draws.
- $`H_M`$: the mixer XOF, evaluated at the public mixer seed.
- $`H_X`$: the keyed expanders for pads and masks.

This idealises BLAKE2s under distinct personalisations or keys as independent
monolithic oracles. The unsalted leaf hash must have its own personalisation.
$`Q_L, Q_N, Q_T, Q_X`$ are the distinguisher's query counts and $Q$ is their
sum. The distinguisher may query before and after it receives the proof.

### 2.3 Idealised randomness

The real pads are the expansion of one 256-bit seed. The clear view contains
more than 256 bits of independent linear information about them, so for the
real prover every row is determined by the view and the witness. Every entropy
statement below is therefore about the idealised prover whose pad and mask
streams are uniform strings. The first step of the proof replaces the real
streams by uniform ones at cost $`\varepsilon_{\mathrm{prg}}`$.

### 2.4 Clear view and the interactive distribution

**Trees.** Tree $`t \in \{0, 1\}`$ has $`n_t`$ leaves with rows $`X_{t,j}`$, and
$`I_t`$ is its set of opened positions. For Recovery $`|I_0| = 37`$ and
$`|I_1| = 28`$, so there are
$`n_{\mathrm{un}} = 131{,}035 + 65{,}508 = 196{,}543`$ unopened leaves
(**LEAN** `Numbers.unopened_total`). A multiproof shows at most $434 + 312 = 746$
sibling digests. $N$ is the total number of tree nodes, below $2^{18.6}$
(**LEAN** `Numbers.node_count`).

**Clear view $z$.** Everything in a proof and its verification except digests
and salts: the statement, the mixer seed, all pre-BEEP masked messages, the
binding, DEEP, fold and pin values, the final message, the opened rows, and all
challenge-derivation answers as raw sampled bytes (challenges, first valid
nonces, every position draw including duplicates).

**Interactive distribution $`D_{\mathrm{int}}(x, w)`$.** Run the idealised
honest prover on statement $x$ and witness $w$. Supply every
challenge-derivation answer from a fresh private random function. Hash no
rows. Condition on the first fold challenge being nonzero. Output $(z, X)$,
where $X$ is the family of all rows of both trees. This distribution is the
same for the salted and the unsalted protocol.

### 2.5 The linear model

Let $\omega$ denote the *public datum* of a transcript: the layout, the mixer
seed (hence the pad selection and the scales), all challenges and all opened
positions. In $`D_{\mathrm{int}}`$, conditioned on $\omega$ and on the data
vector $D$:

- the clear BEEP values are $V m$ for a matrix $V = V(\omega)$ with
  `view_count` + (queries at the last level) rows, 1,164 for Recovery;
- the row of leaf $x$ is $`R_x m`$ for a matrix $`R_x = R_x(\omega)`$ with one row
  per lane;
- $m = G r + \iota(D)$ with $G = G(\omega)$;
- $r$ is uniform on $F^{2048}$ and independent of $(\omega, D)$.

The last point holds because the pad seed is independent of every other seed
(A2 below), and because in $`D_{\mathrm{int}}`$ each challenge-derivation
answer is a fresh uniform value: the transcript input grows with every query,
so the private random function is never asked the same point twice. **PAPER**,
from the **READ** facts of §2.1.

Write $U$ for the space of masked messages, that is, the words with
$`m[2048..\texttt{first\_block}] = 0`$.

### 2.6 Row classes

For an unopened leaf $x$ define the *excess*

```math
d_x \;=\; \operatorname{rank}\begin{bmatrix} V G \\ R_x G \end{bmatrix} - \operatorname{rank}(V G).
```

Each unopened leaf is in exactly one class (**LEAN** `HinokiZK.trichotomy`):

- **H, hidden**: $`d_x \ge 1`$.
- **S, view-computable**: $`\ker V \subseteq \ker R_x`$ on $U$. Equivalently
  $`R_x = \Lambda_x V`$ on $U$ for a matrix $`\Lambda_x`$ that depends on $\omega$
  only (**LEAN** `HinokiZK.isViewComputable_iff`). The row is then
  $`\Lambda_x`$ applied to the view values, for every data vector.
- **B, bad**: $`d_x = 0`$ and not S. Equivalently, $x$ is not S and
  $`R_x = \Lambda V + \psi`$ on $U$ with $\psi G = 0$; then $\psi \ne 0$
  (**LEAN** `HinokiZK.isBad_iff`). The clause "not S" cannot be dropped,
  because a pad-free $\psi$ may itself be a combination of view rows, as the
  claim relation is. The row is then
  $\Lambda \cdot \text{view} + \psi(\iota(D))$: a function of the view and the
  data that is not a function of the view on $U$.

The class of a leaf is a function of $\omega$ alone. Opened leaves are class S,
because their rows are part of the view.

For two distinct unopened leaves $x, y$ of the same tree define the *pair
rank*

```math
\mathrm{pr}_{x,y} \;=\; \operatorname{rank}\begin{bmatrix} V G \\ (R_x - R_y) G \end{bmatrix} - \operatorname{rank}(V G).
```

### 2.7 The row condition

For a public datum $\omega$ write $\mathcal{H}(\omega)$ for its class-H
unopened leaves and define

```math
\gamma(\omega) = \sum_{x \in \mathcal{H}(\omega)} |F|^{-d_x}, \qquad
\delta(\omega) = \sum_{\{x,y\} \subseteq \mathcal{H}(\omega),\ \text{same tree},\ x \ne y} |F|^{-\mathrm{pr}_{x,y}} .
```

$`\mathrm{Good}(\omega)`$ holds if no unopened leaf of either tree is class B
and $`\mathrm{pr}_{x,y} \ge 1`$ for all pairs in the sum. The row condition
$`\mathrm{RC}(\beta, \gamma, \delta)`$ for a profile says:

```math
\beta \ge \sup_{(x,w)} \Pr_{D_{\mathrm{int}}(x,w)}[\lnot \mathrm{Good}(\omega)], \qquad
\gamma \ge \sup_{\mathrm{Good}(\omega)} \gamma(\omega), \qquad
\delta \ge \sup_{\mathrm{Good}(\omega)} \delta(\omega).
```

It is a statement about $`D_{\mathrm{int}}`$ only and involves no hash.

Remarks.

- $\beta$ bounds two events: a class-B row, and a pair of hidden rows with
  pair rank 0. The research of §5.3 and the 769-transcript scans of §5.4
  concern the first event only.

- Class B as defined over-counts. The data part $\psi(\iota(D))$ might be a
  combination of clear pre-BEEP values, in which case the row is still
  computable from the proof. Treating every class-B row as bad is the safe
  direction.
- Rows of the two Recovery trees have different lengths (16 and 8 lanes), so
  they are different $`H_L`$ inputs and cross-tree pairs do not enter
  $\delta$. A profile with equal lane counts in both trees needs cross-tree
  pairs as well.

### 2.8 Zero knowledge

The notion is non-interactive zero knowledge for a single proof in the
programmable random-oracle model. A simulator $S$ receives $x$, may program
the oracles, and outputs a proof. The error against a distinguisher
$\mathcal{D}$ that knows $w$ and makes at most $Q$ oracle queries is

```math
\left| \Pr[\mathcal{D}^{H}(x, w, \pi_{\mathrm{real}}) = 1] - \Pr[\mathcal{D}^{H[S]}(x, w, \pi_{\mathrm{sim}}) = 1] \right| .
```

## 3. Main theorem

**Hypotheses.** Fix a profile and consider the variant in which both trees use
the leaf digest $`H_L(\text{row})`$.

- **(A1) Oracle model** of §2.2.
- **(A2) Fresh randomness.** The pad seed, the data-mask seeds and the mixer
  seed are uniform, mutually independent, independent of the witness, and
  fresh for each proof. This fails for a stuck or replayed device RNG.
- **(A3) Structure**, as listed in §2.1: only binding and the BEEP opening
  read the masked message; all field-valued BEEP disclosures are $F$-linear
  in it; every transcript absorbs $`R_0`$ before its first squeeze; grinding
  uses the first valid nonce; the only prover abort is a zero first fold
  challenge. In addition $\operatorname{rank}(V G) < 2048$ for every public
  datum, which holds for Recovery because $V$ has 1,164 rows.
- **(A4) Clear-view zero knowledge. OPEN, also needed with salts.** There is
  an efficient $`S_{\mathrm{int}}(x)`$ with oracle access to $`H_M`$ whose output
  is $`\varepsilon_{\mathrm{int}}`$-indistinguishable from the $z$-marginal of
  $`D_{\mathrm{int}}(x, w)`$, for every $(x, w)$, against distinguishers that
  know $w$, have oracle access, see raw challenge bytes and nonces, and may
  run the procedure $\Pi$ below.
- **(A5) Row condition. $\beta$ OPEN.** $`\mathrm{RC}(\beta, \gamma, \delta)`$
  holds for the profile.

**Simulator $`S_u`$.** Let $\Pi$ be the following procedure on a clear view $z$:

1. Classify every unopened leaf of both trees from the public datum in $z$.
   For a class-S leaf compute the row $`\Lambda_x \cdot (\text{values in } z)`$
   and hash it with $`H_L`$. For every other unopened leaf draw a uniform
   256-bit digest. Hash the opened rows with $`H_L`$. Build both trees and the
   multiproofs with $`H_N`$.
2. Program $`H_T`$ at the transcript inputs that result from the new roots with
   the challenge-derivation answers recorded in $z$. For each grind, program
   all nonces below the recorded one as invalid. Abort if a point is already
   defined.
3. Output the proof made of $z$ and the digests.

$`S_u(x)`$ runs $`z \leftarrow S_{\mathrm{int}}(x)`$ and outputs $\Pi(z)$. It
programs only $`H_T`$.

**Theorem 1 (unsalted Hinoki, single proof, programmable random-oracle model,
query-bounded). PAPER, conditional on A1–A5.** For every $(x, w)$ and every
distinguisher $\mathcal{D}$ that knows $w$:

```math
\left| \Pr[\mathcal{D}^{H}(x, w, \pi_{\mathrm{real}}) = 1] - \Pr[\mathcal{D}^{H[S_u]}(x, w, \pi_{\mathrm{sim}}) = 1] \right|
\;\le\; \varepsilon_{\mathrm{int}} + \beta + (Q_L + n_S + |I_0| + |I_1|)\,\gamma + \delta + \varepsilon_{\mathrm{fs}} + \varepsilon_{\mathrm{prg}},
```

```math
\varepsilon_{\mathrm{fs}} \le Q_L\, 2^{-k_0} + \frac{2 N Q_N + 4 Q_T}{2^{256}}, \qquad
\varepsilon_{\mathrm{prg}} \le \frac{(\#\text{seeds}) \cdot Q_X}{2^{256}} .
```

Here $`n_S`$ is the largest number of class-S unopened leaves over good public
data, and $`k_0`$ measures the min-entropy of one fixed level-0 row $`j_0`$ of
the idealised prover given the mixer stream:
$`\mathbb{E}\big[\max_\sigma \Pr[X_{0,j_0} = \sigma \mid \text{mixer stream}]\big] \le 2^{-k_0}`$,
the expectation being over the mixer seed. For a fixed mixer the inner
maximum is $`|F|^{-\operatorname{rank}(R_{j_0} G)}`$ by L1.
The constants in $`\varepsilon_{\mathrm{fs}}`$ are not optimised.

Which parts are machine-checked is stated in §4.4. In short: the step that
uses the row condition is **LEAN** for one fixed good public datum; the other
steps and the averaging over public data are **PAPER**.

**Proposition N (the row condition cannot be dropped). PAPER.** Suppose that
with probability $p$ an unopened row whose digest appears as a sibling digest
equals $g(z, w)$ for a known function $g$ that is not constant on the
witnesses of $x$. The distinguisher that computes $g(z, w)$, queries $`H_L`$ on
it and compares the answer with the sibling digest accepts a real proof with
probability at least $p$. Against any simulator that fixes its programming of
$`H_L`$ before it sees the distinguisher's queries, it accepts a simulated proof
with probability at most
$`\Pr[\text{the simulated digest equals } H_L(g(\tilde z, w))] + 2^{-256}`$.
The simulator does not know $w$, so it can make the two agree only by guessing
$g(\tilde z, w)$.

Consequence: salted zero knowledge does not by itself give unsalted zero
knowledge; the row condition is an additional requirement. Whether the regime
of Proposition N occurs for the real mixer is the open question A5. It does
occur as linear algebra for an artificial mixer that the implementation cannot
produce: in harness controls A and B the clear view shows no data leak on the
four sampled data directions and one unopened row is class B (**COMPUTED**,
`logs/r2_control_seed7.log`, §5.4). The controls are not an attack on the
protocol and say nothing about the size of $\beta$.

**Corollary C (salted implies unsalted, given the row condition). PAPER.** If
the salted non-interactive protocol is zero knowledge with simulator $S$ and
error $`\varepsilon_s(Q)`$, then the simulator that strips salts and digests
from the output of $S$ and applies $\Pi$ simulates the unsalted protocol with
error
$`\varepsilon_s(Q + N) + \beta + (Q_L + n_S + |I|)\gamma + \delta + O((Q m + N^2 + N Q)/2^{256})`$,
where $m \le 746$ is the number of sibling digests. This is vacuous until
salted zero knowledge is proved.

**Not covered by Theorem 1.** Several proofs under one oracle (a sketch
exists, §9); the lowmem and device prover paths; the real Recovery
`data_words`; quantum oracle queries; statistical zero knowledge.

## 4. Proof of Theorem 1

### 4.1 Linear algebra lemmas

All statements in this subsection are about arbitrary linear maps over a
finite field and are **LEAN** in
[`Coset.lean`](../formal/HinokiZK/Coset.lean). Probabilities appear there as
cardinality inequalities with denominators cleared.

**Lemma L1 (conditional law).** Let $E$ be a finite $F$-vector space,
$V : E \to W$ and $A : E \to K$ linear, $r$ uniform on $E$, and
$d = \operatorname{rank}(V \times A) - \operatorname{rank}(V)$. For every
$c$ and $\sigma$:

```math
\#\{r : V r = c,\ A r = \sigma\} \cdot |F|^{d} \;\le\; \#\{r : V r = c\},
```

that is, $`\Pr[A r = \sigma \mid V r = c] \le |F|^{-d}`$. Equality holds when
the left set is nonempty, and for attainable $c$ exactly $`|F|^d`$ values
$\sigma$ are compatible. So given the view, the row is uniform on an affine
space of dimension $d$.

*Proof.* A nonempty fibre of a linear map is a coset of its kernel. So the
left set is empty or has $`|\ker(V \times A)|`$ elements, and the right set is
empty or has $`|\ker V|`$ elements. By rank–nullity
$`|\ker V| = |\ker(V \times A)| \cdot |F|^{d}`$. $\square$

**LEAN**: `HinokiZK.card_fiber_mul_le` (the bound),
`card_fiber_eq_zero_or`, `card_view_fiber`, `card_fiber_mul_eq` (equality),
`card_reachable` (support size).

**Lemma L1' (with the data shift).** In the model
$m = G r + \iota(\delta)$ with $r$ uniform on $E$ and $\iota$ arbitrary, for
every value $`(\delta_0, c)`$ of (data, clear view) and every row value $k$:
$`\Pr[R_x m = k \mid \delta = \delta_0,\ V m = c] \le |F|^{-d_x}`$.
**LEAN**: `HinokiZK.Main.card_guess_mul_le`.

Conditioning on all of $D$ is stronger than conditioning on $(z, w)$ and
implies it, since
$\Pr[X = s \mid z, w] = \mathbb{E}[\Pr[X = s \mid z, D] \mid z, w]$. **PAPER**

**Lemma L2 (trichotomy).** $d = 0$ if and only if $A = \Lambda \circ V$ for
some linear $\Lambda$ (**LEAN** `HinokiZK.excess_eq_zero_iff_exists_comp`).
Each leaf is in exactly one of the classes H, S, B (**LEAN**
`HinokiZK.trichotomy`), and class B has the form stated in §2.6 (**LEAN**
`HinokiZK.isBad_iff`). If no leaf is class B, there are linear maps
$`\Lambda_x`$ with $`R_x = \Lambda_x V`$ on $U$ for every leaf that is not hidden
(**LEAN** `HinokiZK.Main.RowCondition.exists_recompute`). This is what step 1
of $\Pi$ computes.

**Lemma L9 (some level-0 leaf is hidden). PAPER.** If
$\operatorname{rank}(V G) < 2048$ then at most $`2{,}047 - |I_0|`$ unopened
level-0 leaves have $`d_x = 0`$. In particular tree 0 has a class-H leaf.

*Proof.* Take $k \ne 0$ in $\ker(V G)$. $G$ is injective, so $G k$ is a
nonzero message and one of its 16 level-0 lanes is a nonzero polynomial of
degree below 2,048. Its codeword vanishes at no more than 2,047 of the
$2^{17}$ distinct domain points. An opened row is part of the view, so all its
lanes vanish on $G k$, and the $`|I_0|`$ distinct opened positions are among
those points. A leaf with $`d_x = 0`$ has $`R_x G k = 0`$ as well, so it is one
of the remaining at most $`2{,}047 - |I_0|`$ points. Every other row has
$`R_x G k \ne 0`$, hence $`d_x \ge 1`$. $\square$

The same count gives at most $`255 - |I_1|`$ unopened level-1 leaves with
$d = 0$ when the level-1 message is not determined. So counting cannot show
that no row has $d = 0$; that needs a probabilistic or computational argument.

### 4.2 Random-oracle lemmas

**Lemma L5 (unsalted, position-free leaf hiding). LEAN**
`HinokiZK.LeafHiding.leafHiding_abs` in
[`LeafHiding.lean`](../formal/HinokiZK/LeafHiding.lean).

Let $(z, X)$ be jointly distributed and independent of a uniformly random
function $H : \mathrm{Rows} \to \mathrm{Dig}$. The rows are indexed by
$`J = J_H \sqcup J_S`$. Assume:

- $`X_j = \mathrm{rec}_j(z)`$ for $`j \in J_S`$;
- $`\Pr[X_i = \sigma \mid z] \le \varepsilon_i`$ for every $`i \in J_H`$, every
  $\sigma$ and every value of $z$.

Let $`\delta_{\mathrm{coll}}`$ be the probability that the $`X_i`$, $`i \in J_H`$,
are not pairwise distinct. Then for every deterministic adaptive algorithm
$\mathcal{A}$ that makes at most $q$ queries to $H$:

```math
\left| \Pr[\mathcal{A}^H(z, (H(X_i))_{i \in J_H}, (H(\mathrm{rec}_j z))_{j \in J_S}) = 1]
     - \Pr[\mathcal{A}^H(z, (u_i)_{i \in J_H}, (H(\mathrm{rec}_j z))_{j \in J_S}) = 1] \right|
\;\le\; (q + |J_S|) \sum_{i \in J_H} \varepsilon_i + \delta_{\mathrm{coll}},
```

with $`u_i`$ independent uniform digests.

*Proof.* Fix prover randomness for which the hidden rows are pairwise
distinct. The map

```math
\Phi(H, u) = \big(H \text{ with } H(X_i) \text{ replaced by } u_i \text{ for } i \in J_H,\ (H(X_i))_{i \in J_H}\big)
```

is an involution of $`(\mathrm{Rows} \to \mathrm{Dig}) \times (J_H \to \mathrm{Dig})`$
(**LEAN** `swap_involutive`), so it preserves the uniform distribution. The
real run on coins $(H, u)$ and the ideal run on coins $\Phi(H, u)$ receive the
same labels, and their oracles agree outside the points $`X_i`$. So the two runs
are identical unless the ideal run touches some $`X_i`$, where the touched
points are the $`|J_S|`$ evaluations at $`\mathrm{rec}_j(z)`$ and at most $q$
adaptive queries (**LEAN** `realAcc_eq_idealAcc_swap`, `Tree.run_congr`). In
the ideal run the set of touched points is a function of $(z, H, u)$, which is
independent of $X$ given $z$. Each touched point therefore equals $`X_i`$ with
probability at most $`\varepsilon_i`$ (**LEAN** `hit_count`). Sum over the
$`q + |J_S|`$ points and over $i$. Prover randomness with a collision is
charged in full, which gives $`\delta_{\mathrm{coll}}`$. $\square$

There is no factor 2 and no $1/(1 - q\varepsilon)$ correction. The Lean
statement is over the integers:
$`M \cdot |\#\mathrm{real} - \#\mathrm{ideal}| \le (q + |J_S|)(\sum_i e_i)\,|\Omega|\,\#\mathrm{oracleCoins} + M \cdot \#\{\omega : X(\omega) \text{ not injective}\} \cdot \#\mathrm{oracleCoins}`$
with $`\varepsilon_i = e_i / M`$. Randomised distinguishers follow by averaging
over their coins; that step is **PAPER**.

**Lemma L5p (position-bound leaf hiding; Zook Lemma B.2). LEAN**
`HinokiZK.PositionBound.position_bound_leaf_hiding_abs` in
[`PositionBound.lean`](../formal/HinokiZK/PositionBound.lean). If leaf $i$
with row $\sigma$ is hashed at a point $\mathrm{enc}(i, \sigma)$ that is
jointly injective in $(i, \sigma)$, and $`\Pr[X_i = \sigma \mid z] \le \varepsilon`$
for every hidden leaf, then the advantage of a $q$-query adaptive
distinguisher is at most $`q\,\varepsilon`$. There is no sum over leaves and no
distinctness term, because each queried point belongs to at most one leaf
index (`card_hit_point_le`, `card_bad_mul_le`). Theorem 1 does not use this
lemma; recommendation 1 of §8 does.

**Lemma L6 (post-processing).** Roots, sibling digests and multiproofs are
functions of the leaf digests and $`H_N`$. Applying the same oracle procedure to
two inputs does not increase their distinguishing advantage, when the
procedure's queries are counted. **PAPER**, immediate. The Lean oracle is the
leaf hash only.

**Lemma L7 (freshness of the transcript points). PAPER.** Consider an
experiment in which a proof is produced after the distinguisher has made some
of its queries, and in which tree 0 has a leaf $`j_0`$ whose digest is either
$`H_L`$ of a row that each earlier query equals with probability at most
$`2^{-k_0}`$, or uniform and independent of the earlier queries. The first case
holds for the idealised prover with $`k_0`$ as in Theorem 1: the row is a
function of the pads, the data and the mixer stream, and the pads are
independent of the oracles and of the earlier queries. Then the probability that an earlier query to $`H_T`$,
or to the grinding hash, is one of the proof's challenge-derivation inputs is
at most

```math
Q_L\, 2^{-k_0} + \frac{N Q_N + 2 Q_T}{2^{256}} .
```

*Proof.* Every challenge-derivation input contains $`R_0`$ (A3). $`R_0`$ is the
$`H_N`$ value of its two children. If the earlier queries do not contain that
$`H_N`$ input, $`R_0`$ is uniform given them, and it occurs inside one of at most
$`Q_T`$ earlier $`H_T`$ inputs with probability at most $`Q_T / 2^{256}`$. If they
do contain it, repeat the argument at the child on the path to $`j_0`$. Over the
nodes of that path, an earlier $`H_N`$ query equals a node input whose child
digest is still uniform with probability at most $`Q_N / 2^{256}`$ per node,
which is at most $`N Q_N / 2^{256}`$ in total. At the leaf, an earlier $`H_L`$
query equals the row of $`j_0`$ with probability at most $`Q_L 2^{-k_0}`$, and
this case does not arise when the digest of $`j_0`$ is uniform. A grinding input
contains an $`H_T`$ output, which adds at most $`Q_T / 2^{256}`$. $\square$

When the event of L7 does not occur, each challenge-derivation answer of the
proof is an $`H_T`$ value at a point no one has queried, so it is uniform and
independent of everything computed before it. Grinding is covered by the
same statement: the first valid nonce is a function of fresh oracle answers.

### 4.3 The hybrids

Fix $(x, w)$ and $\mathcal{D}$.

**$`G_0`$**: the real unsalted prover; $\mathcal{D}$ receives the proof and has
access to the oracles.

**$`G_0 \to G_1`$ (PRG hop). PAPER.** Replace the pad stream and the data-mask
streams by uniform strings. The streams are $`H_X`$ outputs at uniform secret
256-bit seeds. The games differ only if $\mathcal{D}$ queries $`H_X`$ at one of
the seeds, which has probability at most
$`(\#\text{seeds}) \cdot Q_X / 2^{256}`$ in this model. Cost:
$`\varepsilon_{\mathrm{prg}}`$. From here $r$ is uniform on $F^{2048}$ and
independent of the data and the mixer seed.

**$`G_1 \to G_2`$ (Fiat–Shamir resampling). PAPER.** In $`G_2`$ the prover's
challenge-derivation queries are answered by a private random function and
the answers are programmed into $`H_T`$. By L7, applied with a fixed level-0
leaf $`j_0`$ and its row entropy $`k_0`$, the two games are identical unless an
earlier query of $\mathcal{D}$ hits a transcript point. Cost at most
$`Q_L 2^{-k_0} + (N Q_N + 2 Q_T)/2^{256}`$.

The mixer stream is $`H_M`$ at a fresh 256-bit seed chosen before the root. It
is not a transcript query and needs no programming.

After this hop, $(z, X)$ is distributed exactly as $`D_{\mathrm{int}}(x, w)`$
and is independent of $`H_L`$ and $`H_N`$. Write $`\Pi_{\mathrm{real}}(z, X)`$ for
the procedure $\Pi$ with step 1 replaced by "hash every row $`X_x`$ with $`H_L`$".
Then $`G_2`$ is: sample $(z, X)$ from $`D_{\mathrm{int}}`$, give
$`\Pi_{\mathrm{real}}(z, X)`$ to $\mathcal{D}$. This removes the apparent
circularity that the view contains hashes of the hidden rows: the entropy
condition is only evaluated on the clear view.

**$`G_2 \to G_3`$ (unsalted leaf hiding; the only step that uses A5).** $`G_3`$
is: sample $z$ from $`D_{\mathrm{int}}`$, give $\Pi(z)$ to $\mathcal{D}$.

*Step (a), one fixed public datum. LEAN.* Fix $\omega$ with
$`\mathrm{Good}(\omega)`$ and fix the data $D$. By §2.5 the pads are uniform
and independent of $(\omega, D)$, so we are in the finite linear model of
[`Main.lean`](../formal/HinokiZK/Main.lean): pads uniform on $E = F^{2048}$,
message $G r + \iota(D)$, clear linear view $V m$, leaf rows $`R_x m`$. Take $J$
to be all leaves of both trees; opened leaves are class S. Let
$\mathcal{A}$ be the algorithm that receives the data, the view values and one
digest per leaf, builds the trees, programs $`H_T`$ as in step 2 of $\Pi$, and
runs $\mathcal{D}$. Everything $\mathcal{A}$ needs besides its inputs is
either determined by $(\omega, D)$ or is randomness independent of $r$ and
$`H_L`$ (the other oracles, the coins of $\mathcal{D}$), and is fixed by
averaging. $\mathcal{A}$ makes at most $`Q_L`$ queries to $`H_L`$. Queries that
$\mathcal{D}$ makes before it receives the proof are a special case of
adaptive queries. The abort in step 2 of $\Pi$ is charged in step (d). Theorem
`HinokiZK.Main.unsalted_leaf_hiding` states, under `RowCondition` (no class-B
leaf; every class-H leaf has excess at least $d$):

```math
|F|^{d} \cdot |\#\mathrm{real} - \#\mathrm{sim}| \;\le\; (q + n_S)\, n_H\, |\Omega|\, \#\mathrm{oracleCoins}
 + |F|^{d} \cdot \#\{\text{two class-H leaves have equal encoded rows}\} \cdot \#\mathrm{oracleCoins},
```

where the real run shows $`H_L(\text{row}_x)`$ for every leaf and the simulated
run shows a uniform digest for class-H leaves and
$`H_L(\Lambda_x \cdot \text{view})`$ for the others. It composes L1', L2 and L5.
Both runs show the real data and the real clear view; only the digests differ.
With one common $d$ the first term is $`(q + n_S)\, n_H\, |F|^{-d}`$, which for
Recovery with $d = 7$ is $`196{,}543 \cdot 2^{-896}`$ per query and lies between
$2^{-879}$ and $2^{-878}$ (**LEAN** `Numbers.gamma_common_d`). The per-leaf form
is **LEAN** `HinokiZK.Main.unsalted_leaf_hiding_weighted`: given recomputation
maps for all leaves that are not hidden (equivalent to "no class-B leaf") and
numbers $`d_x \le`$ excess of $x$ for the class-H leaves, the first term is
$`(q + n_S) \sum_{x \in \mathcal{H}} |F|^{-d_x}`$, that is
$`(Q_L + n_S + |I|)\,\gamma(\omega)`$. In the Lean statements the opened leaves
are counted inside $`n_S`$; Theorem 1 writes them separately as $`|I|`$.

*Step (b), the collision term.* For two distinct class-H leaves of one tree,
L1' applied to $`R_x - R_y`$ gives
$`\Pr[X_x = X_y \mid D, V m] \le |F|^{-\mathrm{pr}_{x,y}}`$ (**LEAN**
`HinokiZK.Main.card_guess_mul_le`). A union bound over unordered pairs gives
$\delta(\omega)$ (**PAPER**). Lean has the ordered-pair form
$`n_H^2\,|F|^{-p}`$ for a single row space
(`HinokiZK.Main.card_collision_mul_le`,
`unsalted_leaf_hiding_explicit`), which is a factor 2 weaker. Rows of trees
with different lane counts have different lengths and never collide as $`H_L`$
inputs; this is not formalised.

*Step (c), averaging. PAPER.* The class of every leaf and the maps
$`\Lambda_x`$ depend on $\omega$ only, so on a good $\omega$ the simulated run of
step (a) is exactly $\Pi(z)$. Averaging the bound of (a) and (b) over
$(\omega, D)$, and charging the full probability of
$`\lnot\mathrm{Good}(\omega)`$:

```math
|\Pr[G_2 = 1] - \Pr[G_3 = 1]| \;\le\; \beta + (Q_L + n_S + |I|)\,\gamma + \delta .
```

*Step (d), programming with the new roots. PAPER.* In $`G_3`$ the roots are
built from the new digests, so $`H_T`$ is programmed at new points. By L9 tree 0
has a class-H leaf, whose digest is uniform, so L7 applies with that leaf:
the programmed points are fresh except with probability
$`(N Q_N + 2 Q_T)/2^{256}`$.

Internal sibling digests need no separate argument. They are functions of the
leaf digests and $`H_N`$ (L6).

**$`G_3 \to G_4`$ (clear view). PAPER, uses A4.** $`G_4`$ is: sample
$`\tilde z \leftarrow S_{\mathrm{int}}(x)`$, give $\Pi(\tilde z)$ to
$\mathcal{D}$. Both games apply the same efficient oracle procedure $\Pi$
followed by $\mathcal{D}$ to their input, so a difference larger than
$`\varepsilon_{\mathrm{int}}`$ contradicts A4. L9 depends only on the profile,
so L7 covers the programming in $`G_4`$ as in $`G_3`$. $`G_4`$ is the simulated
experiment with $`S_u`$.

**Sum.** The Fiat–Shamir costs of $`G_1 \to G_2`$ and of step (d) add up to at
most $`Q_L 2^{-k_0} + (2 N Q_N + 4 Q_T)/2^{256}`$, which is
$`\varepsilon_{\mathrm{fs}}`$. The consolidated analysis in the notes states
this term as $`Q_L 2^{-k_0} + (N^2 + 2 N Q_N + 3 Q_T)/2^{256}`$; the expression
here is the one the proof above gives. The constants were not optimised and no
result below depends on them. Adding the four hops gives Theorem 1. $\square$

### 4.4 What of this proof is machine-checked

Machine-checked: L1, L1', L2, L5, L5p, and step (a) of $`G_2 \to G_3`$ as the
theorem `HinokiZK.Main.unsalted_leaf_hiding` (one common excess bound) and its
per-leaf form `unsalted_leaf_hiding_weighted`. The exact content is:
*in a finite linear model with all public data fixed, if the row condition
holds, then real unsalted leaf digests and [uniform for class H, recomputed
from the view for class S] differ by at most the stated bound, for a
deterministic adaptive distinguisher that knows the data and the clear view
and makes at most $q$ leaf-oracle queries.* The collision term in these
theorems is an explicit count; it is bounded from pair ranks only for a single
row space and ordered pairs (`unsalted_leaf_hiding_explicit`).
`rowCondition_example` shows the hypothesis is satisfiable with a hidden leaf.
Nothing in Lean shows that it holds for the Hinoki matrices.

Not machine-checked, proved on paper above: the PRG hop, L7 and the
Fiat–Shamir hop, L6 and all node-hash accounting, L9, the union bound for
$\delta$ over unordered pairs, the averaging step (c) that produces
$+\beta$, the hop $`G_3 \to G_4`$, and the extension to randomised
distinguishers.

Not proved at all: A4 and A5. Neither appears in Lean as a proved fact.
`Main.RowCondition` is a hypothesis about one public datum, and $\beta$ does
not occur in any Lean statement.

Also not machine-checked: that Hinoki fits the linear model. This rests on the
**READ** facts of §2.1. The harness asserts linearity of all disclosed
elements on every proof it runs (1,164 values each), which supports those
facts for the stock path.

### 4.5 Remarks on the proof

- **The simulator must compute class-S leaves.** A simulator that draws every
  unopened digest uniformly fails whenever a class-S leaf exists, because the
  distinguisher can recompute that leaf from the proof. For small-data
  profiles every level-1 leaf is class S, and for Recovery class-S leaves
  occur with probability about $2^{-80}$ (§6).
- **A per-node refinement exists on paper only.** Only the at most 746 sibling
  digests are visible, so one may ask for one designated hidden leaf under
  each sibling node instead of a condition on all leaves. This replaces the
  union factor 196,543 by 746. The equality event it needs is more delicate,
  one earlier attempt stated it incorrectly, and the corrected event rests on
  one paper derivation ([synthesis note §5.3](../formal/notes/synthesis.md)).
  Theorem 1 does not use it.

## 5. The row condition

### 5.1 What it says about a row

By L1, given the clear view and all of the data, an unopened row is uniform on
an affine space of $F$-dimension $`d_x`$ (for uniform pads). So:

- class H: the row has $`128\,d_x`$ bits of min-entropy given everything else;
- class S: the row is a public function of the proof, and hashing it reveals
  nothing;
- class B: the row has no entropy given the view and the witness, but the
  simulator cannot compute it. This is the case of Proposition N.

Two criteria and one robustness statement are available for arbitrary linear
maps:

- **L3 ("queries + 1"). LEAN** `HinokiZK.not_isBad_of_queries_plus_one`,
  `le_of_inf_eq_claim`. If every pad-free functional in the span of the view
  rows and the lanes of row $x$ already lies in the view span, then $x$ is not
  class B. So the row condition for a transcript follows from the *salted*
  fixed-challenge leak-freeness condition applied to the view extended by one
  more opened row. This is the analogue of the $t + 1$ seed coordinates in
  Zook's Lemma B.1. It does not give the pair condition, and §5.3 explains why
  it is not easier to establish than the salted rank statement itself.
- **L4 (robustness). LEAN** `HinokiZK.excess_le_excess_prod_add_card`. Adding
  or deleting $k$ view rows changes $`d_x`$ by at most $k$. Level-1 rows sit at
  the structural maximum of lanes $- 1$ free dimensions (the public final
  message fixes one combination of each level-1 row), so with $`d_x = 7`$ they
  stay hidden under up to 6 further scalar disclosures and not necessarily
  under 7.
- **L4' (pad-only rows). PAPER**
  ([review-algebra note §4](../formal/notes/review-algebra.md)). For rows that
  are functions of pads only (level-0 positions below 128, level-1 positions
  below 16), class B is impossible when the clear view has no data leak
  beyond the claim.

### 5.2 Schwartz–Zippel bounds, given a certificate

**L8 (challenges and scales as variables). PAPER, abstract core LEAN.** Fix
the combinatorial datum $`\Pi_c`$ = (layout, pad selection, opened positions).
The entries of $V G$ and $`R_x G`$ are polynomials in the scales, DEEP and pin
points, fold challenges and batching scalars, with total row-degree sum about
$9.07 \cdot 10^5 < 2^{19.8}$ (**PAPER** for the degree count; arithmetic
**LEAN** `Numbers.degree_sum`). If at one point the non-identically-dependent
view rows have full rank $\rho$ and a lane of row $x$ raises the rank to
$\rho + 1$, then the fraction of points with $`d_x = 0`$ is at most
$2^{19.8}/(2^{128} - 1)$, and the union over 196,543 rows is below
$2^{-90.6}$ (**LEAN** `Numbers.sz_union`). The abstract statement, that one
certificate point bounds the fraction of rank-deficient points by
(degree sum)$`/|F|`$, is **LEAN** `HinokiZK.card_rank_lt_le` in
[`RankGeneric.lean`](../formal/HinokiZK/RankGeneric.lean). The Lean statement
counts over all of $F$ in every coordinate and is not tied to the Hinoki
matrices.

This is not a bound on $\beta$: the combinatorial datum is fresh in every
proof, and positions cannot be Schwartz–Zippel variables (row degree up to
2,047 against a domain of $2^{17}$ points).

**Theorem R (scales alone). PAPER**
([beta-research note §2](../formal/notes/beta-research.md)). Fix the layout,
the pad selection, the positions, all challenges and the packed weights. Call
a row *generically* H, S or B according to the ranks over the function field
$F(s)$ in the mixer scales $s$. Then

```math
\Pr_s[\text{some unopened row is class B}] \;\le\; \mathbf{1}[\text{some unopened row is generically B}] + \frac{2048\,(1 + n_{\mathrm{un}})}{2^{128} - 1},
```

and the second term is below $2^{-99.4}$ for Recovery (arithmetic **LEAN**
`Numbers.scale_sz_union`).

*Proof sketch.* With everything but the scales fixed, every entry of the
matrices has degree at most 1 in the scales, so a minor has degree at most
2,048. Specialisation never increases rank. The view keeps its generic rank
except on the zero set of one minor, and each generically hidden row keeps its
generic rank except on the zero set of one minor. Apply Schwartz–Zippel on
$(F^\ast)^n$ and a union bound. Outside these events a generically S row is S
and a generically H row is H. $\square$

The degree fact is read from `prove_or_verify` (folds are local to blocks of
`final_lanes` words, and the pad and mixed regions are unions of such blocks).
It is not asserted by the harness.

### 5.3 What the research on $\beta$ established

All results in this subsection are **PAPER**, from
[the beta-research note](../formal/notes/beta-research.md), with toy checks
over prime fields on toy instances. None was run on the real protocol, and
the notes record no independent review of these proofs.

Notation: each pad $j$ has a *cluster* $`C(\{j\})`$ consisting of the pad word
and the mixed words that use pad $j$. A *partial transversal* is a set of
message coordinates that meets every cluster at most once.

- **Theorem T (exact generic rank).** For a space $T$ of functionals that do
  not depend on the scales, the generic rank of $T$ on the pad image equals
  $`\dim T - \max_I (\dim T(I) - |I|)`$, where $T(I)$ is the subspace supported
  on the clusters of the pad set $I$. It also equals the largest rank of $T$
  on a partial transversal. Both inequalities are proved; the equality uses
  Rado's theorem in defect form (**CITED**, not reproved; brute force agreed
  on 300 of 300 toy instances).
- **Theorem C (mechanism).** Let $T$ be a scale-free view space as in
  Theorem T, and let $I^\ast$ be the largest pad set that
  maximises $`\dim T(I) - |I|`$; these are the pads the view pins generically.
  A row has generic excess 0 exactly when all its lanes lie in
  $T + F[C(I^\ast)]$. If $I^\ast$ is empty, no unopened row is generically
  class B. A toy positive control was class B for 50 of 50 scale vectors.
  The real view is scale-free only when the packed weights or the first
  batching scalar vanish; otherwise 14 fold-coefficient rows depend on the
  scales and only a one-sided lower bound on the generic excess is proved.
- **Proposition F (final message).** For every pad selection the two mixer
  rules allow, and every fold point, the final message alone has full generic
  pad-rank. The proof uses exactly the two rules (distinct pads within a final
  lane; `pad % final_lanes != lane`). Without the second rule the clear view
  can leak data for every choice of scales (toy: 200 of 200), which would
  break the salted protocol as well.
- **Reduction.**
  $`\Pr[\text{some unopened row is class B}] \le \Pr_\omega[\lnot \mathrm{Hall}(\omega)] + 2^{-99.4}`$
  for Recovery. This covers the class-B clause of $\mathrm{Good}$ only. For the
  pair clause the same Schwartz–Zippel step costs about $2^{-83.9}$ over the
  $2^{33.1}$ same-tree pairs and needs generic pair ranks $\ge 1$, which are
  not established. $\mathrm{Hall}(\omega)$ says that every unopened row is an
  identity in the view, or the scale-free space "view at zero batching scalar
  plus the row" has a partial transversal of sufficiently large rank. It
  involves no scales, no data and no hash.
  **$\Pr[\lnot \mathrm{Hall}]$ is OPEN.**
- **Why the argument stops.** The view needs rank about 1,126 from 2,048
  clusters. A hand argument reaches aligned windows and single final lanes
  (about 252 coordinates). The rest needs evaluation functionals in the novel
  basis to stay independent on index subsets that the random pad selection
  determines, jointly with about 60 dense rows. Also, $`d_x`$ is a difference of
  two ranks and is not semicontinuous, so a lower bound for the extended view
  must come with an exact generic rank for the view. This is why the
  "queries + 1" criterion L3 is as hard as the full salted rank statement for
  the extended view.
- **$\beta > 0$.** Theorem C yields an explicit generic class-B event for the
  Recovery layout: 31 occupied blocks draw all their pads from pad block 0 and
  6 opened level-0 positions fall below 8. Its probability is below
  $2^{-15000}$ (**HEURISTIC** estimate). No mechanism of non-negligible
  probability was found, and none is excluded.

### 5.4 Computed evidence

All of this subsection is **COMPUTED** with the harness in
[`../formal/experiments/rank/`](../formal/experiments/rank), which calls the
crate's own field, code, mixer, prover and verifier on verbatim copies of the
sources. Logs are in its `logs/` directory. "Recovery" means the stand-in
policy of §2.1. Data and packed weights are random vectors.

What is exact: a row that is nonzero on a verified kernel vector has
$`d_x \ge 1`$, and a printed rank is a certified lower bound on $`d_x`$. Rank 16
at level 0 and lanes $- 1$ at level 1 are the structural maxima. A verdict
"$d = 0$" or "class S" is one-sided probabilistic, with error about
$2^{-128}$ per row. Class B is reported only with an exhibited pair of inputs
that have the same view and different rows.

| Run | Log | Transcripts | Result |
| --- | --- | ---: | --- |
| Round 1: Recovery stand-in, `data_words` 30,720 and 20,000, and three other profiles | `recovery_*.log`, `margin_recovery_seed2.log`, `profile_*.log` | 16 by the harness README; these logs hold 15, the first run was not logged | Pad-rank 1126 for the stand-in (1130 and 1047 for the other two `data_words`); $d = 16$ at level 0 and lanes $- 1$ at level 1 for every unopened leaf; no class S, no class B; no two unopened rows of a tree agree on a kernel sample |
| Recovery scan, random weights | `r2_scan_recovery_seed2000_part{0,1,2}.log` | 600 | Pad-rank 1126, no clear-view leak on four data directions; 78,621,000 level-0 leaves all with $d = 16$; 39,304,800 level-1 leaves with $d = 7$ except 4 with $d = 6$; 0 class S, 0 class B; all 415,831 sibling nodes hidden |
| Recovery scan, zero weights | `r2_qzero_recovery_seed500.log`, `r2_qzero_recovery_seed501.log` | 167 | Pad-rank 1126; level 0 $d = 16$ except 8 leaves with 15 in one transcript; level 1 $d = 7$ except 3 leaves with 6; 0 S, 0 B |
| Pair ranks, Recovery | `r2_pairs_recovery_seed31.log` | 2 | About $3 \cdot 10^4$ pairs per transcript: pair rank 16 (level 0) and 7 (level 1) in every sampled pair; no two hidden rows agree on a kernel sample |
| Pair ranks, wide profile with 16 lanes in both trees | `r2_pairs_wide_seed41.log` | 2 | In-tree 16 and 15; cross-tree 16 in every sampled pair; no repeated row in the union of both trees on a kernel sample |
| Class-B positive controls, artificial mixer | `r2_control_seed7.log` | 9 | 9 of 9: exactly the constructed row is reported class B, all other leaves keep full rank |
| Mixer count | `r2_mixerstats_seed77.log` | 20 mixers | Every lane residue has hundreds of pads used by exactly one word of the residue |
| Small data, three profiles | `r2_sweep_*.log` | 62 | See §6.2 |
| Margin, Recovery | `margin_recovery_seed2.log` | 1 | With 56 extra level-0 rows or 100 extra level-1 rows all ranks are unchanged; with 57 extra level-0 rows every unopened leaf is still hidden but level-0 $d$ drops to 10, and with 131 extra level-1 rows $d$ drops to 5 in both trees; with 58 or 132 no kernel is left and the clear view itself leaks |

Totals for the Recovery geometry in round 2: 769 openings
(600 + 167 + 2), none with a class-B leaf, none with a $d = 0$ leaf, all
with pad-rank 1126 (`logs/r2_summary_recovery_all.txt`).

Points to read with care:

- **The pair clause of Good was checked on fewer transcripts.** "No two hidden
  rows agree on a kernel sample" certifies pair rank at least 1 for all pairs
  of a transcript. It was checked in the 16 round-1 openings and in the 5
  pair-rank runs (21 transcripts, 20 of them with a log), not in the
  769-transcript scans. Exact pair ranks were
  measured on sampled pairs only; $8.6 \cdot 10^9$ level-0 pairs exist per
  transcript.
- **The exceptions are position-driven identities.** The 7 transcripts that
  opened a level-0 position below 16 are exactly those with one level-1 leaf
  at $d = 6$. The one transcript that opened level-1 position 1 has 8 level-0
  leaves at $d = 15$; the explanation offered for this case (the same family
  of identities read from level 1 to level 0) was not verified row by row.
- **The controls test the classifier, not the protocol.** The control mixers
  repeat pads within a final lane and solve the scales as a function of the
  target row; `Layout::visit` cannot output them. Controls B and C replace
  only the mixer and reuse the view functionals of control A. In controls A
  and B the clear view has no leak on four data directions and pad-rank 1126,
  as in honest transcripts, while one unopened row is class B. So leak-freeness
  of the clear view at fixed challenges does not imply the row condition. In
  control C the clear view itself leaks one dimension.
- **Pad-free rows are excluded for the real mixer, for 20 seeds.** If a pad
  outside a lane's residue is used by exactly one word of that residue, its
  coefficient in the lane is a nonzero scale times a weight, so the lane is
  not pad-free when the weight is nonzero (**PAPER**, one line, unreviewed).
  All weights are nonzero for level-0 rows from 2,048 and level-1 rows from
  256 (asserted on 500 random rows per mixer; in general **PAPER**), so the
  statement is about those rows. The count shows 702
  to 807 such pads per level-0 residue and 467 to 562 per level-1 residue.
  This excludes the class-B form of controls A and C only. The form of
  control B, a row that agrees on the pad image with a combination of view
  rows, is the open case.
- **Zero weights.** Packed weights enter the functionals only multiplied by
  the first batching scalar (**READ**). Under the paper steps of L8, a
  transcript run with zero weights certifies its own combinatorial datum for
  every weight vector. Those paper steps are not checked by the program.

### 5.5 What the samples bound

With $n$ independent transcripts and no bad one, the one-sided 95% upper
bound on the probability of a bad transcript is $1 - 0.05^{1/n}$: 0.50% for
the 600 random-weight transcripts and 0.39% for all 769 (arithmetic **LEAN**
`Numbers.sampling_bound`). This is a statement about one stand-in profile with
fresh random seeds. It says nothing about events of probability $2^{-80}$,
some of which are known to exist (§6.3), and it would not see a class-B
mechanism tied to rare position or pad-selection patterns.

## 6. The intuition "unopened leaves have plenty of entropy"

### 6.1 Where it holds

On the Recovery geometry, in every sampled transcript, every unopened
level-0 row keeps 15 or 16 free field dimensions (at least 1,920 bits) and
every unopened level-1 row keeps 6 or 7 of 8 (at least 768 bits), given the
clear view and the whole data vector. **COMPUTED**, §5.4. If such ranks held
on all good transcripts, the query-dependent hash terms of Theorem 1 would be
of order $Q/2^{256}$, the same order as with salts; the collision term
$\delta$ is separate (§7).

The intuition is also correct as a general principle: Lemma L5 says that
unpredictable rows hash to digests that look uniform. What the intuition
leaves out is that the entropy must be conditional on the entire rest of the
view and on the witness, for every unopened row, on all but a negligible
fraction of transcripts, and that rows without entropy must be computable by
the simulator.

### 6.2 Where it fails literally: small data

At `packed_log` 15 the outcome depends only on $B$, the number of occupied
128-word blocks. **COMPUTED** (`logs/r2_sweep_*.log`, 62 transcripts, and one pair-rank run):

| Profile | All level-1 leaves class S | Transition ($B$: level-1 $d$) | $d = 7$ from |
| --- | --- | --- | --- |
| Recovery slack `6-8~14-10` | $B \le 22$ | 23: 3; 24: 6 | $B = 25$ |
| Default slack `6-8` | $B \le 24$ | 25: 1; 26: 6 | $B = 27$ |
| `4-7~12-11` | $B \le 29$ | 30: 4 | $B = 31$ |

Below the boundary the whole level-1 message is determined by the proof, and
every unopened level-1 leaf has zero entropy. No leaf was class B in these
runs, so the leaves are public rather than dangerous, but only a simulator
that recomputes the level-1 tree from the clear view handles them. This is
true with salts as well; with salts the simulator does not need to care.

`Policy::new(15,[6,8],18,3,3200,None)` is accepted and leaves exactly one
free field element in the whole level-1 message: every unopened level-1 leaf
has $d = 1$ and every sampled pair has pair rank 1
(`logs/r2_pairs_default_slack_data3200_seed912.log`). All 65,506 unopened
level-1 leaves are then functions of one unknown element of $F$. Nothing in
`Policy::new` distinguishes this policy from a generic one. The values
$d = 6$ at $B = 24$ and $B = 26$ occur although the level-1 message has more
than 6 free dimensions; this is unexplained.

The Recovery stand-in has 236 occupied blocks and is far from these
boundaries.

### 6.3 Where it fails literally: position clustering

**PAPER** estimates for Recovery
([review-attack note §2.2](../formal/notes/review-attack.md)):

- With probability $2^{-80.4}$ at least 7 of the 37 level-0 positions fall in
  $[0, 8)$, and then level-1 leaf 0 is class S.
- With probability $2^{-80.1}$ at least 7 level-0 positions fall in
  $[16, 32)$ and level-1 row 2 or 3 is opened, and then a single-leaf sibling
  node is recomputable from the proof.

So "every unopened leaf is hidden" fails with probability about $2^{-80}$ per
Recovery proof. These leaves are class S, because the relations behind them
are identities on the message space, and they are harmless only because the
simulator computes class-S leaves. Partial losses are common: a level-0
position below 16 occurs in 0.45% of proofs and lowers $d$ of level-1 row 0
or 1 from 7 to 6, as observed in 7 of 769 transcripts.

More generally, for every $j$ an opened level-0 row at a position below
$8 \cdot 2^j$ gives one public linear relation among level-1 rows
$0, \dots, 2^j - 1$. **PAPER.** All such relations are identities in $m$,
hence class S and never class B.

### 6.4 Where class B could come from

Every degeneracy observed is an identity on the message space and is class S.
Class B needs a relation that holds on the pad image $G F^{2048}$ but not on
$U$, that is, a coincidence created by the mixer. Theorem C (§5.3) describes
the only generic mechanism for a scale-free view, and the cheapest instance
found has probability below $2^{-15000}$ (**HEURISTIC** estimate). For non-generic scales Theorem R gives $2^{-99.4}$. What is
missing is a bound on the probability, over pad selection and positions, that
the generic mechanism applies.

### 6.5 Why BCS and BEEP do not give it for free

- **BCS** derives all hiding of the Merkle layer from the salt (Lemma 3.4 of
  [BCS][bcs]). Its simulator draws unopened digests without looking at the
  rows, and its proof makes no use of row entropy. **CITED.** Removing the
  salt removes the hypothesis of that lemma.
- **BEEP** §4.2 adapts Zook's folding and code switching without its
  zero-knowledge layer, and **BitZ** §7.3 reports an instantiation without
  zero knowledge. **CITED**, as already noted in
  [`protocol.md` §10](protocol.md#10-zero-knowledge). Neither contains an
  argument to follow.
- **The precedent is Zook, Appendix B**, "hiding Merkle commitments without
  salts" ([Zook][zook]). **CITED.** Lemma B.1 shows that every unopened
  column keeps residual entropy, and Lemma B.2 turns that into hiding of
  position-bound leaf digests in the random-oracle model. The hypotheses are:
  each row polynomial has its own $t + 1$ uniform lowest coefficients, used
  nowhere else, for $t$ openings; every oracle gets fresh randomness; the
  leaf hash includes the position. Hinoki meets none of the three as
  implemented: its pads are reused across words, lanes and levels by the
  compact mixer, the level-1 oracle has no fresh randomness, and the leaf hash
  has no position. Level 0 has 128 pad coefficients per lane against 37
  openings, entangled by reuse; level 1 has 16 against 28.

The Zook-style statement is machine-checked in an idealised single-lane form:

- **L10 (single lane). LEAN** in
  [`RandomPoly.lean`](../formal/HinokiZK/RandomPoly.lean). For
  $`p_c = m + Z \cdot \sum_i c_i X^i`$ with $t + 1$ uniform coefficients $c$ and
  $t$ distinct opened points where $Z$ is nonzero, the value at any further
  such point is exactly uniform given the openings, for every message $m$
  (`HinokiZK.residual_uniform`). With exactly $t$ coefficients the further
  value is a deterministic function of the openings and the message
  (`new_eval_eq_lagrange`, `card_new_values_eq_one`). The threshold $t + 1$
  is sharp.
- **Unconditional idealised theorem. LEAN**
  `HinokiZK.Main.idealised_position_bound`. For that polynomial with
  position-bound leaves, every $q$-query adaptive distinguisher has advantage
  at most $`q/|F|`$ between real and uniform digests of the unopened
  evaluations, for every message and with no rank hypothesis.

This is not a statement about Hinoki. It shows what kind of design makes the
row condition a theorem. The multi-lane form of L10 (Zook Lemma B.1 with $K$
lanes and one revealed combination) is **CITED** and not formalised.

## 7. Bounds for the Recovery parameters

Inputs: 37 and 28 queries, $2^{17}$ and $2^{16}$ rows, 16 and 8 lanes. The
ranks are **COMPUTED** inputs from §5.4, valid on the sampled transcripts;
the arithmetic is **LEAN** in
[`Numbers.lean`](../formal/HinokiZK/Numbers.lean).

| Quantity | Value | Status |
| --- | --- | --- |
| Unopened leaves $`n_{\mathrm{un}}`$ | $131{,}035 + 65{,}508 = 196{,}543$ | **LEAN** `unopened_total` |
| $\gamma$ at $d = 16$ and $d = 7$ | $131{,}035 \cdot 2^{-2048} + 65{,}508 \cdot 2^{-896} < 2^{-879}$ | arithmetic **LEAN** `gamma_measured_rat`, `gamma_measured_weighted`; ranks **COMPUTED**, and 15 sampled leaves had $d = 15$ or $6$ |
| $\gamma$ if only $`d_x \ge 1`$ is known | $196{,}543 \cdot 2^{-128} \le 2^{-110.4}$ | **LEAN** `gamma_worst_case` |
| the same with the per-node refinement | $746 \cdot 2^{-128} < 2^{-118.4}$ | **LEAN** `gamma_per_node`; refinement **PAPER** only |
| the same with a position-bound leaf hash | $2^{-128}$ per query | **LEAN** `Main.unsalted_leaf_hiding_position_bound` |
| $\delta$ at pair rank $\ge 1$ | $(\binom{131035}{2} + \binom{65508}{2}) \cdot 2^{-128} < 2^{-94}$ | arithmetic **LEAN** `delta_pair_rank_one`; pair rank $\ge 1$ **COMPUTED** on the 21 transcripts where it was checked (§5.4) |
| $\delta$ at the sampled pair ranks 16 and 7 | at most (pairs) $\cdot 2^{-896}$ | **COMPUTED** on sampled pairs only |
| $`k_0`$ | 2,048 bits if $`\operatorname{rank}(R_{j_0} G) = 16`$ for all but a negligible fraction of mixers; rank 16 on every sampled mixer ($`\operatorname{rank}(R_x G) \ge d_x`$) | **COMPUTED** on samples |
| $`\varepsilon_{\mathrm{prg}}`$, $`\varepsilon_{\mathrm{fs}}`$ | order $Q/2^{256}$ | **PAPER** |
| Schwartz–Zippel term of L8 | $< 2^{-90.6}$ | arithmetic **LEAN** `sz_union`; applies per certified combinatorial datum |
| Schwartz–Zippel term of Theorem R | $< 2^{-99.4}$ | arithmetic **LEAN** `scale_sz_union`; theorem **PAPER** |
| $\beta$ | no cryptographic bound; class-B part $\le \Pr[\lnot\mathrm{Hall}] + 2^{-99.4}$ with $\Pr[\lnot\mathrm{Hall}]$ open; sampled class-B rate $\le 0.39\%$ at 95% | **OPEN** / **PAPER** / **COMPUTED** |
| $`\varepsilon_{\mathrm{int}}`$ | no bound | **OPEN** |

A correction to the consolidated analysis: it quotes $2^{-118.5}$ for
$746 \cdot 2^{-128}$. The exact value is about $2^{-118.46}$, so $2^{-118.5}$
is a rounding and not an upper bound; `Numbers.gamma_per_node` proves
$< 2^{-118.4}$.

Reading of the table. If A4 and A5 held and the ranks $d = 16$ and $d = 7$
held on all good transcripts, the bound of Theorem 1 would be

```math
\varepsilon_{\mathrm{int}} + \beta + (Q_L + n_S + 65) \cdot 2^{-879} + \delta + O(Q / 2^{256}) .
```

On the sampled transcripts $`n_S = 0`$. The sampled exceptions with $d = 15$
or $d = 6$ change the exponent only slightly: with $d \ge 6$ on level 1 the
level-1 part of $\gamma$ is at most $`65{,}508 \cdot 2^{-768} < 2^{-752}`$. Two
points deserve attention.

- **The collision term is the weak hash term.** With only pair rank
  $\ge 1$ established, $\delta < 2^{-94}$ is a constant per proof that does
  not shrink with fewer queries. The sampled pair ranks suggest it is far
  smaller, but the minimum over all pairs was not computed. A position-bound
  leaf hash removes this term entirely (§8).
- **The measured ranks are not a worst case.** An accepted policy exists with
  $d = 1$ for a whole tree (§6.2), where the hash term is about
  $`Q_L \cdot 2^{-112}`$ for that tree and all its leaves fall to one 128-bit
  guess.

For comparison, with independent uniform 256-bit salts and no hypothesis on
the rows, replacing $n$ leaf digests by uniform ones costs
$n(n - 1 + q)/2^{256}$. **PAPER**; this was formalised in an earlier Lean
development that is no longer in the repository.

## 8. Requirements, recommendations, and cost

### 8.1 What must be true of an unsalted implementation

For Theorem 1 to apply to an implementation, all of the following must hold.
Each is a hypothesis of the theorem or a fact used in its proof.

1. The unsalted leaf hash has its own personalisation, distinct from the node
   hash, the transcript and the expanders (A1).
2. The pad seed, the mask seeds and the mixer seed are fresh and independent
   for each proof (A2). A stuck or replayed RNG voids every statement here;
   this is equally fatal with salts.
3. Only binding and the BEEP opening read the masked message, and every
   disclosure is linear in it (A3). Any new disclosure changes $V$ and must be
   re-examined. This was read for the stock path only.
4. $`R_0`$ is absorbed before any challenge is drawn in every transcript, and
   grinding uses the first valid nonce (A3).
5. Both mixer rules stay in force. Proposition F shows the rule
   `pad % final_lanes != lane` is needed for the clear view, with or without
   salts.
6. The profile satisfies the row condition (A5). No check in the code
   establishes this. The mask-related tests in `Policy::new` are counts
   (`view_count() <= 2048` and a bound on occupied blocks), which are far from
   sufficient.

### 8.2 Recommendations

None of these has been applied or tested.

1. **If salts are removed, bind the position into the leaf hash.** Hash the
   tree level and the row index, and ideally a per-proof public tag such as
   the mixer seed, into the leaf under a new personalisation. Then L5p
   applies: the union factor over leaves and the collision term $\delta$
   disappear, pair ranks are not needed, and cross-proof terms vanish with the
   tag. The hop becomes $`q \cdot |F|^{-d}`$ when every hidden leaf has
   excess at least $d$ (**LEAN**
   `HinokiZK.Main.unsalted_leaf_hiding_position_bound`). That statement covers
   the hidden leaves only, and $q$ counts the hashes of opened and class-S
   rows as well, so $`q = Q_L + n_S + |I|`$. The cross-proof claim is **PAPER**
   (sketch). The class-B clause of the row condition is still needed: a
   position in the hash does not hide a row that is fixed by the view and the
   witness. Whether BLAKE2s parameter-block
   fields can carry the position without an extra compression was not checked
   against the SIMD hashing code.
2. **Add an explicit rank margin to `Policy::new`.** The residual pad
   dimension is currently protected only by three structural dependencies
   (the claim relation, the last-fold DEEP samples, the zero final words). A
   rule such as `view_count + 2 * lanes <= PAD_WORDS` makes the margin
   explicit. It is a necessary condition, not a proof obligation that implies
   the row condition. The measured margin for Recovery is a kernel of
   dimension 922.
3. **Ship the rank harness as a per-profile test.** Run it with the real
   `data_words`, with the zero-weight mode and the class-B controls, and
   include the pair check. It certifies the sampled transcripts and detects
   small-data and $d = 1$ policies; it does not bound $\beta$.
4. **Reject or document small-data policies.** Policies below the boundaries
   of §6.2 have a publicly recomputable level-1 tree, and policies just above
   them have minimal entropy.
5. **Intermediate option: keep salts on the level-1 tree only.** Level 1 is
   the tight tree: no fresh randomness, lanes $- 1$ free dimensions, entirely
   class S for small data. Level 0 holds two thirds of the leaves and 37 of
   the 65 salts. The row condition would then be needed for level 0 only. This
   variant was not analysed separately.
6. **To make the claim provable: a hiding lane (proposal P1). PAPER**
   ([beta-research note §7](../formal/notes/beta-research.md)). Add to each
   tree one lane that encodes a fresh uniform polynomial of degree below
   queries $+ 2$, used only in the leaf and in opened rows. Then for all
   unopened $x \ne y$, $`\Pr[\text{row}_x = \sigma \mid \text{everything else}] \le 2^{-128}`$
   and $`\Pr[\text{row}_x = \text{row}_y] \le 2^{-128}`$, so the row condition
   holds with $\beta = 0$ for every profile and data size. The single-lane
   core of the argument is **LEAN** (`HinokiZK.residual_uniform`, applied with
   one more conditioning point for the pair statement); its application to
   the hiding lane in the novel basis is **PAPER**. The cost
   is 16 bytes per opened row, 1,040 bytes for Recovery against 2,080 bytes of
   salts (**LEAN** `Numbers.hiding_lane_bytes`), and one more lane to encode.
   This is a $(t+2)$-wise independent 128-bit salt, not a free removal. It is
   a design proposal: not implemented, not measured, and its soundness is
   argued only informally (the lane is unconstrained, like a salt). The
   Zook-style alternative of dedicated low pad coefficients does not fit
   level 1 within 2,048 pad words (sketch only).

### 8.3 Cost and benefit of removing the salts

- **Benefit.** 65 salts of 32 bytes are 2,080 bytes, between 3.3% and 3.4% of
  the reported 62,894-byte Recovery proof (**LEAN** `Numbers.salt_bytes`,
  `salt_fraction`; proof size from
  [`protocol.md` §9](protocol.md#9-application-circuits-and-reported-performance)).
  Leaf hashing gets shorter inputs; an estimate of about 31% fewer tree-hash
  compressions was derived by counting and not measured.
- **Cost.** One more unproved hypothesis, A5, on top of A4. With salts, the
  Merkle layer is hiding for any row contents; without them, hiding depends
  on a rank property of the compact mask that no check enforces, that fails
  for some accepted policies, and for which only sampled evidence exists.
- **Assessment.** If the goal is a proved zero-knowledge statement, the
  current evidence does not justify removing the salts: the saving is 3.3% of
  the proof and the price is an open hypothesis that salts make unnecessary.
  If the goal is a design that is expected to be zero knowledge in practice,
  the sampled ranks for Recovery are consistent with large entropy margins,
  and recommendations 1 to 4 reduce the exposure. The hiding lane of
  recommendation 6 keeps half the saving and removes A5.

## 9. Open problems

1. **$\beta$ (A5).** No bound on the probability that some unopened row is
   class B. The cleanest open form is $`\Pr_\omega[\lnot\mathrm{Hall}(\omega)]`$
   of §5.3: a finite statement about the supports of the scale-free view
   functionals relative to the random pad selection, with no scales, data or
   hashes. Candidate routes are lower bounds on generalised Hamming weights
   of the view code, or a random-partition argument over the pad selection.
2. **$`\varepsilon_{\mathrm{int}}`$ (A4).** Clear-view zero knowledge with
   the compact mask, open with salts as well. The harness finds no clear-view
   leak at fixed challenges in any sampled transcript, which is evidence for
   a necessary condition only.
3. **Minimum pair rank.** Certified $\ge 1$ on 21 transcripts (16 round-1 openings
   of several geometries and 5 pair-rank runs) and measured on sampled pairs. Not needed with a position-bound leaf hash.
4. **The real Recovery `data_words` and the device key-switch geometry.**
   Neither is in this repository.
5. **Lowmem and device prover paths.** Not read, not exercised.
6. **Several proofs.** A sketch exists
   ([synthesis note §5.4](../formal/notes/synthesis.md)): apply L5 to the
   union of all proofs' leaves; the hit term gains a factor $T$ for $T$
   proofs and cross-proof row pairs enter the collision term. It is not
   written out as hybrids. A per-proof tag in the leaf hash removes the
   cross-proof terms.
7. **Formalisation gaps.** The averaging step, the PRG and Fiat–Shamir hops,
   node-hash accounting, the multi-lane form of L10, Theorems R, T, C and
   Proposition F are not machine-checked. Rado's theorem is cited. The degree
   fact behind Theorem R is read from the code and not asserted by the
   harness.
8. **Unexplained computations.** Why $d = 6$ occurs at 7 or 9 free level-1
   dimensions (§6.2); a row-by-row check of the 8 level-0 leaves with
   $d = 15$ (§5.4).
9. **The per-node refinement.** Its equality event rests on one paper
   derivation and should be either formalised or left unused.

## References

- Eli Ben-Sasson, Alessandro Chiesa, and Nicholas Spooner. *Interactive
  Oracle Proofs*. TCC 2016-B. [Paper][bcs]
- Alessandro Chiesa, Giacomo Fenzi, and Guy Weissenberg. *Zero-Knowledge
  IOPPs for Constrained Interleaved Codes* (Zook). Lemma 3.29, and Appendix B,
  "Hiding Merkle commitments without salts", Lemmas B.1 and B.2. Linked as in
  [`protocol.md`](protocol.md). [Paper][zook]
- Remco Bloemen and Albert Garreta. *BEEP: IOPPs from List Decoding with
  Better Elimination of Pretenders*. Cryptology ePrint Archive, 2026/2930,
  §4.2. [November 2026 revision][beep]
- Remco Bloemen, Albert Garreta, Marcin Kostrzewa, Shreyas Londhe, Lev
  Soukhanov, and John Wu. *BitZ: proofs and commitments in arbitrary rings
  through binary fields*. Cryptology ePrint Archive, 2026/2141, §7.3.
  [November 2026 revision][bitz]
- R. Rado. *A theorem on independence relations*. Quarterly Journal of
  Mathematics, 1942. Used in defect form in Theorem T.
- Lean development and its theorem map:
  [`../formal/README.md`](../formal/README.md).
- Rank harness, commands and logs:
  [`../formal/experiments/rank/README.md`](../formal/experiments/rank/README.md).
- Working notes, including the consolidated analysis, the research on
  $\beta$ and the second round of experiments:
  [`../formal/notes/`](../formal/notes).

[bcs]: https://eprint.iacr.org/2016/116
[beep]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf
[bitz]: https://opencryptology.org/2026/2141/versions/20261128T184948Z.pdf
[zook]: https://opencryptology.org/2026/391
