# us-lean: machine-checked hash-level core of the soundness argument for removing the level-0 salts

> **Corrected after review.** This note was corrected by the consolidation according to
> `us-review.md`; the consolidated statement is `unsalt-sound.md`, which wins wherever the two differ.
> Corrections made in this note: section 4 item 6: an exact zero-loss relabelling reduction from a P_h prover to a P prover DOES exist on
> paper (`us-proof.md` 3.1 and Remark R5, `us-model.md` Lemma E, re-derived in `us-review.md`). It is not in
> Lean. The reviewer ran `#print axioms` on all 50 theorems of the file (44 use the three standard axioms,
> 6 use none); the count of 19 below is this note's own check of the headline theorems.

File: `/home/user/common/crates/hinoki/formal/HinokiZK/UnsaltSound.lean` (1,142 lines when this note was written; 1,151 after the consolidation extended the header comment; new) plus one
import line in `/home/user/common/crates/hinoki/formal/HinokiZK.lean`. `lake build` passes (6,729 jobs).
No `sorry`, `admit`, `native_decide`, no new axioms: `#print axioms` on the 19 headline theorems gives
only `propext`, `Classical.choice`, `Quot.sound` (script:
`/tmp/claude-0/s/819529963963/scratchpad/us/lean/ax.lean`). No Rust source touched, nothing committed.

Status words: LEAN = machine-checked, exactly the statement given. PAPER = argument sketched here, not
machine-checked, to be written/checked by the paper line. CODE = read in the source by me. OPEN = not
established by anyone as far as I know.

## 0. What this file is and is not

It is a set of abstract statements about hash trees and about a uniformly random function queried
adaptively. Nothing in it mentions Hinoki's interactive protocol, the Fiat-Shamir transform, BLAKE2s,
or the proximity test. It does NOT prove that P_h (or P) is sound. It proves the hash-level steps that
a BCS-style argument "accepting proof => (hash accident) or (cheating strategy for the underlying
interactive oracle proof)" needs, in a form in which the salt visibly plays no role, and it gives the
hash-accident probability with explicit constants.

I found no written soundness proof of the salted protocol P in the files I read (my reading was limited
to `src/pcs/commitment.rs`, `src/suite.rs`, parts of `src/pcs/beep/mod.rs` and `formal/notes/hybrid.md`;
I did not search the whole repository for one, the other lines should confirm).

## 1. Code facts I read and used for the model (CODE)

* `src/pcs/commitment.rs` l.845-876 `verify(root, leaves, positions, hashes, siblings)`: depth is fixed
  by the verifier (`leaves.ilog2()`), positions strictly increasing and `< leaves`, sibling count
  checked exactly; at each level `position & 1 == 0` gives `hash_node(hash, sibling)`, else
  `hash_node(sibling, hash)`. So the position enters the node chain through the left/right order; this
  is the `Bool` of a path entry in the Lean model (`true` = right child).
* l.451-458: node hash personalisation `HinokiN1`, salted leaf `HinokiA1`; an unsalted `HinokiL1` leaf
  exists under `#[cfg(test)]` only. `hash_salted_leaf(row, salt)` = BLAKE2s[A1](salt || row bytes)
  (l.607-611). `hash_node(l, r)` = BLAKE2s[N1](l || r), exactly one 64-byte block (l.445, l.596).
  `src/suite.rs` l.20-31: transcript/derived digests use personalisation `HinokiS1` and a
  length-prefixed label.
* `src/pcs/beep/mod.rs` l.950-962: the verifier reads siblings, then salts, both through
  `transcript.framed_bytes` (so in P the salts ARE absorbed into the transcript, before the batching
  challenge `gamma` of l.983 and before everything of the next level); the only use of a salt is
  `hash_salted_leaf(row, salt)`, whose output goes to `commitment::verify`. No other verifier check
  involves the salt.
* In P both trees use the same leaf personalisation `HinokiA1`; they are separated by input length only
  (288 bytes for 16 lanes, 160 for 8). In P_h (unapplied diff, `hybrid.md` (H1)) the level-0 leaf is
  BLAKE2s[`HinokiB1`](tag(i) || row), 288 bytes, tag(i) occupying the former salt slot.

Not read by me: the transcript internals, proof decoding, `src/proof/`, the diff under `models/hyb/`
beyond its first hunks.

## 2. Theorems, in words, and the paper step each discharges

### 2.1 Paths and binding (section 1 of the file)

Model: `Leaf`, `D` arbitrary types; `hL : Leaf -> D`, `hN : D x D -> D`; a path is a list of
(position bit, sibling) from the leaf upward; `Accepts hL hN root l p` iff folding `hL l` up `p` gives
`root`. The depth is the length of the path (any depth). `IsColl h (a,b)` := `a != b` and `h a = h b`.

* `binding` (LEAN). Two accepting openings of one root, same position bits, different leaves: the
  computable function `findColl hL hN l l' p p'` returns `some c`, and `c` is a collision of `hL`
  (case `inl`) or of `hN` (case `inr`). `findColl` evaluates `hL`, `hN` only at points the verifier
  evaluates. Discharges: "Merkle binding from collision resistance, with an explicit reduction".
  Does not say: anything about multiproofs (see `pt_binding`), or that collisions are hard to find.
* `binding_of_injective` (LEAN). Corollary: if `hL` and `hN` are injective, the two leaves are equal.
* `position_swap` (LEAN). Exact statement of position binding by the node chain: if the SAME running
  digest with the SAME siblings is accepted at two different positions, then `hN` has a collision OR
  the path goes through a node whose two children are equal (running digest = sibling at some level).
  The second alternative is real (example in the file with an injective node hash) and is not a
  collision: an honest tree with two identical subtrees has it. So "the path for position i cannot be
  accepted at j != i without a collision" is FALSE as stated; what holds is the above. It does not
  matter for soundness: the verifier fixes the position, and `binding` holds at each fixed position.
  Remark for the unsalted tree: with a position-FREE unsalted leaf, two equal rows at sibling positions
  produce such a node; with salts or with the position tag of (H1) they do not (unless a leaf collision).

### 2.2 Salted leaves and the comparison (section 2)

* `salted_binding` (LEAN). Leaf hash `hLs : Salt x Leaf -> D`. Two accepting salted openings at one
  position with different leaves and ANY two salts give (via the same `findColl`) a collision of `hLs`
  on (salt, leaf) pairs or of `hN`. No hypothesis on the salts (not random, not secret, not equal).
* `fixedSalt_accepts_iff`, `fixedSalt_coll` (LEAN). If the unsalted leaf hash is the salted one at a
  constant salt `s0`, the unsalted verifier IS the salted verifier with the salt field forced to `s0`
  (definitional), and every collision of the unsalted leaf hash is a collision of the salted one. So for
  that variant binding of the unsalted tree follows from the hypothesis already used for the salted tree.
* `posBound_binding` (LEAN). The (H1) leaf: digest of (position, row), position recomputed by the
  verifier. Two accepted rows at one position give a collision of the leaf hash on two inputs with the
  same position component, or a node collision.

Comparison, what is and is not machine-checked. LEAN: both binding theorems are the SAME lemma
(`binding`) instantiated at `Leaf := Row` resp. `Leaf := Salt x Row`; the hypothesis set has the same
shape (no collision of the leaf hash on its inputs, none of the node hash); the salt appears in no
hypothesis other than as part of the leaf-hash input. NOT a theorem: "collision resistance of
BLAKE2s[HinokiB1] follows from that of BLAKE2s[HinokiA1]". P_h's leaf uses a new personalisation, so
its binding rests on collision resistance of BLAKE2s under that personalisation, a hypothesis of the
same kind but not the same statement. In the model where all personalisations are one function on
tagged inputs it is literally one hypothesis: `two_tree_binding` below.

### 2.3 Partial trees, one hash on tagged domains (section 3)

* `PT` = partial tree (bare digest | opened leaf | node), `PT.root`, `PT.leafAt` (position from the
  root downward), no shape restriction.
* `pt_binding` (LEAN). Two partial trees with equal roots, both with an opened leaf at the same
  position, different leaves: `hL` or `hN` has a collision. This is binding for MULTIPROOFS, provided
  (PAPER, not formalized) that an accepting run of `commitment::verify` on sorted positions is the
  evaluation of the root of such a partial tree of uniform depth with the opened leaves at the queried
  positions. That correspondence is by inspection of `walk`; I did not formalize `walk`.
* `coll_of_comp`, `cross_role`, `tagged_cross` (LEAN, one line each). If roles are `H` composed with
  encodings of disjoint ranges (tags), a digest valid in two roles, e.g. a leaf digest equal to a node
  digest, or a level-0 (B1) leaf digest equal to a level-1 (A1) leaf digest, is a collision of `H` on
  distinct inputs.
* `pt_compat_or_coll` (LEAN). Leaf and node hash = `H` on injective encodings with disjoint ranges.
  Two partial trees of ARBITRARY shapes with the same root are compatible (same shape and same leaves
  wherever both are explicit) or `H` has a collision. Stronger than `pt_binding`: no equal-depth
  assumption, so "a leaf passed off as an internal node" is covered.
* `two_tree_binding` (LEAN). One `H`, three roles (unsalted level-0 leaf `encB`, salted level-1 leaf
  `encA`, node `encN`, each injective): a binding break of the level-0 tree or of the level-1 tree is
  a collision of the same `H`.

What the model assumes about the code (PAPER/CODE to confirm): the byte encodings are injective
(fixed lengths: 288 / 160 / 64 bytes; `to_bytes` injective on field elements), and BLAKE2s with
different personalisations is treated as one function on (personalisation, message). Note that P itself
separates its two leaf roles only by length (same `HinokiA1`); P_h separates them by tag as well.

### 2.4 Uniformly random function, adaptive querier (section 4)

Model: `f : X -> D` uniform over all functions between finite types; a deterministic adaptive
algorithm is an `OTree X D alpha` (`done a | query r k`), `DepthLE q` = at most `q` queries per branch,
`queried f t` = list of queried points in order. All statements are counts over `f` (probabilities
after dividing by `|X -> D|`).

* `Bad ment f t h` (definition). `ment : X -> List D` lists the digests "mentioned" inside an oracle
  input. The run is bad if at some FRESH query the answer equals an earlier answer, or a digest
  mentioned by an earlier query, or a digest mentioned by that query itself.
* `bad_count` (LEAN). Conditional on any history `h`: `#{f agreeing with h, Bad} * |D| <=
  W m q |h| * #{f agreeing with h}` when every input mentions at most `m` digests.
  `W m q s = sum_{k<q} ((1+m)(s+k) + m)`; `W_closed`: `2 W m q s + (1+m) q = 2q(s+ms+m) + (1+m) q^2`.
* `bad_count_nil` (LEAN). From the empty history:
  Pr[Bad] <= ((1+m) q(q-1)/2 + m q) / |D|.
* `natBad_imp_Bad`, `collision_imp_Bad` (LEAN). Natural events imply `Bad`: a point whose first query
  returns the value of `f` at an earlier point, or a digest mentioned by an earlier point or by itself.
* `collision_count` (LEAN). Adaptive birthday bound: Pr[two distinct queried points have equal images]
  <= q(q-1) / (2|D|) (stated as `2 |D| #coll + q #F <= q^2 #F`). Attained for X = D = Bool, q = 2
  (example in the file). This is over FUNCTIONS, adaptively, not merely over answer vectors.
* `fixed_point_hit` (LEAN). `#{f | f x = d} * |D| = |X -> D|`: exactly 1/|D|.
* `guess_count` (LEAN). Adaptive version, any number of queries: an algorithm that outputs (x, d)
  has Pr[x never queried and f x = d] <= 1/|D|.

How these give the extraction-failure bound (PAPER; the union itself is already inside `bad_count`).
Take the combined experiment "prover makes its queries and outputs a proof; verifier then makes its
hash evaluations" as one `OTree` with q = Q_P + Q_V queries, and `ment` = the two children for a node
input, the roots absorbed for a transcript input, nothing for a leaf input (m = 2 if a transcript input
is charged with at most two roots). On a run that is not `Bad`: (i) distinct queried points have
distinct answers; (ii) if a node input (a, b) is in the log, any logged point with answer a or b was
first queried strictly BEFORE it; (iii) any logged point whose answer is a root was first queried
before the first transcript query absorbing that root. Hence the tree under each root is determined by
the log at the time the root is absorbed, and every later accepted opening (whose top node, by (iii),
and then all lower nodes and the leaf, by (ii), are already in that earlier log) agrees with it by
`pt_binding` / `binding` and (i). An opening that uses a hash input the prover never queried forces a
fresh verifier query to hit a mentioned digest, which is `Bad`. So
Pr[extraction fails] <= Pr[Bad] <= W m q 0 / |D|. Steps (ii), (iii) and "hence" are NOT formalized;
they need the verifier's query order (transcript absorption of a root before the Merkle check of that
root, true in `prove_or_verify` as far as I read l.937-962, to be confirmed) and a model of the
transcript as an oracle on whole prefixes (not read by me).
The salt enters none of this: a leaf input mentions no digest whether it is salt||row or tag||row; the
verifier makes the same number of hash evaluations in P and P_h.

### 2.5 Composition and arithmetic (section 5)

* `compose_count` (LEAN, a union bound). If accept => Bad or Win, Pr[Bad] <= b/B, Pr[Win] <= e/E,
  then Pr[accept] <= b/B + e/E.
* `soundness_compose` (LEAN). Coins = one random function. Hypotheses, all named:
  `hment` (at most m mentioned digests per input); `hd` (combined experiment makes <= q queries);
  `hRed` (REDUCTION: every oracle for which a false statement is accepted is Bad or lets the extracted
  strategy win the underlying information-theoretic game) -- PAPER, the whole BCS-type argument lives
  here and is not machine-checked; `hWin` (that game is won for a fraction <= e/E) -- ASSUMED, this is
  the round-by-round / state-restoration soundness of Hinoki's interactive oracle proof, for which I
  know no proof in the repository. Conclusion: Pr[accept false] <= W m q 0 / |D| + e/E.
  The theorem is parametric and blind to the salt: it applies verbatim to P and to P_h with the same
  W; the relative statement "P_h is as sound as P" is exactly as strong as the claim that `hRed` and
  `hWin` hold for both with the same e/E, which is PAPER.
* Arithmetic (LEAN): `W_two_le`: W 2 q 0 <= 2 q^2. `loss_le_pow`: q <= 2^k => W 2 q 0 <= 2^(2k+1).
  `loss_64`: q <= 2^64 => loss <= 2^-127 (as `W 2 q 0 * 2^127 <= 2^256`). `loss_77`: q <= 2^77 =>
  <= 2^-101. `loss_96`: q <= 2^96 => <= 2^-63. `loss_vacuous_128`: at q = 2^128 the bound exceeds 1
  (birthday barrier of a 256-bit digest; identical for P and P_h). `W_zero`: 2 W 0 q 0 + q = q^2.
  `verifier_hashes_le`: for query counts (38, 28) or (58, 33) and tree depths <= 24 the verifier's
  Merkle hash evaluations, counted without multiproof sharing, are <= 2^12; so Q_V is negligible
  against Q_P and q <= Q_P + 2^12 plus the transcript evaluations (not counted by me).
  The depths of the pinned trees were NOT checked by me; 24 is a generous hypothesis, not a code fact.

## 3. Non-vacuity (examples in the file)

`binding` hypotheses satisfiable with `findColl` returning a leaf collision (constant leaf hash) and a
node collision (constant node hash, by `decide`); injective `hL`, `hN` with an accepting opening exist
(D = Nat, Cantor pairing); the second alternative of `position_swap` occurs with an injective node
hash; injective disjoint encodings exist; `collision_count` instantiated at X = D = Bool, q = 2 gives
#coll <= 2 of 4 (attained); `Bad` is true for one oracle and false for another; `soundness_compose`
instantiated on a concrete one-query experiment; `W 2 3 0 = 15`.

## 4. What remains paper / open

1. OPEN/ASSUMED: soundness of the underlying interactive oracle proof (`hWin`), i.e. of the salted
   protocol's information-theoretic core. Everything here is relative to it.
2. PAPER: the reduction `hRed` (BCS-type extraction for a Fiat-Shamir transcript with two Merkle
   commitments, grinding, and the masked sumchecks), for P and for P_h.
3. PAPER: the correspondence multiproof walk <-> partial tree; injectivity and disjointness of the byte
   encodings; the verifier's query order used in 2.4 (ii)-(iii); the transcript as an oracle.
4. MODEL: BLAKE2s (with personalisations) as one random function; no quantum queries; one experiment
   (no multi-instance statement); deterministic adversaries (a randomized one is a mixture, not
   formalized).
5. NOT formalized and not claimed: knowledge soundness. The extractor of 2.4 is the standard
   straight-line one, but no extraction theorem is stated in Lean.
6. Difference between P and P_h that the hash-level theorems do not see and the paper line must treat:
   in P the level-0 salts are absorbed into the transcript before `gamma` (beep/mod.rs l.953), in P_h
   nothing is absorbed there; and the frame flag changes. CORRECTED after review: an exact "relabel the
   oracle" reduction from a P_h prover to a P prover with zero additive loss EXISTS ON PAPER: the
   transcript inputs are related by a fixed injection of byte strings (flip the frame bit; parse the
   position samples, which are in the string, and insert the salt records tag(i) after the level-0
   siblings): `us-proof.md` 3.1, `us-model.md` Lemma E, `us-review.md` section 1. It is NOT in Lean;
   formalising Lemma E (two abstract verifiers that touch a level-0 salt only through "leaf := H(salt,
   row)" and "absorb salt") is the natural next Lean target. Nothing in `UnsaltSound.lean` is that
   relative theorem.
