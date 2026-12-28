# unsalt-sound: soundness of Hinoki with the level-0 leaf salts removed (consolidated)

Question: is the hybrid protocol P_h (level-0 Merkle leaves without salt, under a personalisation of
their own; level-1 leaves salted as today; `hybrid.md` sections 1 and 9) as sound as the protocol in the
code, P?

This note consolidates five line notes and one adversarial review, all in this directory:
`us-code.md` (what the code does), `us-proof.md` (paper proof), `us-lean.md` (Lean file),
`us-impl.md` (the diff built and attacked), `us-model.md` (model questions and interactions),
`us-review.md` (review). The line notes carry the reviewer's corrections, each marked "CORRECTED after
review"; where a line note and this note differ, this note wins. Section 11 lists the corrections.

Repository `/home/user/common` at HEAD b0ef6e6. **The change is not in the code**: P_h exists as an
unapplied diff, and every run recorded here used scratch copies. Nothing under `crates/*/src` was
modified and nothing was committed. The only files this round added to the repository are
`formal/HinokiZK/UnsaltSound.lean`, one import line in `formal/HinokiZK.lean`, notes, experiment
sources and a documentation section.

Status words used throughout:

| word | meaning |
|---|---|
| LEAN | machine-checked by the Lean 4 kernel, for exactly the statement of the named theorem |
| PAPER | written argument, not machine-checked; who derived it is said |
| READ | fact about the implementation, read in the source |
| RUN / MEASURED | executed on scratch copies; evidence for those runs only |
| INHERITED | taken from a line note without an independent re-run or re-derivation |
| ASSUMED | a hypothesis, named |
| OPEN | neither proved nor refuted |

---------------------------------------------------------------------------------------------------
## 0. Verdict

1. **Removing the level-0 salts costs no soundness, relative to the salted protocol, in the
   random-oracle model.** For the three pinned geometries the statement is exact: every prover against
   P_h is converted into a prover against P that convinces the salted verifier of the same statement
   with exactly the same probability, with no additive loss. The reason is one sentence: an unsalted
   proof is a salted proof whose prover chose salt_i = tag(i), and the salted verifier accepts any salt.
   This is a PAPER proof (two independent derivations and one re-derivation by a reviewer). It is not
   machine-checked.
2. **Nothing absolute is established, because nothing absolute exists for P.** The repository has no
   soundness proof of the salted protocol (READ: `docs/protocol.md` section 11, `docs/piop.md`,
   `CHANGELOG.md`). "P_h is as sound as P" is therefore the strongest statement available, and it says
   nothing about how sound P is. Section 9 lists what P's soundness is assumed to be.
3. **What is machine-checked is the hash-level core only**: Merkle binding at a fixed position for
   salted, fixed-salt and position-bound leaves, partial trees, and counting bounds for a random
   function (50 theorems, standard axioms only). None of it is the relative theorem of item 1.
4. **Knowledge soundness**: P claims none in writing; the applications need it. The reduction transfers
   any extractor for P that handles randomised stateful provers to P_h with the same knowledge error.
5. **No attack was found** on the patched verifier: 0 accepted of 918,724 mutated or maliciously
   produced proofs (one line, INHERITED), 0 accepted under nine wrong leaf rules and 11,410 further
   wire and statement mutations (reviewer, RUN), 0 accepted of 148,773 further mutants in the final
   audit (RUN, section 5.4). Tests of this kind cannot find an attack that needs a designed false
   codeword or a hash collision.
6. **The salt removal is not free of consequences elsewhere**: zero knowledge (the subject of
   `docs/zk-unsalted.md`) and, through it, simulation extractability, which is the notion the two
   deployed uses (signatures of knowledge) rely on. Those are not soundness questions and are not
   settled here.

---------------------------------------------------------------------------------------------------
## 1. The theorem

### 1.1 Protocols and game

P: the protocol of `crates/hinoki/src` for one fixed key. P_h: P with the diff of `hybrid.md` section 9,
for the same relation and policy; its key differs from the P key in one bit of the frame byte (flags
0xe0 against 0xc0). V, V_h: the two verifiers. In P_h:

* the level-0 leaf digest is BLAKE2s-256 under personalisation `HinokiB1` of tag(i) || row, where
  tag(i) is the row position as u64 little endian followed by 24 zero bytes (32 bytes, the slot the
  salt had) and row is 16 field elements of 16 bytes each: 288 bytes;
* no level-0 salt is sent, read or absorbed into the transcript;
* the length pre-filter counts 32 q_0 fewer bytes;
* nothing else in the verifier changes (READ hunk by hunk, `us-code.md` section 5).

Game Snd_W(Pi, A), for a predicate W on statements: A has oracle access to the hashes and outputs a
statement x and a proof; A wins if the verifier of Pi accepts and W(x) holds. W = "x is not in the
language" is soundness; the theorem holds for every W. eps(Pi; Q) is the supremum of the winning
probability over adversaries with at most Q oracle queries.

### 1.2 Model M (ASSUMED)

BLAKE2s-256 under the three personalisations

* `HinokiS1` (H_S: all transcripts, work hashes, mixer, digests),
* `HinokiA1` (H_A: salted leaf),
* `HinokiB1` (H_B: unsalted leaf, new)

are three independent uniformly random functions on byte strings. Every other hash (`HinokiN1` node
hash, BLAKE2Xs roots and output blocks, keyed streams) is an arbitrary oracle independent of these
three; it may be a fixed function. Adversaries are classical, randomised, unbounded in time, and
bounded only in the number Q of oracle queries.

This is an idealisation of BLAKE2s, not a property of the code. P needs the same idealisation for
`HinokiS1` and `HinokiA1` already; the only addition is one more personalisation.

### 1.3 Hypothesis G (READ + RUN for the pinned geometries)

The level-0 and level-1 leaf inputs have different byte lengths. In the code: 32 + 16 x 16 = 288 bytes
at level 0 and 32 + 16 x 2^recursive_k at level 1, i.e. 160 bytes for `recursive_k = 3`. Every pinned
profile sets `recursive_k: 3` (READ: both orchard profiles and all gadget profiles; re-checked by the
consolidation with grep). `Policy::new` also allows 4, which gives 288 bytes at both levels; it appears
in three test profiles only. G is false there.

### 1.4 Statement (PAPER)

**Theorem (relative soundness, no additive loss).** Assume M and G. For every prover A_h against P_h
making at most Q oracle queries there is a prover B against P making at most Q + q_T oracle queries
such that for every predicate W

    Pr[ V_h accepts A_h's output (x, pi_h) and W(x) ]  =  Pr[ V accepts B's output (x, pi) and W(x) ].

Hence

    eps(P_h; Q)  <=  eps(P; Q + q_T),

with no additive term. q_T is the number of hash evaluations in one replay of the transcripts up to the
level-0 position samples (transcript hashes only, no Merkle hash); it is 0 if the game counts the
verifier's own queries. B's running time is that of A_h plus a linear overhead.

**Loss for the three geometries asked about:**

| geometry | level-0 / level-1 rows | queries q_0 / q_1 | leaf bytes | G | additive loss |
|---|---|---|---|---|---|
| Recovery 6-8~14-10, N = 2^16 | 262,144 / 131,072 | 38 / 28 | 288 / 160 | holds | 0 |
| Recovery 6-8~14-10, N = 2^17 | 524,288 / 262,144 | 38 / 28 | 288 / 160 | holds | 0 |
| key-switch authorization 4-7~12-11, N = 2^13 | 8,192 / 8,192 | 58 / 33 | 288 / 160 | holds | 0 |

Rows, query counts and lane counts: RUN by the reviewer (`Policy::security` in the patched crate) and
by a Python port (`us-code.md` 4.2). That the real pinned circuits have these sizes: READ for the
JoinSplit (2^16, orchard fixture constant); INHERITED from `hyb-scope.md` for 2^17 and 2^13.

### 1.5 Construction and proof

B runs A_h and answers its oracle queries from its own oracles (H_S, H_A, others):

| A_h asks | B answers |
|---|---|
| `HinokiB1` on a 288-byte input x | its own H_A(x) |
| `HinokiB1` on any other length | a private lazily sampled table |
| `HinokiA1` on a 288-byte input | a second private lazily sampled table |
| `HinokiA1` on any other length | its own H_A |
| `HinokiS1` on tau | its own H_S(phi(tau)), phi below |
| anything else | passed through |

When A_h outputs (x, pi_h), B replays the transcripts with the simulated oracle to obtain the level-0
positions i_1 < ... < i_q0 and outputs (x, pi), where pi is pi_h with the 32-byte strings tag(i_1), ...,
tag(i_q0) inserted where V reads the level-0 salts (after the level-0 siblings).

The map phi = iota o psi on byte strings:

* psi flips bit 5 (0x20) of the frame byte in every `HinokiS1` string that starts with the header of
  one of the five frame-bearing transcript labels and is long enough to contain that byte. The offset
  depends only on the label and the key, so psi is an involution.
* iota acts on strings with the BEEP opening label. It parses the position-sample records, which are in
  the string because squeezed bytes are written back into the transcript state, from an offset A that
  is a constant of the policy; it stops when q_0 distinct positions are collected; if the string
  reaches the end of the level-0 sibling records it inserts there the q_0 records
  `0x00 || 32 as u64 || tag(i_j)`. Otherwise it is the identity.
* iota is injective: the insertion point and the inserted bytes are functions of the prefix before the
  insertion point (`us-proof.md` 3.1, Claim 1). psi changes a byte below A, outside what the parse
  reads. So phi is injective.

Step 1 (the simulated oracles are exactly model M). H_S o phi is a uniformly random function because
phi is injective. Under G the P verifier evaluates H_A at 288 bytes only for level-0 leaves, and V_h
evaluates `HinokiA1` only at 160 bytes and `HinokiB1` only at 288 bytes. The simulated `HinokiA1` and
`HinokiB1` are assembled from disjoint parts of H_A and of two private tables, so the three simulated
functions are independent and uniform. There is no bad event.

Step 2 (the two verifiers decide alike). Run V on (x, pi) with B's oracles and V_h on (x, pi_h) with
the simulated oracles side by side. Each hash evaluation of V is the image of the corresponding
evaluation of V_h:

* level-0 leaf: H_A(tag(i) || row) against simulated `HinokiB1`(tag(i) || row), equal by construction;
* level-1 leaves (160 bytes), node hashes, BLAKE2Xs expansions: the same function on equal inputs;
* transcript strings: V hashes phi(tau) where V_h hashes tau. Before the level-0 siblings the strings
  differ in the frame byte only. After them V has absorbed the q_0 salts, which are exactly the records
  iota inserts, and V_h has absorbed nothing; V takes no digest between the siblings and the salts
  (the next finalisation is the batch work check);
* work checks hash (work label, digest, bits, nonce): another label, fixed by phi, on equal digests.

All other computations are the same code on equal values, and the wire lengths differ by the 32 q_0
inserted bytes. So the two runs take the same decisions. QED.

Outputs that cannot be converted (added by the final audit; PAPER, one author). The construction above
defines pi only when B's replay reaches the level-0 position samples. If V_h, replayed by B, rejects
before that point (malformed encoding, a failed check or work check, a short wire), B outputs (x, pi_h)
unchanged. Up to the place where V reads the level-0 salts the two verifiers read the same wire layout
and, by Step 2, make corresponding queries, so V reaches the image of the same failing check and
rejects, unless its length pre-filter has rejected already (the pre-filter of V expects 32 q_0 more
bytes). Both verifiers reject, and the equality of 1.4 is not affected. The line notes do not spell
this case out.

Who derived it: the injection and Step 2 in `us-proof.md` (3.1 to 3.3, written for a variant with a
secret k); the zero-loss simulation in `us-model.md` (Lemma E) and, as a sketch, in `us-code.md`
section 7, independently; the combination re-derived by the reviewer (`us-review.md` section 1). The
consolidation re-read the argument and the code lines 937 to 985 of `pcs/beep/mod.rs` and found
nothing to change.

Executed evidence for Step 2 (INHERITED from `us-proof.md` section 5; logs read by the reviewer, not
re-run): the translation was run with the crate's own code. 80 hybrid proofs (4 geometries x 20, among
them the three above) made under simulated oracles are accepted, after conversion, by the UNMODIFIED
salted verifier with real BLAKE2s; with either part of phi switched off 0 of 16 are accepted. That run
used the salts tag(i) xor K for a fixed nonzero K (the variant of 1.6), covers honest proofs only and
the BEEP opening and binding transcripts only. For the circuit and exchange transcripts the frame
offsets are READ, not run.

Re-run by the final audit (RUN, smaller): the same harness on fresh copies (stock tree from
`git archive HEAD`, hybrid tree from the delivered diff), with K = 0, i.e. with the salts tag(i) of 1.5
and not the shifted salts of 1.6: 24 of 24 converted hybrid proofs (4 geometries x 6) accepted by the
unmodified salted verifier with real BLAKE2s, each rejecting a wrong target; with iota off 0 of 6, with
psi off 0 of 6 (key-switch geometry and Recovery 2^16, 3 each). Same limits: honest proofs, opening and
binding transcripts only; an honest run never asks `HinokiA1` at 288 bytes, so the private tables of
1.5 are not exercised. The delivered `mkc.py` did not rebuild the author's tree as it stood (the
transcript field it reads was private); the one-word fix is applied to
`experiments/models/us/proof/mkc.py` and the rebuilt tree differs from the author's in the constant K
only.

### 1.6 Variants (PAPER)

**Without G (`us-proof.md` Theorem R).** Model M, no assumption on leaf lengths. B draws a secret
k in {0,1}^256 and answers `HinokiB1`(t || r), t a tag, with H_A((t xor k) || r); salts are tag(i) xor k.
The simulation fails only if A_h queries `HinokiA1` at a shifted tag:

    eps(P_h; Q) <= eps(P; Q + q_V) + delta_R,     delta_R = Q_A288 x min(n_0, Q_B + q_0) / 2^256,

Q_A288 = number of 288-byte `HinokiA1` queries of A_h and of the verifier (add q_1 when both trees
have 16 lanes), Q_B = `HinokiB1` queries, n_0 = level-0 rows, q_V = the queries of one verification.
With Q_A288 = Q_B = Q (exact rationals, `us/proof/nums.py`; first entry re-derived by the reviewer,
the rest INHERITED):

| n_0 | Q = 2^64 | Q = 2^100 | Q = 2^128 |
|---|---|---|---|
| 2^18 (Recovery N = 2^16) | 2^-174 | 2^-138 | 2^-110 |
| 2^19 (Recovery N = 2^17) | 2^-173 | 2^-137 | 2^-109 |
| 2^13 (key-switch authorization) | 2^-179 | 2^-143 | 2^-115 |

This is the statement to use if a profile with `recursive_k = 4` is ever pinned. For the pinned
geometries it is superseded by 1.4.

**Only the transcript hash idealised (`us-proof.md` Remark R0).** If only H_S is a random oracle and
all tree hashes are arbitrary fixed functions: eps(P_h; Q) <= eps(P^(B1); Q + q_T), no loss, where
P^(B1) is P with the level-0 leaf personalisation renamed to `HinokiB1`. Passing from P^(B1) to P is
then the assumption that BLAKE2s under `HinokiB1` is as good a leaf hash as under `HinokiA1`.

**Is the new personalisation needed for soundness?** No (`us-proof.md` R3): with `HinokiA1` reused for
the unsalted leaf, R0 applies with P^(B1) = P. The personalisation is there for the zero-knowledge
theorems. It also separates the two trees' leaves when they have the same length.

### 1.7 Knowledge soundness (PAPER, transfer only)

P claims no knowledge soundness in writing (READ). The transfer: let E be an extractor for P with
knowledge error kappa(Q) that works for **randomised, stateful** provers (B holds private tables; for a
rewinding extractor B's coins are fixed across rewinds). Then E run on B = B[A_h] is an extractor for
P_h for the same statement with knowledge error kappa(Q + q_T) under G, and kappa(Q + q_V) + delta_R
without G. The extracted object is the same function of the level-0 tree contents. No such E is known
to exist in writing.

### 1.8 What the theorem does not say

1. Any absolute bound. eps(P; Q) is OPEN in the repository.
2. Anything about BLAKE2s as it is. Outside M the two protocols differ by a personalisation constant,
   a public value in the salt slot and 38 (58) fewer absorbed messages; the claim becomes the heuristic
   that BLAKE2s with distinct personalisations behaves as independent functions.
3. Anything from collision resistance alone. There only Merkle binding is available (section 2), and
   the Fiat-Shamir step needs the transcript hash idealised in any case.
4. Quantum queries. Sketch only: phi composes with superposition queries; the private table for
   288-byte `HinokiA1` inputs must be a function B can evaluate in superposition (a 2q-wise independent
   function, or an unused `HinokiB1` oracle given to the P adversary and swapped on 288-byte inputs).
   Nobody wrote this out, and nothing is known about P in the quantum random-oracle model.
5. Simulation soundness, simulation extractability, non-malleability. These involve honest or
   simulated proofs and therefore the zero-knowledge property of P_h (section 7).
6. The converse (P bounded by P_h). Not claimed, not needed.
7. The diff as production code. It is unapplied and was exercised, not reviewed line by line.

---------------------------------------------------------------------------------------------------
## 2. Status of every statement

| statement | LEAN (theorem in `HinokiZK/UnsaltSound.lean`) | PAPER | INHERITED | ASSUMED | RUN / MEASURED |
|---|---|---|---|---|---|
| Relative soundness, no loss, under M and G (1.4) | none | yes: `us-proof` 3.1-3.3 + `us-model` Lemma E, re-derived in `us-review` 1; re-read line by line against the code by the final audit, which added the case of outputs that cannot be converted (1.5) | | M; G is READ + RUN | translation executed on honest proofs, BEEP transcripts: 80 / 80 accepted by the stock verifier, controls 0 / 16 (INHERITED run, salts tag xor K); 24 / 24, controls 0 / 12, with the salts tag(i) of 1.5 (final audit, RUN) |
| Relative soundness with loss delta_R, without G (1.6) | none | yes: `us-proof` Theorem R, Claims 1-3; re-derived by the reviewer | delta_R table except first entry | M | same run as above (it used this variant) |
| Remark R0 (only H_S ideal) | none | yes; re-derived | | H_S random oracle | |
| Knowledge-soundness transfer (1.7) | none | yes | | an extractor for P handling randomised stateful provers | |
| Merkle binding at a fixed position, any depth, explicit collision finder | `binding`, `binding_of_injective` | `us-proof` Proposition C | | | |
| The same with a salted leaf, no hypothesis on the salts | `salted_binding` | | | | |
| Unsalted leaf = salted leaf at a constant salt: same verifier, collisions transfer | `fixedSalt_accepts_iff`, `fixedSalt_coll` | | | | |
| Position-bound leaf (the diff's form) | `posBound_binding` | | | | |
| What replaying an opening at another position gives | `position_swap` | | | | |
| Binding for partial trees (multiproof abstraction) | `pt_binding`, `pt_compat_or_coll` | | | | |
| A digest valid in two roles is a collision of the one underlying hash | `coll_of_comp`, `cross_role`, `tagged_cross` | | | | |
| Both trees of P_h under one hash on tagged inputs | `two_tree_binding` | | | | |
| `commitment::verify` on sorted positions evaluates a uniform-depth partial tree with the opened leaves at the queried positions | none | READ + PAPER (`us-proof` Prop. C proof) | | | free-hash model, 79,008 position sets up to height 4 (`us/code/multiproof.py`); every position set of trees with 2 to 16 leaves, 2,020,255 bad inputs, 0 accepted (INHERITED) |
| Random function, adaptive deterministic querier: bad-event bound | `bad_count`, `bad_count_nil`, `natBad_imp_Bad`, `collision_imp_Bad` | | | | |
| Adaptive birthday bound q(q-1) / (2 \|D\|) | `collision_count` | | | | |
| Guessing an unqueried point: at most 1 / \|D\| | `fixed_point_hit`, `guess_count` | | | | |
| Union bound "accept false => Bad or Win" | `compose_count`, `soundness_compose` | | | its hypotheses `hRed` (the whole BCS-type reduction) and `hWin` (soundness of the interactive oracle proof) are NOT proved for Hinoki | |
| Arithmetic of the hash term | `W_closed`, `W_two_le`, `W_zero`, `loss_le_pow`, `loss_64`, `loss_77`, `loss_96`, `loss_vacuous_128`, `verifier_hashes_le` | | | tree depth at most 24 in `verifier_hashes_le` is a hypothesis, not a code fact | |
| Random-oracle Merkle extraction does not use the salt; hash terms (Q_N^2 + Q_L^2) / 2^257 + (Q_N + Q_L)(2 Q_N + Q_R) / 2^256 | counting core only (`bad_count`) | `us-proof` Lemma A, Theorem B2; re-derived | | random oracles for node and leaf hash | |
| Code facts of section 4 | none | | | | READ by two or more readers each (section 4) |
| Diff applies; hinoki suite 209 passed / 0 failed / 1 ignored after regenerating digests and fixtures | | | | | RUN three times (`us-impl`, reviewer, final audit, each on an own copy and target directory). The audit also ran the delivered diff alone: 201 passed / 8 failed / 1 ignored, the 8 failures being the pinned digests and fixtures named in `us-impl.md` 2.1. The audit did not regenerate the fixtures itself: it applied `us-impl`'s patch, whose three source files are byte-identical to the delivered diff applied |
| orchard, halo2_gadgets, bare-metal builds, feature builds, stock suite | | | yes (`us-impl` 2) | | RUN once |
| No accepted forgery | | | 918,724 hybrid / 210,695 stock mutants (`us-impl`) | | reviewer's own attacks (5.2); 148,773 mutants of the final audit (5.4) |
| Soundness of P: every part of section 9 | none | none | | ASSUMED by any absolute reading | |
| Per-round parameter targets of section 9 | | | yes, not reviewed | | Python port calibrated on five documented data points |

Lean check (RUN by the line, by the reviewer and again by the consolidation after a comment-only edit of
the file header): `lake build` passes (6,729 jobs); the file has no `sorry`, `admit`, `native_decide`,
`axiom`, `opaque` or `implemented_by`; `#print axioms` on all 50 theorems: 44 depend on a subset of
`propext`, `Classical.choice`, `Quot.sound` (35 on all three, 6 on two, 3 on `propext` alone) and 6 on
no axiom (`us/consolidate/ax_all.log`). The final audit repeated this (RUN): `lake build` passes (6,729
jobs), `lake env lean HinokiZK/UnsaltSound.lean` elaborates the file from source without error, a scan
of every file of `HinokiZK/` with comments removed finds no `sorry`, `admit`, `native_decide` or
`axiom` declaration, and `#print axioms` on the 50 theorem names taken from the file by `grep` gives
the same 35 / 6 / 3 / 6 split.

---------------------------------------------------------------------------------------------------
## 3. What each Lean theorem says about Hinoki, and what it does not

The file is about abstract functions `hL` (leaf), `hN` (node) and list-shaped paths, and about a
uniformly random function between finite types. It mentions neither BLAKE2s, nor bytes, nor the
transcript, nor the proximity test.

* `binding`, `salted_binding`, `posBound_binding`, `pt_binding`: two accepted openings of one root at
  one position with different leaves yield, by a computable function that evaluates the hashes only
  where the verifier does, a collision of the leaf hash or of the node hash. The salted version makes
  no assumption on the salts. They say: binding of the unsalted tree needs a hypothesis of the same
  shape as binding of the salted tree (no leaf-hash collision, no node-hash collision). They do not
  say that collisions of BLAKE2s are hard to find, and they are not about the multiproof code: the
  link between `commitment::verify` and a partial tree is READ.
* `fixedSalt_accepts_iff`, `fixedSalt_coll`: if the unsalted leaf hash IS the salted one at a constant
  salt, the unsalted verifier is the salted verifier with that salt and collisions transfer. The first
  holds by unfolding the definitions (its proof is `Iff.rfl`): it records a definition, it is not a
  result. This is the abstract shadow of "salt := tag(i)" for one tree, with ONE constant salt for all
  positions, where the hybrid has one tag per position (`posBound_binding` is the per-position form). It is not the relative theorem: it does not
  model the transcript, the new personalisation or a probability.
* `position_swap`: the node chain alone does not bind the position when a node has two equal children.
  This is true and harmless: the verifier fixes the position (it comes from the transcript), and
  `binding` gives one leaf per fixed position.
* `two_tree_binding`, `cross_role`: in the model where all personalisations are one function on tagged
  inputs with injective disjoint encodings, a binding break of either tree is a collision of that one
  function. That the byte encodings are injective and disjoint is READ.
* `bad_count`, `collision_count`, `guess_count`: counts over all functions between FINITE types for a
  DETERMINISTIC adaptive algorithm with at most q queries. Byte strings of bounded length satisfy the
  finiteness; a randomised adversary is covered by averaging, on paper.
* `soundness_compose`: a union bound. Everything specific to Hinoki is in its hypotheses `hRed` and
  `hWin`, which nobody proved. It gives the same formula for P and for P_h because the salt occurs in
  neither hypothesis. **It does not prove P or P_h sound and it is not a relative statement between
  them.**

Non-vacuity: the file contains examples in which the hypotheses hold and both alternatives of each
disjunction occur (reviewer: "nothing vacuous").

---------------------------------------------------------------------------------------------------
## 4. What the argument needs from the implementation, and its status

### 4.1 The questions asked, answered from the code (READ)

Paths relative to `crates/hinoki/src`. Each fact was read by at least two of the lines and by the
reviewer.

* **Leaf hash input.** P: BLAKE2s-256, no key, personalisation `HinokiA1`, no length prefix, input
  salt (32 bytes) || row, each field element 16 bytes little endian, a bijection (`pcs/commitment.rs`
  451-458, 607-622; `binary_field.rs` 22-28). 288 bytes at level 0, 160 at level 1 on the pinned
  profiles. P_h level 0: personalisation `HinokiB1`, input tag(i) || row, 288 bytes. The reviewer
  reproduced the library root with plain BLAKE2s over this layout (RUN).
* **Node hash.** Personalisation `HinokiN1`, input left || right, exactly 64 bytes (591-601). Both
  trees share it; it binds no level, index or tree size.
* **Other hash uses.** Transcripts, work checks, mixer, key and relation digests: personalisation
  `HinokiS1`, input starts with len(label) as u64 and the label (`suite.rs` 20-47). BLAKE2Xs roots and
  output blocks use other parameter blocks. A test-only unsalted leaf `HinokiL1` exists under
  `#[cfg(test)]`. Twelve parameter blocks pairwise distinct, before and after the diff; none of the 11
  non-test labels is a prefix of another (RUN, `us/code/hashcheck.py`). `HinokiB1` occurs nowhere in
  the workspace today. `HinokiA1` and `HinokiN1` occur only in `crates/hinoki/src`: there is no second
  verifier and no in-circuit verifier.
* **Domain separation of the two trees.** In P the leaves of both trees share `HinokiA1` and are
  separated by input length only. In P_h they are separated by personalisation as well.
* **What Fiat-Shamir absorbs.** The level-0 root with the frame, in the circuit, binding and opening
  transcripts; the level-1 root before its pins and before the level-0 positions are drawn; per level,
  in this order: work check, positions sampled, opened rows, siblings, salts (`pcs/beep/mod.rs`
  937-963); then, for level 0, the work check and batching challenge of the next level. So in P the
  level-0 salts are absorbed before a challenge; in P_h nothing is absorbed in their place. The salt
  seed is never absorbed and never on the wire. Squeezed bytes are written back into the transcript
  state, so every challenge is a function of the digest of the whole prefix.
* **Does the Merkle path bind the row position?** Yes at a fixed position: `commitment::verify`
  (845-881) requires the positions sorted, distinct and below the leaf count, the exact sibling count,
  walks exactly log2(rows) levels and puts the running hash left or right by the position bit. The
  positions come from the transcript, not from the proof. The verifier recomputes every leaf hash.
* **Does any verifier check involve the salt?** Two places only: the leaf-hash input
  (`hash_salted_leaf`) and one absorption (`framed_bytes`). No comparison, range or format check. The
  salted verifier accepts any 32 bytes.

### 4.2 Requirements of the proof, with their status when the diff is applied

| # | requirement | used in | status |
|---|---|---|---|
| 1 | The salted verifier constrains a salt only through the leaf hash and one absorption | 1.5 Step 2 | holds (READ) |
| 2 | Level-0 salts are absorbed right after the siblings and no digest is taken in between; P_h absorbs nothing there | Step 2 | holds (READ); the diff removes exactly that `framed_bytes` call for level 0 |
| 3 | Everything absorbed or squeezed before the level-0 position samples has a length fixed by the policy; samples are written back into the transcript | iota well defined | holds (READ); RUN: formula for the offset A equals the measured length in 96 runs (INHERITED) |
| 4 | Positions are drawn until q_0 distinct values exist, and the parse reproduces that | iota | holds (READ) |
| 5 | Leaf input = 32 bytes, then an injective fixed-length row encoding | Step 2; Lean binding | holds (READ) |
| 6 | The tag is injective on the positions and is a function of the position alone | salts computable by B | holds: u64 little endian, at most 2^19 rows |
| 7 | Fixed path length; left/right from the position bits; exact sibling count | binding | holds (READ) |
| 8 | G: level-0 and level-1 leaf inputs differ in length | Step 1 (no loss) | holds for all pinned profiles (`recursive_k: 3`); fails for `recursive_k = 4`, then 1.6 applies |
| 9 | `HinokiB1` differs from every other personalisation | model M | holds (READ + RUN) |
| 10 | The frame byte sits at an offset fixed by the key in each of the five transcripts that absorb it, and no transcript is finalised before its frame is absorbed | psi | holds (READ). In the circuit transcript the frame follows the instance, so the offset is fixed ONLY because the key fixes every instance column length (`accepts_instance` is checked first in `verify_inner`). RUN for the BEEP opening and binding transcripts only |
| 11 | Frames of P and P_h differ in one bit that cannot collide with the size bits | psi | holds: flags 0xe0 / 0xc0, `packed_log` at most 18 |
| 12 | No digest containing the frame is absorbed elsewhere | no further case in phi | holds (READ): the key digest contains the frame but is not an input to verification; the transcripts absorb the relation digest, which has no frame; the mixer hash absorbs the seed only |
| 13 | Soundness involves verifier code only | scope | holds (READ): the low-memory and device paths are prover code |
| 14 | The diff changes nothing else in the verifier | Step 2 | READ hunk by hunk by two readers; not reviewed as production code |

If the diff is changed (another tag layout, or something absorbed in place of the salts), items 2, 3,
6 and 14 must be re-read. The proof adapts as long as the unsalted leaf input is (32 bytes computable
from the position) || row.

### 4.3 What a real switch needs beyond the three source files (`us-impl.md` 2.3)

The diff as given (126 insertions, 47 deletions, 3 files) applies and compiles. It lacks test data:
8 pinned key digests in 4 hinoki test files and 5 hinoki proof fixtures; in orchard 6 pinned key
digests, 1 pinned device-proof digest and 2 stored proofs. All key digests change (the frame is in
them). Not built or run by anyone: the NEON leaf batching on aarch64 (prover side only, so a
completeness matter).

---------------------------------------------------------------------------------------------------
## 5. Negative tests: what ran and what was found

No run accepted a forgery. None of this bounds a probability.

### 5.1 The implementation line (`us-impl.md` sections 4 to 6; INHERITED, not re-run at this scale)

Patched verifier, with a test harness that records what the verifier reads and lets a corrupted prover
continue:

| attack | count (hybrid) | accepted |
|---|---|---|
| BEEP level, the three pinned geometries: bit flips of every statement and proof field, wrong shapes, truncation, extension, trailing bytes, reused and duplicated rows, exchanged roots, a prover that re-grinds after a corruption, random mutants | 470,410 | 0 |
| BEEP level, one small geometry | 371,014 | 0 |
| complete encoded proofs, 5 hinoki fixtures | 65,308 | 0 |
| the 2 real stored orchard proofs (Recovery 2^16, key-switch authorization 2^13) | 11,992 | 0 |
| total | 918,724 | 0 |
| stock verifier, same harness (control) | 210,695 | 0 |
| Merkle multiproof verifier alone: every position set of every tree with 2 to 16 leaves | 2,020,255 bad inputs | 0 |

Every single-bit change of an opened row, a sibling or a salt that was tried is rejected by the Merkle
check of its level, never later (329,216 flips cover every bit of one key-switch-geometry proof).

Cross-protocol: no P proof is accepted by the P_h verifier and none the other way (5 hinoki and 2
orchard fixtures in both directions; 8 BEEP-level proofs per direction as they are and after exact
reformatting). With the frame flag reverted (experiment `nf`) they are still rejected, at the level-0
Merkle check, because of the leaf personalisation. With the personalisation reverted as well (`nfa`),
a P_h-style level-0 opening with its tags written as salts passes the stock level-0 Merkle check in
8 of 8 cases and is rejected only at the next work check, because the stock verifier absorbs the salts.
That is the structural fact the theorem uses, seen in the code: the unsalted position-bound leaf is the
salted leaf with salt := tag.

### 5.2 The reviewer (`us-review.md` section 5; RUN, patched crate)

A malicious prover: the level-0 commitment is built by a test-only constructor with rows and leaf
digests of the reviewer's choice, then the crate's prover runs normally, so all challenges and proofs
of work are recomputed.

| attack | geometry | result |
|---|---|---|
| honest leaves through the forging path; honest leaves recomputed with plain BLAKE2s (controls) | key-switch | 8 of 8 accepted |
| nine wrong leaf rules: neighbouring position's tag; salted layout under `HinokiA1`; tag = position + rows; zero tag; no tag; big-endian tag; tag in the last 8 bytes; node domain; test-leaf domain | key-switch | 0 of 4 each |
| every row, or every second row, corrupted under correctly formed leaves | key-switch | 0 of 6; 0 of 6 |
| one row in 64 corrupted | key-switch | 46 of 120 accepted; 48.1 expected from (63/64)^58 |
| one row in 1,024 corrupted | key-switch | 55 of 60 accepted; 56.7 expected |
| one row in 16 exchanged with another | key-switch | 0 of 40; 0.9 expected |
| 32 q_0 bytes inserted at every 8th offset of an honest proof | key-switch | 0 of 10,258 accepted; all pass the length pre-filter |
| statement bit flips (root, context, mixer seed, binding values, target) | key-switch | 0 of 1,152 accepted |
| honest (2 controls); neighbouring tag; salted layout | Recovery 2^16 | 2 of 2 accepted; 0 of 1; 0 of 1 |

The corrupted-row lines accepted with the frequency proximity testing predicts: a commitment close to
a codeword is accepted when no bad row is queried. That is the expected behaviour of P as well and
shows that the harness is not vacuous; it is not a finding.

Limits: at Recovery 2^16 only 4 of 11 leaf rules ran (the 2 controls and 2 wrong rules); nothing ran at 2^17; whether a rejection came
from the prover's shared copy of the check or from the verifier on finished bytes was not recorded;
the stock build was not re-run by the reviewer.

### 5.3 Parser leniency (pre-existing, harmless)

The decoder checks only that the BEEP part's length lies in the range the policy allows, so it decodes
most P proofs under a P_h key and the reverse. Verification rejects all of them: it checks the exact
sibling count and that no byte is left (RUN twice).

### 5.4 The final audit (RUN; `experiments/models/us/audit/`)

Fresh `git archive HEAD`, the delivered diff applied, own target directories. All mutants are changes
of HONEST proofs or of their statements, given to the patched verifier as finished bytes; nothing is
re-ground, so most are rejected at the first work check or Merkle check after the change. Controls
(the unchanged proof before and after each batch) are accepted.

| attack | geometry | mutants | accepted |
|---|---|---|---|
| BEEP opening: one random bit in every byte of the proof | key-switch | 41,408 | 0 |
| BEEP opening: at every 8th offset, 32 bytes deleted, duplicated, overwritten with a tag-shaped value; two 16-byte fields exchanged; a block of q_0 tag-shaped salts inserted | key-switch | 25,810 | 0 |
| BEEP opening: truncation, extension, prefix; bit flips of root, context, mixer seed, binding values, target, weights; a second honest proof exchanged and spliced | key-switch | 1,694 | 0 |
| the same three classes, sampled (1,500 flips, every 512th offset) | Recovery 2^16 | 3,667 | 0 |
| the same, sampled (700 flips, every 1,024th offset) | Recovery 2^17 | 2,679 | 0 |
| complete encoded proof (`words.proof`, a test key, not a pinned profile): one random bit in every byte; 32 or 8 bytes deleted, inserted or zeroed at every 16th offset; truncation and extension; 59,065 of the 73,115 still decode | test key | 73,115 | 0 |
| the same proof under 400 wrong public inputs | test key | 400 | 0 |
| total | | 148,773 | 0 |

Parameters printed by the patched crate in the same run: rows 262,144 / 131,072, 524,288 / 262,144 and
8,192 / 8,192; queries 38 / 28, 38 / 28 and 58 / 33; lanes 16 / 8 and leaf inputs 288 / 160 bytes in all
three; frame byte 0xf0, 0xf1, 0xed; fold work (18, 17), (19, 18), (13, 13).

Limits: no forged commitment, no re-grinding prover, no orchard proof, stock verifier not run; the
relabelling run is in 1.5.

---------------------------------------------------------------------------------------------------
## 6. Things that could have been missed, checked by the reviewer

* **Salts as a grinding nonce.** In P the level-0 salts are absorbed before a challenge, but each is
  fixed by its leaf digest under the already bound root. Removing them removes no defence and adds no
  freedom. P_h gives the prover 38 x 32 (58 x 32) fewer bytes of its choice before that challenge.
* **Variable number of position samples.** Positions are drawn until q_0 distinct ones exist, so the
  insertion offset is not a constant; iota parses the samples from the string.
* **Flag bit against size bits; key digest in the transcript; other verifiers; tag width.** Items 11,
  12 and 9 of 4.2 and "u64, at most 2^19 rows".
* **Batched leaf hashing.** The diff threads the personalisation through the NEON / AVX2 batch path:
  prover side only; AVX2 was run, NEON was not.

None gives an attack.

---------------------------------------------------------------------------------------------------
## 7. Interactions and other notions

| notion or interaction | effect of the salt removal | status |
|---|---|---|
| Soundness, adaptive choice of the statement | none (1.4) | PAPER |
| Knowledge soundness | none, as a transfer (1.7) | PAPER; no extractor for P exists in writing |
| Round-by-round or state-restoration soundness of the underlying interactive oracle proof | none expected: the verifier of the interactive protocol never used the salt in a decision | PAPER, short (`us-model.md` row 1b); P has no such analysis |
| Simulation soundness / simulation extractability (what a signature of knowledge needs; both deployed uses are signatures of knowledge) | **affected only through zero knowledge**: the adversary's own trees transfer by 1.4, but a simulator must publish level-0 sibling hashes of rows it does not know, which is exactly where the salt was doing work | SKETCH only (`us-model.md` section 4): SE error of P_h at most that of P plus (proofs seen) x (single-proof zero-knowledge distance of `hybrid.md` / `real3072.md`), provided that distance composes over several proofs, which the zero-knowledge notes list as not covered. OPEN for P itself |
| Malleability of a proof on the wire | no new handle: an opened salt was already fixed by the leaf digest; P_h's level-0 opening has no free bytes | READ; strong non-malleability is proved for neither |
| Several proofs, several keys: equal (position, row) gives equal leaf hashes | no soundness effect: the soundness game has no honest secret; a P prover may already use one salt everywhere | PAPER. It is a hiding matter (multi-target row guessing), listed as not covered in the zero-knowledge notes |
| Reuse of leaves, subtrees or roots across proofs or keys | none: the leaf binds no key in P either; the statement is bound to the root through the transcripts | PAPER |
| Determinism | the level-0 tree becomes a deterministic function of the masked message; one layer less of defence against a failing prover random generator | READ; a hiding matter, not soundness |
| Grinding / proof of work | work-check inputs change value, not structure or difficulty; under phi they coincide | READ |
| `recursive_k` | it is the fold arity of the second BEEP round, not proof recursion; no circuit verifies a Hinoki proof | READ. `recursive_k = 4` falsifies G (1.6) |
| `PAD_WORDS` = 3,072 | none claimed: the verifier's claim is about a public linear image of the committed message, whatever the pad count; a changed N changes P and P_h alike | PAPER by one author (`us-model.md` 4a), **not reviewed**. RUN: hybrid + 3,072 pads passes the hinoki suite after regenerating the same 8 digests and 5 fixtures (214 / 0; INHERITED) |
| Private-reserve mixer rule (`rulep.md`) | none claimed: the rule changes a public linear map determined by the absorbed seed | PAPER by one author (`us-model.md` 4b), **not reviewed**; consistent with "unaffected by reading, not re-proved" in `rulep.md` |
| Quantum random-oracle model | relative statement expected to carry over (1.8 item 4) | SKETCH |
| Proof size | 32 bytes less per level-0 query: 1,216 bytes for both Recovery sizes, 1,856 for key-switch authorization; stored Recovery proof 70,404 -> 68,420 bytes, stored key-switch device proof 59,062 -> 57,782 | MEASURED (`us-impl.md` 7) |

---------------------------------------------------------------------------------------------------
## 8. Found about the salted protocol itself (independent of the salt removal)

None of these is an attack. None is introduced by the diff.

1. **No soundness proof of P exists in the repository**, and no knowledge-soundness claim. No budget
   anywhere accounts for a hash term (Merkle collisions, number of Fiat-Shamir queries). CONFIRMED by
   every line and the reviewer (READ).
2. **`recursive_k = 4` gives both trees 288-byte `HinokiA1` leaves** and one node hash that binds no
   tree or level. Not a break: binding of each tree at its fixed depth still reduces to collisions.
   No pinned profile uses it. If one ever does, give the two trees' leaves different personalisations;
   the hybrid does that for level 0 already. CONFIRMED (READ).
3. **Stale documentation.** `docs/protocol.md` section 8 (and `docs/piop.md`, `authorization.md`)
   describe the JoinSplit at 2^15 packed words with 37 level-0 queries; the pinned key is 2^16 with
   38. Fold work is 18 and 19 bits at 2^16 and 2^17 where `docs/protocol.md` section 11 says "up to
   17". CONFIRMED (READ + RUN). The documented error budget is therefore not the budget of the pinned
   circuit.
4. **The node hash binds no level, index or tree size; the leaf binds no key.** Same in P and P_h;
   harmless because the verifier fixes the depth and the root is bound to the statement in the
   transcripts. CONFIRMED (READ).
5. **The length pre-filter does not separate encodings** (5.3). Harmless. CONFIRMED (RUN).
6. **The parameter targets reach 2^-128 only by counting grinding bits as security bits.** Per-round
   statistical errors of the query rounds are 2^-111.4 to 2^-116.8; the sums over BEEP's 27 rounds are
   2^-107.5, 2^-106.6 and 2^-112.0 without credit for work and about 2^-124.2 with it (`us-model.md`
   7.3; INHERITED, computed by a Python port calibrated on five documented data points, not reviewed).
   `docs/piop.md` says the budget has "no margin for the losses of a composed analysis".
7. **Not examined by anyone**: `Policy` derives `Deserialize` under the device features, so a key
   loaded that way does not pass through `Policy::new`; the relation digest hashes one table without a
   length; the reductions before BEEP beyond their transcript framing.

---------------------------------------------------------------------------------------------------
## 9. What the salted protocol's soundness is assumed to be

The relative theorem needs none of this. An absolute statement about P_h needs all of it, and none of
it is established in the repository:

* (S1) BEEP Theorem 4.6 as stated in a preprint that, per `docs/piop.md`, "proves the theorem in
  outline", with the Johnson-radius list bounds the code computes.
* (S2) Bounds for the five parts the documentation lists as outside that theorem: the initial binding
  evaluations and their batching, the interleaved DEEP samples of the first fold, distinct instead of
  independent queries, the directly checked final message, all proof of work.
* (S3) A composed round-by-round or state-restoration argument through the chained transcripts and the
  reductions before BEEP (Pallas fingerprints, bit sumcheck, GKR, ring switch).
* (S4) A BCS-type compilation theorem for this shape (two trees, query answers absorbed in the middle
  of the protocol, multiproofs), which adds Merkle terms of the order (Q^2 + Q) / 2^256. `us-proof.md`
  Lemma A and Theorem B2 give those terms and show they do not depend on the salt; the counting core
  is in Lean. The identification of the remaining game with the state-restoration game of the
  interactive protocol is not written.
* (S5) The ideal-hash model for BLAKE2s with personalisations.
* For knowledge soundness in addition: an extractor.

---------------------------------------------------------------------------------------------------
## 10. Open items, in order of leverage

1. **Any soundness proof of P** (S1 to S4). This dominates everything else: the relative theorem
   multiplies whatever is proved there by one.
2. **Machine-check the relative theorem.** Formalise Lemma E in Lean: two abstract verifiers that touch
   a level-0 salt only through "leaf := H(salt, row)" and "absorb salt"; acceptance is invariant under
   (fix salt := tag, drop the absorption, compose the transcript oracle with an injection). Today the
   main theorem is PAPER, and the Lean file proves only its hash-level surroundings.
3. **Run the relabelling on complete proofs.** The executed check covers the BEEP opening and binding
   transcripts; the frame offsets in the circuit and exchange transcripts are READ only (requirement 10).
4. **Simulation extractability**, the notion the deployments name. It depends on multi-proof zero
   knowledge of P_h, which is open in the zero-knowledge study, and on SE of P, which is open.
5. **Review the diff as production code**, with fixtures regenerated, on aarch64 (NEON batching), on
   the device prover, and with orchard run in full. Re-run the forged-leaf attacks at Recovery 2^16
   (7 of 11 rules missing) and 2^17 (none run), recording whether prover or verifier rejects.
6. **Review `us-model.md` rows 4a and 4b** (no soundness interaction with the pad count and the mixer
   rule). Short arguments, one author.
7. **The quantum-query sketch** (1.8 item 4), only meaningful once item 1 exists for quantum queries.
8. **Correct `docs/protocol.md` sections 8 and 11** and the documents that repeat them (finding 3 of
   section 8), independently of this change.
9. **A statement from collision resistance alone.** Not expected in a tight form; Fiat-Shamir needs
   the transcript hash idealised regardless.

---------------------------------------------------------------------------------------------------
## 11. Corrections made to the line notes after review

Applied by `us/consolidate/repair.py` (exact replacements); each is marked in the note.

| note | correction |
|---|---|
| `us-proof.md` | Theorem R: under its own requirement 8 the loss delta_R is avoidable; Remark R5 added with the zero-loss form; Theorem R kept for `recursive_k = 4`. Requirement 10: the frame offset in the circuit transcript is fixed only because the key fixes the instance column lengths. Section 7: the extractor must handle randomised stateful provers |
| `us-model.md` | Corollary E1: Q + q_T queries, not Q. "State-restoration soundness" removed from E1 (the notion belongs to an interactive oracle proof). Corollary E2: condition on the extractor. Quantum remark restated with the condition on the private table. Rows 4a, 4b and section 7 marked as not reviewed |
| `us-code.md` | Section 7: Q + q_T queries. Summary: the key digest contains the frame but is not used in verification |
| `us-lean.md` | Section 4 item 6: a zero-loss relabelling reduction does exist on paper; it is not in Lean |
| `us-impl.md` | none to the content; which results were re-run by someone else is stated |
| `UnsaltSound.lean` | no statement changed. Header comment extended with "What is NOT in this file" (comment only; `lake build` re-run, 6,729 jobs) |

Disagreements between the notes, resolved by the reviewer: loss delta_R against loss 0 (two different
theorems, both correct; the zero-loss one applies to the pinned geometries); "position binding is
false" against "the path binds the position" (different statements; section 3, `position_swap`); the
query budget (Q + q_T).

Nothing was cut: no claim of the five notes was found wrong in a way that changes a conclusion.

Left as written in `us-review.md` (not edited by the consolidation): its section 0 cites the sentence
"A composed analysis still needs to establish ..." as `docs/protocol.md` section 8; it is in section 11
(the 2^15 / 37-query table is in section 8, "up to 17 bits" in section 11). Its section 7 item 3 should
be read accordingly.

---------------------------------------------------------------------------------------------------
## 11a. Final audit: what was re-checked and what was changed

Done by an auditor who wrote none of the above. RUN unless marked.

* Lean: see the end of section 2. Each headline statement was read in the file against section 3 and
  against `formal/README.md`; no description says more than its statement.
* Section 1.5 re-derived line by line against `crates/hinoki/src` at b0ef6e6 and the delivered diff
  (READ): `pcs/beep/mod.rs` 252-257 (root, frame, data words, seed), 792-801 (opening prefix), 913-923
  (level-1 root and pins before the level-0 positions), 937-963 (work check, positions, rows, siblings,
  salts, leaf hash, Merkle check), 982 (next finalisation), 677-687 (`framed_bytes` absorbs each salt),
  715-721 (positions until q_0 distinct); `transcript/mod.rs` 31-36, 47-49, 76-82 (record formats,
  squeezed bytes written back), 93-145 (work check on the digest); `pcs/commitment.rs` 451-458,
  591-622, 845-881; `pcs/mod.rs` 330-346 (exchange frame); `proof/mod.rs` 158-167, 204-219 (key digest
  against circuit transcript); `proof/verifier.rs` 74-77; `instance.rs` 52-63 (exact column lengths);
  `Policy::new` 92-95. No discrepancy with section 4.
* Loss numbers recomputed by hand and with `proof/nums.py`: 0 under G; delta_R as in 1.6.
* Rebuild, suites, relabelling run and mutants: sections 2, 1.5 and 5.4.
* `git status`: no change under any `crates/*/src`; nothing above 1 MB, no binary and no build
  directory among the added files (130 files, 1.2 MB before this audit's 6 small files). Nothing
  committed.

Changes made by the audit:

| file | change |
|---|---|
| this note, 1.5 | added the case of outputs B cannot convert (the line notes did not treat it); added the audit's relabelling run with the salts tag(i) |
| this note, 0, 2, 3, 5 | audit runs added; `fixedSalt_accepts_iff` marked as holding by definition and as the one-salt form; "4 of 11 leaf rules" spelled out as 2 controls and 2 wrong rules |
| `docs/zk-unsalted.md` section 11 | knowledge error stated at Q + q_T queries (it said "the same knowledge error"); the 80-proof run attributed to its author and to the shifted-salt variant; the audit's runs added; "two independent runs" of the suite replaced by three builds that share one set of regenerated fixtures; the diff-alone result (201 / 8 / 1) added; `fixedSalt_accepts_iff` qualified |
| `experiments/models/us/proof/mkc.py` | one word: the transcript field is `pub(crate)`, as in the tree the author actually ran; the script as delivered did not compile into the harness. With the fix it reproduces the author's tree byte for byte |
| `experiments/models/us/audit/` | new: the audit's test sources and result lines |

Not verified by the audit: the 918,724 / 210,695 mutants, the orchard, halo2_gadgets, feature and
bare-metal builds, and the stock suite (INHERITED); the reviewer's forged-leaf attacks (read, not
re-run); the frame offsets of the circuit and exchange transcripts by execution (READ only); the
private-table branch of the reduction by execution (no honest run reaches it); the parameter targets
of section 8 item 6; `us-model.md` rows 4a and 4b; the regeneration of the fixtures (the audit applied
`us-impl`'s regenerated fixtures); any line of the five line notes beyond what this note cites.

---------------------------------------------------------------------------------------------------
## 12. Files

In the repository, under `crates/hinoki/formal/`:

* `HinokiZK/UnsaltSound.lean` (new), one import line in `HinokiZK.lean`.
* `notes/unsalt-sound.md` (this note), `notes/us-code.md`, `us-proof.md`, `us-lean.md`, `us-impl.md`,
  `us-model.md`, `us-review.md`.
* `experiments/models/us/`: sources, diffs, tests and logs, with a README saying what was left out;
  `audit/` holds the final audit's tests and result lines.

Session scratch (not durable): `/tmp/claude-0/s/819529963963/scratchpad/us/`.
