# us-proof: soundness of Hinoki with the level-0 leaf salts removed (paper proof)

> **Corrected after review.** This note was corrected by the consolidation according to
> `us-review.md`; the consolidated statement is `unsalt-sound.md`, which wins wherever the two differ.
> Corrections made in this note: (1) under requirement 8 (leaf lengths differ, true for every pinned geometry) the loss delta_R of
> Theorem R is avoidable: Remark R5 (new) states the zero-loss form; Theorem R with delta_R stays as the
> statement for `recursive_k = 4`. (2) Requirement 10: in the circuit transcript the frame offset is fixed
> only because the key fixes every instance column length. (3) Section 7: the extractor for P must handle
> randomised stateful provers.

Scope: the hybrid protocol P_h of `formal/notes/hybrid.md` sections 1 and 9 (level-0 leaves unsalted
under personalisation `HinokiB1`, level-1 leaves salted as today) against the protocol as coded, P.
The diff of P_h is NOT applied; every code fact about P_h below is read from the diff and from scratch
copies under `/tmp/claude-0/s/819529963963/scratchpad/us/proof/`. No file of the repository was changed
by this line. Nothing was committed.

Status words. PROVED: complete argument written here from the stated model. READ: fact of the code, with
file and line. RUN: executed on scratch copies. INHERITED / ASSUMED: not proved here, named. OPEN.

---------------------------------------------------------------------------------------------------
## 0. Result in short

1. **The repository contains no soundness proof of the salted protocol P.** `docs/protocol.md` section
   11: "A composed analysis still needs to establish round-by-round soundness, end-to-end classical
   security in the random-oracle model, and zero knowledge."; `docs/piop.md` ("The protocol also needs a
   composed soundness argument"); `orchard/.../key_switch/authorization.rs` l.95 ("Hinoki's complete
   soundness and zero-knowledge analyses are still open"). So the result is RELATIVE.

2. **Theorem R (PROVED, direct reduction, section 3).** Model M_R: BLAKE2s under the three
   personalisations `HinokiS1` (transcripts), `HinokiA1` (salted leaf), `HinokiB1` (unsalted leaf) are
   three independent random oracles; every other hash (nodes `HinokiN1`, BLAKE2Xs output blocks, keyed
   streams) is an arbitrary oracle independent of them and may even be a fixed function. Fix a key
   (relation, policy). For every prover A_h against P_h there is a prover B against P, with the same
   number of oracle queries plus those of one verification, the same running time up to a linear
   overhead, and

       Pr[A_h makes V_h accept a statement with property W]
           <=  Pr[B makes V accept a statement with property W]  +  delta_R,
       delta_R = Q_A288 * min(n_0, Q_B + q_0) / 2^256            (position-bound leaf, the diff)
       delta_R = Q_A288 / 2^256                                   (position-free leaf)

   for EVERY predicate W of the statement (W = "false statement" gives soundness). Q_A288 = number of
   A_h's own `HinokiA1` queries of length 288 bytes, Q_B = its `HinokiB1` queries, n_0 = number of
   level-0 rows, q_0 = number of level-0 queries. Nothing is assumed about P. Hence
   **eps_sound(P_h; Q) <= eps_sound(P; Q + q_V) + delta_R**, whatever eps_sound(P) is.
   CORRECTION (review): when the level-0 and level-1 leaf inputs differ in length (requirement 8; true
   for the three pinned geometries) the term delta_R can be dropped altogether: Remark R5 in 3.6. Theorem
   R with delta_R is the statement to use only when both trees have 16 lanes (`recursive_k = 4`).

3. Numbers (section 6): delta_R = 2^-174 / 2^-138 / 2^-110 (Recovery N = 2^16), 2^-173 / 2^-137 / 2^-109
   (Recovery N = 2^17), 2^-179 / 2^-143 / 2^-115 (key-switch authorization N = 2^13) at Q = 2^64 / 2^100 /
   2^128. The hash terms that any ROM proof of P itself carries (collisions, Q^2/2^257 per oracle) are
   2^-129 / 2^-57 / vacuous at the same Q: the loss is at least 45 bits below them wherever they are not vacuous.

4. **Remark R0 (PROVED): with tree hashes in the standard model the loss is zero.** With ONLY `HinokiS1`
   a random oracle and all tree hashes arbitrary fixed functions, P_h is exactly as sound as P^(B1) := P
   with the level-0 leaf personalisation renamed to `HinokiB1`: a P_h proof IS a P^(B1) proof whose
   prover chose the salts tag(i), up to an injective relabelling of transcript strings.

5. **Lemma A (PROVED, section 4): Merkle extraction in the ROM does not use the salt.** The extractor
   reads query tables. Bad events Col (collision) and Inv (a later answer hits an earlier child block or
   registered root); Pr <= (Q_N^2 + Q_L^2)/2^257 + (Q_N + Q_L)(2 Q_N + Q_R)/2^256. Same events and same
   formula with and without salt; unopened leaves included. **Proposition C (PROVED, no model)**: two
   accepted openings of one root at one position with different leaf inputs give a collision of
   BLAKE2s-`HinokiN1` or of the leaf function, by an explicit algorithm; no cross-domain collision is
   needed because the path length is fixed.

6. **Knowledge soundness (section 7).** P claims none formally. Theorem R transfers it: any extractor
   for P, run on B, is an extractor for P_h with knowledge error increased by delta_R. `recursive_k` is
   not recursion (it is the arity log of the second BEEP fold).

7. RUN (section 5): the reduction's translation was executed with the crate's own code: 80 hybrid
   proofs (4 geometries x 20) made under the simulated oracles are accepted, after conversion, by the
   UNMODIFIED salted verifier; with either part of the relabelling switched off 0 of 16 are accepted.

Not proved, first (section 8): any absolute soundness number; the composed IOP analysis of Hinoki; BLAKE2s
as it is (the model is ideal); quantum queries; simulation soundness / non-malleability; the diff is
unapplied and unreviewed.

---------------------------------------------------------------------------------------------------
## 1. Code facts (READ; paths relative to `crates/hinoki/src`)

F1. **Leaf hash, P.** `pcs/commitment.rs` l.607-622 `hash_salted_leaf(row, salt)`: BLAKE2s-256, no key,
    personalisation `HinokiA1` (l.452), input salt (32 bytes) || row, each field as 16 bytes little
    endian (`binary_field.rs` l.22-28: `to_bytes`/`from_bytes` are `u128::to_le_bytes`/`from_le_bytes`,
    a bijection between F and 16-byte strings). Level 0: 16 lanes, 288 input bytes. Level 1: 8 lanes,
    160 bytes. Lane counts for all three pinned geometries are 16 / 8 (RUN, section 5).
F2. **Leaf hash, P_h (diff).** `hash_bound_leaf(row, position)` = BLAKE2s-256 personalisation `HinokiB1`
    of tag(position) || row, tag = position as u64 little endian then 24 zero bytes. 288 bytes.
F3. **Node hash.** l.591: personalisation `HinokiN1`, input left || right, exactly 64 bytes.
F4. **Merkle verification.** `commitment::verify` l.845-881: rejects unless positions are sorted,
    distinct, below `leaves`, and the sibling count equals `sibling_count(positions, leaves)`; walks
    exactly `leaves.ilog2()` levels; at each level the hash of `position` is the left input iff
    `position & 1 == 0`; accepts iff the single remaining value equals the root. So the path length is
    fixed by the policy and the path binds the position.
F5. **Verifier and salt.** `pcs/beep/mod.rs` l.953-963: the salts are read from the wire, absorbed
    (`framed_bytes`, l.677), used only as leaf-hash input. No other check reads them.
    `accepts_proof_len` (l.165) counts 32 bytes per query. The verifier accepts ANY salt for which the
    leaf hash chains to the root.
F6. **Transcript.** `transcript/mod.rs`: one running BLAKE2s state per transcript, personalisation
    `HinokiS1`, started with len(label) as u64 || label (`suite.rs` l.24). Absorb = 0x00 || len u64 ||
    bytes (l.47). Squeeze (l.75): absorb 0x01 || len u64, output = BLAKE2Xs(digest of the state),
    then the output bytes are written back into the state. Grinding (l.93-141): seed = S1-hash of
    (work label, digest of the state, bits), check on (seed || nonce), then the nonce is absorbed. Every
    challenge is thus a function of the S1-digest of the whole transcript prefix.
F7. **What the BEEP opening transcript holds, in order** (`prove_or_verify` l.769-1004): root, frame
    (6 bytes), data words, mixer seed, binding values, context, weights, target; work; gamma; per fold:
    points, DEEP values, 2 coefficients, work, x, work, gamma; then for level 0: the level-1 root
    (l.913), pin points, pin claims, query work (l.937), the position samples (l.715: 16-byte samples,
    index = low bits, until q_0 distinct), the opened rows, the siblings, **the q_0 salts** (P only),
    then work and gamma of the next batch. Level 1 likewise, salts in both protocols. Roots are absorbed
    before any challenge that depends on them; the level-1 root before the level-0 positions.
F8. **Frame.** First frame byte = packed_log | flags; flags 0xc0 in P, 0xe0 in P_h (diff). The frame is
    absorbed in the circuit transcript (`proof/mod.rs` l.204-219), the two exchange transcripts
    (`pcs/mod.rs` l.330), the binding transcript and the opening transcript (`bind_policy`, l.252). In
    each the records before it have lengths fixed by the key (instance column lengths are fixed:
    `instance.rs` l.52-55). The mixer hash (`compact_mask.rs` l.53) holds the seed only.
F9. **Domain table** (all BLAKE2s, 32-byte digest):

    | use | parameter block | input |
    |---|---|---|
    | transcripts, labelled digests, work | personalisation `HinokiS1` | len(label) \|\| label \|\| ... |
    | node | `HinokiN1` | 64 bytes |
    | salted leaf | `HinokiA1` | 32 + 16 lanes bytes |
    | unsalted leaf (P_h) | `HinokiB1` | 32 + 16 lanes bytes |
    | test-only leaf | `HinokiL1` (`#[cfg(test)]`) | row |
    | BLAKE2Xs root | no personalisation, key or empty key, node offset 0xffff << 32 | digest or label |
    | BLAKE2Xs output block | no personalisation, fanout 0, depth 0, node offset 0xffff << 32 \| index | 32 bytes |
    | device seed (prover only) | key and `HinokiS1` | counter, random |

    `HinokiB1` occurs nowhere in the workspace today (grep over `/home/user/common`, sources only).
F10. **Soundness depends on verifier code only.** The low-memory and device prover paths
    (`commit_salted_roots`, `lowmem`) are prover code; `verify` reaches none of them.
F11. `recursive_k` (`proof/mod.rs` l.52, `keygen.rs` l.182) is the fourth argument of `Policy::new`,
    "number of variables folded in BEEP's second round". Hinoki proofs are not verified recursively
    anywhere in this crate.

---------------------------------------------------------------------------------------------------
## 2. Protocols, games, model

V, V_h: the verifiers of P, P_h for one fixed key. P_h = P with (H1)-(H6) of `hybrid.md` section 1:
level-0 leaf per F2, no level-0 salts on the wire, none absorbed, frame flag 0xe0.

Game Snd_W(Pi, A): A has oracle access to the hash family, outputs (x, pi); A wins iff the verifier
accepts and W(x) holds. W is any predicate (for soundness: x is not in the language).

Model M_R: H_S := BLAKE2s[`HinokiS1`], H_A := BLAKE2s[`HinokiA1`], H_B := BLAKE2s[`HinokiB1`] (each with
the exact parameter block the verifier uses) are independent uniformly random functions {0,1}* ->
{0,1}^256. All other hash computations are answered by an oracle family O independent of these three,
with any distribution (ideal or fixed). This is the model of the zero-knowledge notes ("ideal hashes
with a separate domain for the unsalted level-0 leaf") restricted to what the proof uses.
ASSUMED: that this idealisation is appropriate for BLAKE2s with distinct personalisations.

Constants of the key: n_0 = number of level-0 rows, q_0 = level-0 queries, w = 16 lanes, and A = the
length of the opening transcript body (bytes after the label header) at the first level-0 position
sample. A is a constant of the policy because every absorption and squeeze before that point has a
length fixed by the policy (F7; formula in `h/src/exp.rs` `formula_a`; RUN: formula = measured length
in all 96 runs of section 5).

---------------------------------------------------------------------------------------------------
## 3. Theorem R and its proof

### 3.1 The two relabellings (pure string functions, no oracle call)

psi (frame flip). For a string tau that starts with the header of one of the five transcript labels of
F8 and is longer than that label's frame offset o: flip bit 5 (0x20) of byte o. Otherwise identity. The
offset depends only on the label, which psi does not change; so psi is an involution, hence a bijection
of {0,1}*. It maps the hybrid frame to the salted frame.

iota_k (salt insertion), k in {0,1}^256. For a string tau = header("Halo2 BEEP opening v1") || body:
read 25-byte blocks of body from offset A; block j gives index_j = (little-endian u128 of its last 16
bytes) mod n_0; stop when q_0 distinct indices i_1 < ... < i_q0 are collected; let
o(tau) = (offset after the last block read) + 25 w q_0 + 41 sibling_count({i}, n_0). If body is too
short for this parse, or |body| < o(tau): iota_k(tau) = tau ("type I"). Otherwise ("type II"):

    iota_k(tau) = header || body[..o] || S || body[o..],
    S = concatenation over j = 1..q_0 of  0x00 || 32 as u64 || (tag(i_j) xor k).

Position-free variant: the salt is k for every j. All other strings: identity (type I).

Claim 1: iota_k is injective. Proof. o(tau) and S are functions of body[..o(tau)] alone. (i) Two type II
strings with equal images share the prefix before the insertion point, so the same o and S, so they are
equal. (ii) A type I string tau_1 equal to the image of a type II string tau_2 has the prefix
header || body_2[..o_2] and length >= o_2, so its own parse succeeds with o(tau_1) = o_2 <= |body_1|:
tau_1 is type II, contradiction. (iii) Type I strings are fixed. QED.

phi_k := iota_k o psi is injective (psi changes one byte at an offset below A, outside the blocks the
parse reads, so the two commute).

### 3.2 The reduction B

B has the oracles (H_S, H_A, O) of P's world. It draws k uniformly from {0,1}^256 and runs A_h, answering
A_h's queries:

* S1 query tau: answer H_S(phi_k(tau)).
* B1 query x: if |x| = 288 and x = t || r with t in T := {tag(i) : i < n_0}: answer H_A((t xor k) || r);
  otherwise answer from B's own lazily sampled table. (Position-free: |x| = 256, answer H_A(k || x).)
* A1 queries and all other queries: passed through.

When A_h outputs (x, pi_h), B runs V_h on it with the same simulated oracles, reads the level-0 indices
i_1 < ... < i_q0, and outputs (x, pi) where pi = pi_h with the q_0 salts tag(i_j) xor k inserted on the
wire after the level-0 siblings (the place where V reads them, F7).

### 3.3 Claim 2: V^{H_S, H_A, O}(x, pi) accepts iff V_h^{H'_S, H'_B, H_A, O}(x, pi_h) accepts

Run both verifiers side by side. Invariant: at every point where V_h hashes a transcript string tau,
V hashes phi_k(tau), and all values derived so far are equal.

* Transcripts other than the opening: they differ only in the frame byte (F8); psi maps one to the
  other; iota_k is the identity on them.
* Opening transcript, body shorter than o: equal up to the frame byte, and iota_k is the identity
  because |body| < o (or the parse is incomplete). The position samples lie in the transcript itself
  (F6: squeezed bytes are written back), in 25-byte records from offset A, and V_h derives its indices
  from them exactly as the parse does; so the parse's indices and o are V_h's indices and the length of
  the body after the siblings.
* After the siblings V absorbs the q_0 salts, which are exactly S; V_h absorbs nothing. From here on
  V's body is body_h[..o] || S || body_h[o..], which is iota_k of V_h's. The first hash of V_h after
  this point is the digest for the next work check, taken on a body of length exactly o; this is why
  the insertion applies from |body| >= o on. V never hashes its transcript between the siblings and
  the salts.
* Work checks hash (work label, digest, bits, nonce) under S1: a string with another label, fixed by
  phi_k; the inner digest is equal by the invariant. BLAKE2Xs expansions are in O, on equal digests.
* Level-0 leaves: V computes H_A((tag(i) xor k) || row) = H'_B(tag(i) || row), which is what V_h
  computes. Level-1 leaves, all node hashes, all algebraic checks, the wire lengths
  (`accepts_proof_len` differs by 32 q_0 bytes, which is what was inserted): identical.

So the two runs take the same decisions. QED. (RUN for the BEEP part, section 5; the frame offsets of
the circuit and exchange transcripts are READ only.)

### 3.4 Claim 3: the simulated oracles are within delta_R of M_R

For each fixed k, H_S o phi_k is a uniformly random function (phi_k injective), independent of H_A and
O; so H'_S is independent of (k, H_A, O). H'_B on inputs outside T x {0,1}^2048 is B's own independent
table. On T x {0,1}^2048, H'_B(t || r) = H_A((t xor k) || r). Compare with the real hybrid game G_real
(independent H_B) by lazy sampling: the two games answer every new query with a fresh uniform value,
except when in the simulation a direct A1 query (s || r) and a B1 query (t || r), t in T, satisfy
s = t xor k ("bad"). Until bad the views are identically distributed, and in G_real the view is
independent of k. Each direct A1 query of length 288 is bad for at most min(n_0, number of B1 queries)
values of k. The verifier's own A1 queries have length 160 (level-1 leaves, 8 lanes), never 288; its B1
queries are q_0. Hence, with A_h's and V_h's queries counted,

    Pr[bad] <= Q_A288 * min(n_0, Q_B + q_0) / 2^256.

Position-free variant: bad iff a direct A1 query of length 288 has prefix k: Pr <= Q_A288 / 2^256.

### 3.5 Conclusion

Pr[A_h wins Snd_W(P_h)] <= Pr[V_h accepts under simulated oracles and W] + Pr[bad]
= Pr[B wins Snd_W(P)] + Pr[bad] by Claim 2. B makes A_h's queries (its B1 queries become A1 queries)
plus those of one run of V_h (q_V: at most q_0 h_0 + q_1 h_1 node hashes, q_0 + q_1 leaf hashes, and
the transcript hashes of one verification). QED.

### 3.6 Remarks

R0 (tree hashes not idealised). Take k = 0 and no embedding: let P^(B1) be P with the level-0 leaf
personalisation `HinokiB1` (and any frame flag). Then B, which only relabels S1 queries by phi_0 and
passes everything else through, satisfies Claim 2 exactly, and Claim 3 holds with no bad event. So in
the model where ONLY H_S is a random oracle and node and leaf hashes are arbitrary:
eps(P_h; Q) <= eps(P^(B1); Q + q_V), loss zero. In words: an unsalted proof is a salted proof whose
prover fixed salt_i = tag(i); the salted verifier accepts any salts (F5); fewer prover choices cannot
help a cheating prover. Passing from P^(B1) to P is a renaming of one personalisation constant; in M_R
it costs the delta_R of Theorem R, and in the standard model it is the assumption that BLAKE2s under
`HinokiB1` is as good a leaf hash as under `HinokiA1`.

R1 (direction). Theorem R bounds P_h by P. The converse (P by P_h) is not claimed and not needed.

R2 (why the salts in the transcript do not matter). P absorbs the salts before the next challenge; P_h
absorbs nothing there. The proof handles this by the injection iota_k, not by an argument about
grinding: a random oracle composed with an injection is a random oracle.

R3 (the new personalisation). Theorem R as stated models H_B independent of H_A because the
zero-knowledge theorems need that. For SOUNDNESS the separate personalisation is not needed: with
`HinokiA1` reused for the unsalted leaf, R0 applies verbatim with P^(B1) = P (up to the frame flag), loss
zero. It is needed for nothing in Lemma A or Proposition C either (fixed path length).

R5 (zero loss under requirement 8; added after review). Suppose the level-0 and level-1 leaf inputs
differ in length (288 against 160 bytes: all pinned geometries). Then B needs no secret k and no
embedding at shifted salts: it answers a B1 query on a 288-byte input x with its own H_A(x), an A1 query
on a 288-byte input from a private lazily sampled table, B1 on other lengths from a second private
table, A1 on other lengths with H_A, and S1 queries with H_S o phi_0. The P verifier evaluates H_A at
288 bytes only for level-0 leaves and V_h evaluates `HinokiA1` only at 160 bytes, so the simulated
oracles are exactly independent and uniform (no bad event) and Claim 2 holds with k = 0, salts tag(i).
Hence eps_sound(P_h; Q) <= eps_sound(P; Q + q_T) with NO additive term, q_T = the hash evaluations of
one replay of the transcripts up to the level-0 position samples (B needs the positions to insert the
tags; no Merkle hash is needed for that). This is Lemma E of `us-model.md` with the explicit injection
of 3.1. When both trees have 16 lanes the simulation is not faithful (a level-1 salted leaf is a
288-byte `HinokiA1` input the P verifier does evaluate) and Theorem R with delta_R, q_1 added to
Q_A288, is the statement.

R4 (position-bound against position-free). No difference for binding or extraction (the path binds the
position, F4). In Theorem R only the loss differs (Q n_0 / 2^256 against Q / 2^256), an artefact of the
embedding; both are far below the collision terms.

---------------------------------------------------------------------------------------------------
## 4. Merkle binding and extraction without salts (BCS style)

### 4.1 Proposition C (PROVED; no model; collision finder)

Let two inputs (root, leaves = 2^h, positions, leaf digests, siblings) be accepted by
`commitment::verify` with the same root and h, let position i occur in both, with leaf digests computed
as L(x) and L(x'), x != x' (L = the leaf function of that tree). Then one computes with at most
2 q h node hashes two distinct 64-byte strings with equal BLAKE2s-`HinokiN1` digest, or outputs
(x, x') with L(x) = L(x').

Proof. By F4 an accepting run assigns a value to every ancestor (level l, index i >> l) of every
opened position, each computed as the node hash of its two children's values in left-right order, and
the value at (h, 0) is the root. (Two active nodes with a common parent are consecutive, even first, so
they are paired; the parents are again sorted and distinct; after h levels one node remains.) Compare
the two runs along the path of i from the top. At level h the values agree. If the values at
(l+1, i >> (l+1)) agree and the child pairs differ, that is a node collision. Otherwise the values at
(l, i >> l) agree. At level 0 the leaf digests agree while x != x'. QED.

For level 0 of P_h, x = tag(i) || bytes(row): x != x' iff the rows differ (injective encoding, F1, F2).
For salted leaves x = salt || bytes(row). The statement and proof are the same; the salt is a part of
x that the argument never looks at. No collision between different personalisations is involved: the
depth is fixed, so a node value is never read as a leaf digest or the converse.

Proposition C is binding only. It does not give soundness of the non-interactive protocol in the
standard model: Fiat-Shamir needs the transcript hash idealised, and extraction of the unopened rows
from a collision-resistant hash needs rewinding (NOT PROVED here; no tight statement is known to me).
What the standard model does give is R0: the comparison of P_h with the salted protocol needs no
property of the tree hashes at all.

### 4.2 Lemma A (PROVED; random-oracle extraction)

Setting. H_N : {0,1}^512 -> {0,1}^256 and a leaf oracle H_L : {0,1}* -> {0,1}^256 are independent
random oracles (H_L = H_A or H_B). An adversary makes at most Q_N and Q_L queries to them, any queries
to other oracles, and at most Q_R "registrations" of 256-bit values (in the application a root is
registered when it first appears in the root slot of a transcript query; at most 2 per S1 query).
Queries are numbered by time; repeated queries are ignored.

    Col: two distinct queries to the same oracle (H_N, or H_L) have the same answer.
    Inv: the answer of a query to H_N or H_L, made at time s, equals (a) the left or right half of the
         input of an H_N query made at time <= s, or (b) a value registered before time s.

    Pr[Col] <= (Q_N (Q_N - 1) + Q_L (Q_L - 1)) / 2^257,
    Pr[Inv] <= (Q_N + Q_L) (2 Q_N + Q_R) / 2^256.

(Each answer is uniform given the past and must avoid a set of at most 2 Q_N + Q_R values.)

A chain for (rt, i, x) in a table T: node queries u_h, ..., u_1 and the leaf query x in T with
answer(u_h) = rt, the half of u_{l+1} selected by bit l of i equal to answer(u_l) (l = h-1..1), and
the half of u_1 selected by bit 0 of i equal to answer(x). Ext_t(rt)_i := x if the table T_t at time t
contains a chain for (rt, i, x) (the first one found), else "none".

Lemma A. Outside Col and Inv: for every rt registered at time t, every i and every chain for (rt, i, x)
in the FINAL table, the whole chain is in T_t and Ext_t(rt)_i = x.

Proof. answer(u_h) = rt and rt was registered at t, so u_h was asked before t (else Inv (b)). The
selected half of u_{l+1} is answer(u_l), so u_l was asked strictly before u_{l+1} (else Inv (a)); the
same for x and u_1. So the chain is in T_t. Outside Col each step of a chain is determined by the
answer it must produce, so the chain for (rt, i) in any table is unique. QED.

Use. Count the verifier's hash calls as queries (run V at the end; +q_V). If V accepts an opening of
(rt, i) then by F4 a chain for (rt, i, x) is in the final table, x being the leaf input V hashed. So
outside Col and Inv every row that can ever be opened under a registered root equals the row decoded
from Ext_t(rt)_i, fixed when the root was registered.

Where the salt is. Salted leaf: x = salt || bytes(row); the extractor reads x from the table and drops
the first 32 bytes. Unsalted leaf: x = tag || bytes(row); it does the same, and treats i as "none" if
tag != tag(i) (V would never hash that x at position i). The decoding bytes(row) -> row is a bijection
on strings of the verifier's length (F1); V hashes no other length. Events, bounds and proof are word
for word the same. In particular:

* Unopened leaves. In both cases the extractor obtains them from the table, not from the proof. A leaf
  digest under which no leaf query was made before registration can never be opened outside Inv, with
  or without salt. That an unsalted leaf could be RECOMPUTED by a third party from the row is true and
  irrelevant here: in the soundness game every query is the adversary's.
* Uniqueness of the extracted row: unique x outside Col, then injective encoding.

### 4.3 Theorem B2 (PROVED as stated; the BCS-shaped decomposition)

Game Snd^id: as Snd, but the adversary wins only if, in addition, for each of the two trees every
opened row equals the row decoded from Ext_t(rt)_i, t the registration time of that tree's root. Then
for Pi in {P, P_h}, with the verifier's queries counted,

    Pr[win Snd(Pi)] <= Pr[win Snd^id(Pi)] + Pr[Col] + Pr[Inv],

    P   : Col over H_N and H_A (one leaf oracle for both trees),
    P_h : Col over H_N, H_A and H_B,
          Pr <= (Q_N^2 + Q_A^2 + Q_B^2)/2^257 + (Q_N + Q_A + Q_B)(2 Q_N + Q_R)/2^256.

Term by term the bound of P_h is the bound of P with the leaf budget split over two oracles; since
Q_A^2 + Q_B^2 <= (Q_A + Q_B)^2 it is never larger at equal total budget (numbers in section 6).
Proof: Lemma A applied to each tree. QED.

What B2 does NOT contain: a bound on Pr[win Snd^id]. In Snd^id the prover is committed, from the
registration of each root, to one vector of rows, and all later challenges are random-oracle outputs;
this is the state-restoration game of the underlying interactive oracle protocol in the sense of
Ben-Sasson, Chiesa and Spooner (their bound: s_sr + 3(Q^2 + 1)/2^lambda), here with queries answered
in the middle of the protocol. That identification, and the value of the state-restoration error of
Hinoki's IOP (BEEP Theorem 4.6, Johnson list bounds, DEEP samples, sumchecks, trace packing, prime
fingerprints, proof of work), are INHERITED / OPEN: the repository has no such analysis. Snd^id is the
same game for P and P_h except for the leaf format, the frame byte and the absorbed salts, which
Theorem R disposes of without any IOP analysis. Theorem R is the result to rely on; B2 only shows
where the hash terms sit and that they do not depend on the salt.

---------------------------------------------------------------------------------------------------
## 5. Executed check of the reduction (RUN)

Directory `/tmp/claude-0/s/819529963963/scratchpad/us/proof/`. Tree `a` = verbatim copy of
`crates/hinoki/src`; `b` = `a` + `hybrid.clean.diff` (`git apply`, clean); `c` = `b` + `mkc.py`, which
replaces the hybrid's two oracles by the reduction's: `HinokiB1`(tag || row) is computed as
`HinokiA1`((tag xor K) || row) for a fixed 32-byte K, and every transcript digest is computed as the
S1-digest of phi_K(transcript bytes) (`h/src/exp.rs` `phi`: psi at offset 50 of the opening and binding
transcripts, iota with A from `formula_a`). Harness `h/` (the harness of `models/hyb/thm` adapted)
compiles the copied modules `pcs/beep`, `pcs/commitment`, `transcript`, `suite`, `binary_field`.

* Kind c: honest hybrid prover and V_h, both with the simulated oracles; V_h accepts; the proof is
  converted (salts tag(i) xor K inserted after the level-0 siblings) and written out.
* Kind a: the UNMODIFIED salted verifier, real BLAKE2s, frame 0xc_, reads the converted proofs.

| geometry | `Policy::new` | rows 0 / 1 | queries 0 / 1 | A (bytes) | accepted by the salted verifier | wrong target rejected |
|---|---|---|---|---|---|---|
| stand-in | (15,[6,8],18,3,30100,[14,10]) | 2^17 / 2^16 | 37 / 28 | 822,407 | 20 / 20 | 20 / 20 |
| Recovery N = 2^16 | (16,[6,8],18,3,30916,[14,10]) | 2^18 / 2^17 | 38 / 28 | 1,641,707 | 20 / 20 | 20 / 20 |
| Recovery N = 2^17 | (17,[6,8],18,3,70000,[14,10]) | 2^19 / 2^18 | 38 / 28 | 3,280,207 | 20 / 20 | 20 / 20 |
| key-switch auth. N = 2^13 | (13,[4,7],13,3,3692,[12,11]) | 2^13 / 2^13 | 58 / 33 | 207,807 | 20 / 20 | 20 / 20 |

Controls: iota switched off (`HYB_CTRL=noiota`): 0 / 4 accepted for Recovery 2^16 and 0 / 4 for the
key-switch geometry; psi switched off (`nopsi`): 0 / 4 and 0 / 4. Logs `run1.log`, `run2.log`,
`run3.log` (`run2.log` ends with truncated control output from a closed pipe; `run3.log` is the clean
control run).

What this shows: Claim 2 for the BEEP opening on honest proofs, with the crate's own verifier: the
grammar of iota (A constant, 25-byte sample records, insertion offset), the wire position of the salts,
the frame offset 50, and that the salted verifier accepts salts it did not choose. What it does not
show: anything about probabilities; malicious provers; the circuit and exchange transcripts (not in
the harness; psi there is READ, F8). The 70,000 data words of the N = 2^17 row are a placeholder that
`Policy::new` accepts, not a pinned circuit's count; the transcript grammar does not depend on it.

---------------------------------------------------------------------------------------------------
## 6. Numbers (`nums.py`, `nums.log`; exact rationals)

n_0 / n_1 = 2^18 / 2^17 (Recovery, N = 2^16), 2^19 / 2^18 (N = 2^17), 2^13 / 2^13 (key-switch
authorization). One verification makes at most 1,160 / 1,226 / 1,183 node hashes, q_0 unsalted-leaf
and q_1 salted-leaf hashes.

Loss of Theorem R, log2, with Q_A288 = Q_B = Q:

| geometry | Q = 2^64 | Q = 2^100 | Q = 2^128 |
|---|---|---|---|
| Recovery N = 2^16 (38 + 28 queries), position-bound | -174 | -138 | -110 |
| Recovery N = 2^17 (38 + 28), position-bound | -173 | -137 | -109 |
| key-switch auth. N = 2^13 (58 + 33), position-bound | -179 | -143 | -115 |
| any, position-free leaf | -192 | -156 | -128 |
| R0 (tree hashes standard model, against P^(B1)) | 0 loss | 0 loss | 0 loss |

Hash terms of Lemma A / Theorem B2 with Q queries to each oracle and Q_R = 2Q (the same to two decimals
for the three geometries):

| | Q = 2^64 | Q = 2^100 | Q = 2^128 |
|---|---|---|---|
| hybrid: Col | -127.42 | -55.42 | above 1 (vacuous) |
| hybrid: Inv | -124.42 | -52.42 | vacuous |
| hybrid: sum | -124.25 | -52.25 | vacuous |
| salted, leaf budget 2Q on the one leaf oracle: sum | -124.14 | -52.14 | vacuous |

Reading: at Q = 2^128 every ROM bound for a 256-bit hash is vacuous for P itself (birthday bound), so
"Q = 2^128" is meaningful only for the loss, which is 2^-109 or smaller. The loss never exceeds the
salted protocol's own hash terms: where those are below 1 it is at least 2^45 times smaller.

---------------------------------------------------------------------------------------------------
## 7. Knowledge soundness

Claimed by P? Not formally. The Orchard statements are statements of knowledge ("Proves knowledge of
`sk`", `key_switch/authorization.rs` l.120), so extractability is what the application needs, and the
repository marks the analysis open (l.95).

Transfer (PROVED from Theorem R's construction). Let E be an extractor for P of any black-box kind
(straight-line from the prover's query list, or rewinding with control of the oracles), with knowledge
error kappa(Q): for every prover B*, Pr[V accepts and E fails] <= kappa. Define E_h := E run on the
prover B = B[A_h] of section 3.2 (B is a prover for P; whatever oracle answers E supplies to
B, B relabels for A_h). CORRECTION (review): B is RANDOMISED and STATEFUL (it holds the secret k, or
in the zero-loss form of R5 a private lazily sampled table), so E must be an extractor that handles
such provers; for a rewinding E, B's coins (k, the private table) are fixed across rewinds. Then Pr[V_h accepts and E_h fails] <= kappa(Q + q_V) + delta_R, by the proof
of Theorem R with W replaced by "E fails" evaluated on B's run. The extracted object is the same
(the committed level-0 message determined by the extracted rows, hence the witness words); with
unsalted leaves the extractor of Lemma A reads the rows from the `HinokiB1` table directly.

Not covered: simulation-extractability / non-malleability (an adversary that sees honest proofs). There
the honest prover's leaf queries are not the adversary's; whether unsalted leaves change anything there
was not examined, for P or P_h.

---------------------------------------------------------------------------------------------------
## 8. Requirements on the implementation, and status with the hybrid diff applied

| # | property | used in | true in the code + diff? |
|---|---|---|---|
| 1 | the salted verifier constrains a salt only through the leaf hash | Thm R, R0 | yes (F5) |
| 2 | level-0 salts are absorbed right after the siblings, with no digest taken in between; P_h absorbs nothing there | Claim 2 | yes (F7; diff removes exactly the `framed_bytes` call for level 0) |
| 3 | all transcript content before the level-0 position samples has policy-fixed length; samples are written back into the transcript | iota well defined | yes (F6, F7); RUN: formula = measured in 96 runs |
| 4 | leaf input = 32-byte tag or salt, then an injective fixed-length row encoding | Lemma A, Prop. C, embedding | yes (F1, F2) |
| 5 | position tag injective on [0, n_0) | embedding, Lemma A | yes (u64 little endian, n_0 <= 2^19) |
| 6 | fixed path length; left/right order from the position bits | Lemma A, Prop. C | yes (F4) |
| 7 | `HinokiB1` distinct from every other personalisation | model M_R of Thm R (not needed for R0, Lemma A, Prop. C) | yes (F9) |
| 8 | level-0 and level-1 leaf inputs have different lengths (288 / 160) | count of bad pairs in delta_R | yes for 16 / 8 lanes (all pinned geometries; `second_fold_log` in {3, 4} gives 8 or 16 lanes: with 16 / 16 add q_1 to Q_A288) |
| 9 | roots are absorbed before the challenges that depend on them | Thm B2 only | yes (F7) |
| 10 | frame byte at a key-fixed offset in each transcript; frames of P and P_h differ in one bit | psi | yes (F8); RUN for the BEEP transcripts only. CORRECTION (review): in the circuit transcript the frame follows the instance, so its offset is fixed ONLY because the key fixes every instance column length (`accepts_instance` is checked first in `verify_inner`); that dependency is part of this requirement. In the exchange and circuit transcripts the offsets are READ, not run |
| 11 | soundness involves verifier code only | scope | yes (F10) |
| 12 | the diff changes nothing else in the verifier | Claim 2 | READ: diff touches `accepts_proof_len`, `prove_or_verify` (level-0 branch), leaf hashing, frame flag; not code-reviewed beyond that |

If the diff is changed (for example a different tag layout, or salts replaced by something absorbed),
items 2, 3, 5 and 12 must be re-read; the proof adapts as long as the unsalted leaf input is
(32 bytes computable from the position) || row.

---------------------------------------------------------------------------------------------------
## 9. Status of each step, and what is not established

| step | status |
|---|---|
| code facts F1-F11 | READ (this line) |
| Theorem R, Claims 1-3, Remarks R0-R4 | PROVED on paper here; re-derived by the reviewer (`us-review.md`); not machine-checked |
| Remark R5 (zero loss under requirement 8) | PAPER, added after review; it is the reviewer's theorem |
| Claim 2 for the BEEP opening, honest proofs | also RUN (80 / 80; controls 0 / 16) |
| Claim 2 for the circuit and exchange transcripts | PROVED from READ offsets; not run |
| Proposition C | PROVED (no model) |
| Lemma A, Theorem B2 | PROVED (ROM) |
| identification of Snd^id with BCS state-restoration soundness; the IOP's error | INHERITED / OPEN (no analysis in the repository) |
| knowledge-soundness transfer | PROVED relative to an extractor for P that handles randomised stateful provers; no such extractor is known to exist in writing |
| model M_R for BLAKE2s | ASSUMED |

What the salted protocol's soundness is assumed to be, for an ABSOLUTE statement about P_h (none of it
is needed for Theorem R): (S1) a state-restoration or round-by-round soundness bound for the composed
interactive oracle protocol with the pinned parameters (the documentation quotes per-round targets of
about 2^-128 "in the work model" and a statistical sum of 2^-108.2 for the stand-in's BEEP rounds, and
calls the composition open); (S2) a BCS-type compilation theorem for this protocol shape (two trees,
queries answered mid-protocol, chained transcripts); (S3) the accounting of proof of work; (S4) the
ideal model for BLAKE2s.

Not established here:
1. Any absolute soundness error for P or P_h.
2. Security against quantum queries: phi_k is fine in the quantum random-oracle model (an injection),
   the embedding of H_B with a secret k and Lemma A are classical lazy-sampling arguments.
3. BLAKE2s as it is rather than as independent random functions per personalisation.
4. Simulation soundness / non-malleability; several keys or proofs in one experiment are covered only
   in so far as the adversary may make any queries (the bound is per key and per forgery).
5. The diff as code: unapplied, compiled and run on scratch copies only, not reviewed; the full crate
   test suite, the device prover and the other crates were not run with it.
6. Machine-checking: nothing in this note is checked in Lean by this line.

---------------------------------------------------------------------------------------------------
## 10. Files

Scratch directory `/tmp/claude-0/s/819529963963/scratchpad/us/proof/`:
`mkc.py` (builds tree `c` from `b`), `h/Cargo.toml`, `h/build.rs`, `h/src/main.rs`, `h/src/exp.rs`
(harness, `phi`, `formula_a`, conversion), `run1.log`, `run2.log`, `run3.log`, `nums.py`, `nums.log`.
Build: `HYB_KIND=c HYB_SRC=.../c/crates/hinoki/src cargo build --release --offline --target-dir tc` and
the same with `a` / `ta`; run `tc/release/hyb-thm-harness <geometry> <trials> <file>` then
`ta/release/hyb-thm-harness <geometry> <trials> <file>`.
