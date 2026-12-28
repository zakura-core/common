# us-review: adversarial review of the five "salt removal soundness" notes

Reviewed: `us-code.md`, `us-proof.md`, `us-lean.md`, `us-impl.md`, `us-model.md` (same directory).
Repository `/home/user/common` at HEAD b0ef6e6; nothing under `/home/user/common` was modified by this
review, nothing committed. Scratch: `/tmp/claude-0/s/819529963963/scratchpad/us/review/`.

Status words: LEAN = machine-checked by the kernel; PAPER = written argument, re-derived by me;
READ = read in the source by me; RUN = executed by me; INHERITED = taken from another note without
re-running; ASSUMED; OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

No claim of the five notes is WRONG in a way that changes the conclusion. I found no soundness weakness
introduced by removing the level-0 salts, and no way to break the reduction. Four claims need repair
(section 4). The two notes that seem to disagree on the loss (us-proof: loss delta_R > 0; us-model and
us-code: loss 0) are both right: they prove two different theorems, and for the pinned geometries the
zero-loss one applies (section 3).

The repository contains NO soundness proof of the salted protocol P (READ: `docs/protocol.md` section 8
last paragraph, "A composed analysis still needs to establish round-by-round soundness, end-to-end
classical security in the random-oracle model, and zero knowledge"). Every statement about P_h is
therefore RELATIVE to P.

---------------------------------------------------------------------------------------------------
## 1. The theorem I stand behind

**Model M.** BLAKE2s-256 under the personalisations `HinokiS1` (H_S: all transcripts, work hashes,
mixer, digests), `HinokiA1` (H_A: salted leaf) and `HinokiB1` (H_B: unsalted leaf) are three independent
uniformly random functions on byte strings. Every other hash (`HinokiN1` nodes, BLAKE2Xs roots and
blocks, keyed streams) is an arbitrary oracle independent of these three; it may be a fixed function.
Adversaries are classical, unbounded in time, randomised, and bounded only in the number Q of oracle
queries.

**Hypothesis G.** The level-0 and level-1 leaf inputs have different byte lengths. RUN on the patched
crate: 288 and 160 bytes for all three pinned geometries (16 and 8 lanes). False only for
`recursive_k = 4`, which no pinned profile uses (READ: both orchard profiles and all gadget profiles
set `recursive_k: 3`).

**Theorem (relative soundness, zero loss; PAPER).** Fix a key of P_h and let the P key be the same key
with the frame flag 0xc0 in place of 0xe0. Assume M and G. For every prover A_h against P_h making at
most Q queries there is a prover B against P making at most Q + q_T queries such that, for every
predicate W on statements,

    Pr[V_h accepts A_h's output (x, pi_h) and W(x)]  =  Pr[V accepts B's output (x, pi) and W(x)].

Hence eps_sound(P_h; Q) <= eps_sound(P; Q + q_T), with NO additive term. q_T is the number of hash
evaluations in one replay of the transcripts up to the level-0 position samples (no Merkle hashes);
it is 0 if the game already counts the verifier's queries.

**Variant without G (us-proof Theorem R; PAPER).** Without G (or if one refuses to let B keep a private
table), the same holds with the additive loss delta_R = Q_A288 * min(n_0, Q_B + q_0) / 2^256, where
Q_A288 counts 288-byte `HinokiA1` queries of A_h and of the verifier (so add q_1 when both trees have
16 lanes).

**Variant with only the transcript hash idealised (us-proof Remark R0; PAPER).** If only H_S is a random
oracle and all tree hashes are arbitrary fixed functions: eps(P_h; Q) <= eps(P^(B1); Q + q_T), zero
loss, where P^(B1) is P with the level-0 leaf personalisation renamed to `HinokiB1`.

**Knowledge soundness.** P claims none (READ). Transfer only: any extractor E for P that works for
randomised stateful provers, run on B, is an extractor for P_h for the same statement with the same
knowledge error (plus delta_R in the variant without G).

**Loss per geometry** (the user's three):

| geometry | rows 0 / 1 | queries 0 / 1 | leaf bytes 0 / 1 | additive loss (G holds) | delta_R if one uses Theorem R instead, Q = 2^64 / 2^100 / 2^128 |
|---|---|---|---|---|---|
| Recovery 6-8~14-10, N = 2^16 | 262,144 / 131,072 | 38 / 28 | 288 / 160 | 0 | 2^-174 / 2^-138 / 2^-110 |
| Recovery 6-8~14-10, N = 2^17 | 524,288 / 262,144 | 38 / 28 | 288 / 160 | 0 | 2^-173 / 2^-137 / 2^-109 |
| key-switch auth. 4-7~12-11, N = 2^13 | 8,192 / 8,192 | 58 / 33 | 288 / 160 | 0 | 2^-179 / 2^-143 / 2^-115 |

Rows, queries, lanes: RUN (my test `rv_parameters` calls `Policy::security` in the patched crate).
delta_R figures: INHERITED from us-proof `nums.py`; I re-derived the first by hand
(2^64 * 2^18 / 2^256 = 2^-174).

**Proof (re-derived by me; this is us-model Lemma E with us-proof's explicit injection).**
B runs A_h and answers its queries as follows.
* `HinokiB1` on a 288-byte input x: B's own H_A(x). `HinokiB1` on other lengths: a private lazily
  sampled table.
* `HinokiA1` on a 288-byte input: a private lazily sampled table. Other lengths: B's own H_A.
* `HinokiS1` on tau: B's own H_S(phi(tau)), phi the injection below.
* Everything else: passed through.
On output (x, pi_h), B replays the transcripts to obtain the level-0 positions i_1 < ... < i_q0 and
inserts the 32-byte strings tag(i_j) as salts after the level-0 siblings.
(1) phi = iota o psi. psi flips bit 5 of the frame byte, in every `HinokiS1` string that starts with one
of the five transcript labels and is long enough; it is an involution. iota acts on strings with the
BEEP opening label: it parses the position sample records (which the transcript contains, because
squeezed bytes are written back), and if the string reaches the end of the level-0 sibling records it
inserts the q_0 records `0x00 || 32 as u64 || tag(i_j)` there. iota is injective (the parse depends
only on the prefix before the insertion point). So H_S o phi is a uniformly random function.
(2) Under G the P verifier evaluates H_A at 288 bytes only for level-0 leaves and V_h evaluates
`HinokiA1` only at 160 bytes and `HinokiB1` only at 288 bytes. So the four simulated functions are
independent and uniform (exactly model M), and each verifier evaluation in V on (x, pi) is the image of
the corresponding evaluation in V_h on (x, pi_h): leaf H_A(tag(i) || row) against `HinokiB1`(tag(i) ||
row); transcript string phi(tau) against tau; work seeds and BLAKE2Xs on equal digests. Both verifiers
run the same code otherwise, so they take the same decision. QED.

Code facts the proof uses, each READ by me in `crates/hinoki/src` and in the diff:
* The salted verifier uses a salt in exactly two places: `hash_salted_leaf` (beep/mod.rs 956-960) and
  one absorption (`framed_bytes`, 953-955). It accepts any 32 bytes.
* The level-0 salts are absorbed right after the siblings; no digest is taken between them
  (the next finalisation is the batch work check). The diff removes exactly that `framed_bytes` call
  for level 0.
* Everything absorbed or squeezed before the level-0 position samples has a length fixed by the policy
  (fields, nonces, one root); samples are 25-byte records written back into the state
  (`fill_sampling_bytes`); positions are drawn until q_0 distinct values exist, which the parse
  reproduces.
* The frame is absorbed in five transcripts at an offset fixed by the key: BEEP opening and witness
  binding (after the root), the two `Exchange` transcripts (after context, root, binding, shape frame),
  and the circuit transcript (after domain, relation digest, log rows, the instance and the root).
  In the circuit transcript the offset depends on the instance column lengths; these are fixed by the
  key (`accepts_instance` is checked first in `verify_inner`). No transcript is finalised before its
  frame is absorbed.
* The key digest (`key_digest`, label `zcash/halo2-hinoki/key/v2`) contains the frame but is not used
  by `verify_inner`; the transcript absorbs `self.digest`, the relation digest, which has no frame.
  The mixer hash absorbs only the seed. So no other `HinokiS1` string needs relabelling.
* Merkle check (`commitment::verify`): positions sorted, distinct, below the leaf count; exact sibling
  count; depth log2(rows); left/right from the position parity; one root comparison. Positions come
  from the transcript, not from the proof.
* `packed_log` is at most 18 (`Policy::new`), so the flag bits 0xe0 and 0xc0 never collide with the
  size bits.

What the theorem does NOT say: (a) any absolute bound: eps(P) is OPEN in the repository; (b) anything
about real BLAKE2s: outside M the claim is the heuristic that BLAKE2s with distinct personalisations
behaves as independent functions, which P already needs; (c) anything from collision resistance alone
(only Merkle binding is available there, section 2); (d) quantum queries; (e) simulation soundness,
simulation extractability or non-malleability, which involve honest proofs and therefore the
zero-knowledge property of P_h; (f) the diff as production code: it is unapplied.

---------------------------------------------------------------------------------------------------
## 2. What is machine-checked, paper, run, inherited, assumed, open

| item | status |
|---|---|
| Merkle binding at a fixed position, any depth, explicit collision finder; salted, fixed-salt and position-bound leaves; partial trees (multiproof abstraction); cross-role collisions; both trees under one hash | LEAN (`HinokiZK/UnsaltSound.lean`: `binding`, `salted_binding`, `fixedSalt_accepts_iff`, `posBound_binding`, `pt_binding`, `pt_compat_or_coll`, `two_tree_binding`) |
| Counting for a uniform random function on a FINITE domain against a deterministic adaptive querier: bad-event bound, birthday bound, guessing bound | LEAN (`bad_count`, `collision_count`, `guess_count`, `fixed_point_hit`) |
| Union bound "accept false => Bad or Win" with the Bad term discharged | LEAN (`soundness_compose`); its hypotheses `hRed` and `hWin` are NOT proved for Hinoki |
| The relative theorem of section 1 (relabelling) | PAPER; not machine-checked. Executed on honest proofs only: us-proof ran the unmodified salted verifier on converted hybrid proofs, 80 of 80 accepted, controls 0 of 16 (INHERITED; I read the logs, did not re-run) |
| Theorem R with delta_R, Remark R0, Proposition C, Lemma A, Theorem B2 (us-proof) | PAPER; re-derived by me, correct |
| That `walk`/`verify` evaluates a uniform-depth partial tree with the opened leaves at the queried positions | READ (me) + PAPER; not formalised |
| Hybrid diff applies and the crate suite passes with regenerated fixtures: 209 passed, 0 failed, 1 ignored | RUN (me, own copy and own target directory) |
| Forged-commitment and wire attacks of section 5 | RUN (me) |
| us-impl's 918,724 mutants, orchard suites, device builds | INHERITED |
| Soundness of P: BEEP Theorem 4.6, the parts outside it, the composed round-by-round argument, BCS-type compilation, proof-of-work credit | OPEN in the repository; ASSUMED by any absolute reading |
| BLAKE2s personalisations as independent random oracles | ASSUMED |
| packed_log 16, 17, 13 of the real pinned circuits | INHERITED for 2^17 and 2^13; for the JoinSplit, READ: `RECOVERY_PACKED_WORDS = 2^23 / 128 = 2^16` in the orchard fixture test |

Lean check (RUN): `lake env lean HinokiZK/UnsaltSound.lean` compiles from source with no error;
`lake build` passes (6,729 jobs); the file has no `sorry`, `admit`, `native_decide`, `axiom`,
`opaque` or `implemented_by`; `#print axioms` on all 50 theorems: 44 depend on `propext`,
`Classical.choice`, `Quot.sound` only, 6 on no axiom.

What each Lean theorem does and does not say about Hinoki:
* The binding theorems are about abstract functions hL, hN and list-shaped paths. They say: two accepted
  openings at one position with different leaves give a collision. They are not about BLAKE2s bytes
  and not about the multiproof code; the link is by reading.
* `position_swap` says the node chain alone does not bind the position when a node has two equal
  children. This does not contradict "the path binds the row position" in the sense soundness needs:
  the verifier fixes the position, and `binding` then gives one leaf per position.
* The counting theorems need `Fintype X` (a finite input space) and a deterministic algorithm. Byte
  strings of bounded length satisfy this; a randomised adversary is covered by averaging (PAPER).
* `soundness_compose` is a union bound. All the content specific to Hinoki is in the hypothesis
  `hRed`. It does not show that P or P_h is sound, and it is not a relative statement between them:
  it gives the same formula for both because the salt appears in neither hypothesis. us-lean says
  this correctly.

---------------------------------------------------------------------------------------------------
## 3. Where the notes disagree, resolved

1. **Loss delta_R (us-proof) against loss 0 (us-model, us-code).** Both correct. us-proof embeds H_B
   into H_A at salts tag(i) xor k with a secret k and pays for the event that A_h hits such a salt.
   us-model and us-code answer A_h's 288-byte `HinokiA1` queries from a private table instead, which
   is a perfect simulation exactly when the P verifier never evaluates `HinokiA1` at 288 bytes outside
   level 0, i.e. under G. us-proof's own requirement 8 is G, so under its own hypotheses the loss can
   be dropped. Theorem R remains the right statement when G fails (with q_1 added to Q_A288, as
   us-proof notes).
2. **"Position binding is false" (us-lean) against "the Merkle path binds the position" (others).**
   Different statements; see `position_swap` above. No conflict for soundness.
3. **Query budget.** us-model and us-code say B makes the same number of queries as A_h; us-proof says
   Q + q_V. B must learn the level-0 positions to insert the tags, which costs one transcript replay.
   Correct form: Q + q_T (section 1), or equal budgets if the game counts the verifier's queries.
4. **Order of absorption.** All notes agree with the code (READ): level-0 positions are drawn after
   root 1 and the level-1 pin claims; level-0 salts are absorbed after the siblings and before the
   level-1 batching challenge; level-1 salts after everything.

---------------------------------------------------------------------------------------------------
## 4. Verdict per claim

### us-code
| claim | verdict |
|---|---|
| Hash roles, personalisations, byte layouts (N1 64 bytes; A1 salt \|\| row, 288 / 160; B1 tag \|\| row, 288; S1 with length-prefixed label) | CORRECT (READ; `rv_forged_leaf_rules` "raw-honest" RUN: plain BLAKE2s-`HinokiB1` over u64 LE position, 24 zero bytes, row reproduces the library root) |
| Merkle check fixes depth, order, sibling count; positions transcript-derived, sorted, distinct | CORRECT (READ) |
| Salt enters only the leaf hash and one absorption; salt seed never absorbed | CORRECT (READ) |
| Position order in the transcript | CORRECT (READ) |
| Frame absorbed in all five transcripts and in the key digest | CORRECT (READ). Addition: the key digest is not used in verification |
| Parameter table (rows, queries) | CORRECT for rows and queries (RUN). Error exponents 2^-114.00 etc.: not re-run (INHERITED) |
| Repository has no soundness proof of P, no knowledge-soundness claim | CORRECT (READ `docs/protocol.md`) |
| Diff: verifier-side changes are the flag, the length pre-filter, the level-0 leaf, the new personalisation | CORRECT (READ, hunk by hunk) |
| Zero-loss sketch under M1-M3 | CORRECT WITH REPAIR: "at most Q queries" must be Q + q_T (B replays the transcript). The handling of strings in the image of phi (fresh values) is right and needed |

### us-proof
| claim | verdict |
|---|---|
| Theorem R, Claims 1-3 | CORRECT. I checked: iota injective; psi an involution; no digest taken between siblings and salts; bad-event count. Note: under requirement 8 the loss is avoidable (section 3.1) |
| "frame byte at a key-fixed offset" in the circuit transcript | CORRECT WITH REPAIR: fixed only because the key fixes the instance column lengths (`accepts_instance`); say so. RUN evidence exists for the BEEP transcripts only |
| Remark R0 | CORRECT |
| Proposition C | CORRECT; the abstract core is LEAN (`pt_binding`), the link to `walk` is READ |
| Lemma A and the bound on Col, Inv | CORRECT (re-derived; "time <= s" covers a query that mentions its own answer) |
| Theorem B2 | CORRECT as stated; it bounds nothing about Snd^id, as the note says |
| Knowledge-soundness transfer | CORRECT WITH REPAIR: the extractor for P must accept randomised stateful provers (B holds k or a private table); for a rewinding extractor B's coins are fixed across rewinds |
| delta_R numbers | CORRECT (first entry re-derived; rest INHERITED) |

### us-lean
| claim | verdict |
|---|---|
| Build passes; no sorry / admit / native_decide / new axioms | CORRECT (RUN, all 50 theorems) |
| Statements (1)-(5) as described | CORRECT; each statement read against its description. Nothing vacuous: hypotheses are satisfiable (examples in the file) |
| "does NOT prove P_h or P sound" | CORRECT, and it must stay worded that way |
| "No zero-loss reduction ... is not immediate" | CORRECT WITH REPAIR: the reduction exists on paper (section 1); it is not in Lean |
| Choice m = 2 mentioned digests per transcript input | CORRECT for extraction (root 0 and root 1 are the only digests whose preimages matter; READ) |

### us-impl
| claim | verdict |
|---|---|
| Diff applies; hinoki suite 209 / 0 / 1 after regeneration | CORRECT (RUN: `git apply` of `hybrid_final_with_fixtures.patch` on a fresh `git archive HEAD`, own target directory: 209 passed, 0 failed, 1 ignored) |
| The three source files of `hybrid_final.diff` equal the delivered `hybrid.clean.diff` | CORRECT (RUN: `cmp` of the delivered diff with us-impl's copy; `git apply --check` at the repository root passes) |
| 0 accepted forgeries; rejection at the Merkle check | Not re-run at that scale (INHERITED). My own smaller attacks agree (section 5) |
| Decoder leniency: only a length range is checked before verification | CORRECT (READ `accepts_proof_len`; RUN: all 10,258 proofs with 32 q_0 inserted bytes pass the length pre-filter and all are rejected by `verify`) |
| "P_h is P with salt := position tag" experiment | Plausible; not re-run (INHERITED). Consistent with us-proof's stronger run |
| orchard, gadgets, thumbv7em results | Not re-run (INHERITED) |

### us-model
| claim | verdict |
|---|---|
| Lemma E | CORRECT. The extension of t to a bijection is unnecessary (an injection suffices) but valid |
| Corollary E1, "same number of queries", "equality" | CORRECT WITH REPAIR: equality of acceptance probability holds; the budget is Q + q_T unless verifier queries are counted |
| E1 for "state-restoration soundness" | CORRECT WITH REPAIR: that notion belongs to an interactive oracle proof, not to the compiled protocol; drop it or define it |
| Corollary E2 | CORRECT WITH REPAIR: same condition on the extractor as above |
| Quantum-query remark | CORRECT WITH REPAIR: the private table for 288-byte `HinokiA1` inputs must be a random function usable in superposition (a 2q-wise independent function suffices); or give the P adversary an unused `HinokiB1` oracle and swap. Relative only, as stated |
| No soundness effect of PAD_WORDS = 3072 or the private-reserve mixer rule | Not reviewed here (they change prover-side layout and a public linear map; I did not re-derive it) |
| Simulation extractability affected only through zero knowledge | Plausible sketch; unproved, as the note says |
| eps_P figures (2^-124.2 with work, 2^-107.5 / 2^-106.6 / 2^-112.0 without) | Not re-run (INHERITED). These are parameter targets, not proved errors |

### Flagged weaknesses of the salted protocol
| flag | verdict |
|---|---|
| `recursive_k = 4` gives both trees 288-byte `HinokiA1` leaves and one node hash that binds no tree or level | CONFIRMED as a fact (READ: `Policy::new` allows `second_fold_log` 3..=4). NOT a soundness break: binding of each tree at fixed depth still reduces to collisions. Its only effect here is that the zero-loss relabelling fails and Theorem R (with q_1 added) is the statement |
| Documentation describes the JoinSplit at 2^15 words, 37 queries; pinned key is 2^16, 38 queries | CONFIRMED (READ `docs/protocol.md` section 8 table against the orchard fixture constant; RUN: 38 queries at packed_log 16) |
| Fold work is 18 / 19 bits at the pinned sizes where the document says "up to 17" | CONFIRMED (RUN: `fold_work` = (18, 17) at 2^16, (19, 18) at 2^17, (13, 13) at 2^13) |
| Node hash binds no level, index or tree size; leaf binds no key | CONFIRMED (READ), same in P and P_h; harmless because the verifier fixes depth and the root is bound to the statement through the transcripts |
| Length pre-filter does not separate P and P_h encodings | CONFIRMED (RUN), harmless: the verifier consumes the wire exactly and rejects leftovers |
| Relation digest hashes a table without a length; serde-built `Policy` could bypass `Policy::new` | Not examined by me |

---------------------------------------------------------------------------------------------------
## 5. My own attacks (RUN; patched crate; file `ws-h/crates/hinoki/src/pcs/beep/rv.rs`, log `rv.log`)

These use a malicious prover: the level-0 commitment is built by a test-only constructor with rows and
leaf digests of my choice, then the crate's prover runs normally, so every challenge and proof of work
is recomputed and a rejection comes from the check under test, not from a stale transcript. The prover
and verifier share `prove_or_verify`, so a prover-side `None` is the same check on the same state (but see the limitation below the table).

| attack | geometry | result |
|---|---|---|
| Honest leaves through the forging path (control) | ks13 | 4 of 4 accepted |
| Honest leaves recomputed with plain BLAKE2s-`HinokiB1` (control of the byte layout) | ks13 | 4 of 4 accepted |
| Leaf under the neighbouring position's tag | ks13 | 0 of 4 |
| Leaf under `HinokiA1` with the tag as salt (the salted layout) | ks13 | 0 of 4 |
| Tag = position + number of rows | ks13 | 0 of 4 |
| Tag 0 for every row; no tag; big-endian tag; tag in the last 8 bytes | ks13 | 0 of 4 each |
| Leaf under `HinokiN1`; under the test-only `HinokiL1` | ks13 | 0 of 4 each |
| Rows corrupted under correctly formed leaves: every row; every second row | ks13 | 0 of 6; 0 of 6 |
| One row in 64 corrupted | ks13 | 46 of 120 accepted; (63/64)^58 * 120 = 48.1 expected |
| One row in 1,024 corrupted | ks13 | 55 of 60 accepted; 56.7 expected |
| One row in 16 exchanged with another | ks13 | 0 of 40; 0.9 expected |
| 32 q_0 bytes (0x00 or 0xff) inserted at every 8th offset of an honest proof | ks13 | 0 of 10,258 accepted; all pass the length pre-filter |
| Statement bit flips (root, context, mixer seed, binding values, target) | ks13 | 0 of 1,152 accepted |

The corrupted-row lines are the expected proximity behaviour of P as well (a commitment that is close
to a codeword is accepted when no bad row is queried); they show the harness is not vacuous and that
acceptance depends only on the queried rows. They are not a finding against P_h.

Recovery N = 2^16 (one proof per rule, about four minutes each with my slow test constructor): honest
1 of 1 accepted, plain-BLAKE2s honest 1 of 1 accepted, neighbouring tag 0 of 1, salted layout under
`HinokiA1` 0 of 1. I stopped the run there: the other seven rules at 2^16 and all rules at 2^17 were
NOT run.

Limitation: a rejection is counted whether the prover's own copy of the check refused to finish the
proof or the verifier rejected finished bytes; the split was not recorded. In the first failed run of
this test the prover refused (returned `None`) for a forged leaf rule, so at least the leaf-rule
rejections happen in the shared Merkle check on the prover side.

Not done: stock build and stock suite (us-impl's 209 / 0 / 1 for stock is INHERITED); attacks that need
a designed false codeword or a hash collision; orchard-level proofs.

---------------------------------------------------------------------------------------------------
## 6. Things all five lines could have missed, checked here

* **Salts as a grinding nonce.** In P the level-0 salts are absorbed before a challenge. They are not a
  free nonce: each is fixed by its leaf digest under the already bound root. Removing them removes no
  defence and adds no freedom. (READ)
* **Key digest in the transcript.** If a digest containing the frame were absorbed, the relabelling
  would need one more case. It is not: the transcript absorbs the relation digest. (READ)
* **Flag bit against size bits.** 0xe0 | packed_log cannot equal 0xc0 | packed_log' for sizes 10..=18.
  (READ)
* **Variable number of position samples.** Positions are drawn until q_0 distinct ones exist, so the
  insertion offset is not a constant. The injection parses the samples from the string; us-proof's
  iota does this correctly. (READ)
* **Other verifiers.** `HinokiA1`, `HinokiN1`, `hash_salted_leaf` occur only in `crates/hinoki/src`
  (and in experiment copies under `formal/`); there is no second verifier or in-circuit verifier to
  update. (RUN: grep)
* **Batched leaf hashing.** The diff threads the personalisation through the NEON / AVX2 batch path.
  That is prover-side only (completeness, not soundness) and was not run on aarch64 by anyone.
* **Position tag width.** `position as u64`, rows at most 2^19 on pinned profiles; injective.

None of these gives an attack.

---------------------------------------------------------------------------------------------------
## 7. Recommended next steps

1. Formalise Lemma E in Lean as a statement about two abstract verifiers that touch a level-0 salt
   only through "leaf := H(salt, row)" and "absorb salt". Today the main theorem is PAPER.
2. Extend us-proof's executed check of the relabelling to the circuit and exchange transcripts (full
   proofs), since their frame offsets are READ only.
3. Correct `docs/protocol.md` section 8 (2^15 / 37 queries / "up to 17 bits") independently of this
   change.
4. If `recursive_k = 4` is ever pinned, give the two trees' leaves different personalisations (the
   hybrid does this for level 0 already).

---------------------------------------------------------------------------------------------------
## 8. Files

* `/tmp/claude-0/s/819529963963/scratchpad/us/review/ws-h/` : `git archive HEAD` + us-impl's
  `hybrid_final_with_fixtures.patch` + my test-only additions (`src/pcs/beep/rv.rs`, 20 lines at the end
  of `src/pcs/commitment.rs`, 2 lines at the end of `src/pcs/beep/mod.rs`)
* `/tmp/claude-0/s/819529963963/scratchpad/us/review/test_h.log` : crate suite, 209 / 0 / 1 (before my additions)
* `/tmp/claude-0/s/819529963963/scratchpad/us/review/rv.log` : my attacks
* `/tmp/claude-0/s/819529963963/scratchpad/us/review/ax_all.lean` : `#print axioms` for all 50 theorems
