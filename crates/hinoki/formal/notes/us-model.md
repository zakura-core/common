# us-model: soundness of the level-0 salt removal -- model questions and interactions

> **Corrected after review.** This note was corrected by the consolidation according to
> `us-review.md`; the consolidated statement is `unsalt-sound.md`, which wins wherever the two differ.
> Corrections made in this note: (1) Corollary E1: the reduction makes Q + q_T queries, not Q (one transcript replay), unless the game
> counts the verifier's queries. (2) 'state-restoration soundness' removed from E1 (that notion belongs to
> an interactive oracle proof, not to the compiled protocol). (3) Corollary E2: the extractor for P must
> handle randomised stateful provers. (4) The quantum-query remark is restated with the condition it
> needs. Section 4a/4b (pad count, mixer rule) and the eps_P figures of section 7 were NOT reviewed.

Scope of this note: which security notions the deployment needs, how the removal of the level-0 leaf
salts (protocol P_h of `formal/notes/hybrid.md` sections 1 and 9) interacts with each of them and with
the rest of the system, and what the salted protocol P's soundness is assumed to be (the inherited
quantity eps_P). No Rust source, doc or Lean file was changed. Nothing was committed. Scratch:
`/tmp/claude-0/s/819529963963/scratchpad/us/model/params.py` (port of `Policy::security`).

Status words. READ: read in the code at the cited place. PAPER: argument written here, one author, not
reviewed. SKETCH: argument outlined, steps named, not written in full. INHERITED: assumed about P, not
proved anywhere in the repo. COMPUTED: exact/float computation by the scratch script. OPEN: neither.
Nothing in this note is machine-checked.

---------------------------------------------------------------------------------------------------
## 0. Summary

1. **The repo contains no soundness proof of the salted protocol P.** `src/lib.rs` l.5 ("needs a
   complete soundness and zero-knowledge analysis"), `docs/protocol.md` section 11 ("A composed analysis
   still needs to establish round-by-round soundness, end-to-end classical security in the
   random-oracle model, and zero knowledge"), `docs/piop.md` "Error budget" and "Soundness of the batch"
   ("the composed argument ... remains open"), and
   `crates/orchard/.../key_switch/authorization.md` ("These are the opening's parameter targets, not a
   proof of the composed system's soundness"). So every soundness statement about P_h can only be
   RELATIVE to P. eps_P is defined in section 7 as an inherited quantity; the numbers there are the
   code's parameter TARGETS, not a bound.

2. **Structural fact (READ + PAPER, section 2): P_h is P with the level-0 salt of row i fixed to the
   public value tag(i), under a relabelled leaf oracle and a relabelled transcript oracle.** The
   unapplied diff implements exactly that (`position_tag` is written into the slot where the salt was,
   `hash_tagged_leaf`), the only other changes being the personalisation (`HinokiB1`), the frame flag,
   and that the 38/58 level-0 salts are neither sent nor absorbed. P's verifier accepts ANY 32 bytes as
   a level-0 salt. Consequence, in the model where the leaf, node and transcript hashes are independent
   random oracles and for geometries whose level-0 and level-1 leaf inputs have different byte lengths
   (all pinned profiles: 288 vs 160 bytes): every prover against P_h is turned into a prover against P
   with the same number of oracle queries plus one transcript replay (q_T; corrected after review) and
   EXACTLY the same acceptance probability on the same statement, and a P-extractor that handles
   randomised stateful provers yields a P_h-extractor. Loss term: 0. For quantum-query adversaries the
   relabelling still works under the condition stated at the end of section 2 (corrected after review).
   It is a paper argument (section 2), not machine-checked, and it says nothing about how large eps_P is.

3. **The deployment needs more than plain soundness.** Both pinned uses are signatures of knowledge
   (`authorization.md`: "which makes the proof a signature of knowledge on M"; the JoinSplit binds
   `SigHash` the same way). Plain soundness of the key-switch authorization statement is close to
   vacuous (an opening of a 64-byte hash value exists for almost every C); the needed notions are
   knowledge soundness and simulation extractability. The salt removal affects knowledge soundness not
   at all (item 2) and simulation extractability only through the zero-knowledge term, i.e. through the
   earlier ZK study (tier 1 / tier 2), which is where the level-0 salt was doing work.

4. No interaction found with grinding, PAD_WORDS = 3072, the private-reserve mixer rule, or any
   in-circuit verifier (there is none; `recursive_k` is a fold arity, not recursion).

5. Flags on P's parameters and documents (section 7.4): the published error budget and the
   authorization.md table are for N = 2^15 / 37 queries; the pinned Recovery circuits are N = 2^16 and
   2^17 with 38 queries, where the largest statistical round error is a fold challenge at 2^-110.1 /
   2^-109.2 and fold work is 18 / 19 bits (the doc says "up to 17"). Sum of round targets counting work:
   about 2^-124.2 for every pinned geometry; statistical (no credit for work): 2^-107.5, 2^-106.6,
   2^-112.0.

---------------------------------------------------------------------------------------------------
## 1. Code facts the arguments use (all READ; file:line in `crates/hinoki/src`)

| # | fact | where |
|---|---|---|
| C1 | Salted leaf = BLAKE2s-256, personalisation `HinokiA1`, no key, no length prefix, input = salt (32 bytes) followed by the row, each lane 16 bytes little-endian. Level 0: 16 lanes, 288 bytes, 5 compressions. Level 1: 2^second_fold_log lanes; all pinned profiles have `recursive_k: 3`, so 8 lanes, 160 bytes. | `pcs/commitment.rs` 451-452, 607-623; `pcs/beep/mod.rs` 24 (`FIRST_FOLD_LOG = 4`), 104-113 |
| C2 | Node = BLAKE2s-256, personalisation `HinokiN1`, input = left digest followed by right digest, exactly 64 bytes. Leaves and nodes are separated by personalisation only (not by a prefix byte). | `commitment.rs` 451, 591-601 |
| C3 | Every other hash (transcripts, work checks, mixer, key and relation digests) uses personalisation `HinokiS1` and starts with an 8-byte length and a label. Keyed BLAKE2Xs streams (salts, masks, weights) carry no personalisation and a key. XOF blocks use a different parameter block (node offset, inner hash length). | `suite.rs` 20-47, 55-66; `transcript/mod.rs` 22-27 |
| C4 | The Merkle multiproof binds the position: `verify` takes the transcript-derived sorted distinct `positions`, checks `last < leaves`, the exact sibling count, and at every height puts the running hash left or right according to the position bit; the tree height is fixed by the policy. | `commitment.rs` 845-879, 806-819 |
| C5 | The only verifier uses of an opened salt are (i) `hash_salted_leaf(row, salt)` fed to `commitment::verify`, and (ii) `framed_bytes`, which absorbs each salt into the BEEP transcript after the siblings of the same level. No comparison, range or format check on a salt. Any 32 bytes are accepted as a salt. | `beep/mod.rs` 953-963, 617-628 |
| C6 | Order inside a level: work check, positions sampled, opened rows absorbed, siblings absorbed, salts absorbed, Merkle check; then (level 0 only) work check for the level-1 batch and the batching challenges. So in P the level-0 salts influence the level-1 batch grind and every later challenge; in P_h (H4) nothing is absorbed in their place. | `beep/mod.rs` 938-978 |
| C7 | Root R_0 is absorbed, with the frame, in three places: the circuit transcript (after application domain, relation digest, log rows, the whole instance), the binding transcript `Halo2 BEEP witness binding v1`, and the BEEP transcript `Halo2 BEEP opening v1` (with `data_words`, mixer seed, binding values, a 32-byte context squeezed from the earlier transcript, the extended weights, the target). The level-1 root is absorbed in the BEEP transcript before its pins are sampled. | `proof/mod.rs` 204-219; `beep/mod.rs` 252-263, 790-795, 913-914 |
| C8 | The leaf hash binds neither the key, the frame, the circuit, the instance nor the tree size. This is so in P (salt, row) and in P_h (position, row). The statement is bound to the tree only through C7. | C1, hybrid.md section 9 |
| C9 | Work check input = `HinokiS1`-domain hash of (label `Halo2 BitZ opening proof of work v1`, 32-byte digest of the current transcript state, bits as u32, nonce as u64). Difficulty bits come from `Policy::security` (positions, bad positions, list bound) and `query_work`; none depends on the leaf format. The verifier accepts any valid nonce, absorbs it, and all later challenges depend on it. | `transcript/mod.rs` 93-143; `beep/mod.rs` 327-335 |
| C10 | Transcript encoding: absorb = `0x00`, 8-byte length, message; sample = `0x01`, 8-byte count, then the sampled bytes are hashed back. Every operation is marked and length-prefixed, so a transcript state is a uniquely parseable byte string. | `transcript/mod.rs` 31-83 |
| C11 | Proof decoding rejects trailing bytes and any BEEP length outside the multiproof bounds; `verify` requires the wire to be consumed exactly. | `proof/proof_encoding.rs` 29-73; `beep/mod.rs` 1044-1048 |
| C12 | The mask map is public and linear: for every committed message m and every mixer seed, <extend_weights(w), m> = <w, D(m)> with D(m)_i = m[start+i] + scale_i * m[pad_i] (characteristic 2). The extended weights are absorbed. `PAD_WORDS` and the pad selection rule enter only D and `Policy::new`. | `beep/compact_mask.rs` 46-112; `beep/mod.rs` 783-795 |
| C13 | Exactly two Merkle trees per proof, both built by `commit_salted`; no other caller. | grep `commit_salted`, `beep::commit` |
| C14 | The diff of hybrid.md section 9: `position_tag(i)` = i as u64 little-endian + 24 zero bytes, written into the same 32-byte slot as the salt and hashed under `HinokiB1`; level-0 salts not sent, not read, not absorbed; `accepts_proof_len` drops them; frame flag 0b1110_0000. | hybrid.md 445-700 |

Not found anywhere in the repo: `HinokiA1`/`HinokiN1` outside `crates/hinoki/src` (so no other crate,
circuit or gadget recomputes a Hinoki leaf); a Hinoki verifier expressed as a circuit.

---------------------------------------------------------------------------------------------------
## 2. The embedding (PAPER; the fact everything else leans on)

**Model.** H_A, H_B, H_N (personalisations `HinokiA1`, `HinokiB1`, `HinokiN1`), H_S (`HinokiS1`) and the
BLAKE2Xs block functions are independent random functions on byte strings. Adversaries are bounded only
in the number of queries (classical; see the last paragraph for quantum queries).

**Hypothesis G (geometry).** 32 + 16 * lanes_0 != 32 + 16 * lanes_1, i.e. the level-0 and level-1 leaf
inputs differ in length. True for every pinned profile (lanes 16 and 8: 288 and 160 bytes). FALSE for
`recursive_k: 4` (lanes 16 and 16), which appears in tests only (`proof/tests/mod.rs` 551, 635;
`binary_circuit.rs` 1112).

**Definitions.** For a P_h key K_h let K_s be the P key of the same circuit and profile (frames differ
in the flag bit only). For a P_h proof pi let ins(pi) be pi with the 32-byte strings tag(i_1), ...,
tag(i_q0) inserted after the level-0 siblings, where i_1 < ... < i_q0 are the level-0 positions (a
function of the transcript, hence of pi and the oracles).

**Lemma E (verifier equivalence).** Assume G. There are a bijection p of the set of byte strings and an
oracle transformation
    H_A'(x) = H_B(x) if |x| = 288, H_A(x) otherwise;   H_S' = H_S o p^-1;   H_N' = H_N;
such that for every statement, every pi and every value of the oracles:
    V_h^{H_A, H_B, H_N, H_S}(K_h, x, pi) accepts  <=>  V_s^{H_A', H_N', H_S'}(K_s, x, ins(pi)) accepts.
If (H_A, H_B, H_N, H_S) are independent uniform, so are (H_A', H_N', H_S').

*Proof.* By C5, C6, C14 the two verifiers run the same code except: (a) level-0 leaf hash:
V_h computes H_B(tag(i) || row), V_s on ins(pi) computes H_A'(tag(i) || row), a 288-byte input, so the
same value; level-1 leaves are 160-byte inputs, where H_A' = H_A; nodes are equal. (b) Transcript
strings: the P_h state strings and the P state strings on ins(pi) differ by the frame flag byte inside
each absorbed frame message and by the q0 absorbed tags after the level-0 siblings. Let t be the map
that makes these two edits on a P_h transcript state string. By C10 state strings parse uniquely, the
positions needed to compute the inserted tags are a function of sampled bytes that are themselves part
of the string, and deleting the tags and flipping the flag inverts t; so t is injective from the set
T_h of P_h state strings to the set T_s of P state strings (prefixes before the first frame are common
and fixed by t). Both complements are countably infinite, so t extends to a bijection p. With H_S' =
H_S o p^-1 every digest V_s takes of p(s) equals the digest V_h takes of s; therefore the squeezed
challenges, the query positions, the work-check inputs (C9: digest, bits, nonce) and all later strings
correspond by induction along the transcript. (c) Length checks (C11, C14) agree by construction of
ins. Independence: H_A' is assembled from disjoint parts of two independent uniform functions, and
H_S o p^-1 is uniform because p is a bijection. []

**Corollary E1 (soundness, any flavour that only involves the adversary and the verifier).** Assume G.
For every algorithm A_h with oracle access making q_A, q_B, q_N, q_S queries there is an algorithm A
making q_A + q_B queries to its leaf oracle, q_N node queries, q_S + q_T transcript queries (CORRECTED
after review: A must replay the transcripts once, q_T hash evaluations and no Merkle hash, to learn the
level-0 positions before it can insert the tags; q_T = 0 if the game counts the verifier's queries), with
    Pr[V_s accepts A's output for (K_s, x)] = Pr[V_h accepts A_h's output for (K_h, x)]   (equality).
A runs A_h, answers H_B(x) for |x| = 288 by its own H_A(x), H_B on other lengths and H_A on 288-byte
inputs by private random functions (V_h never evaluates either), H_S(x) by its own H_S(p(x)), and
outputs ins(pi). Hence, writing Adv for the supremum over adversaries with a given query budget:
    Adv_sound[P_h](q) <= Adv_sound[P](q + q_T)     and likewise for adaptive soundness.
(CORRECTED after review: the earlier text also said "state-restoration soundness"; that notion is
defined for an interactive oracle proof, not for the compiled non-interactive protocol, and is removed
here. Row 1b of section 3 is the separate, IOP-level remark.)
No additive loss, no collision term: the level-0 queries (38, 38, 58) and the tree sizes do not enter
the loss.

**Corollary E2 (knowledge soundness).** If E_s is an extractor for P that works from the adversary's
query log and output (straight-line) or by rewinding, then running E_s on the transformed adversary A
of E1 is an extractor for P_h with the same success probability and the same knowledge error,
PROVIDED (corrected after review) E_s handles randomised stateful provers: A holds private random
tables, and for a rewinding extractor these coins are fixed across rewinds. The
extracted witness is the same function of the level-0 tree contents (C12: witness bits = D(decoded
message)).

**What E, E1, E2 do NOT say.** (i) Nothing about the size of Adv_sound[P]; that is section 7. (ii)
Nothing when G fails (recursive_k = 4): there P uses one oracle for both levels and P_h two, and the
exact relabelling breaks on level-1 salts of tag form; a relative statement then needs the usual
Merkle-extraction argument, with a loss of the order (Q^2 + Q) / 2^256 in the number Q of leaf and node
queries (SKETCH, not written). (iii) Nothing about the real BLAKE2s: outside the ideal model the two
protocols differ by a personalisation constant, a fixed public salt and 38 fewer absorbed messages, and
the claim becomes the heuristic that BLAKE2s under distinct personalisations behaves as independent
functions (the same heuristic P already needs for `HinokiA1` / `HinokiN1` / `HinokiS1`). (iv) p is not
claimed to be efficiently computable on arbitrary strings; t and its inverse are, which is what a
concrete reduction evaluates on well-formed transcripts. A query-bounded statement needs only
existence. (v) Nothing about notions in which an HONEST prover's output appears (zero knowledge,
simulation extractability): an honest P_h proof is an honest P proof whose level-0 salts are public
constants, which is precisely the difference the ZK study is about.

**Quantum queries (scope note only; corrected after review).** The transformation of E1 is applied
input-by-input by fixed functions, so it composes with superposition queries, PROVIDED the private
table for 288-byte `HinokiA1` inputs is a function A can evaluate in superposition: a lazily sampled
table is not. Two repairs: A uses a 2q-wise independent function (indistinguishable from random for q
quantum queries), or the P adversary is given an unused `HinokiB1` oracle and A swaps the two on
288-byte inputs. With either, Adv_sound[P_h] <= Adv_sound[P] also for quantum-query adversaries, as a
RELATIVE statement only, by a sketch nobody wrote out. Nothing is known or claimed here about P in the
QROM.

**Machine-checking candidate.** Lemma E is a statement about two deterministic verifiers and is the
natural Lean target for the soundness line: model a verifier as a function of (oracles, proof bytes)
that touches a level-0 salt only through "leaf := H(salt || row)" and "absorb salt"; prove acceptance
is invariant under (fix salt := tag, drop absorption, compose the transcript oracle with a bijection).
Whether the Lean file of the sibling task states exactly this must be read from that file; this note
does not claim it.

---------------------------------------------------------------------------------------------------
## 3. Table: notion or interaction / affected? / argument / residual risk

| # | notion or interaction | affected by the removal? | argument (status) | residual risk |
|---|---|---|---|---|
| 1a | Plain (adaptive) soundness in the ROM | No; exact, additive loss 0 and q_T more queries, under G | Corollary E1 (PAPER) | eps_P itself is unproved (INHERITED, section 7). G fails for recursive_k = 4 (tests only). Ideal-hash model. |
| 1b | State-restoration / round-by-round soundness of the underlying IOP | No | The IOP of P_h is the IOP of P with a verifier that ignores, and no longer receives, a part of each level-0 symbol that never entered a decision (C5). A state-restoration prover against the IOP of P_h embeds into one against P's by appending fixed salts; a round-by-round "doomed" predicate for P that ignores salts is one for P_h (PAPER, short). | P has no written round-by-round analysis. |
| 1c | Knowledge soundness / extractability | No; exact under G, for extractors that handle randomised stateful provers | Corollary E2 (PAPER). The straight-line extractor reads level-0 rows from H_B queries instead of H_A queries; position binding (tag(i)) makes the row-to-position assignment explicit. | The repo CLAIMS signatures of knowledge (`authorization.md`) but proves no extractor for P. Needed notion: plain soundness of the key-switch statement is near-vacuous (existence of a preimage of a 64-byte value from an 800-bit witness). |
| 1d | Simulation soundness / simulation extractability (the signature-of-knowledge property the deployment relies on) | Only through the ZK term | SKETCH. SE = "a prover that has seen simulated proofs cannot prove anything new without knowing a witness". The adversary side transfers by E1. The simulated-proof side is where the level-0 salt mattered: the simulator must output level-0 sibling hashes without knowing the unopened rows. With salts that costs q/2^256 unconditionally; without, it is the ZK hop of the hybrid study (tier 1 bad event E_0 plus tier-2 leaf terms). So the SE error of P_h is at most that of P plus the P_h-vs-P ZK distance already quantified in hybrid.md / real3072.md, with the same open items (A4, several proofs under one oracle). | OPEN for P itself (neither ZK nor soundness composed). SE under many simulated proofs needs multi-proof ZK of P_h, which the ZK notes list as not covered. |
| 1e | Proof malleability on the wire | No new handle, none removed | READ. P: an opened salt cannot be altered (it is inside the leaf hash checked against the root, C5; changing it needs a second preimage under H_A); unopened salts are not in the proof; so salts never made P re-randomisable by a third party. P_h: the level-0 opening has no free bytes at all. In both: every nonce is absorbed and followed by challenges (C9), the final-level siblings and salts are bound by the Merkle check, trailing bytes and length variants are rejected (C11). | Strong non-malleability (same statement, different accepted proof without the witness) is not proved for either. A witness holder can always re-prove. hybrid.md section 9 reports single-bit corruption runs on a scratch copy (evidence only). |
| 1f | Is a P_h proof a deterministic function of (witness, pads, seeds)? | Partly | READ. The level-0 tree and root become a deterministic function of the masked message (witness, pad stream, public mixer seed). The proof as a whole still depends on the level-1 salt seed, the field-mask seeds and (deterministically) the first valid nonces. No soundness use of this. | A repeated masked message gives a repeated root; that needs a repeated pad seed (prover RNG failure). In P the level-0 salt seed was an independent second draw, so P_h has one layer less of defence against a bad RNG -- a hiding matter, not soundness. |
| 2a | Several proofs / several instances: equal (position, row) at level 0 gives equal leaf hashes | No soundness effect | PAPER. Soundness games contain no honest secret; the bound is in the adversary's query budget, not in the number of proofs. E1 holds for every statement simultaneously and for any number of forgery attempts. Merkle binding and extraction never used the salt's randomness, only that the leaf input determines the row. | Hiding only: across proofs and keys an observer can compare sibling leaf hashes and test one row guess against many proofs at the same position (multi-target). Listed as not covered in the ZK notes. |
| 2b | Cross-proof / cross-key reuse of leaves, subtrees, roots; replay | No | PAPER. The leaf binds no key or frame in P either (C8). A subtree or root copied from another proof is a commitment the copier can open only where it knows the content (P: salt and row; P_h: row). Knowing the content of what one commits to is harmless for soundness. The statement is bound through the root in the circuit transcript (C7), which also contains domain, relation digest, instance and frame. Replaying an entire proof for the same (statement, message) is inherent and handled by the application (SigHash, nullifiers). Level-0 leaves of all keys share one domain in both protocols (FIRST_FOLD_LOG is fixed, so 288 bytes always); tag(i) does not contain the tree size. P and P_h proofs cannot be confused: different leaf domain, frame flag and length. | In P_h a third party can open a further position of someone else's tree iff it can guess that row; in P never (unknown salt). That is the ZK tier-1 question again, not a soundness one. |
| 2c | Should the leaf hash bind the key or frame digest? | Not needed for soundness in either protocol | PAPER (2b). Optional hardening for hiding across proofs, at no wire cost: the 24 zero bytes of tag(i) could carry a per-proof public value (e.g. 24 bytes of the mixer seed, which is drawn before the commitment and already on the wire) or of the key digest. Soundness-neutral by Lemma E (P accepts any salt). NOT analysed for ZK; it would change the object the existing ZK theorems and Lean files speak about. | None for soundness. |
| 3 | `recursive_k` / recursion / in-circuit verification | No | READ. `recursive_k` is "number of variables folded in BEEP's second round" (`proof/mod.rs` 51-52), passed as `second_fold_log`; it is not proof recursion. No circuit verifies a Hinoki proof or hashes a Hinoki leaf (`HinokiA1`/`HinokiN1` occur only in `crates/hinoki/src`). The BLAKE2s Merkle trees that ARE hashed in-circuit are the Zcash pool trees of the statement (`ZcashIRW`/`ZcashORC`/`ZcashSAP`, position in the BLAKE2s salt parameter; `docs/protocol.md` 4.3), unrelated to the commitment trees and with disjoint personalisations from `HinokiB1`. | If a recursive verifier is ever written: the unsalted leaf is still 288 bytes / 5 compressions, with 32 public-derived bytes in place of 32 witness bytes per query; constraint count essentially unchanged. Hypothetical. recursive_k = 4 breaks hypothesis G (row 1a). |
| 4a | PAD_WORDS = 3072 | No soundness interaction with the salt removal | PAPER from C12. For every m and seed the verifier's claim is about the public linear image D(m); soundness and extraction go through D whatever the number of pads. PAD_WORDS can change `packed_log` (`Policy::new` takes max with ceil_log2(data_words + PAD_WORDS)) and so move a circuit to the next geometry; then eps_P changes as in section 7, identically for P and P_h. | A circuit whose N changes gets different query counts and round errors; pinned fixtures and key digests change. Not a salt matter. |
| 4b | Private-reserve mixer rule (rulep.md) | No | PAPER from C12. The rule changes which pad index is selected, i.e. D, on prover and verifier alike; D stays a public linear map determined by the absorbed seed. The mixer seed is prover-chosen in both protocols; any seed is sound. | Prover and verifier must implement the same rule (a mismatch is a completeness failure, not a soundness one). |
| 5 | Quantum random-oracle model | Relative statement expected to carry over under the condition of section 2; absolute not claimed | Section 2, last paragraphs (SKETCH, scope note). | P's parameters are classical targets; Merkle binding at 256 bits has the usual cubic-root quantum collision bound; nothing composed. |
| 6 | Grinding / proof of work | Input values change, structure and difficulty do not | READ (C6, C9). In P the level-0 salts are absorbed before the level-1 batch work check, so that grind's digest depends on them; in P_h it does not. Salts are fixed by the commitment (C5), so they were never a free nonce. Work bits are functions of the code parameters only. Under Lemma E the work-check inputs of the two verifiers coincide. | None found. |
| 7 | What P's soundness is assumed to be | n/a | Section 7 (INHERITED + COMPUTED). | Section 7.4 flags. |

---------------------------------------------------------------------------------------------------
## 4. Notes on row 1d (simulation extractability), since it is the notion the applications name

`authorization.md`: "No constraint reads M. The proof binds it through its transcript ... which makes
the proof a signature of knowledge on M"; "Changing either C or M fails verification"; READ in
`proof/mod.rs` 204-219: the whole instance (C and M) is absorbed before the root. That gives message
binding in the Fiat-Shamir sense. A signature of knowledge needs, beyond knowledge soundness and zero
knowledge, that seeing honest (or simulated) proofs does not help forge. The standard route for
Fiat-Shamir arguments is: ZK simulator that programs the oracle + knowledge soundness + a
uniqueness-type property of the last messages. Where the level-0 salt enters that route:

* adversary's own trees: not at all (section 2);
* simulated proofs: the simulator has to publish level-0 sibling hashes of rows it does not know. In P
  it picks them at random and is caught only if the adversary queries H_A at the right 256-bit salt. In
  P_h it is caught if the adversary queries H_B at (tag(i), row) for the true row of a sibling, i.e.
  exactly the event bounded in the hybrid's tier 2 outside the tier-1 bad event E_0;
* reuse of a simulated/honest root by the adversary under a different M: new query positions, which
  need rows the adversary has not been shown. P: also the salt (2^-256 per try). P_h: the row only;
  guessing it is again the tier-1/tier-2 event.

So, as a SKETCH: SE-error(P_h) <= SE-error(P) + (number of proofs seen) x (single-proof ZK distance
between P_h and P from hybrid.md / real3072.md), provided the multi-proof composition of that ZK
distance holds. That proviso is listed as not covered by the ZK notes, and SE of P is itself unproved.
This is the one place where "soundness-like" security of the deployment is not independent of the
earlier ZK work.

---------------------------------------------------------------------------------------------------
## 5. Notes on rows 2a-2c (several proofs)

Why no soundness consequence, stated once more without the embedding: a Merkle commitment is binding
because (leaf input -> digest) and (children -> digest) are collision resistant; nothing requires leaf
inputs to be unpredictable or distinct across trees. In P a malicious prover is free to use the same
salt everywhere, so "equal rows give equal leaves" is already an available behaviour in P; P_h makes it
the only behaviour. Any attack on P_h that exploits it is an attack on P by a prover that picks
salt_i = tag(i).

Does position binding matter for soundness? No: the Merkle path already binds the position (C4), in P
and P_h alike. tag(i) is there for the hiding argument (and it makes Lemma E's salt a legal P salt).

---------------------------------------------------------------------------------------------------
## 6. Notes on row 6 (grinding) and on transcript framing

Checked for an ambiguity that the removal could touch: the work digest is the hash of a complete
transcript state, a squeeze root is the hash of a state extended by `0x01 || count`; by C10 a complete
state never ends in an unanswered sample header with count > 0, and the work hash itself lives under a
different label, so the three families of H_S inputs are disjoint in both protocols. Removing 38
absorbed 32-byte messages between the level-0 siblings and the next work check keeps the string
uniquely parseable (the next operation in P_h is an absorbed 8-byte nonce; in P a 32-byte salt), which
is what makes the map t of Lemma E injective.

---------------------------------------------------------------------------------------------------
## 7. The inherited quantity eps_P

### 7.1 Definition used by the relative statement

eps_P(K, q) := sup over adversaries making at most q oracle queries (ideal model of section 2) of
Pr[ V_s accepts (x, pi) and x is not in the language of K ]; eps_P^know(K, q) likewise for the failure
probability of a fixed extractor. Corollaries E1/E2: eps_{P_h}(K_h, q) <= eps_P(K_s, q) and
eps_{P_h}^know <= eps_P^know, under G. The repo gives no bound on either. What the repo does contain
is a per-round TARGET, reproduced next.

### 7.2 What the parameters target (READ: `beep/mod.rs` 19-27, 289-335, 395-430, 554-570; `docs/piop.md` "Error budget")

List decoding inside the Johnson radius for an interleaved Reed-Solomon code of rate 2^-l: agreement
threshold a = ceil(sqrt(n k)) + ceil(n / 2^slack) rows out of n, list bound L from a Cauchy-Schwarz
count (`johnson`), b = n - a "bad" rows. Per-round errors as the code's comments and the doc use them
(BEEP Theorem 4.6, a preprint that "proves the theorem in outline" per the doc):

* out-of-domain / binding samples: L^2 (2^log / 2^128)^s, s = 2;
* DEEP samples of a fold: (2^128 L)^3 / (b+1)^2 x (2^half_log / 2^128)^s, s = 5 or 6;
* fold challenge: (b + 1 + 2L) / 2^128, preceded by ceil(log2(b+1+2L)) bits of work;
* batching challenge: L / 2^128, preceded by ceil(log2 L) bits of work;
* queries: prod_{i<q} (a - i)/(n - i) for q distinct positions, q the least value with this at most
  2^-(129 - query_work), preceded by query_work bits of work;
* sumcheck/GKR rounds before BEEP: 2^-126..2^-128 statistical with 2..10 bits of work
  (`WORK_BITS = 10`), three prime fingerprints about 2^-168, trace packing 2 x 2^-128 (doc figures, not
  recomputed here).

"Counting work" means subtracting the work bits from the exponent, i.e. pricing each attempt at 2^w
hashes. That is a cost model, not a statistical error: in a pure query-counting ROM statement the
round errors are the "statistical" ones and enter multiplied by the number of attempts.

### 7.3 Numbers per geometry (COMPUTED by `us/model/params.py`, a line-by-line port of `Policy::security`, `johnson`, `distinct_queries`)

Check of the port: for the documented stand-in (N = 2^15) it returns 37 and 28 queries, largest
statistical round 2^-111.03, sum 2^-108.17, counting work 2^-128.07 and 2^-124.22 -- the doc says
2^-111.0, 2^-108.2, 2^-128.1, 2^-124.2 (27 rounds, work before 18). For the key switch it returns
query errors 2^-116.80 and 2^-116.15 -- `authorization.md` says 116.8 and 116.1.

| geometry | level | rows | agreement a | bad b | list L | queries | query err | fold err / work | batch err / work | DEEP samples (worst err) |
|---|---|---|---|---|---|---|---|---|---|---|
| Recovery 6-8~14-10, N = 2^16, work 18 | 0 | 2^18 | 32,784 | 229,360 | 5,736 | 38 | 2^-114.00 | 2^-110.12 / 18 | 2^-115.51 / 13 | 6,6,6,5 (2^-194.2) |
| | 1 | 2^17 | 8,320 | 122,752 | 456 | 28 | 2^-111.44 | 2^-111.08 / 17 | 2^-119.17 / 9 | 5,5,5 (2^-208.3) |
| Recovery 6-8~14-10, N = 2^17, work 18 | 0 | 2^19 | 65,568 | 458,720 | 6,373 | 38 | 2^-113.99 | 2^-109.15 / 19 | 2^-115.36 / 13 | 6,6,6,6 (2^-287.7) |
| | 1 | 2^18 | 16,640 | 245,504 | 469 | 28 | 2^-111.40 | 2^-110.09 / 18 | 2^-119.13 / 9 | 6,5,5 (2^-210.2) |
| Key switch 4-7~12-11, N = 2^13, work 13 | 0 | 2^13 | 2,050 | 6,142 | 769 | 58 | 2^-116.80 | 2^-115.09 / 13 | 2^-118.41 / 10 | 5,5,5,5 (2^-192.4) |
| | 1 | 2^13 | 729 | 7,463 | 355 | 33 | 2^-116.15 | 2^-115.00 / 13 | 2^-119.53 / 9 | 5,5,5 (2^-216.3) |
| (stand-in, N = 2^15, work 18) | 0 | 2^17 | 16,392 | 114,680 | 4,780 | 37 | 2^-111.03 | 2^-111.08 / 17 | 2^-115.78 / 13 | 6,6,5,5 (2^-192.9) |
| | 1 | 2^16 | 4,160 | 61,376 | 430 | 28 | 2^-111.50 | 2^-112.07 / 16 | 2^-119.25 / 9 | 5,5,5 (2^-211.6) |

Binding / pin samples: 2 at every level in every geometry, errors between 2^-196.7 and 2^-221.1.

BEEP only, 27 rounds each:

| geometry | largest statistical round | sum statistical | largest counting work | sum counting work |
|---|---|---|---|---|
| Recovery N = 2^16 | 2^-110.12 (level-0 fold challenge) | 2^-107.50 | 2^-128.08 | 2^-124.19 |
| Recovery N = 2^17 | 2^-109.15 (level-0 fold challenge) | 2^-106.60 | 2^-128.09 | 2^-124.15 |
| Key switch N = 2^13 | 2^-115.00 (level-1 fold challenge) | 2^-111.98 | 2^-128.00 | 2^-124.19 |
| stand-in N = 2^15 | 2^-111.03 (level-0 queries) | 2^-108.17 | 2^-128.07 | 2^-124.22 |

These are the right-hand side the relative theorem inherits IF one accepts, for P: (S1) BEEP Theorem
4.6 as stated in the preprint; (S2) bounds for the five parts the doc lists as outside it (initial
binding evaluations and their batching, interleaved DEEP samples of the first fold, distinct instead of
independent queries, the directly checked final message, all proof of work); (S3) a composed
round-by-round argument through the four chained transcripts and the pre-BEEP reductions ("has to
follow one committed message through every reduction"); (S4) a BCS-type compilation theorem for this
non-standard shape (query answers absorbed mid-protocol, two trees, multiproofs), adding the Merkle
terms of order (Q^2 + Q)/2^256; (S5) the ideal-hash model for BLAKE2s with personalisations. None of
S1-S5 is established in the repo. None is touched by the salt removal (section 2).

### 7.4 Flags (parameters or documents that look inconsistent; all independent of the salt removal)

F1. `docs/protocol.md` section 8 and 11, `docs/piop.md` "Error budget" and the table in
    `authorization.md` describe the JoinSplit as 2^15 packed words with 37 and 28 queries. The pinned
    Recovery fixture asserts 2^16 packed words (`ironwood_join_split/tests/fixtures.rs` l.19, l.62),
    which gives 38 and 28 queries and the row "Recovery N = 2^16" above. The documented budget is
    therefore not the budget of the pinned circuit.
F2. `docs/protocol.md` section 11: "Other rounds use up to 17 bits of proof of work". At N = 2^16 the
    level-0 fold work is 18 bits and at N = 2^17 it is 19 bits, more than the 18-bit query work. The
    largest statistical round error at the pinned sizes is a fold challenge (2^-110.1, 2^-109.2), not a
    query round as the doc says for 2^15.
F3. The sum over BEEP's rounds counting work is about 2^-124.2 in every geometry, below the 128-bit
    label; the doc says so ("no margin for the losses of a composed analysis"). The pre-BEEP rounds add
    to it. Without credit for work the sums are 2^-106.6 .. 2^-112.0.
F4. The first level's query count overshoots at N = 2^16/2^17 (38 queries give 2^-114.0 where 2^-111
    was required; 37 give about 2^-110.97, just short). Harmless.
F5. `key_digest` binds TARGET, FIELD_BITS, the slack logs and WORK_BITS, but the transcripts absorb only
    the relation digest and the 6-byte frame (C7), and `circuit_digest` "covers neither the domain nor
    the opening parameters" (`proof/mod.rs` 153-155). A verifier must therefore be pinned by
    `key_digest`; this is documented, and P_h's new frame flag changes both digests as intended.
F6. Hypothesis G fails for `recursive_k: 4`. If such a profile were ever pinned, the exact embedding of
    section 2 would have to be replaced by an extraction argument with a small Merkle loss.

Not checked: the correctness of the Johnson list bound formula, of the DEEP exponent, or of using the
per-word query bound without a list factor; these belong to S1/S2.

---------------------------------------------------------------------------------------------------
## 8. What is and is not established here

* READ: the code facts C1-C14.
* PAPER (ideal-hash model, hypothesis G; re-derived by the reviewer, corrected as marked): Lemma E,
  Corollaries E1 and E2 -- soundness of P_h is bounded by that of P with zero additive loss and q_T more
  queries, and a P-extractor that handles randomised stateful provers gives a P_h-extractor, for the
  pinned geometries (Recovery 6-8~14-10 at N = 2^16 and 2^17 with 38 + 28 queries; key switch
  4-7~12-11 at N = 2^13 with 58 + 33 queries). Quantum queries: sketch only, under the condition of
  section 2.
* NOT REVIEWED: rows 4a and 4b (pad count, mixer rule) and every number of section 7.
* PAPER: rows 2a, 2b, 4a, 4b of the table. SKETCH: row 1d and the G-fails case.
* COMPUTED: section 7.3, reproducing the two documented data points.
* INHERITED and unproved: every absolute number for P (S1-S5).
* OPEN: any absolute soundness or knowledge-soundness bound for P or P_h; simulation extractability of
  either; behaviour with the real BLAKE2s; the diff as code (it is unapplied and was not reviewed, and
  Lemma E is about the protocol the diff describes, checked against the diff text, not against a
  compiled binary).
* Not run: no test executes the embedding (convert a P_h proof into a P proof under relabelled hashes);
  with real BLAKE2s that conversion is not possible, since the relabelling is of ideal oracles.
