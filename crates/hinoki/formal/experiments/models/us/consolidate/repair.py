#!/usr/bin/env python3
"""Apply the repairs of us-review.md to the five us-*.md notes (exact string replacements).
Usage: repair.py <notes-dir>.  Fails if any target string is missing (so it cannot half-apply)."""
import sys, pathlib
d = pathlib.Path(sys.argv[1])
R = {}
def rep(f, old, new, count=1):
    R.setdefault(f, []).append((old, new, count))

HDR = ("> **Corrected after review.** This note was corrected by the consolidation according to\n"
       "> `us-review.md`; the consolidated statement is `unsalt-sound.md`, which wins wherever the two differ.\n"
       "> Corrections made in this note: {}\n\n")

# ---------------- us-proof
f = "us-proof.md"
rep(f, "Scope: the hybrid protocol P_h of",
    HDR.format("(1) under requirement 8 (leaf lengths differ, true for every pinned geometry) the loss delta_R of\n"
    "> Theorem R is avoidable: Remark R5 (new) states the zero-loss form; Theorem R with delta_R stays as the\n"
    "> statement for `recursive_k = 4`. (2) Requirement 10: in the circuit transcript the frame offset is fixed\n"
    "> only because the key fixes every instance column length. (3) Section 7: the extractor for P must handle\n"
    "> randomised stateful provers.") + "Scope: the hybrid protocol P_h of")
rep(f, "   **eps_sound(P_h; Q) <= eps_sound(P; Q + q_V) + delta_R**, whatever eps_sound(P) is.\n",
    "   **eps_sound(P_h; Q) <= eps_sound(P; Q + q_V) + delta_R**, whatever eps_sound(P) is.\n"
    "   CORRECTION (review): when the level-0 and level-1 leaf inputs differ in length (requirement 8; true\n"
    "   for the three pinned geometries) the term delta_R can be dropped altogether: Remark R5 in 3.6. Theorem\n"
    "   R with delta_R is the statement to use only when both trees have 16 lanes (`recursive_k = 4`).\n")
rep(f, "R4 (position-bound against position-free).",
    "R5 (zero loss under requirement 8; added after review). Suppose the level-0 and level-1 leaf inputs\n"
    "differ in length (288 against 160 bytes: all pinned geometries). Then B needs no secret k and no\n"
    "embedding at shifted salts: it answers a B1 query on a 288-byte input x with its own H_A(x), an A1 query\n"
    "on a 288-byte input from a private lazily sampled table, B1 on other lengths from a second private\n"
    "table, A1 on other lengths with H_A, and S1 queries with H_S o phi_0. The P verifier evaluates H_A at\n"
    "288 bytes only for level-0 leaves and V_h evaluates `HinokiA1` only at 160 bytes, so the simulated\n"
    "oracles are exactly independent and uniform (no bad event) and Claim 2 holds with k = 0, salts tag(i).\n"
    "Hence eps_sound(P_h; Q) <= eps_sound(P; Q + q_T) with NO additive term, q_T = the hash evaluations of\n"
    "one replay of the transcripts up to the level-0 position samples (B needs the positions to insert the\n"
    "tags; no Merkle hash is needed for that). This is Lemma E of `us-model.md` with the explicit injection\n"
    "of 3.1. When both trees have 16 lanes the simulation is not faithful (a level-1 salted leaf is a\n"
    "288-byte `HinokiA1` input the P verifier does evaluate) and Theorem R with delta_R, q_1 added to\n"
    "Q_A288, is the statement.\n\n"
    "R4 (position-bound against position-free).")
rep(f, "B = B[A_h] of section 3.2 (B is an ordinary prover for P; whatever oracle answers E supplies to\nB, B relabels for A_h).",
    "B = B[A_h] of section 3.2 (B is a prover for P; whatever oracle answers E supplies to\nB, B relabels for A_h). CORRECTION (review): B is RANDOMISED and STATEFUL (it holds the secret k, or\n"
    "in the zero-loss form of R5 a private lazily sampled table), so E must be an extractor that handles\n"
    "such provers; for a rewinding E, B's coins (k, the private table) are fixed across rewinds.")
rep(f, "| 10 | frame byte at a key-fixed offset in each transcript; frames of P and P_h differ in one bit | psi | yes (F8); RUN for the BEEP transcripts only |",
    "| 10 | frame byte at a key-fixed offset in each transcript; frames of P and P_h differ in one bit | psi | yes (F8); RUN for the BEEP transcripts only. CORRECTION (review): in the circuit transcript the frame follows the instance, so its offset is fixed ONLY because the key fixes every instance column length (`accepts_instance` is checked first in `verify_inner`); that dependency is part of this requirement. In the exchange and circuit transcripts the offsets are READ, not run |")
rep(f, "| knowledge-soundness transfer | PROVED relative to an extractor for P that is not known to exist in writing |",
    "| knowledge-soundness transfer | PROVED relative to an extractor for P that handles randomised stateful provers; no such extractor is known to exist in writing |")
rep(f, "| Theorem R, Claims 1-3, Remarks R0-R4 | PROVED on paper here, one author, not independently reviewed, not machine-checked |",
    "| Theorem R, Claims 1-3, Remarks R0-R4 | PROVED on paper here; re-derived by the reviewer (`us-review.md`); not machine-checked |\n| Remark R5 (zero loss under requirement 8) | PAPER, added after review; it is the reviewer's theorem |")

# ---------------- us-model
f = "us-model.md"
rep(f, "Scope of this note:",
    HDR.format("(1) Corollary E1: the reduction makes Q + q_T queries, not Q (one transcript replay), unless the game\n"
    "> counts the verifier's queries. (2) 'state-restoration soundness' removed from E1 (that notion belongs to\n"
    "> an interactive oracle proof, not to the compiled protocol). (3) Corollary E2: the extractor for P must\n"
    "> handle randomised stateful provers. (4) The quantum-query remark is restated with the condition it\n"
    "> needs. Section 4a/4b (pad count, mixer rule) and the eps_P figures of section 7 were NOT reviewed.") + "Scope of this note:")
rep(f, "with the same number of oracle queries and EXACTLY the same acceptance probability on the same\n   statement, and a P-extractor yields a P_h-extractor. Loss term: 0. This is a query-for-query\n   relabelling, so it also holds for quantum-query adversaries. It is a paper argument (section 2), not\n   machine-checked, and it says nothing about how large eps_P is.",
    "with the same number of oracle queries plus one transcript replay (q_T; corrected after review) and\n   EXACTLY the same acceptance probability on the same statement, and a P-extractor that handles\n   randomised stateful provers yields a P_h-extractor. Loss term: 0. For quantum-query adversaries the\n   relabelling still works under the condition stated at the end of section 2 (corrected after review).\n   It is a paper argument (section 2), not machine-checked, and it says nothing about how large eps_P is.")
rep(f, "For every algorithm A_h with oracle access making q_A, q_B, q_N, q_S queries there is an algorithm A\nmaking q_A + q_B queries to its leaf oracle, q_N node queries, q_S transcript queries, with",
    "For every algorithm A_h with oracle access making q_A, q_B, q_N, q_S queries there is an algorithm A\nmaking q_A + q_B queries to its leaf oracle, q_N node queries, q_S + q_T transcript queries (CORRECTED\nafter review: A must replay the transcripts once, q_T hash evaluations and no Merkle hash, to learn the\nlevel-0 positions before it can insert the tags; q_T = 0 if the game counts the verifier's queries), with")
rep(f, "    Adv_sound[P_h](q) <= Adv_sound[P](q)     and likewise for state-restoration and adaptive soundness.\nNo additive loss, no collision term, no dependence on the number of queries: the level-0 queries\n(38, 38, 58) and the tree sizes do not enter.",
    "    Adv_sound[P_h](q) <= Adv_sound[P](q + q_T)     and likewise for adaptive soundness.\n(CORRECTED after review: the earlier text also said \"state-restoration soundness\"; that notion is\ndefined for an interactive oracle proof, not for the compiled non-interactive protocol, and is removed\nhere. Row 1b of section 3 is the separate, IOP-level remark.)\nNo additive loss, no collision term: the level-0 queries (38, 38, 58) and the tree sizes do not enter\nthe loss.")
rep(f, "of E1 is an extractor for P_h with the same success probability and the same knowledge error. The",
    "of E1 is an extractor for P_h with the same success probability and the same knowledge error,\nPROVIDED (corrected after review) E_s handles randomised stateful provers: A holds private random\ntables, and for a rewinding extractor these coins are fixed across rewinds. The")
rep(f, "**Quantum queries (scope note only).** The transformation of E1 is applied input-by-input by fixed\nfunctions, so it composes with superposition queries; the private random functions can be taken as\nindependent random functions held by A. Hence Adv_sound[P_h] <= Adv_sound[P] also for quantum-query\nadversaries, as a relative statement. Nothing is known or claimed here about P in the QROM.",
    "**Quantum queries (scope note only; corrected after review).** The transformation of E1 is applied\ninput-by-input by fixed functions, so it composes with superposition queries, PROVIDED the private\ntable for 288-byte `HinokiA1` inputs is a function A can evaluate in superposition: a lazily sampled\ntable is not. Two repairs: A uses a 2q-wise independent function (indistinguishable from random for q\nquantum queries), or the P adversary is given an unused `HinokiB1` oracle and A swaps the two on\n288-byte inputs. With either, Adv_sound[P_h] <= Adv_sound[P] also for quantum-query adversaries, as a\nRELATIVE statement only, by a sketch nobody wrote out. Nothing is known or claimed here about P in the\nQROM.")
rep(f, "* PAPER (one author, unreviewed, ideal-hash model, hypothesis G): Lemma E, Corollaries E1 and E2 --\n  soundness, state-restoration soundness and knowledge soundness of P_h are bounded by those of P with\n  zero loss, for the pinned geometries (Recovery 6-8~14-10 at N = 2^16 and 2^17 with 38 + 28 queries;\n  key switch 4-7~12-11 at N = 2^13 with 58 + 33 queries), also against quantum-query adversaries.",
    "* PAPER (ideal-hash model, hypothesis G; re-derived by the reviewer, corrected as marked): Lemma E,\n  Corollaries E1 and E2 -- soundness of P_h is bounded by that of P with zero additive loss and q_T more\n  queries, and a P-extractor that handles randomised stateful provers gives a P_h-extractor, for the\n  pinned geometries (Recovery 6-8~14-10 at N = 2^16 and 2^17 with 38 + 28 queries; key switch\n  4-7~12-11 at N = 2^13 with 58 + 33 queries). Quantum queries: sketch only, under the condition of\n  section 2.\n* NOT REVIEWED: rows 4a and 4b (pad count, mixer rule) and every number of section 7.")
rep(f, "| 1a | Plain (adaptive) soundness in the ROM | No; exact, loss 0, under G | Corollary E1 (PAPER) |",
    "| 1a | Plain (adaptive) soundness in the ROM | No; exact, additive loss 0 and q_T more queries, under G | Corollary E1 (PAPER) |")
rep(f, "| 1c | Knowledge soundness / extractability | No; exact under G | Corollary E2 (PAPER).",
    "| 1c | Knowledge soundness / extractability | No; exact under G, for extractors that handle randomised stateful provers | Corollary E2 (PAPER).")
rep(f, "| 5 | Quantum random-oracle model | Relative statement unaffected; absolute not claimed | Section 2, last paragraphs (PAPER, scope note). |",
    "| 5 | Quantum random-oracle model | Relative statement expected to carry over under the condition of section 2; absolute not claimed | Section 2, last paragraphs (SKETCH, scope note). |")

# ---------------- us-code
f = "us-code.md"
rep(f, "Scope: read-only study of",
    HDR.format("(1) section 7: the reduction makes at most Q + q_T queries (one transcript replay), not Q. (2) summary\n"
    "> and section 6: the key digest contains the frame but is not an input to verification, so the relabelling\n"
    "> needs no case for it. The error exponents of section 4.2 were not re-run by the reviewer.") + "Scope: read-only study of")
rep(f, "against P making at most Q queries whose proof is accepted by the P verifier exactly when A_h's proof is\naccepted by the P_h verifier, for the same instance. Hence eps_{P_h}(Q) <= eps_P(Q), and any (straight-line\nor rewinding) extractor for P applies to B.",
    "against P making at most Q + q_T queries (CORRECTED after review: B replays the transcripts once to learn\nthe level-0 positions; q_T hash evaluations, no Merkle hash; q_T = 0 if the game counts the verifier's\nqueries) whose proof is accepted by the P verifier exactly when A_h's proof is accepted by the P_h\nverifier, for the same instance. Hence eps_{P_h}(Q) <= eps_P(Q + q_T), and any (straight-line or\nrewinding) extractor for P that handles randomised stateful provers applies to B.")
rep(f, "4. (READ) P_h's verifier is P's verifier with: one flag bit more in the frame byte,",
    "4. (READ) P_h's verifier is P's verifier with: one flag bit more in the frame byte (the frame also enters the key digest, but the key digest is not\n   an input to verification: the transcript absorbs the relation digest, which has no frame; section 6,\n   F6; added after review),")
rep(f, "inputs and is not faithful; (d) a statement about the real BLAKE2s. It was not reviewed by anyone and was\nnot checked against an executable model.",
    "inputs and is not faithful; (d) a statement about the real BLAKE2s. Since this note was written the\nsketch was re-derived by the reviewer (`us-review.md` section 1) and its translation was executed on\nhonest proofs by `us-proof.md` section 5; it is not machine-checked.")

# ---------------- us-lean
f = "us-lean.md"
rep(f, "File: `/home/user/common/crates/hinoki/formal/HinokiZK/UnsaltSound.lean`",
    HDR.format("section 4 item 6: an exact zero-loss relabelling reduction from a P_h prover to a P prover DOES exist on\n"
    "> paper (`us-proof.md` 3.1 and Remark R5, `us-model.md` Lemma E, re-derived in `us-review.md`). It is not in\n"
    "> Lean. The reviewer ran `#print axioms` on all 50 theorems of the file (44 use the three standard axioms,\n"
    "> 6 use none); the count of 19 below is this note's own check of the headline theorems.") + "File: `/home/user/common/crates/hinoki/formal/HinokiZK/UnsaltSound.lean`")
rep(f, "nothing is absorbed there; and the frame flag changes. An exact \"relabel the oracle\" reduction from\n   a P_h prover to a P prover with zero loss is therefore not immediate (the transcript inputs are not\n   related by a fixed injection of byte strings as far as I can see); I did not prove one. Qualitatively\n   P_h gives the prover 38 x 32 (resp. 58 x 32) fewer free bytes before `gamma`, never more.",
    "nothing is absorbed there; and the frame flag changes. CORRECTED after review: an exact \"relabel the\n   oracle\" reduction from a P_h prover to a P prover with zero additive loss EXISTS ON PAPER: the\n   transcript inputs are related by a fixed injection of byte strings (flip the frame bit; parse the\n   position samples, which are in the string, and insert the salt records tag(i) after the level-0\n   siblings): `us-proof.md` 3.1, `us-model.md` Lemma E, `us-review.md` section 1. It is NOT in Lean;\n   formalising Lemma E (two abstract verifiers that touch a level-0 salt only through \"leaf := H(salt,\n   row)\" and \"absorb salt\") is the natural next Lean target. Nothing in `UnsaltSound.lean` is that\n   relative theorem.")

# ---------------- us-impl
f = "us-impl.md"
rep(f, "Task line `impl` of the round",
    HDR.format("none to the content. Reviewer's re-runs: the diff applies and the hinoki suite passes after\n"
    "> regeneration (209 / 0 / 1, own copy); the decoder leniency of section 9 is confirmed. NOT re-run by\n"
    "> anyone else: the 918,724 mutants, the stock suite, orchard, halo2_gadgets and the bare-metal builds.\n"
    "> Section 6.2's random-oracle argument 'that I did not write out' is written out in `us-proof.md` and\n"
    "> `us-model.md`.") + "Task line `impl` of the round")

out = {}
for f, lst in R.items():
    s = (d / f).read_text()
    for old, new, count in lst:
        if s.count(old) != count:
            sys.exit(f"{f}: expected {count} occurrence(s), found {s.count(old)}: {old[:70]!r}")
        s = s.replace(old, new)
    out[f] = s
for f, s in out.items():          # write only after every replacement of every file was found
    (d / f).write_text(s)
    print("repaired", f, len(R[f]))
