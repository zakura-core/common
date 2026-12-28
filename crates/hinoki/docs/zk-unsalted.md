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
| **MODEL** | Exact computation in a standalone model of the view (C or Python, written from the source, not running the crate's code). The scripts and logs are named in the notes and are not in this repository. Evidence for the computed instances only, and weaker than **COMPUTED**. |
| **HEURISTIC** | An estimate without proof. |
| **OPEN** | Neither proved nor refuted. |

Neither the unsalted variant nor the hybrid of §4.7 is implemented, and
the pad region is 2,048 words in the code. No Rust source file was changed
for this analysis; the hybrid's code change exists as a diff that is not
applied ([hybrid §9](../formal/notes/hybrid.md)), and every run with 3,072
pads used a scratch build that differs in the constant `PAD_WORDS`.

Section 10 is about a different question, on which every absolute
statement of this document depends: whether the salted protocol, as it
runs today, is zero knowledge in its clear part (hypothesis A4).

Section 11 is about soundness of the hybrid, which the zero-knowledge
analysis does not touch. Its result is relative: the hybrid is as sound
as the salted protocol in the random-oracle model, by a proof on paper.
The repository has no soundness proof of the salted protocol, so
nothing absolute follows.

## 1. Summary and status

**Clear-view zero knowledge (A4) of the salted protocol, examined at
3,072 pads (§10, [clearview](../formal/notes/clearview.md),
[rankstmt](../formal/notes/rankstmt.md),
[rankcheck](../formal/notes/rankcheck.md)).** A4 says
that everything in a proof other than Merkle digests and salts can be
simulated without the witness. The salted protocol needs it, and so does
every absolute statement below. First what is not proved and what was
found:

- **A4 is not proved with a cryptographically small error for any of the
  eight pinned circuits.** It is reduced on paper, with the linear core
  machine-checked, to
  $`\varepsilon_{\mathrm{int}} \le \varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$
  for one honest proof and an honest verifier.
  $`\varepsilon_{\mathrm{pre}} \le n_P \cdot 2^{-260.99}`$ covers the
  layers before the opening (**PAPER**, one complete reading of the
  code). $`\varepsilon_{\mathrm{CV}}`$ is the probability that the 3,072
  compact pads fail to hide the opening's linear view. A round that set
  out to prove $`\varepsilon_{\mathrm{CV}} \le 2^{-100}`$ did not reach
  it for any circuit. What is proved on paper, modulo lemmas inherited
  from earlier rounds, for every position set and under the current
  rules: at most $2^{-17.12}$ for the four circuits with $2^{16}$
  message words, at most $2^{-16.87}$ for the three with $2^{17}$ (by a
  transfer of the inherited lemmas that nobody re-derived line by line),
  and no bound for key-switch authorization ($2^{13}$).
- **The obstruction is exact.** For $2^{16}$ and $2^{17}$ message words
  99% of the bound is the union bound for one event: one of 672 (688)
  mixed words that the proof must cover has all 16 pads in a fixed
  reserve of 973 (982) pads. Removing it needs a statement about fixed field constants,
  independence across the basis towers of the two trees, which is
  **OPEN** (under it: $2^{-106.71}$ to $2^{-111.78}$), or a reserve
  chosen after the mixer, whose failure probability nobody computed. For
  $2^{13}$ a lemma of the chain has no proof at that geometry, and for
  some position sets the condition really fails with probability
  $2^{-35.21}$ over the mixer; those position sets have probability
  below $2^{-290}$ for an honest verifier.
- **With a change of the public mixer rule** (mixed positions never
  select the first 1,280 pads; not in the crate) the bound is
  $2^{-112.58}$ or better for the seven large circuits, on paper with
  the same inherited lemmas, and there is still no bound for $2^{13}$
  (§10.4, [rulep](../formal/notes/rulep.md)). A round on this rule
  established three things. The rule's matching theorem (failure at
  most $2^{-310}$) and the logical skeleton from a matching to the rank
  condition are **LEAN**, in abstract form: no machine-checked statement
  is about Hinoki's code or matrices, and three steps between the Lean
  files and the code are paper. The rule was written as a diff and run
  on scratch copies: all eight circuits prove and verify, the
  measurements resolve no difference in cost, every proof changes and
  no key digest does. And the lemma
  that is missing at $2^{13}$ is false for explicit position sets, so
  for key-switch authorization, the hardware-wallet circuit, the rule
  gives a bound only per position set satisfying a public predicate
  ($2^{-113.96}$) and no bound on
  $`\varepsilon_{\mathrm{CV}}`$.
- **The cheapest failures of the condition that were found** have
  probability $2^{-405.27}$ ($2^{13}$), about $2^{-476}$ ($2^{16}$) and
  $2^{-479}$ ($2^{17}$) for an honest verifier. Nothing found suggests
  that the true error is near $2^{-100}$; what is missing is a proof.
- **No leak was found for an honest verifier**: 0 exceptions on several
  hundred transcripts with exact linear algebra, among them 209 fresh
  transcripts of the real prover, and 26 more in the final audit over
  seven of the eight circuits, that each certify their pad selection
  and positions for every claim vector. This is evidence; it excludes
  nothing below a few percent per geometry.
- **The interactive protocol leaks to a malicious verifier** that sends
  1 for all seven fold challenges and queries level-0 row 0 (reproduced).
  This is outside the model and has probability $2^{-890}$ for an honest
  Fiat–Shamir proof, so it is not an attack on the deployed proof.
- A failure of the rank condition would not abort: the proof would
  verify and reveal a linear functional of the committed data.
- **A prover-side check of the condition was designed and proved on
  paper; it is not in the code** (§10.10,
  [rankcheck](../formal/notes/rankcheck.md)). The honest prover
  evaluates a public predicate on the proof it has just made, and on
  failure discards the attempt and starts again with all randomness
  fresh, at most 16 times. In the ideal-transcript model, for one proof
  and an honest verifier, the released proof together with the number
  of attempts is then within $`16\,\varepsilon_{\mathrm{pre}}`$, below
  $2^{-244}$, of a simulation for the seven circuits with $2^{16}$ or
  $2^{17}$ message words, with an exact check that works at 2,048 and
  at 3,072 pads and leaves verifier and proof format unchanged; and
  within $2^{-111.77}$ for key-switch authorization with a cheap check
  that needs 3,072 pads. These are **PAPER**; the rejection-sampling
  and composition steps are **LEAN** for abstract experiments, and no
  machine-checked statement is about Hinoki. Not established: the
  passage from the ideal-transcript model to the proof string when
  attempts are discarded (a sketch); the cost of the cheap check on
  the hardware wallet (about 675,000 field multiplications and 0.47 MB
  on a host; never run on the device); any proved bound on how often
  the cheap check rejects (none was observed). The exact check costs
  1.6 to 6.6 s and 38 to 90 MB of a host core per proof and cannot run
  on the device.
- **At the crate's 2,048 pads the hardware-wallet circuit has no
  affordable check.** Its opening is rank-degenerate there: every
  honest transcript has 12 pad-free combinations of view rows beyond
  the structural ones, all free of the data, so the rank equality on
  which every cheap check and every proof of §10.4 rests is false for
  every transcript, while the condition itself held on every
  transcript computed. For that circuit a pure mixer-seed event of
  probability $2^{-326.5}$ leaks at 2,048 pads and not at 3,072
  (§10.10). For the seven large circuits at 2,048 pads the exact check
  accepted every honest transcript run; no bound on the failure
  probability of the condition is proved there.

So the statements below that are "conditional on A4" stay conditional,
and the statements "relative to the salted protocol" are unaffected.

**The hybrid: salts removed from the level-0 tree only, with the pad
region raised to 3,072 words.** This is the variant under decision: the
first tree hashes its leaves without salt, the second tree keeps its
salts, and `PAD_WORDS` goes from 2,048 to 3,072. A proof is 32 bytes per
level-0 query shorter: 1,216 bytes for the seven pinned circuits with 38
level-0 queries, 1,856 bytes for key-switch authorization with 58. The
larger pad region costs no proof bytes. The criterion it was measured
against: a bad event of probability at most $2^{-100}$ for the honest
prover, and outside it zero knowledge with hash terms at the level of
32-byte salts. Status (§4.7, [real3072](../formal/notes/real3072.md));
first what is not proved:

- **Every first-tier number is a bound in a product experiment**, in
  which the pad selection, the mixer scales, the query positions and the
  field challenges are independent. That the honest prover of one proof
  is within $`\varepsilon_{\mathrm{coll}}`$ of that experiment is
  Proposition IND, a statement in an ideal-hash model. It is inherited
  from the round on the stand-in and restated for the real transcript
  schedule by one author; the reviewer of this round read the restatement
  and did not re-derive it against the transcript code.
- **No rank statement is machine-checked.** The first-tier theorems are
  paper proofs. The Lean file of this round checks the leaf hop of the
  second tier and arithmetic.
- **A4 is open**, for the hybrid as for the salted protocol (§10: reduced
  to a rank condition on the opening, proved with error $2^{-17.12}$ or
  $2^{-16.87}$ for seven circuits and not at all for key-switch
  authorization; a prover-side check that would remove the rank term
  is designed and proved on paper in the ideal-transcript model and is
  not in the code, §10.10). The absolute form of the second tier
  is conditional on it.
- **Neither change is in the code.** `PAD_WORDS` is 2,048 and the level-0
  leaf is salted. At 2,048 pads no pinned circuit has a first-tier bound
  that meets the criterion: the seven circuits of the Recovery ladder have
  none, and key-switch authorization has $2^{-28.96}$.
- **The key-switch authorization circuit is the one the hardware wallet
  proves.** The device and low-memory prover paths are outside every
  statement of this document; the bound for that circuit is for the stock
  prover path.
- For $2^{17}$ message words the proof has one re-derivation (the
  reviewer's) besides its first author. Its row tables were compared with
  the crate's matrix only in the final audit, on two transcripts, with
  the model written for $2^{16}$ after two basis sizes in it were made
  to depend on the message size (§4.7). The data sizes of OrchardRecovery and
  SaplingRecovery are measured by a test run and not pinned by a fixture.
- Not covered: a prover that chooses its seeds, several proofs or several
  openings under one oracle, BLAKE2s as it is.
- Soundness of the hybrid is treated in §11, and only relative to the
  salted protocol: for the pinned profiles every prover against the
  hybrid converts into a prover against the salted protocol with the
  same success probability, in the random-oracle model (**PAPER**, not
  machine-checked). No absolute soundness bound exists for either
  protocol, and simulation extractability is not covered.

What is established, for each of the eight pinned circuits, at 3,072 pads,
for one honest proof on the stock prover path, in the ideal-hash model
(**PAPER**, modulo Proposition IND; re-derived by an adversarial
reviewer):

- **First tier.** Some unopened level-0 row has $`d_x \le 1`$ with
  probability at most $2^{-112.65}$ in the worst case
  (IronwoodJoinSplit with five inputs) and $2^{-113.19}$ for the pinned
  Recovery circuit; the eight bounds lie between $2^{-112.65}$ and
  $2^{-114.95}$ (table in §4.7), plus
  $`\varepsilon_{\mathrm{coll}} \le 2^{-215}`$. The bounds hold for
  every position set. Key-switch authorization, for which the earlier
  proof fails, has a theorem of its own (Theorem KS, $2^{-114.95}$).
- **Second tier, relative to the salted protocol, without A4.** Outside
  that event a hybrid proof and a converted salted proof are
  indistinguishable up to $2^{-171.2}$, $2^{-135.2}$, $2^{-107.2}$ for
  $2^{64}$, $2^{100}$, $2^{128}$ hash queries in the worst geometry
  ($2^{-170.1}$, $2^{-134.1}$, $2^{-106.1}$ with a conservative bound on
  the transcript length). So the hybrid is zero knowledge whenever the
  salted protocol is. One author, lightly reviewed; the leaf hop is
  **LEAN** for one public datum.
- **Second tier, absolute**, conditional on A4:
  $`\varepsilon_{\mathrm{int}}`$ plus hash terms of the same size. By §10,
  $`\varepsilon_{\mathrm{int}} \le \varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$,
  and no cryptographic bound on $`\varepsilon_{\mathrm{CV}}`$ is proved.
- The leaf terms alone are below those of the salted protocol in every
  geometry.

So the criterion is met on paper for all eight pinned circuits at 3,072
pads, in the relative sense and with the qualifiers above. No reserve rule
or mixer rule has to change. By the two computations of the notes the
smallest pad count that serves all eight circuits is 2,944 (a variant of
the proof evaluated in the consolidation gives 2,816; one script, not
reviewed).

- Under the changed mixer rule of §10.4 the hybrid's first-tier and
  second-tier numbers are the same in every printed digit, the matching
  part of the first tier drops from $2^{-163}$ or more ($2^{-127.2}$ for
  key-switch authorization) to $2^{-310}$ or less, and nothing was found
  that gets worse (**PAPER**, one author; first tier recomputed and its
  chain read by the reviewer of that round, second tier read only; §4.7).
- The level-1 floor of $2^{-65.70}$ described below does not enter: a
  salted leaf needs no property of its row (**LEAN**
  `Hybrid.hybrid_guess`). The pair clause is not needed for the level-0
  tree (**PAPER**, §4.7). The unsalted leaf needs a personalisation of its
  own; binding the row position into it is optional.
- The pad count is bound into neither the frame nor the key digest
  (**READ**, executed): key digests are identical at 2,048 and 3,072
  pads. If the constant changes, a version byte or the pad count should
  enter the frame.
- The results for the stand-in profile ($2^{15}$ message words, 2,048
  pads, $2^{-114.13}$) are unchanged and are about a unit-test geometry.

The rest of this summary is about the fully unsalted protocol.

**The answer.** It is not proved that unsalted Hinoki is zero knowledge, for
any profile. What exists is a conditional theorem (Section 3), proved on paper
with one step machine-checked, with two hypotheses that remain open:

- **A4, clear-view zero knowledge.** The part of the proof that is not a hash
  must be simulatable. The salted protocol needs the same hypothesis, and
  [`protocol.md` §10](protocol.md#10-zero-knowledge) records it as open.
  §10 of this document reduces it to a rank condition on the opening and
  finds no leak for an honest verifier; it remains unproved at a
  cryptographic level.
- **A5, the row condition.** With probability at most $\beta$ over the mixer
  seed, the challenges and the query positions, some unopened Merkle row is
  fixed by the clear view together with the witness data without being fixed
  by the clear view alone ("class B", Section 2.6), or the difference of two
  hidden rows of one tree is fixed by the clear view and the data (pair rank
  0, the pair clause of Section 2.7).
  No cryptographic bound on $\beta$ is proved. The salted protocol does not
  need this hypothesis. Section 1.1 explains the condition in plain terms.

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

**A sharper, two-tier target was examined and is not met.** The target: a
bad event over the honest prover's randomness and the challenges, of
probability at most $2^{-100}$, outside which every unopened row that is not
view-computable keeps at least two free field elements ($`d_x \ge 2`$), so
that the hash terms are those of 32-byte salts. The findings, all **PAPER**
and for the Recovery stand-in in an ideal-hash model (§4.6, §5.6,
[target100](../formal/notes/target100.md)):

- The bad event has true probability at least $2^{-65.70}$ for the present
  protocol, at each pad size examined (2,048, 2,560, 3,072 and 4,096
  words, in the layouts of §5.6 with $2^{15}$ message words). Two rows of
  the second tree coincide with two octets of the first tree's evaluation
  domain; if exactly 6 of the 37 opened positions fall in such an octet and
  the row is not opened, the row keeps at most one free field element for
  every pad selection and every pad count, and exactly one outside small
  events. No proof can remove this, and no pad count in these layouts
  changes it. It needs a change of protocol or of the target. For $2^{16}$
  message words neither the lower nor the upper bound was derived.
- The best proved upper bound for the bad event is $2^{-51.04}$
  (adversarially reviewed), or $2^{-59.88}$ with a repaired argument that
  has had a second reader but no adversarial review. Both are set by a
  positional event of the second tree on which the proof knows nothing
  about the rows; no row has been seen to lose a free element there, but
  that is not proved, and a part of it of probability $2^{-64.10}$ is
  outside the reach of the method.
- Raising the pad region from 2,048 to about 3,000 words does not move
  either number. It moves only terms that do not bind. With the stand-in's
  30,100 data words, 3,072 pads do not fit in $2^{15}$ message words and the
  code would move to $2^{16}$, for which only the level-0 tree is treated
  (§4.7).
- For the first tree alone the first-tier bound holds on paper: some
  unopened level-0 row has $`d_x \le 1`$ with probability at most
  $2^{-114.13}$ (one adversarial review; inherits earlier results that
  were read, not re-proved; re-derived against the code by a second
  reader in the following round). The variant that keeps salts on the
  second tree only is now specified and its theorem written (§4.7); it
  holds for the stand-in at 2,048 pads and, on paper, for the pinned
  circuits at 3,072 pads, not for the pinned circuits at 2,048 pads.
- The second tier is a conditional theorem (Theorem 2T, §4.6): it needs A4,
  and it reaches the level of salts only for a leaf hash that includes the
  row position, which the crate does not implement.

**What removing the salts changes.** Salts make leaf hiding independent of the
row contents. Without them leaf hiding depends on the conditional distribution
of every unopened row given everything else the verifier sees. So removing the
salts replaces an unconditional step by hypothesis A5. Proposition N
(Section 3) shows that A5 cannot be dropped: a class-B row under a visible
sibling digest gives a one-hash test of a witness guess.

### 1.1 What the row condition is and why it matters

This subsection is for the protocol designer. It contains no new claim; the
precise definitions are in Sections 2.6 and 2.7.

**Setting.** A Merkle leaf is a row of field elements: 16 words in the first
tree, 8 in the second. A proof opens 37 + 28 rows and shows the digests
needed to authenticate them, so the verifier also sees digests that depend on
unopened rows. With salts a leaf digest is $H(\text{salt} \,\|\, \text{row})$.
The salt of an unopened leaf is 256 fresh random bits that are never shown,
so its digest looks uniform whatever the row is. Without salts the digest is
$H(\text{row})$, a fingerprint of the row: anyone who can compute the row can
confirm it with one hash.

**Three kinds of unopened row.** The committed message is the witness data
masked by 2,048 random pad words. Everything the verifier sees in clear is a
list of linear functions of that message. For one unopened row, ask what is
still unknown about it given the clear part of the proof:

| Class | The row is | Consequence without salts |
| --- | --- | --- |
| H, hidden | still random: at least one field element (128 bits) of pad randomness in it is not fixed by the clear view, even to someone who knows the witness | The digest is a hash of an unpredictable value and looks uniform. Safe. |
| S, view-computable | a public function of the clear view, the same for every witness | The digest reveals nothing new. Safe, but the simulator has to recompute the row rather than draw a random digest. |
| B, bad | fixed by the clear view *together with the witness*, and it does depend on the witness | The digest is a one-hash test of a guess about the witness. A leak. |

The row condition says that no unopened row of either tree is class B (and,
for the plain leaf hash, that no two hidden rows of a tree are forced equal
up to a known shift; that second clause disappears if the leaf hash includes
the row position). $\beta$ is the probability that it fails for a proof.

**A worked example with two words sharing a pad.** Take one pad word $r$,
uniform, and two data words $`D_1, D_2`$ masked with that same pad:

```math
m_1 = D_1 + s_1 r, \qquad m_2 = D_2 + s_2 r, \qquad s_1, s_2 \text{ public and nonzero.}
```

Suppose the proof shows $`m_1`$ in clear, and one unopened leaf consists of
the single word $`m_2`$.

- *The clear view is fine.* $`m_1`$ alone is uniform and says nothing about
  $`D_1`$. With salts this is the end of the story.
- *The unsalted digest is not.* From $`m_1`$ one gets
  $`r = (m_1 - D_1)/s_1`$, hence
  $`m_2 = D_2 + (s_2/s_1)(m_1 - D_1)`$. Someone holding a candidate
  $`(D_1', D_2')`$ computes the candidate $`m_2'`$ and compares
  $`H(m_2')`$ with the digest in the proof. The true data passes; a candidate
  with a different value of $`D_2 - (s_2/s_1) D_1`$ fails. The digest is a
  test oracle for that combination of the data. If the witness has little
  entropy, it can be searched offline. In the formal definition the
  distinguisher knows the witness, runs this test, and tells a real proof
  from the output of any simulator that does not know the witness.
- *In rank terms.* Counting pad randomness only, the view has rank 1 (the
  functional $`s_1 r`$) and adding the row $`s_2 r`$ leaves it at 1. Counting
  pads and data together, the row is new. That is the definition of class B.
- *The boundary.* If $`m_2`$ used a second pad that the view does not fix,
  the row would be class H. If the leaf were $`m_1`$ itself, it would be
  class S.

In Hinoki the view is 1,164 linear functionals of the message, there are
2,048 pads, and each of the 30,208 mixed words shares its pad with about 14
others. The example scales up as follows: class B occurs if the view fixes
some set of pads *through values that carry data*, and some unopened row lives
entirely on words mixed with those pads. Whether that happens depends on the
random pad selection, the query positions and the challenges.

**Why salts make the question irrelevant.** The salted digest hides the row
for any row contents, so no property of rows is needed. Removing the salts
turns "is every unopened row unpredictable or recomputable" from a
non-question into a hypothesis.

**Why "the leaves have plenty of entropy" does not settle it.** Three things
are missing from that sentence.

1. The entropy must be conditional on the clear view *and on the witness*.
   In the example, $`m_2`$ has 128 bits of entropy for someone who does not
   know the data, even after seeing $`m_1`$. It has none for the
   distinguisher of the zero-knowledge definition.
2. It must hold for each of the 196,543 unopened rows, in all but a
   negligible fraction of proofs. Measured rows keep at least 1,920 bits (level 0) and at least 768
   bits (level 1) given view and witness (§5.4).
   The open question is not the typical proof but a proof that the
   exceptions are negligible. Sampling cannot show that: no number of
   experiments separates $2^{-40}$ from $2^{-100}$.
3. Exceptions exist. Rows with no entropy at all occur with probability at
   least $2^{-78.72}$ for Recovery (§6.3). All known ones are class S, which
   is harmless only because the simulator recomputes them. Class-B rows can
   be constructed by choosing the pad selection by hand (§6.4); the cheapest
   construction found has probability about $2^{-4180}$. So the true
   statement is "class B is extremely rare", not "class B is impossible",
   and a proof has to control a random combinatorial object, the pad
   selection, against a structured code.

**What is known now.** First what is still missing, then what is proved.
All numbers are for the Recovery stand-in of §2.1 and on paper. Since the
last round the question has been sharpened to a two-tier target: a bad event
of probability at most $2^{-100}$, and outside it at least two free field
elements in every unopened row that is not class S. Class H with
$`d_x = 1`$ is safe in the sense of the table above but gives a hash term of
$2^{-128}$ per query for that row; with $`d_x \ge 2`$ everywhere the hash
terms equal those of 32-byte salts (§4.6, §7).

Not proved:

- **The two-tier target. It is false as stated for the present protocol.**
  The event "some unopened row is not class S and has $`d_x \le 1`$" has
  probability at least $2^{-65.70}$ at each pad size examined, in the
  layouts of §5.6 with $2^{15}$ message words
  (Proposition FL, §5.6). The cause is positional: level-1 rows 0 and 1
  have the same evaluation vectors as level-0 octets 0 and 1, so every
  opened level-0 position in such an octet fixes one more combination of
  the lanes of that row. The pad selection cannot give the row more than
  $7 - n$ free elements when $n$ positions of its octet are opened.
- **A proof that the bad event is at least that rare.** The best proved
  upper bound is $2^{-51.04}$ (Theorem GP7, adversarially reviewed) or
  $2^{-59.88}$ (Theorem GP6$'$: the reviewer's repair of a theorem whose
  exhaustive input turned out false; re-derived by one further reader, no
  adversarial review). Both are set by a position event of the level-1
  tree on which nothing is proved about the rows. A general-position
  statement for three or more level-0 octets against the opened level-1
  rows is still **OPEN**; with it the proved bound would be about
  $2^{-63.5}$, close to the floor and far from $2^{-100}$.
- **Any benefit of a larger pad region for that target.** With 2,560, 3,072
  or 4,096 pad words the bounds for the bad event are the same to the
  printed digits. For 3,072 and 4,096 they hold only for a layout with
  $2^{15}$ message words and a data size just below $2^{15}$ minus the pad
  count; the stand-in's 30,100 data words do not fit, the code would switch
  to $2^{16}$ message words, and nothing is proved there for the level-1
  tree (the level-0 tree of the pinned circuits at 3,072 pads is treated
  in §4.7).
- A5 as a whole. There is no bound for the pair clause, and nothing for
  any profile other than the Recovery stand-in or for small data. For the
  class-B clause alone the bound for both trees is now $2^{-66.18}$
  (reviewed) or $2^{-75.02}$ (second reader), which is not at a
  cryptographic level.
- A4 (§10), and with it both tiers of the two-tier theorem.
- A leaf hash that includes the row position. Without it the second tier
  of Theorem 2T is stated with pair rank at least 2 for all pairs of
  hidden rows of a tree, for which there is no bound for the level-1 tree.
  The crate's leaf hash is position-free. For the level-0 tree this is
  resolved: the pair condition is not needed there, and it also holds
  (§4.7).
- That the idealisation holds. The independence that every probability
  below rests on is now derived, for the honest prover of one proof, in an
  ideal-hash model (BLAKE2s and its expander as random functions;
  Proposition IND, §4.6). It is a model statement, not a statement about
  BLAKE2s, and it uses one fact about the layers before the opening that
  was not re-read in that round (§2.1); one author has since followed it
  through the bodies of those layers (§4.7).
- That the models agree with the prover, beyond the opening layer of the
  stand-in. The row formulas were read from the source for several
  separately written models that agree with each other. In the last round
  the map from the pads to the view and to the level-0 rows was compared
  with the executing prover for the stand-in (§4.7, **COMPUTED**), and
  since then for the pinned sizes at 3,072 pads, in full at $2^{13}$ and
  $2^{16}$ message words and for part of the pad columns at $2^{17}$
  (§4.7); the layers before the opening were not, and the claims are
  synthetic.
- Nothing in these arguments is machine-checked beyond the abstract tools
  of §5.6 and the leaf-hiding hop of §4. The results of the last round were
  written in five separate notes and examined by one adversarial reviewer,
  who recomputed the exhaustive inputs and the composed numbers with
  separate code (not the rank models, and not one 17-case check behind the
  adaptive reserve), found one false finite statement and repaired the
  theorem that used it; a consolidating reader re-derived the repair and
  recomputed it; a final audit re-read the main arguments, recomputed the
  bounds once more and re-ran that 17-case check and a few rank runs
  (§5.6). The repaired theorem still has no adversarial review.
  The results they build on (the fold-through theorems, the positional
  theorem of the level-1 tree, the matching bounds, the degree counts of
  the challenge events) were read, not re-proved, in that review.

Proved or measured:

- The condition is necessary: Proposition N (§3).
- No honestly generated transcript examined so far contains a class-B row:
  769 real openings (§5.4) and 50 further instances of the Recovery stand-in
  in round 3 (§5.7).
- The independence of the pad selection, the scales, the 135 field
  challenges and the two position sets, for the honest prover of one proof
  in the ideal-hash model, up to a statistical distance of at most
  $2^{-217}$ if the layers before the opening make at most $2^{20}$
  transcript squeezes (Proposition IND, §4.6). Earlier rounds assumed it.
- A two-tier form of the main theorem (Theorem 2T, §4.6): outside the bad
  event, and with a position-bound leaf hash, the leaf-hiding term is
  $2^{-256}$ per hash query, conditional on A4. The pre-query term of the
  Fiat–Shamir hop is $2^{-256}$ per query with no rank hypothesis
  (Lemma K).
- For the first tree (level 0, 2/3 of the leaves, 37 of the 65 salts):
  $`\Pr[\text{some unopened level-0 row has } d_x \le 1] \le 2^{-114.13}`$
  (Theorem L0+, §5.6), for every position set, at the actual mixer scales,
  with no union over rows in any leading term. This replaces the earlier
  $2^{-98.6}$ for class B (and $2^{-12.65}$ before Theorem K0) and no longer
  uses Theorem R or (K0) for this tree. Outside a challenge event, every
  unopened level-0 row keeps at least 15 free elements (12 on a further
  challenge event for that row) minus the losses that the bound counts. At
  2,048 pads the bound uses the inherited bound for that further event
  ($`E_D`$, $2^{-99.97}$); from 2,560 pads on it does not.
- For the second tree (level 1): the free dimension of an unopened row is,
  outside a challenge event, a function of the opened positions alone, and
  outside an explicit position event it is 0 (class S) or at least
  $7 - n(x)$ (Theorem P1). The position event now has probability at most
  $2^{-51.04}$ (Theorem GP7) or $2^{-59.92}$ (Theorem GP6$'$) instead of
  $2^{-42.97}$. For class B this gives $2^{-66.18}$, resp. $2^{-75.02}$, in
  place of $2^{-58.1}$; with a reserve of pads that adapts to the pad
  selection, $2^{-79.94}$, resp. $2^{-88.39}$ (2,048 pads only).
- The mixer scales are still dealt with by Theorem R (§5.2) for the level-1
  tree: outside an event of probability $2^{-99.4}$ it is enough to look at
  ranks with the scales as indeterminates.

So A5 is still a hypothesis, and the two-tier target is not met. What the
last round changed is: the independence assumptions became a derivation in
an ideal-hash model; the level-0 tree went to $2^{-114.13}$ for the stronger
event; the level-1 tree has a proved obstruction at $2^{-65.70}$ that is a
property of the evaluation points and not of the mask; and of the remaining
distance between the proved $2^{-51.04}$ and that obstruction, the part
down to about $2^{-63.5}$ is one open general-position statement (§9). The
rest is a position event of probability $2^{-64.10}$ on which the method
says nothing.

### 1.2 Evidence and status

**What supports A5.** In 769 honestly generated openings with the Recovery
geometry, no class-B row occurred, and every unopened row kept at least 6 of
its 7 or 15 of its 16 free field dimensions (Section 5.4). The classifier
reports class B on instances built to contain it. This sample bounds the
probability of a transcript with a class-B row at 0.39% with 95% confidence
(the pair clause was checked on 21 transcripts only). It cannot
separate $2^{-10}$ from $2^{-100}$, and a zero-knowledge statement needs the
second kind of number. Round 3 adds 50 baseline instances, 43 adversarial
position sets and 34 adversarial pad selections (§5.7): class B appeared
only for hand-built pad selections of probability at most about $2^{-4180}$.
The proved part is in §5.6. For class B: level-0 tree $2^{-12.65}$ from
round 3, $2^{-98.6}$ with Theorem K0 and $2^{-114.13}$ with Theorem L0+;
level-1 tree $2^{-58.1}$ (Theorem L1) and $2^{-66.18}$ or $2^{-75.02}$ with
Theorems GP7 and GP6$'$. For the stronger event of the two-tier target
("not class S and $`d_x \le 1`$"): at most $2^{-51.04}$ (or $2^{-59.88}$)
and at least $2^{-65.70}$. All on paper, all in the ideal-hash model. None
covers the pair clause, none of the level-1 figures is a cryptographic
bound, and the lower bound shows that the two-tier target cannot be met
for the protocol as it is.

**Status table.**

| Item | Status | Where |
| --- | --- | --- |
| Unsalted Hinoki is zero knowledge | **OPEN** | |
| Hybrid (level-0 salts removed, level-1 salts kept) meets the two-tier criterion for the eight pinned circuits with `PAD_WORDS` = 3,072 | **PAPER**, in the relative sense: first tier below, second tier relative to the salted protocol; modulo Proposition IND; absolute form conditional on A4 (**OPEN**); not the crate's constant; hybrid not implemented; stock prover path only | §4.7, [real3072](../formal/notes/real3072.md) |
| The same at the crate's 2,048 pads | **not proved**: no first-tier bound for any pinned circuit (five fail by counting, two by a divergent union bound, key-switch authorization has $2^{-28.96}$) | §4.7, §9 |
| First tier at 3,072 pads, seven circuits of the Recovery ladder ($2^{16}$ and $2^{17}$ message words): $`\Pr[\text{some unopened level-0 row has } d_x \le 1]`$ between $2^{-112.65}$ and $2^{-114.22}$, $2^{-113.19}$ for the pinned Recovery circuit; every position set | **PAPER**, modulo Proposition IND; $2^{16}$: independent re-derivation and adversarial review of every step; $2^{17}$: the reviewer's re-derivation; matching tails recomputed by the reviewer (floating point; they enter at $2^{-163}$ or below) | §4.7 |
| First tier at 3,072 pads, key-switch authorization ($2^{13}$ message words): $\le 2^{-114.95}$ (Theorem KS) | **PAPER**, modulo Proposition IND; author and adversarial reviewer; matching tail in exact rationals, reproduced digit for digit; stock prover path only, and this is the hardware-wallet circuit | §4.7 |
| Second tier at 3,072 pads, relative to the salted protocol, pinned circuits: $2^{-171.2}$, $2^{-135.2}$, $2^{-107.2}$ at $2^{64}$, $2^{100}$, $2^{128}$ queries in the worst geometry | **PAPER**, one author, light review; no A4; the joint leaf hop **LEAN** `HybridReal.hybrid_mixed` for one public datum; transcript length measured, with a stated fallback that costs about one bit | §4.7 |
| Proposition IND for the real transcript schedule (138, 142, 152 field challenges) | **PAPER**, one author; read, not re-derived, by the reviewer; hypothesis of every number at 3,072 pads | §4.7, §9 |
| No message before the opening depends on the pads | **READ**: data flow followed through the bodies of the layers before the opening (one author); was read from argument lists only | §4.7 |
| Smallest pad count for all eight circuits | 2,944 by two independent computations of the notes (counting hypothesis of the proof); 2,816 by a variant evaluated once in the consolidation; neither reviewed | §4.7 |
| Cost of 3,072 pads | no proof bytes; prover time unchanged within noise at $2^{16}$ and $2^{17}$ message words; 5 proof fixtures of this crate and at least 2 of `orchard` to regenerate; key digests unchanged (**COMPUTED** on scratch builds) | §8.3 |
| Model against the executing prover at 3,072 pads | **COMPUTED**: $`d_x = 16`$ on every unopened level-0 row of 30 honest transcripts at each of four pinned sizes; at least 15 on forced position sets; full replay of the prover for two transcripts each at $2^{13}$ and $2^{16}$ message words, partial at $2^{17}$; exact ranks recomputed by the reviewer on 12 dumps. No probability content | §4.7 |
| Hybrid, stand-in (2,048 pads), first tier: $`\Pr[\text{some unopened level-0 row has } d_x \le 1] \le 2^{-114.13} + 2^{-217}`$ | **PAPER**; Theorem L0+ and Proposition IND; adversarially reviewed | §4.7 |
| Hybrid, stand-in, second tier relative to the salted protocol (Theorem HYB, relative form): $`\Delta_{\mathrm{rel}}`$, no A4 | **PAPER**, adversarially reviewed; leaf hops **LEAN** for one public datum | §4.7 |
| Hybrid, stand-in, second tier absolute: $`\varepsilon_{\mathrm{int}} + {}`$hash terms | **PAPER**, conditional on A4 (**OPEN**) | §4.7 |
| Joint leaf hop with unsalted and salted hidden leaves, no hypothesis on the salted rows; two-tier composition; arithmetic of the stand-in | **LEAN** `Hybrid.lean`, `TwoTier.lean`, `HybridNumbers.lean`; not tied to the Hinoki matrices; matching tails are hypotheses | §4.7 |
| The same hop with one coefficient for both leaf families, $`(q + n_S) \max(E_0/M_0,\, n_1/\lvert\mathrm{Salt}\rvert)`$; arithmetic of the pinned geometries at 3,072 pads | **LEAN** `HybridReal.lean`; not tied to the Hinoki matrices; the numeric theorems prove the next integer exponent, not the decimals of the tables | §4.7 |
| Level-0 pair clause: not needed (collision term $`\delta_0 \le 2^{-853.6}`$, Lemma KP, Theorem PF); pair rank $\ge 2$ modulo the view outside $2^{-114.13}$ (Theorem PR) | **PAPER**; KP and PF re-derived by the reviewer; PR counts recomputed only; stand-in | §4.7 |
| Map from the pads to the view and the level-0 rows: model against the executing prover | **COMPUTED**: replay of the real prover, $1{,}164 \times 2{,}048$ entries, 0 mismatches, two stand-in transcripts (the second in the final audit); 3 real proofs reproduced by a separate model; layers before the opening and larger profiles not compared | §4.7 |
| Data sizes of the pinned circuits: Recovery 30,916 words, $2^{16}$ message words | **READ** (fixture assertion) and executed on a scratch copy | §2.1 |
| Hybrid code change | a diff, not applied; compiled and tested on a scratch copy (39 unit tests, honest proofs verify, corruptions rejected); not reviewed as code | [hybrid §9](../formal/notes/hybrid.md) |
| Soundness of the hybrid relative to the salted protocol, pinned profiles, random-oracle model, no additive loss | **PAPER** (two derivations, one re-derivation by a reviewer); executed on honest proofs for the opening's transcripts; not machine-checked. No soundness proof of the salted protocol exists | §11 |
| Merkle binding at a fixed position for salted, fixed-salt and position-bound leaves; counting bounds for a random function | **LEAN** `UnsaltSound.lean`; abstract, not tied to BLAKE2s or the transcript; not the relative statement | §11.3 |
| Conditional theorem: A1–A5 imply the bound above | **PAPER**; the leaf-hiding hop for one fixed good public datum is **LEAN** | §3, §4 |
| Conditional law of a row given a linear view (L1) | **LEAN** | `Coset.lean` |
| Classes H / S / B are exhaustive and exclusive (L2) | **LEAN** | `Coset.lean` |
| "Queries + 1" criterion (L3), robustness (L4) | **LEAN** | `Coset.lean` |
| Unsalted leaf hiding in the random-oracle model (L5) | **LEAN** | `LeafHiding.lean` |
| Position-bound leaf hiding (Zook Lemma B.2) | **LEAN** | `PositionBound.lean` |
| Leaf-hiding hop on one fixed public datum that satisfies the row condition (data and clear view real in both experiments) | **LEAN** | `Main.lean` |
| Idealised protocol with dedicated coefficients: unsalted hiding, unconditional (single lane) | **LEAN** | `RandomPoly.lean`, `Main.lean` |
| Schwartz–Zippel bound for rank drops (abstract) | **LEAN** | `RankGeneric.lean` |
| Generic rank in the mixer scales, abstract: transversal lower bound (`transversal_le_genericRank`), counting core of Theorem R (`card_rank_lt_units_le`, `card_excess_lt_le`), specialisation (`rank_map_eval_le_genericRank`) | **LEAN**; not tied to the Hinoki matrices | `GenericRank.lean`, §5.6 |
| Arithmetic of the Recovery bounds | **LEAN** | `Numbers.lean` |
| Averaging over transcripts (the $+\beta$ term), PRG hop, Fiat–Shamir hop, clear-view hop | **PAPER** | §4 |
| Hinoki fits the linear model (linearity, independence, transcript order) | **READ**, partly asserted by the harness | §2.1 |
| Ranks for the Recovery stand-in: pad-rank 1126, $d = 16$ and $d = 7$ (15 leaves in 8 transcripts with 15 or 6), no class B in 769 openings | **COMPUTED** | §5.4 |
| Round 3: boolean-fold and transversal certificates, adversarial positions and pad selections, enumeration of class-S events | **COMPUTED** | §5.7 |
| Reduction of the class-B part of $\beta$ to a scale-free Hall condition, plus $2^{-99.4}$ | **PAPER**, re-derived by two reviewers; counting core **LEAN** | §5.2, §5.3 |
| Fold-through theorem FT: rank on a small coordinate set equals rank on the message coordinates | **PAPER**, re-derived by a reviewer | §5.6 |
| Lane lemma, coefficient-row count, matching lemma, Theorem RC0 | **PAPER**, written after the reviews; re-derived once in the final audit, no second adversarial review | §5.6 |
| Level-0 tree, Recovery stand-in, in $`D_{\mathrm{int}}`$: $`\Pr[\text{some unopened level-0 row is class B}] \le 2^{-12.65}`$ | **PAPER** (same caveat) | §5.6 |
| Independence of the pad selection, the scales, the 135 field challenges and the two (uniform) position sets, used by every probability of §5.6 | **PAPER** for the honest prover of one proof in an ideal-hash model, up to $2^{-217}$ (Proposition IND), one adversarial review; outside that model an assumption; the fact about the pre-opening layers that it uses was read in the last round (§4.7) | §4.6, §9 |
| Two-tier target: bad event "some unopened row is not class S and has $`d_x \le 1`$" of probability $\le 2^{-100}$ | **not met; false as stated**: the event has probability $\ge 2^{-65.70}$ at each pad size examined, in the layouts of §5.6 (Proposition FL, **PAPER**, reviewed; uses inherited results) | §4.6, §5.6 |
| Upper bound for that bad event, both trees | **PAPER**: $\le 2^{-51.04}$ (Theorem GP7, one adversarial review); $\le 2^{-59.88}$ (Theorem GP6$'$, reviewer's repair, second reader, no adversarial review); the same at 2,048, 2,560, 3,072 and 4,096 pad words | §5.6 |
| Two-tier theorem 2T: outside the bad event the leaf-hiding term is $2^{-256}$ per query with a position-bound leaf hash | **PAPER**, conditional on A1–A4; the hop on one public datum is **LEAN** (existing theorems at $d = 2$); with the implemented position-free hash there is no bound for the pair part of the bad event | §4.6 |
| Lemma K: the pre-query leaf term of the Fiat–Shamir hop is $2^{-256}$ per query, no rank hypothesis | **PAPER**, reviewed | §4.6 |
| Level-0 tree: $`\Pr[\text{some unopened level-0 row has } d_x \le 1] \le 2^{-114.13}`$ (Theorem L0+), every position set, actual scales; stand-in only | **PAPER**, one adversarial review; inherits Theorem FT, Lemma M and the row tables of Theorem K0, all re-derived against the code by a second reader ([hyb-inherit](../formal/notes/hyb-inherit.md)); matching tail certified with outward rounding ($`p_{14} \le 2^{-117.7784}`$); the same proof gives $2^{-108.17}$ for $`d_x \ge 3`$ and $2^{-98.71}$ for $`d_x \ge 4`$ | §5.6 |
| Level-1 position event: $2^{-51.04}$ (Theorem GP7), $2^{-59.92}$ (Theorem GP6$'$), was $2^{-42.97}$ | **PAPER** with exhaustive exact computations (**MODEL**); review status as two rows above | §5.6 |
| Larger pad region (2,560, 3,072, 4,096 words): transfer of the rank statements, new matching tails | **PAPER** (monotonicity lemma, reviewed), tails recomputed by three scripts; for 3,072 and 4,096 only a $2^{15}$-word layout whose data just fills the message; the stand-in's data does not fit | §5.6 |
| The real Recovery data with 3,072 pads ($2^{16}$ message words) | level-0 tree: $2^{-113.19}$ (**PAPER**, independently re-derived and reviewed, §4.7); level-1 tree and the two-tier event for both trees: not examined | §4.7, §5.6, §9 |
| Agreement of the row models with the executing prover | tested in the last round for the opening layer of the stand-in (**COMPUTED**, row above in the hybrid group); before that, three separately written row builders agree, one of them sharing no code with the others (**MODEL**) | §4.7, §5.6, §9 |
| (K0) for all challenges | false: fails on 17 explicit hypersurfaces, probability $> 2^{-123.92}$ (**PAPER**) | §5.6 |
| Theorem K0: for every position set of the Recovery stand-in, (K0) holds outside a challenge event (zero set of polynomials of bounded degree) of probability $< 2^{-111.1}$ | **PAPER**, two independent proofs, one adversarial review; probability under the independence assumption; 341 of 341 unspecialised instances (**MODEL**) | §5.6 |
| Level-0 tree with Theorem K0: $`\Pr[\text{some unopened level-0 row is class B}] \le 2^{-98.6}`$ | **PAPER**; Lemmas LN, CF, M and Theorem RC0 still have one audit and no second adversarial review; $`E_D`$ re-derived in the last round ($2^{-99.97}$); superseded by Theorem L0+ | §5.6 |
| $`(\mathrm{K}_x)`$ for one fixed row, outside an event of probability $< 2^{-106.6}$; $< 2^{-90.6}$ over all level-1 rows | **PAPER**, one proof, reviewed; same assumption | §5.6 |
| General position of three or more level-0 octet vectors against the opened level-1 vectors (what would bring the level-1 position event to $2^{-64.1}$, class B to about $2^{-78.7}$) | **OPEN**; one and two octets **PAPER** with exhaustive exact computations (**MODEL**); partial substitutes: Theorems GP7, GP6$'$ | §5.6, §9 |
| Level-1 rows: outside a challenge event and an explicit position event, the free dimension $`d_x^U`$ of an unopened level-1 row is 0 (class S) or at least $7 - n(x)$ (Theorem P1) | **PAPER**, re-derived by one adversarial reviewer; exhaustive parts recomputed with separate code (**MODEL**) | §5.6 |
| Fold-through with 662 reserved pads (Theorem FT$'$) and its matching bound (Lemma M$'$) | **PAPER**, re-derived by one adversarial reviewer; numbers by three scripts | §5.6 |
| Level-1 tree, Recovery stand-in: $`\Pr[\text{some unopened level-1 row is class B}] \le 2^{-58.1}`$ (Theorem L1) | **PAPER**; independence as in the first row of this group; the combining step has had no adversarial review; superseded by the next row; not a cryptographic bound | §5.6 |
| The same with Theorems GP7 / GP6$'$: $\le 2^{-66.18}$ / $\le 2^{-75.02}$; with the adaptive reserve (2,048 pads only) $\le 2^{-79.94}$ / $\le 2^{-88.39}$ | **PAPER**; review status of GP7 and GP6$'$ as above; not a cryptographic bound | §5.6 |
| The same with no assumption on the law of the positions: $\le 2^{-15.1}$ | **PAPER**; same remaining assumptions | §5.6 |
| Position-driven identities (octet, alias, shell); some unopened row is class S with probability $\ge 2^{-78.72}$ | **PAPER**; the classification "no other identities" is conditional, and its list is incomplete for all position sets (shell merge, §5.6) | §6.3 |
| Pair clause of the row condition | level-0 tree: not needed, and holds (**PAPER**, §4.7); level-1 tree and hence the fully unsalted protocol: **OPEN**; not needed with a position-bound leaf hash | §2.7, §4.7, §8.2 |
| A cryptographic bound on $\beta$ (A5) | **OPEN**; for the stronger two-tier bad event a bound below $2^{-65.70}$ is impossible for the present protocol | §5, §9 |
| Clear-view zero knowledge (A4) | **OPEN**, also with salts. Reduced to $`\varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$ (**PAPER**; linear core **LEAN** `ClearView`); at 3,072 pads $`\varepsilon_{\mathrm{CV}} \le 2^{-17.12}`$ for the four circuits with $2^{16}$ message words and $2^{-16.87}$ for the three with $2^{17}$ (**PAPER**, modulo inherited lemmas; the latter by transfer), no bound for key-switch authorization; $2^{-100}$ not reached for any circuit; no leak found for an honest verifier (**COMPUTED**) | §10 |
| The same for a prover that checks the rank condition on its own proof and restarts with fresh randomness (at most 16 attempts, then abort; **not in the crate**), in the ideal-transcript model: at most $`16\,\varepsilon_{\mathrm{pre}}`$, below $2^{-244}$, for the seven large circuits with the exact check at 2,048 or 3,072 pads; below $2^{-111.77}$ for key-switch authorization with the cheap check at 3,072 pads only | **PAPER** (the second conditional on inherited lemmas); rejection sampling and composition **LEAN** `RankCheck.capped_composed`, `released_or_abort_close`, `opening_checked_exact`, abstract; exact check **COMPUTED** against an independent implementation (53 of 53), cheap check **MODEL** (20,980 position pairs, no violation); passage to the proof string **OPEN**; cost on the device not measured | §10.10, [rankcheck](../formal/notes/rankcheck.md) |
| Key-switch authorization at the crate's 2,048 pads | rank-degenerate (12 further data-free relations on every transcript; **COMPUTED**); no affordable check exists; the exact check needs 42 MB | §10.10 |
| The same with a changed public mixer rule (mixed positions never select the first 1,280 of 3,072 pads; not in the crate), seven large circuits: $`\varepsilon_{\mathrm{CV}} \le 2^{-113.11}`$ to $2^{-114.07}$ ($2^{16}$ message words), $2^{-112.58}$ to $2^{-113.54}$ ($2^{17}$) | **PAPER**, modulo Proposition IND and inherited lemmas (two of them by transfer at $2^{17}$), reviewed; the skeleton of the proof is **LEAN** `RuleP.eps_cv_le` with every fact about Hinoki as a hypothesis; about a protocol that is not in the code | §10.4, [rulep](../formal/notes/rulep.md) |
| The same, key-switch authorization ($2^{13}$) | **no bound**. $2^{-113.96}$ for every position set that satisfies a public predicate (**PAPER**, conditional; one author, read by the reviewer); the predicate fails on explicit position sets (**MODEL**), each family found of probability at most $2^{-278.49}$; the probability that it fails is not bounded | §10.4 |
| Matching theorem of the changed rule: under the ideal law every admissible family of pad words, mixed words and blocks has a matching into the selectable pads outside probability $2^{-310}$ ($2^{-311}$ for $2^{16}$ message words, $2^{-319}$ for $2^{13}$) | **LEAN** `PrivateReserve.theoremP_P80_310`, `_311`, `_319`, for an abstract model with 128 final lanes; that the patched code realises the model, the real sampler, and the link to the hypothesis of `RuleP.eps_cv_le` are **PAPER** | §10.4 |
| The changed rule as code | a diff, not applied; **COMPUTED** on scratch copies: test suite of this crate passes after 5 proof fixtures are regenerated, all eight circuits prove and verify, the selection equals an independent implementation on 27 layout and seed cases; proofs incompatible in both directions, key digests identical; no cost resolved; no run on a device | §10.4, §8.3 |
| Hybrid with the changed rule: first tier and second tier | the numbers of the hybrid rows above, unchanged; **PAPER**, one author, first tier recomputed by the reviewer, second tier read only | §4.7 |
| Layers before the opening are simulatable, $`\varepsilon_{\mathrm{pre}} \le n_P \cdot 2^{-260.99}`$ | **PAPER**, one complete reading; **COMPUTED** on 3 of 8 circuits | §10.3 |
| Interactive protocol against a malicious verifier | **broken** (all fold challenges 1 and level-0 row 0); outside the model; $2^{-890}$ under Fiat–Shamir | §10.1 |
| Lowmem and device prover paths | not examined for zero knowledge (the hybrid's commit path was run in low-memory mode on a scratch copy; the entry, the seed derivation and the drop points were read for the retry loop of §10.10; nothing was run on a device); the key-switch authorization circuit is proved on the device path | §9, §10.10 |
| The real Recovery `data_words`; other profiles | sizes established (§2.1; two of the eight without a digest fixture); level-0 ranks **COMPUTED** on the real prover; no proved bound at 2,048 pads; first-tier bounds on paper at 3,072 pads | §4.7, §9 |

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

All numbers for "Recovery" below are for the stand-in value 30,100, and the
stand-in is not the Recovery circuit. An earlier version of this section
said that the real `data_words` is at most 30,720; that is false. The
pinned Recovery circuit (IronwoodJoinSplit with two inputs) commits 30,916
data words, and since $30{,}916 + 2{,}048 > 2^{15}$ its policy has $2^{16}$
message words: a level-0 tree of $2^{18}$ rows with 38 queries and a
level-1 tree of $2^{17}$ rows with 28 queries. The repository's fixture
asserts `packed_words == (1 << 23) / 128`
(`crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/tests/fixtures.rs`).
**READ**; the data sizes of the other pinned circuits (34,525 to 114,581
words with $2^{16}$ or $2^{17}$ message words; key-switch authorization
3,692 words with $2^{13}$) were printed by the repository's tests on a
scratch copy ([hyb-scope §2](../formal/notes/hyb-scope.md)). No production
circuit found in the repository has the stand-in's geometry. Statements of
[`protocol.md`](protocol.md) or of the notes that speak of 32,768 packed
words for Recovery are stale in this respect.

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
- **(A4) Clear-view zero knowledge. OPEN, also needed with salts; examined
  in §10, where it is reduced to a rank condition on the opening.** There is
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

**Two-tier form.** §4.6 restates Theorem 1 with the bad event taken out of
both experiments and with the stronger requirement $`d_x \ge 2`$
(Theorem 2T). It is conditional on A1–A4, and its first tier is not met at
the level asked for (§5.6).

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

Not proved: A4 and A5. Neither appears in Lean as a proved fact. For A4,
`ClearView.lean` checks the linear core of the reduction of §10, not the
rank condition it reduces to.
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
  occur with probability at least $2^{-78.72}$ (§6.3).
- **A per-node refinement exists on paper only.** Only the at most 746 sibling
  digests are visible, so one may ask for one designated hidden leaf under
  each sibling node instead of a condition on all leaves. This replaces the
  union factor 196,543 by 746. The equality event it needs is more delicate,
  one earlier attempt stated it incorrectly, and the corrected event rests on
  one paper derivation ([synthesis note §5.3](../formal/notes/synthesis.md)).
  Theorem 1 does not use it.

### 4.6 The two-tier form

Sources: [t100-indep](../formal/notes/t100-indep.md) for the statements and
proofs, [t100-review](../formal/notes/t100-review.md) for the review, and
the consolidated note [target100](../formal/notes/target100.md), which is
the corrected version where they differ.

**What this subsection does not establish.** A4, which stays **OPEN** (§10). A
bound of $2^{-100}$ for the bad event: §5.6 shows that the event has
probability at least $2^{-65.70}$. Anything for the position-free leaf hash
that the crate implements, beyond a statement with an unbounded pair
clause (for the level-0 tree the clause was removed afterwards, §4.7). Anything for a prover that chooses its seeds, for several proofs,
or for BLAKE2s as it is rather than as a random function. Only the
leaf-hiding hop on one fixed public datum is machine-checked.

**The target.** Theorem 1 pays $\beta$ for the proofs whose public datum is
not good, and its hash term $\gamma$ is only as small as the smallest
excess of a hidden row allows: with $`d_x = 1`$ somewhere it is $2^{-128}$
per query for that row. The two-tier form asks for (tier 1) a bad event of
small probability over the honest prover's randomness and the challenges,
and (tier 2) outside it, hash terms at the level of 32-byte salts. That
needs $`d_x \ge 2`$ for every unopened row that is not class S.

**Events.** For a public datum $\omega$, with $`d_x`$ the excess of §2.6 at
the actual scales and the actual $`\gamma_0`$:

- $`E_1(\omega)`$: some unopened leaf is class B.
- $`E_2(\omega)`$: some unopened leaf is not class S and has $`d_x \le 1`$.
- $`E_2^{\mathrm{pf}}(\omega)`$: $`E_2`$, or two distinct class-H leaves of
  one tree have pair rank at most 1.

All three are functions of $\omega$ and are computable from a proof,
because the mixer seed is absorbed in clear (**READ**).

**Ideal-hash model (M).** A1 made concrete: BLAKE2s under the transcript
personalisation is a random function $H$; the unkeyed expander is an
independent random function from 256-bit digests to streams; the keyed
expander streams are independent random functions of their key; leaf and
node hashes are further independent random functions.

**Proposition IND (independence for the honest prover). PAPER, in (M)
under A2 and the READ facts of §2.1; one adversarial review.** For the
honest prover of one proof there is an experiment $I$, at statistical
distance at most $`\varepsilon_{\mathrm{coll}}`$ from the real one, in
which the following are mutually independent: the pads (uniform), the
mixer's index draws (uniform 64-bit integers, from which the pad selection
is computed), the scales (uniform nonzero), each of the 135 field
challenges (uniform; the first fold challenge uniform nonzero given no
abort), the level-0 position set (a uniform 37-subset of $2^{17}$), the
level-1 position set (a uniform 28-subset of $2^{16}$), the grinding nonces,
and the block of everything computed before the opening. Here
$`\varepsilon_{\mathrm{coll}} \le (\mathbb{E}\binom{n}{2} + 3)/2^{256}`$
for $n$ hash finalisations: at most $2^{-240.7}$ for the opening alone and
$2^{-217}$ with $2^{20}$ earlier squeezes.

*Proof idea.* Within one transcript every hash input is a strictly longer
string than the previous one, and different transcripts, the mixer and the
proof of work use different labels, so all inputs of one honest proof are
distinct strings. By lazy sampling every answer is fresh given the past,
unless two digests collide. A set of the first $c$ distinct values of
uniform draws is a uniform $c$-subset. Grinding conditions a separate work
hash, not a challenge. Details and the transcript schedule:
[t100-indep §1–5](../formal/notes/t100-indep.md). $\square$

This replaces the independence assumptions of §5.6 (called
$`D_{\mathrm{int}}`$, H-ind and H-pos in the notes) by a derivation in (M).
It says nothing for chosen seeds, for several openings of one commitment,
or for several proofs. The fact that the packed opening weights are
independent of the mixer rests on the statement of §2.1 that only binding
and the opening read the masked message, which was not re-read in that
round and has since been followed through the bodies of the earlier
layers by one author (§4.7).

**Lemma K (pre-query leaf term). PAPER, reviewed.** For every level-0 row,
every pad selection and all data, the probability over the scales that the
row has rank at most 1 on the pads is at most $`(2/(2^{128}-1))^8`$. Hence
$`2^{-k_0} \le 2^{-256}(1 + 2^{-760})`$ in Theorem 1, with no rank
hypothesis. This replaces the **COMPUTED** entry for $`k_0`$ in §7.

**Theorem 2T (two-tier form of Theorem 1). PAPER, conditional on A1 in
the form (M) and on A2–A4; one adversarial review, which confirms it as a
conditional theorem.** Fix $(x, w)$ and a distinguisher $\mathcal{D}$ that
knows $w$. Let
$`\varepsilon_{\mathrm{bad}} = \sup_{(x,w)} \Pr_I[E_2]`$.

*Tier 1.*
$`\Pr_{\mathrm{real}}[E_2] \le \varepsilon_{\mathrm{bad}} + \varepsilon_{\mathrm{coll}}`$.

*Tier 2, leaf hash $`H_L(\text{level}, \text{index}, \text{row})`$.*

```math
\left| \Pr_{\mathrm{real}}[\mathcal{D} = 1 \wedge \lnot E_2] - \Pr_{\mathrm{sim}}[\mathcal{D} = 1 \wedge \lnot E_2] \right|
\;\le\; \varepsilon_{\mathrm{int}} + (Q_L + n_S + 65)\,|F|^{-2} + \varepsilon_{\mathrm{fs}} + \varepsilon_{\mathrm{prg}} \;=:\; \Delta_2 ,
```

with $`|F|^{-2} = 2^{-256}`$, $`n_S \le 2{,}237`$ (L9),
$`\varepsilon_{\mathrm{fs}} \le Q_L 2^{-k_0} + (2 N Q_N + 4 (Q_T + n))/2^{256}`$
and $`k_0`$ from Lemma K.

*Tier 2, leaf hash $`H_L(\text{row})`$, as implemented.* The same with
$`E_2^{\mathrm{pf}}`$ in place of $`E_2`$ and
$`(Q_L + n_S + 65)\,\gamma_2 + \delta_2`$ in place of
$`(Q_L + n_S + 65)\,|F|^{-2}`$, where
$`\gamma_2 \le 196{,}543 \cdot 2^{-256} < 2^{-238.4}`$ and
$`\delta_2 < 2^{-222.6}`$. There is no bound for
$`\Pr[E_2^{\mathrm{pf}} \setminus E_2]`$: the pair clause is **OPEN**
for the level-1 tree. For the level-0 tree it is not needed (§4.7).

*Conditional form.*
$`|\Pr_{\mathrm{real}}[\mathcal{D} = 1 \mid \lnot E_2] - \Pr_{\mathrm{sim}}[\mathcal{D} = 1 \mid \lnot E_2]| \le 2\Delta_2 / (1 - \varepsilon_{\mathrm{bad}} - \varepsilon_{\mathrm{coll}} - \Delta_2)`$.

*Proof.* Tier 1 is Proposition IND. For tier 2 let $\mathcal{D}'$ replay
the verifier's transcript on the proof it receives, compute $\omega$,
output 0 if $`E_2(\omega)`$ holds and otherwise run $\mathcal{D}$. Run the
hybrids of §4.3 for $\mathcal{D}'$. In the hop $`G_2 \to G_3`$, on a public
datum in $`E_2`$ both games output 0. On a public datum outside $`E_2`$ no
leaf is class B and every class-H leaf has excess at least 2, which is
`Main.RowCondition` with $d = 2$, and
`HinokiZK.Main.unsalted_leaf_hiding_position_bound` gives
$`q\,|F|^{-2}`$ with $`q = Q_L + n_S + |I|`$ (**LEAN** for one fixed public
datum; the Lean statement has one row space, and its use for two trees
with different lane counts is on paper). The other hops are unchanged,
with $`Q_T + n`$ transcript queries and with A4 applied to a distinguisher
that also evaluates $`E_2`$. The conditional form follows from the joint
one applied to $\mathcal{D}$ and to the constant 1. Full proof:
[t100-indep §7](../formal/notes/t100-indep.md). $\square$

**Corollary G (graded form, averaged). PAPER, conditional on A1–A4 like
Theorem 2T; written in the consolidation, read once in the final audit,
no adversarial review.** With a position-bound leaf hash, for every
$\mathcal{D}$:

```math
\left| \Pr_{\mathrm{real}}[\mathcal{D} = 1] - \Pr_{\mathrm{sim}}[\mathcal{D} = 1] \right|
\;\le\; \varepsilon_{\mathrm{int}} + \Pr[E_1] + \varepsilon_{\mathrm{coll}}
 + (Q_L + n_S + 65)\left( \Pr[E_2]\,|F|^{-1} + |F|^{-2} \right) + \varepsilon_{\mathrm{fs}} + \varepsilon_{\mathrm{prg}} .
```

*Proof.* Step (c) of §4.3 averages a bound that holds for each public
datum. Outside $`E_1`$ the row condition holds with the least excess of a
hidden leaf, which is at least 1 and at least 2 outside $`E_2`$. $\square$

This is a statement about the average proof, not about every proof
outside a bad event: in a proof that contains a row with $`d_x = 1`$, that
row is guessable at $2^{-128}$ per query. It also carries the additive
term $`\Pr[E_1]`$, for which the best proved bound is $2^{-66.18}$
(Theorem GP7) or $2^{-75.02}$ (Theorem GP6$'$) at 2,048 pads (§5.6). So
the graded form does not give a first tier of $2^{-100}$ either; only its
per-query coefficient is small.

**Numbers for Recovery.** Arithmetic by exact script
([`models/t100/indep/`](../formal/experiments/models/t100/indep)); five
numerals for $d = 2$ compile against the Lean library in a scratch file
([`models/t100/indep/Scratch.lean`](../formal/experiments/models/t100/indep/Scratch.lean))
that is not part of the Lean build.

| Per hash query | only $`d_x \ge 1`$ | $`d_x \ge 2`$ | 32-byte salts |
| --- | --- | --- | --- |
| position-free leaf hash | $196{,}543 \cdot 2^{-128} = 2^{-110.42}$ | $196{,}543 \cdot 2^{-256} = 2^{-238.42}$ | $196{,}608 \cdot 2^{-256} = 2^{-238.42}$ |
| position-bound leaf hash | $2^{-128}$ | $2^{-256}$ | |
| pair constant per proof, position-free | $2^{-94.68}$ if pair rank $\ge 1$ (unproved) | $2^{-222.68}$ if pair rank $\ge 2$ (unproved) | $2^{-220.83}$ |
| Corollary G with the bounds of §5.6 (2,048 pads) | | averaged coefficient at most $2^{-179.04}$ (Theorem GP7) or $2^{-187.88}$ (Theorem GP6$'$), the $2^{-256}$ included; plus the additive $`\Pr[E_1]`$ | |

**What tier 1 comes to.** §5.6 bounds
$`\varepsilon_{\mathrm{bad}}`$ from both sides:
$`2^{-65.70} \le \varepsilon_{\mathrm{bad}} \le 2^{-51.04}`$ (or
$2^{-59.88}$), at every pad size examined. A first tier of $2^{-100}$ is
therefore out of reach for $`E_2`$ and the present protocol. For the
level-0 tree alone the corresponding event has probability at most
$2^{-114.13}$.

### 4.7 The hybrid: level-0 tree unsalted, level-1 tree salted

Sources: the consolidated note [hybrid](../formal/notes/hybrid.md), which
is the corrected version where the notes differ, and
[hyb-thm](../formal/notes/hyb-thm.md),
[hyb-pair](../formal/notes/hyb-pair.md),
[hyb-inherit](../formal/notes/hyb-inherit.md),
[hyb-lean](../formal/notes/hyb-lean.md),
[hyb-scope](../formal/notes/hyb-scope.md), with the adversarial review
[hyb-review](../formal/notes/hyb-review.md). For the pinned circuits at
3,072 pads: the consolidated note
[real3072](../formal/notes/real3072.md), and
[r3k-rederive](../formal/notes/r3k-rederive.md),
[r3k-circuits](../formal/notes/r3k-circuits.md),
[r3k-cert](../formal/notes/r3k-cert.md),
[r3k-run](../formal/notes/r3k-run.md),
[r3k-tier2](../formal/notes/r3k-tier2.md), with the adversarial review
[r3k-review](../formal/notes/r3k-review.md).

**What this subsection does not establish.**

- **Anything for a pinned production circuit at the crate's 2,048 pads.**
  Theorem HYB is about the stand-in of §2.1, which is a unit-test
  geometry with $2^{15}$ message words and 37 level-0 queries. The pinned
  Recovery circuit has 30,916 data words, $2^{16}$ message words, a
  level-0 tree of $2^{18}$ rows and 38 level-0 queries (§2.1). For it,
  and for every other pinned circuit, the first tier has no proof at
  2,048 pads: for five circuits the matching of the proof needs more pads
  than exist outside the reserve, for every pad selection; for the two
  smallest Recovery-ladder circuits the union bound behind Theorem L0+
  exceeds 1; for the key-switch authorization circuit ($2^{13}$ message
  words) a lemma of the proof is false and the replacement theorem gives
  only $2^{-28.96}$. This is a failure of the proof technique and not an
  observed leak: every unopened level-0 row had $`d_x \ge 15`$ on every
  transcript of the real prover at the pinned data sizes (**COMPUTED**),
  which says nothing about an event of probability $2^{-100}$. The
  results for the pinned circuits, below under "The pinned circuits at
  3,072 pads", need `PAD_WORDS` = 3,072, which is not the crate's
  constant.
- **Proposition IND as a reviewed statement for the real schedule.** Every
  first-tier number is a bound in the product experiment; the transfer to
  the honest prover is inherited and was restated for the real transcript
  schedule by one author.
- **Anything for the device and low-memory prover paths.** The key-switch
  authorization circuit is the one the hardware wallet proves.
- A4 (§10: not proved at a cryptographic level). The absolute form is
  conditional on it. The relative form does not use it and asserts
  nothing absolute.
- A machine check of any rank statement. Theorem L0+ is **PAPER** with two
  readers; its matching tail is a numerical certificate with outward
  rounding.
- Anything for a prover that chooses its seeds, several proofs or several
  openings under one oracle, the device and low-memory prover paths, or
  BLAKE2s as it is.
- Soundness of $`P_h`$ beyond the relative statement of §11. An absolute
  bound, and simulation extractability, are open.
- An implementation. The code change is a diff that is not applied
  ([hybrid §9](../formal/notes/hybrid.md)).

**The protocol $`P_h`$.** The present protocol $`P_s`$ with these changes
only. The level-0 tree draws no salt seed; its leaf is BLAKE2s under a
personalisation of its own, of a 32-byte position tag followed by the row
(position-bound form), or of the row alone (position-free form). The
level-1 tree is unchanged, with its 28 salts on the wire. The level-0
salts are neither sent nor absorbed; nothing else in the transcript
changes. One more flag bit in the frame keeps keys and transcripts of the
two protocols apart. The separate personalisation is required by the
theorem (the two leaf oracles are independent in the model); position
binding is optional. A proof is 32 bytes per level-0 query shorter: 1,184
bytes for the stand-in, 1,216 bytes for the seven pinned circuits with 38
level-0 queries, 1,856 bytes for key-switch authorization with 58
(**LEAN** `HybridReal.Numbers.salt_bytes`, arithmetic).

**Model and hypotheses.** The ideal-hash model of §4.6 with the leaf
oracle split in two: $`H_A`$ for the salted level-1 leaves, $`H_B`$ for
the level-0 leaves. A2 with the level-1 salt seed among the secret seeds.
The code facts of §2.1 (**READ**), among them that no message before the
opening depends on the pads (read from argument lists in the round on the
stand-in; followed through the bodies of those layers in the last round,
[r3k-tier2 §2](../formal/notes/r3k-tier2.md), one author). Proposition
IND and Lemma K of §4.6, and Theorem L0+ of §5.6 with what it inherits. A4
for the absolute form only. One honest proof, stock prover path.

**The bad event.** $`E_0(\omega)`$: some unopened level-0 row has
$`d_x \le 1`$. It is a function of the public datum. It contains "some
unopened level-0 row is class S or class B", so outside it no unopened
level-0 row is class S and the simulator classifies no row. Level-1 rows
do not occur in it.

**Theorem HYB (stand-in, 2,048 pads). PAPER; the two leaf hops are LEAN
for one public datum; the absolute form is conditional on A4.** Let
$\mathcal{D}$ make at most $`Q_T, Q_X, Q_A, Q_B, Q_N`$ queries to the
transcript hash, the expanders, the two leaf oracles and the node oracle;
$`n_{\mathrm{seed}}`$ secret seeds, $`n_g`$ grinds,
$`n_{\mathrm{fin}}`$ transcript finalisations.

*Tier 1.*
$`\Pr_{\mathrm{real}}[E_0] \le 2^{-114.13} + \varepsilon_{\mathrm{coll}}`$,
$`\varepsilon_{\mathrm{coll}} \le 2^{-217}`$.

*Tier 2, relative to the salted protocol; A4 is not used.* There is an
efficient conversion $\mathrm{Conv}$ of a salted proof into a hybrid
proof, using the statement and the proof only, such that for honest
proofs $`\pi_h`$ of $`P_h`$ and $`\pi_s`$ of $`P_s`$

```math
\bigl|\Pr[\mathcal{D}(\pi_h) = 1 \wedge \lnot E_0] - \Pr[\mathcal{D}(\mathrm{Conv}(\pi_s)) = 1 \wedge \lnot E_0]\bigr| \;\le\; \Delta_{\mathrm{rel}},
```

```math
\Delta_{\mathrm{rel}} = \underbrace{\varepsilon_{\mathrm{prg}} + \varepsilon_{\mathrm{fs}}^{h} + \varepsilon_{\mathrm{salt1}} + \varepsilon_{\mathrm{leaf0}}}_{\text{hybrid side}}
 + \underbrace{\varepsilon_{\mathrm{prg}}^{s} + \varepsilon_{\mathrm{fs}}^{s} + \varepsilon_{\mathrm{conv}}}_{\text{salted side}} ,
```

| Term | Value |
| --- | --- |
| $`\varepsilon_{\mathrm{prg}}`$, $`\varepsilon_{\mathrm{prg}}^{s}`$ | $`n_{\mathrm{seed}} Q_X / 2^{256}`$, $`(n_{\mathrm{seed}} + 1) Q_X / 2^{256}`$ |
| $`\varepsilon_{\mathrm{fs}}^{h}`$ | $`Q_B\,2^{-256}(1 + 2^{-760}) + (17 Q_N + (1 + n_g) Q_T + n_{\mathrm{fin}} (Q_X + 1)) / 2^{256}`$ |
| $`\varepsilon_{\mathrm{fs}}^{s}`$ | $`Q_A\,2^{-256} + (17 Q_N + (1 + n_g) Q_T + n_{\mathrm{fin}} (Q_X + 1)) / 2^{256}`$ |
| $`\varepsilon_{\mathrm{salt1}}`$ | $`((Q_A + 28) \cdot 65{,}508 + \binom{65508}{2}) / 2^{256} = (Q_A + 28)\,2^{-240.0006} + 2^{-225.001}`$ |
| $`\varepsilon_{\mathrm{leaf0}}`$, position-bound leaf | $`(Q_B + 37) / 2^{256}`$ |
| $`\varepsilon_{\mathrm{leaf0}}`$, position-free leaf | $`(Q_B + 37) \cdot 131{,}035 / 2^{256} + \delta_0`$, $`\delta_0 \le 2^{-853.6}`$ |
| $`\varepsilon_{\mathrm{conv}}`$ | $`(2^{17} Q_A + (2^{17} - 1) Q_N + Q_T + 2) / 2^{256}`$ |

Consequently, if $`S_s`$ is any simulator of the salted protocol in the
programmable model, $`\mathrm{Conv} \circ S_s`$ simulates the hybrid
outside $`E_0`$ with error $`\varepsilon_s + \Delta_{\mathrm{rel}}`$,
where $`\varepsilon_s`$ is the advantage against $`S_s`$ of a
distinguisher with about $2^{17.6}$ more node-hash queries. The statement
compares two real distributions; it does not say that either protocol is
zero knowledge.

*Tier 2, absolute; conditional on A4.* With the simulator "run the
clear-view simulator of A4, draw every hidden leaf digest of both trees
uniformly, build both trees, program the transcript points",

```math
\bigl|\Pr_{\mathrm{real}}[\mathcal{D} = 1 \wedge \lnot E_0] - \Pr_{\mathrm{sim}}[\mathcal{D} = 1 \wedge \lnot E_0]\bigr|
 \;\le\; \Delta_h = \varepsilon_{\mathrm{int}} + \varepsilon_{\mathrm{prg}} + \varepsilon_{\mathrm{fs}}^{h} + \varepsilon_{\mathrm{salt1}} + \varepsilon_{\mathrm{leaf0}} .
```

*Unconditional forms.*
$`|\Pr_{\mathrm{real}}[\mathcal{D} = 1] - \Pr_{\mathrm{sim}}[\mathcal{D} = 1]| \le \Delta + 2^{-114.13} + \varepsilon_{\mathrm{coll}}`$
with $`\Delta = \Delta_h`$ or
$`\Delta = \varepsilon_s + \Delta_{\mathrm{rel}}`$ (the tier-2 bound
applied to $\mathcal{D}$ and to its complement; the composition step is
**LEAN** in abstract form, `TwoTier.two_tier_real_le`).

**Proof, in hops.** Full text in [hyb-thm §4–§6](../formal/notes/hyb-thm.md);
each hop was checked by the reviewer against the code and the Lean
statements.

| Hop | Cost | Status |
| --- | --- | --- |
| Tier 1: the law of $\omega$ under the honest prover is within $`\varepsilon_{\mathrm{coll}}`$ of the product experiment (Proposition IND); Theorem L0+ there. Its $`d_x`$ is taken modulo the full view, which contains the opened level-1 rows, the level-1 pins, the DEEP values of the level-1 folds and the final words, for every level-1 position set | $2^{-114.13} + \varepsilon_{\mathrm{coll}}$ | **PAPER**; Theorem L0+ re-derived against the code by a second reader and its numbers recomputed by the reviewer; Proposition IND not re-derived in this round |
| Keyed streams to uniform strings | $`\varepsilon_{\mathrm{prg}}`$ | **PAPER** |
| Private challenge derivation, then programming (path from $`R_0`$ to one level-0 leaf, Lemma K for that leaf) | $`\varepsilon_{\mathrm{fs}}^{h}`$ | **PAPER** |
| Hidden level-1 leaf digests to uniform: the hidden "row" is (salt, row) and the salt is independent of the view. **No property of the level-1 rows is used**, so the alias rows of §5.6 and every level-1 rank statement are irrelevant | $`\varepsilon_{\mathrm{salt1}}`$ | instance of **LEAN** `LeafHiding.leafHiding_abs`; joint form **LEAN** `Hybrid.hybrid_guess`, `Hybrid.hybrid_leaf_hiding_pr`; instantiation **PAPER** |
| Hidden level-0 leaf digests to uniform, on each $\omega \notin E_0$ | $`\varepsilon_{\mathrm{leaf0}}`$ | **LEAN** for one public datum: `Main.unsalted_leaf_hiding_position_bound` at $d = 2$ (position-bound), `Main.unsalted_leaf_hiding_weighted` with $`\delta_0`$ explicit (position-free); averaging **PAPER** (abstract form **LEAN** `TwoTier.averaging_const`) |
| Clear view from the simulator of A4 | $`\varepsilon_{\mathrm{int}}`$ | **OPEN** (A4; §10: at most $`\varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$, with no cryptographic bound on $`\varepsilon_{\mathrm{CV}}`$); absolute form only |
| Relative form, salted side: the same two first hops for $`P_s`$, then a first-hit argument on the discarded salted level-0 root | $`\varepsilon_{\mathrm{prg}}^{s} + \varepsilon_{\mathrm{fs}}^{s} + \varepsilon_{\mathrm{conv}}`$ | **PAPER** |

*Where the level-1 salts meet the rest.* In one place. A hidden salted
level-1 digest $`H_A(s_y, X_{1,y})`$ depends on the pads through its row,
so the level-0 hop, whose reduction may use only randomness independent of
the pads, must not receive the true level-1 digests. The salted hop is
therefore done first; afterwards the hidden level-1 digests are uniform
values independent of the pads, and the level-1 root, inner nodes and
siblings are functions of them, the opened rows, the opened salts and the
node oracle. This order is necessary and sufficient; one joint application
of the leaf lemma to both families is equivalent and is the form of
`Hybrid.lean`. Everything else of level 1 is linear and inside the view of
Theorem L0+. Inner nodes cost nothing in either leaf hop: both experiments
build the trees from leaf digests by the same procedure. **PAPER**

*The pair clause.* Not needed for the level-0 tree, and not assumed away.
The collision term of L5 is the unconditional probability, over the
prover's coins, that two hidden rows are equal (it is the count
`collCount` in the **LEAN** statements), not a condition given the view.
For two level-0 rows $x \ne y$ that probability is 0 or
$`|F|^{-\rho_{xy}}`$ with $`\rho_{xy}`$ the rank of the difference of
their lane functionals on the pads, a function of the mixer alone. Lemma
KP: for every pair and every pad selection,
$`\Pr[\rho_{xy} \le k - 1] \le (k/(2^{128} - 1))^{\lfloor 16/k \rfloor}`$
over the scales (the difference of two evaluation vectors is nonzero at
word 1, and a $k \times k$ minor on the pads of word 1 is a nonzero
polynomial of degree at most $k$ in the scales of its lanes). Hence
$`\delta_0 \le \binom{2^{17}}{2} \cdot 2^{-886.63} < 2^{-853.6}`$ with no
positional exception and no change of the bad event (Theorem PF).
**PAPER**; re-derived by the reviewer against the mixer and encoder code
with separate field code; not in Lean. The clause that earlier rounds
asked for (pair rank at least 2 modulo the view for all pairs of unopened
level-0 rows) also holds outside an event of probability $2^{-114.13}$
(Theorem PR of [hyb-pair](../formal/notes/hyb-pair.md), **PAPER**,
inherits what Theorem L0+ inherits, counts recomputed by the reviewer); it
is not used.

**Numbers for the stand-in.** Exact rationals,
[`models/hyb/consolidate/nums.py`](../formal/experiments/models/hyb/consolidate/nums.py);
all query counts equal to $Q$, $`n_{\mathrm{seed}} = 6`$, $`n_g = 64`$,
$`n_{\mathrm{fin}} = 2^{20}`$ (stated, not measured).

| $Q$ | hash part of $`\Delta_h`$ (add $`\varepsilon_{\mathrm{int}}`$) | $`\Delta_{\mathrm{rel}}`$ | leaf terms, hybrid, position-bound (position-free) | leaf terms, both trees salted |
| --- | --- | --- | --- | --- |
| $2^{64}$ | $2^{-171.9}$ | $2^{-170.8}$ | $2^{-176.0}$ ($2^{-174.4}$) | $2^{-174.4}$ |
| $2^{100}$ | $2^{-135.9}$ | $2^{-134.8}$ | $2^{-140.0}$ ($2^{-138.4}$) | $2^{-138.4}$ |
| $2^{128}$ | $2^{-107.9}$ | $2^{-106.8}$ | $2^{-112.0}$ ($2^{-110.4}$) | $2^{-110.4}$ |

The hash parts are dominated by $`n_{\mathrm{fin}} (Q_X + 1) / 2^{256}`$,
an early query to the unkeyed expander at one of the transcript digests.
That term belongs to the transcript construction, is the same with salts,
and is not in the last two columns.

**What is machine-checked.** `Hybrid.lean`: the joint leaf hop with
unsalted and salted hidden leaves, with no hypothesis on the salted rows.
`TwoTier.lean`: the composition of a per-datum bound outside a bad event
with the probability of the event. `HybridNumbers.lean`: the arithmetic,
with the matching tails and $`\Pr[E_D]`$ as hypotheses (its hypothesis on
$`p_{14}`$ was below the certified value in a first version and was
repaired). No Lean theorem states the position-bound level-0 coefficient
together with the salted position-free level-1 coefficient; the theorem
above obtains it from two existing Lean theorems in two hops. No Lean
statement is about Hinoki's matrices.

**Agreement of the model with the prover.** For the stand-in, the map from
the pads to the view and to the level-0 rows was compared with the
executing prover: the crate's commit, bind and prove were re-run with the
sampled transcript strings frozen and the pads set to 0 and to each unit
vector; the differences of the disclosed proof values and of committed
rows equal the model matrices in all $1{,}164 \times 2{,}048$ view entries
and $128 \times 16 \times 2{,}048$ row symbols
(`replay_full_p15_seed7.log`). A separately written row model reproduces
all 1,164 disclosed field elements of 3 real proofs. A third model equals
the harness matrices on 94 transcripts of 14 profile and pad-count
combinations. **COMPUTED** for these transcripts. Outside every
comparison: the layers before the opening, `prepare_message`, production
claims (the harness proves synthetic packed claims), and, in that round,
a replay at $2^{16}$ or $2^{17}$ message words (done since at 3,072
pads, below).

**The pinned circuits at 3,072 pads.** Source:
[real3072](../formal/notes/real3072.md). Everything in this part assumes
`PAD_WORDS` = 3,072, one honest proof, the stock prover path and the
ideal-hash model, and is **PAPER** unless marked.

*Geometry.* Two opening profiles are used in production (**READ** in
`crates/orchard/src/circuit/halo2/recovery/`): the Recovery ladder
`6-8~14-10` with 18 bits of query grinding, and `4-7~12-11` with 13 bits
for key-switch authorization. No pinned circuit changes its message size
between 2,048 and 3,072 pads, so query counts, fold samples, view rows and
frames are unchanged (the crate's `Policy::new` executed on three scratch
builds, and a separate port).

| Circuit | Data words | Message words | Level-0 rows, queries | View rows | Mixed blocks |
| --- | --- | --- | --- | --- | --- |
| IronwoodJoinSplit, 2 inputs, recovery key (pinned Recovery) | 30,916 | $2^{16}$ | $2^{18}$, 38 | 1,438 | 242 |
| OrchardRecovery | 34,525 | $2^{16}$ | $2^{18}$, 38 | 1,438 | 270 |
| SaplingRecovery | 51,931 | $2^{16}$ | $2^{18}$, 38 | 1,438 | 406 |
| payment, first key | 62,280 | $2^{16}$ | $2^{18}$, 38 | 1,438 | 487 |
| IronwoodJoinSplit, 5 inputs, recovery key | 69,332 | $2^{17}$ | $2^{19}$, 38 | 1,954 | 542 |
| payment, second key | 100,656 | $2^{17}$ | $2^{19}$, 38 | 1,954 | 787 |
| key-switch validity | 114,581 | $2^{17}$ | $2^{19}$, 38 | 1,954 | 896 |
| key-switch authorization | 3,692 | $2^{13}$ | $2^{13}$, 58 | 1,344 | 29 |

The data sizes were printed by the repository's key generation on a
scratch copy; six circuits have a pinned key-digest fixture, OrchardRecovery
and SaplingRecovery have none. The bounds depend on the data size only
through the first mixed block.

*Hypotheses of the first tier.* (H1) The product experiment: the pad
selection has the law of the mixer with ideal index draws up to a factor
$1 + 2^{-34}$ and is independent of the rest; the scales are independent
and uniform on $`F \setminus \{0\}`$; given both position sets the field
challenges are independent and uniform. This is the conclusion of
Proposition IND. (H2) The row model of the opening, re-derived from the
code's index arithmetic by two people and compared with the executing
prover (below). (H3) The layout of the table.

**Theorem G (seven circuits of the Recovery ladder). PAPER, modulo
(H1).** With $`\rho = 1/(2^{128} - 1)`$, $`k_b`$ the index of the first
mixed block, in the product experiment, for every position set of both
trees,

```math
\Pr[\text{some unopened level-0 row has } d_x \le 1] \;\le\; c_P\,\rho + (1 + 2^{-34}) \sum_{j=0}^{11} p_{11-j}\,Q_j ,
\qquad c_P = 13 + \deg(\mathrm{A}) + 60\,(k_b + \kappa - 1) + 39 + 15 + 18 + 2 ,
```

with $`\deg(\mathrm{A}) = 7{,}502`$, $\kappa = 84$,
$`Q_j = 262{,}106 \binom{1466}{j} \rho^j`$ for $2^{16}$ message words and
$`\deg(\mathrm{A}) = 7{,}686`$, $\kappa = 86$,
$`Q_j = 524{,}250 \binom{1982}{j} \rho^j`$ for $2^{17}$; $`p_t`$ bounds the
probability that the matching between mixed words and the 2,048 pads
outside the reserve of 1,024 has deficiency at least $t$ for some set of
at most $\kappa$ mixed blocks, a function of the pad selection alone. The
event "$`d_x \le 2`$" has the same bound with 10 in place of 11.

The proof is that of Theorem L0+ (§5.6) carried out for these
geometries: outside a challenge event every unopened row has
$`d_x \ge 12 - t - \delta`$, with $t$ the matching deficiency and $\delta$
a rank loss in the scales and in 13 batching scalars. The challenge event
is the zero set of polynomials that are nonzero for every position set:
the two that matter are the determinant (A) of the slice vectors and the
determinant (B7) of seven block slices, whose degree grows with the zero
region of the layout. Nothing is verified on sampled positions only.

**Theorem KS (key-switch authorization). PAPER, modulo (H1).** For that
circuit Theorem G is not available (it needs 130 block slices on at most
64 blocks). A different chain, which gives up seven of the thirteen
sources and uses one matching graph (111 pad words and all 232 mixed
words against 1,776 pads outside a reserve of 1,296), gives for every
position set

```math
\Pr[\text{some unopened level-0 row has } d_x \le 1] \;\le\; 8{,}487\,\rho + (1 + 2^{-35}) \sum_{j=0}^{9} p_{9-j}\,Q_j \;<\; 2^{-114.94},
```

with $`Q_j = \min(1,\, 8{,}192 \binom{1422}{j} \rho^j)`$ and the tail
$`p_9 = 2^{-127.18}`$ evaluated in exact rationals. For "$`d_x \le 2`$"
the same formula gives $2^{-111.72}$.

| Circuit | $`c_P`$ | Matching part | First tier |
| --- | --- | --- | --- |
| IronwoodJoinSplit, 2 inputs, recovery key | 28,769 | $2^{-184.1}$ | $2^{-113.188}$ |
| OrchardRecovery | 27,089 | $2^{-182.4}$ | $2^{-113.275}$ |
| SaplingRecovery | 18,929 | $2^{-175.9}$ | $2^{-113.792}$ |
| payment, first key | 14,069 | $2^{-173.0}$ | $2^{-114.220}$ |
| IronwoodJoinSplit, 5 inputs, recovery key | 41,793 | $2^{-171.3}$ | $2^{-112.649}$ |
| payment, second key | 27,093 | $2^{-165.3}$ | $2^{-113.274}$ |
| key-switch validity | 20,553 | $2^{-163.3}$ | $2^{-113.673}$ |
| key-switch authorization | 8,487 | $2^{-127.2}$ | $2^{-114.949}$ |

For the real honest prover add $`\varepsilon_{\mathrm{coll}}`$:
at most $2^{-232.9}$ if a proof has at most $2^{11}$ transcript
finalisations (between 1,204 and 1,567 were measured), $2^{-215.0}$ if at most
$2^{20}$. Every bound is its challenge term; the matching, which is what
fails at 2,048 pads, is far below it. For any data size of the Recovery
ladder with $2^{16}$ message words and at least 84 mixed blocks the bound
is at most $2^{-112.78}$; with $2^{17}$ and at least 86, $2^{-111.92}$,
the latter given a matching tail that one note certifies and the reviewer
did not recompute at the extreme block count; the final audit recomputed
it at 1,000 mixed blocks ($`p_{11} = 2^{-161.54}`$, $`p_{10} = 2^{-145.68}`$,
floating point, separate code), which is the largest count possible and
bounds the smaller ones term by term.

Review status. The reviewer re-derived every step for $2^{16}$ message
words, which an independent re-derivation
([r3k-rederive](../formal/notes/r3k-rederive.md)) had already done without
starting from the first author's transfer; re-derived the transfer to
$2^{17}$, which no note had; re-derived Theorem KS; recomputed every
matching tail with separate code (floating point for the seven large
circuits, exact rationals for key-switch authorization) and every total
in exact rationals; and could break no step. The consolidation re-ran the
totals. Not machine-checked.

*Second tier.* The hops of Theorem HYB carry over with the constants of
each geometry: tree depth 18, 19, 13 in place of 17; 262,106, 524,250,
8,134 hidden level-0 leaves; 131,044, 262,116, 8,159 hidden level-1
leaves; 38 or 58 opened level-0 rows; $`\delta_0 \le 2^{-851.6}`$,
$2^{-849.6}$, $2^{-861.6}$ (Lemmas K and KP use pad words 0 and 1 and the
mixer rule only). Additions found while reading the layers before the
opening, none of which costs a term: a keyed stream at a public key, a
second work-hash domain, a second honest abort of probability at most
$2^{-37}$ per proof, a variable number of finalisations. **PAPER**, one
author ([r3k-tier2](../formal/notes/r3k-tier2.md)), read by the reviewer
without a re-derivation. Values of $`\log_2`$ at
$Q = 2^{64} / 2^{100} / 2^{128}$, all query budgets equal to $Q$,
position-free leaf (the position-bound leaf is up to 1.6 bits better):

| Message words | Absolute form, hash part (add $`\varepsilon_{\mathrm{int}}`$, A4) | $`\Delta_{\mathrm{rel}}`$, measured transcript size | $`\Delta_{\mathrm{rel}}`$, fallback $`n_{\mathrm{fin}} \le 2^{20}`$ |
| --- | --- | --- | --- |
| $2^{16}$ | $-173.4 / -137.4 / -109.4$ | $-172.2 / -136.2 / -108.2$ | $-170.5 / -134.5 / -106.5$ |
| $2^{17}$ | $-172.4 / -136.4 / -108.4$ | $-171.2 / -135.2 / -107.2$ | $-170.1 / -134.1 / -106.1$ |
| $2^{13}$ | $-177.8 / -141.8 / -113.8$ | $-176.8 / -140.8 / -112.8$ | $-171.0 / -135.0 / -107.0$ |

Per leaf-hash query the hybrid costs $2^{-238.0}$, $2^{-237.0}$,
$2^{-243.0}$ (position-free), against $2^{-237.4}$, $2^{-236.4}$,
$2^{-242.0}$ for the protocol with both trees salted; the constants per
proof are $2^{-223.0}$, $2^{-221.0}$, $2^{-231.0}$ against $2^{-219.8}$,
$2^{-217.8}$, $2^{-229.0}$. Outside the bad event the hybrid's leaf terms
are below the salted protocol's own. The totals are dominated by terms of
the transcript construction that are the same with salts. These are bounds
against a converted salted proof, or conditional on A4; they are not an
unconditional zero-knowledge statement.

*Machine-checked for this part.* `HybridReal.lean`: the leaf hop with a
per-point hypothesis and the single coefficient
$`(q + n_S)\max(E_0/M_0,\, n_1/|\mathrm{Salt}|)`$ for both leaf families
(`hybrid_mixed`, with position-bound, position-free and linear-model
forms), and the arithmetic of the three geometries, where each numeric
theorem proves the next integer exponent (for example below $2^{-171}$)
and not the decimals of the table. **LEAN**; no `sorry`; standard axioms.
It contains no statement about Hinoki's matrices or about the first tier.

*Agreement with the prover at 3,072 pads.* **COMPUTED**
([r3k-run](../formal/notes/r3k-run.md), [r3k-review §6](../formal/notes/r3k-review.md)).
On 30 honest transcripts at each of four pinned sizes (3,692, 30,916,
62,280 and 114,581 data words, synthetic packed claims) every unopened
level-0 row has $`d_x = 16`$. Under forced position sets (a programmed
oracle; hand-picked families, not a search) the minimum is 15, on rows
whose folded value is in the view, as the chain predicts. The reviewer
recomputed rank and $`d_x`$ exactly with separate field code on 12 dumps
and 782 probe rows, with no disagreement. The full map from the pads to
the view was extracted from the executing prover by replay for two
transcripts each at $2^{13}$ and $2^{16}$ message words (0 mismatches in
$1{,}344 \times 3{,}072$ and $1{,}438 \times 3{,}072$ entries) and for 64
to 256 of the 3,072 columns at 62,280 and 114,581 data words. The row
tables of the proofs were checked against the crate's matrix for $2^{16}$
(4 transcripts) and $2^{13}$ (6 transcripts). For $2^{17}$ this was done
only in the final audit: on one transcript each at 69,332 and 114,581 data
words the 1,954 view rows built from the closed forms equal the rows of
the harness matrix (0 mismatching entries in 3,072 columns), the 13 chosen
functionals add rank 13, the fold-through equality holds (ranks 1,462 and
1,816), the matching has deficiency 0 and two probe rows have
$`d_x = 16`$. The model is the one written for $2^{16}$ with two basis
sizes made to depend on the message size; it is not a separately written
model, and the harness matrix was compared with the executing prover on
128 of the 3,072 columns for one of the two transcripts and not for the
other. None of this bounds a probability.

*Smallest pad count.* Not reviewed. In the form of the proof that the
first author used, one note finds the smallest multiples of 128 to be
2,304, 2,304, 2,432, 2,432, 2,560, 2,816 and 2,944 for the seven
Recovery-ladder circuits in the order of the table, and 2,816 for
key-switch authorization by Theorem KS; a second note, with separate code
and a sharper count, agrees on the last four of the seven and on the
binding circuit, key-switch validity, where at 2,816 pads the matching
has 1,777 left vertices against 1,776 pads. The form
stated above reserves 16 fewer pads at $2^{17}$ message words and, by one
evaluation in the consolidation, reaches 2,816 for all seven. At 3,328
pads or more the payment circuit's first key would move to $2^{17}$
message words; it has 184 words of headroom at 3,072.

*Under the changed mixer rule.* **PAPER**, one author
([rp-hybrid](../formal/notes/rp-hybrid.md)); the reviewer of that round
recomputed the first-tier numbers and read the chain, and read the
second tier without checking it ([rulep §5](../formal/notes/rulep.md)).
The rule of §10.4 (3,072 pads, mixed positions never select the first
1,280) is not needed by the hybrid: the statements above are for the
mixer as it is. If the rule is adopted, they hold with these changes.
Every challenge-side step is a statement about a fixed pad selection and
is used as it stands; only the two matching bounds and the compositions
on top of them were redone. The first-tier bounds are the eight values
of the table above, unchanged to three decimals, because each is its
challenge term; for key-switch authorization the term $2^{-127.17}$ of
the matching disappears and the proof reserves pad words 0 to 79, which
is exactly the private region (zero slack). The matching part is at
most $2^{-310}$ ($2^{-311}$ for $2^{16}$ message words, $2^{-319}$ for
$2^{13}$), which for the pinned circuits is **LEAN** for an abstract
model (`PrivateReserve.pPriv_le_310`, `_311`, `_319`; §10.4); for every
data size with $2^{17}$ message words, up to 1,000 mixed blocks, it is
$2^{-309.7}$ by a floating-point sum and below $2^{-307}$ by an
integer-only certificate, one author, not in Lean. The same first-tier
bound then holds for "$`d_x \le 10`$" for the seven large circuits (the
mixer as it is: 7) and for "$`d_x \le 8`$" for key-switch authorization
(the mixer as it is: 1). In the second tier two terms become
deterministic: for every pad selection of the rule and all scales every
level-0 row has pad rank 16 and every pair of level-0 rows has pair rank
16, so $`\delta_0 \le 2^{-2011}`$; the totals of the table above change
in the sixth decimal or later, and the comparison protocol of the
relative form is the salted protocol with the same rule. The level-1
floor is not moved: its cause is positional. On scratch builds with the
rule, $`d_x = 16`$ on every unopened level-0 row of 65 honest
transcripts over all eight data sizes and at least 15 under 29 forced
position sets, and the hybrid diff applies on top of the rule and 18
proofs verify (**COMPUTED**; no probability content). The second-tier
transcript sizes were not re-measured under the rule.

*Level 1.* Forced position sets produce view-computable level-1 rows at
every geometry, and at $2^{13}$ message words with 2,048 pads every
unopened level-1 row is view-computable (**COMPUTED**). The hybrid keeps
the level-1 salts and uses no property of those rows.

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

**Theorem R (scales alone). PAPER, counting core LEAN**
([beta-research note §2](../formal/notes/beta-research.md); re-derived by
both round-3 reviewers). Fix the layout,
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
It is not asserted by the harness. With the first batching scalar
$`\gamma_0`$ treated as a variable as well (uniform on $F$ in
$`D_{\mathrm{int}}`$ and independent of the scales and of everything that
enters the ranks of §5.6), 14 rows have degree 2 and 2,048 becomes 2,062; the
bound stays below $2^{-99.4}$. This is the variant used in §5.6. It is
**PAPER** only: the Lean counting statements below assume entries of degree
at most 1, so they cover the scales-only form; of the variant only the
arithmetic with 2,062 is in Lean (`Numbers.scale_sz_union`).

The abstract counting statements are **LEAN** in
[`GenericRank.lean`](../formal/HinokiZK/GenericRank.lean), for a matrix whose
entries are polynomials of total degree at most 1 over a field $F$:
`HinokiZK.card_rank_lt_units_le` (if some $k \times k$ minor is a nonzero
polynomial, at most a fraction $k/(|F| - 1)$ of the points of
$`(F^\ast)^n`$ have rank below $k$), `card_excess_lt_le` (the excess at a
point is at least the generic excess outside such a set),
`rank_eval_ext_le_of_generic_eq` (the generically-S step) and
`rank_map_eval_le_genericRank` (specialisation never increases rank). Not in
Lean: the union bound over rows, the fact $k \le 2048$, the degree fact
above, and that the Hinoki matrices are an instance.

### 5.3 What the research on $\beta$ established

All results in this subsection are **PAPER**, from
[the beta-research note](../formal/notes/beta-research.md), with toy checks
over prime fields on toy instances. The round-3 reviewers re-derived
Theorem R and the transversal lower bound of Theorem T, and the latter is now
**LEAN** in abstract form (`HinokiZK.transversal_minor_ne_zero`,
`transversal_le_genericRank`). The equality in Theorem T, Theorem C and
Proposition F were not reviewed again. §5.6 continues from the reduction at
the end of this subsection.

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
  pair clause the same Schwartz–Zippel step costs about $2^{-83.68}$ over the
  $2^{33.32}$ same-tree pairs and needs generic pair ranks $\ge 1$, which are
  not established. (Earlier versions of this document and the note give
  $2^{-83.9}$ and $2^{33.1}$; the review corrected them.) $\mathrm{Hall}(\omega)$ says that every unopened row is an
  identity in the view, or the scale-free space "view at zero batching scalar
  plus the row" has a partial transversal of sufficiently large rank. It
  involves no scales, no data and no hash.
  **$\Pr[\lnot \mathrm{Hall}]$ is OPEN.** §5.6 proves a weak bound for the
  rows of the level-0 tree by a variant of this reduction.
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
  6 opened level-0 positions fall below 8. Round 3 built this event and
  cheaper variants in the harness and confirmed class B with a leak-free
  clear view (§6.4); the cheapest has probability about $2^{-4180}$. No
  mechanism of non-negligible probability was found, and none is excluded.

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

### 5.6 Round 3: a proved bound for the level-0 tree, and what is missing

Sources: the consolidated note
[row-condition](../formal/notes/row-condition.md), which supersedes the
others where they differ; the attempts
[hall-specialize](../formal/notes/hall-specialize.md),
[hall-matroid](../formal/notes/hall-matroid.md),
[hall-exceptional](../formal/notes/hall-exceptional.md) and
[hall-lab](../formal/notes/hall-lab.md); the formalisation note
[hall-lean-rt](../formal/notes/hall-lean-rt.md); and two adversarial reviews,
[hall-review-algebra](../formal/notes/hall-review-algebra.md) and
[hall-review-probability](../formal/notes/hall-review-probability.md).
For (K0), added after round 3: the consolidated note
[k0](../formal/notes/k0.md), the two proofs
[k0-alt](../formal/notes/k0-alt.md) and [k0-tri](../formal/notes/k0-tri.md),
the numeric lab [k0-lab](../formal/notes/k0-lab.md) and the adversarial
review [k0-review](../formal/notes/k0-review.md); where they differ, k0
is the corrected version.
For the level-1 tree, added after that: the consolidated note
[level1](../formal/notes/level1.md), the attempts
[l1-rank](../formal/notes/l1-rank.md), [l1-alt](../formal/notes/l1-alt.md)
and [l1-match](../formal/notes/l1-match.md), the numeric lab
[l1-lab](../formal/notes/l1-lab.md) and the adversarial review
[l1-review](../formal/notes/l1-review.md); where they differ, level1 is the
corrected version.
For the two-tier target ($`d_x \ge 2`$, larger pad regions), added last:
the consolidated note [target100](../formal/notes/target100.md), the
attack notes [t100-mask](../formal/notes/t100-mask.md),
[t100-gp](../formal/notes/t100-gp.md),
[t100-dead](../formal/notes/t100-dead.md),
[t100-lvl0](../formal/notes/t100-lvl0.md) and
[t100-indep](../formal/notes/t100-indep.md), and the adversarial review
[t100-review](../formal/notes/t100-review.md); where they differ,
target100 is the corrected version. One of the attack notes (t100-gp) was
written without running any computation; its exhaustive statement EXH-G3
is false and its Theorem GP6 is replaced by Theorem GP6$'$ below.

Everything here is for the Recovery stand-in of §2.1 only, in
$`D_{\mathrm{int}}`$. Up to and including Theorem L1 it concerns the
class-B clause only; the last block ("The two-tier target") concerns the
stronger event that some unopened row is not class S and has
$`d_x \le 1`$.

**What this subsection does not establish.** (o) The two-tier target. The
bad event "some unopened row is not class S and has $`d_x \le 1`$" has
probability at least $2^{-65.70}$ at each pad size examined, in the
layouts named below (Proposition FL
below), so it cannot be bounded by $2^{-100}$ for the present protocol;
the proved upper bound is $2^{-51.04}$, or $2^{-59.88}$ with an argument
that has had no adversarial review; a larger pad region changes neither.
(i) A cryptographic bound for
the level-1 tree: the bound proved for class B is $2^{-58.1}$ in
Theorem L1 and $2^{-66.18}$ (or $2^{-75.02}$) with the last block, and its
size comes
from a general-position statement that is still **OPEN** (three or more
level-0 octets against the opened level-1 rows) and from the proof's fixed
choice of reserved pads. Nothing for the pair clause, another profile or
small data, and nothing for $2^{16}$ message words, which is what the code
selects for the stand-in's data size with 3,072 or more pad words. (ii) The independence
it assumes: every Schwartz–Zippel bound below ($`E_D`$, Theorem K0,
$`(\mathrm{K}_x)`$, the challenge events of Theorems P1 and FT$'$) is proved
for a fixed position set and needs the
challenges to be uniform, mutually independent and independent of the opened
positions. The level-1 bound needs in addition that the two sets of opened
positions are uniform and independent of each other (called H-pos in the
notes) and that the pad selection is independent of positions and
challenges. In the protocol the level-0 positions are drawn after the level-0
challenges and before the level-1 ones, all from one hash transcript, and the
two header binding points are a hash of the root and the mixer seed under
their own domain. $`D_{\mathrm{int}}`$ (§2.4) supplies every
challenge-derivation answer from a fresh random function, which makes the
independence plausible by lazy sampling (distinct inputs, grinding under a
separate domain, the header points counted among the answers). That
argument is now written for the honest prover of one proof in an
ideal-hash model (Proposition IND, §4.6; **PAPER**, one adversarial
review). Within that model the independence is derived; as a statement
about BLAKE2s it remains an assumption, and the derivation uses one fact
about the layers before the opening that was not re-read in that round
(read since by one author, §4.7). (iii) That the
row formulas used are those of the running prover: they were read from the
source and are **MODEL**-checked only. (iv) A machine check of any step
beyond the abstract tools listed at the end.

Review status:
Theorem R, Theorem FT and the transversal lower bound were re-derived by the
reviewers. The lane lemma, the coefficient-row count, the matching lemma and
Theorems RC0 and RC1 were written after the reviews, in the consolidated
note. A final audit re-derived the proofs of Lemmas LN and CF and of
Theorems RC0 and RC1, read the final-check identity of Lemma CF and the
mixer's draw rule from the source, checked the union bound of Lemma M term
by term against `matchbound.py`, and re-ran that script for $t = 1, 2, 3$
with the same results. It found no error in them. That is one pass by one
reader; these results have **not** had a second adversarial review of the
kind Theorems R and FT had. Theorem K0 was proved afterwards, twice and by
independent arguments, and both proofs were re-derived by one adversarial
reviewer with an independent model; four small repairs were applied, none
of which changed a bound ([k0-review](../formal/notes/k0-review.md),
[k0 §9](../formal/notes/k0.md)). A final audit by a further reader
re-derived part (a), the first proof and part (e) of Theorem K0 line by
line against the source, recomputed the degree counts and the bounds, and
re-ran the reviewer's model on seven new configurations
([k0 §11](../formal/notes/k0.md)); it found no error in the mathematics. It
did not re-derive the second proof, so (d) and $`(\mathrm{K}_x)`$ rest on
their author and the one reviewer.
The level-1 results (Theorems P1, FT$'$, RC1$'$, Lemma M$'$) were written in
three separate attempts and re-derived by one adversarial reviewer, who
repeated every exhaustive computation that a proof rests on with separately
written field and basis code and found no error in a theorem; three repairs
to labels and bookkeeping were applied
([l1-review](../formal/notes/l1-review.md),
[level1 §12](../formal/notes/level1.md)). Theorem L1 combines two of the
attempts. The combination was first written by the reviewer, then
re-derived and recomputed for the consolidated note; it has had no
adversarial review of its own. The level-1 results inherit Theorem R,
Lemmas L and CF, the second part of Theorem RC1, $`(\mathrm{K}_x)`$,
condition A and the distinct-degree lemma of Theorem K0, the row table of
[k0 §1](../formal/notes/k0.md) and the bound $`\dim D_1 \le 108`$ without a
new audit. A final audit by a further reader
([level1 §15](../formal/notes/level1.md)) re-derived Theorems P1 (parts
(a) to (c), with the two-octet and low-region steps), FT$'$ (the theorem,
not the proof that (a$'$) holds outside $`E'_D`$), RC1$'$ and the
combining step of Theorem L1 line by line, re-read the row, basis, mixer
and position-sampling code they cite, recomputed the bound with its own
script ($3.199 \cdot 10^{-18}$), rebuilt and re-ran the reviewer's
exhaustive program and the positional tester (420 new position sets, 948
rows, no violation) and the full model (4 new position sets, 12 probe
rows: $`d_x^U = 7 - n(x)`$ with values 7, 2 and 1, and the equality of
Theorem FT$'$ on all of $U$ each time), and repeated part of the
exhaustive computations (the kernel of the $`\mathbb{F}_2`$-linear map, the
transition matrices up to $32 \times 32$ with their $2 \times 2$ minors,
the 1,820 minors) in a third, separately written implementation. It
found no error in the mathematics and corrected wording in eight places
of this document (listed there). It is one reader's pass, not an adversarial review of the combining
step, and it did not re-derive the proof of (a$'$), the degree counts, or
any inherited result.
The results of the last block (Proposition IND, Theorem 2T, Lemma K,
Theorems L0+, B$^\circ$, GP7, the transfer lemma, the adaptive reserve,
Proposition FL) were written in five separate notes and examined by one
adversarial reviewer ([t100-review](../formal/notes/t100-review.md)), who
re-derived the proofs, re-ran every exhaustive input with separately
written field code, recomputed the position laws in exact rationals and
the matching tails with an own implementation, and found them correct,
with one exception: the exhaustive statement EXH-G3 behind Theorem GP6 is
false (four dependent triples), so Lemmas 5.1, 5.2 and Theorem GP6 of
t100-gp were unproved as written. The reviewer repaired them (Theorem
GP6$'$). The consolidating reader re-derived the repair, recomputed the
corrected exhaustive statement over all 346,258,550 triples with a
further field implementation, and recomputed the bounds in exact integers
([target100 §5.4, §11](../formal/notes/target100.md)); two small
omissions of the repair were filled, without a change in any printed
digit. That is a second reader for Theorem GP6$'$, not an adversarial
review. Not re-run by the reviewer or the consolidation: the rank models
of the last round, one 17-case check behind the adaptive reserve, the
Lean build, the Monte Carlo of the mixer. Not re-derived by either: the
inherited results named in
[target100 §1.1](../formal/notes/target100.md), among them Theorems FT
and FT$'$, Theorem P1, Lemmas L and CF, $`(\mathrm{K}_x)`$ and the degree
counts of the challenge events. The matching tails are sums in floating
point, checked by three implementations and in their leading terms by
exact rationals; they are not exact certificates.

A final audit by one further reader, who wrote none of it, re-read the
proofs of Theorems GP7 and GP6$'$ (with Lemmas 5.1$'$, 5.2$'$ and the
level-6 count), the statement and composition of Theorem L0+, Lemma K,
Corollary G and the level-1 composition, and found no error; recomputed
the matching tails for the four pad sizes with a fourth implementation
and every position law and composed bound with a separate exact script
(the same values to the printed digits); re-ran the corrected EXH-G3 and
the 17-case check from source (4 dependent triples; 0 violations);
rebuilt the rank model and ran three transcripts at each pad size; and
ran `lake build` (succeeds; no Lean file was changed in this round).
Files: [`models/t100/audit/`](../formal/experiments/models/t100/audit).
This is a third reading of Theorem GP6$'$, still not an adversarial
review, and it did not re-derive the inherited results, Proposition IND,
the proofs behind Theorem L0+ (Proposition C, the lemmas of its §5), the
proof of Theorem 2T, the adaptive reserve, or the other exhaustive
inputs. The audit corrected the wording of this document in several
places where it said more than the notes: the floor and the upper bounds
are derived for $2^{15}$ message words only; the general-position
statement would close the gap only down to about $2^{-63.5}$; the
graded form (Corollary G) is conditional on A4 and carries the additive
term $`\Pr[E_1]`$; and the variant with salts on the level-1 tree is a
reading of the level-0 bound, not a result about a protocol.

**Result in one table.**

| Statement | Rows | Status | Bound |
| --- | --- | --- | --- |
| two-tier target: no unopened row is "not class S with $`d_x \le 1`$", failure $\le 2^{-100}$ | both trees | **not met**; false for the present protocol (**PAPER**, Proposition FL) | failure $\ge 2^{-65.70}$ at each pad size examined ($2^{15}$-word layouts) |
| the same event, upper bound | both trees | **PAPER** (Theorem GP7 reviewed; Theorem GP6$'$ second reader only) | failure $\le 2^{-51.04}$; $\le 2^{-59.88}$; the same with 2,560, 3,072, 4,096 pads |
| general position for three or more level-0 octets against the opened level-1 rows | | **OPEN** | would give about $2^{-78.7}$ for class B at level 1 and about $2^{-63.5}$ for the two-tier event |
| no unopened row has $`d_x \le 1`$ | level-0 tree | **PAPER** (Theorem L0+), reviewed | failure $\le 2^{-114.13}$ ($2^{-114.27}$ from 2,560 pads on) |
| no unopened row is class B | level-1 tree | **PAPER** (Theorems GP7 / GP6$'$) | failure $\le 2^{-66.18}$ / $2^{-75.02}$; adaptive reserve $2^{-79.94}$ / $2^{-88.39}$ |
| pair clause; other profiles; small data | | not covered | |
| no unopened row is class B | level-1 tree | **PAPER** (Theorem L1); uniform positions assumed | failure $\le 3.2 \cdot 10^{-18} < 2^{-58.1}$ |
| no unopened row is class B | level-1 tree | **PAPER**, no assumption on the law of the positions | failure $\le 2.76 \cdot 10^{-5} = 2^{-15.1}$ |
| no unopened row is class B | level-0 tree | **PAPER**, without Theorem K0 | failure $\le 1.56 \cdot 10^{-4} = 2^{-12.65}$ |
| (K0) for the transcript's positions and challenges | | **PAPER** (Theorem K0) | failure $< 2^{-111.1}$ and $> 2^{-123.92}$ |
| no unopened row is class B | level-0 tree | **PAPER**, with Theorem K0 | failure $\le 2^{-98.6}$ |

**Coordinates and row types. READ**
([hall-specialize §1](../formal/notes/hall-specialize.md), checked against
the code by [hall-review-algebra §1](../formal/notes/hall-review-algebra.md)).
Write a message index as $j = 128k + 16l' + l$ with block $k < 256$, level-1
lane $l' < 8$ and level-0 lane $l < 16$, and call $a = 8k + l'$ the *word*
of $j$. Pads are $[0, 2048)$, the zero region is $[2048, 2560)$ and the mixed
region is $[2560, 2^{15})$ (236 blocks). $U$ is the set of the 32,256 pad and
mixed coordinates, and $`\operatorname{rank}_U`$ is the rank of a set of
functionals on $F^U$, with all coordinates free. Let $`e_0`$ and $`e_1`$ be
the equality tables of the 4 level-0 and the 3 level-1 fold challenges, so
that the level-1 message is $`m_1[a] = \sum_l e_0[l]\, m[16a + l]`$ and the
final word of block $k$ is $`\sum_{l'} e_1[l']\, m_1[8k + l']`$.

The view has 1,164 rows: 1,150 rows that do not depend on the scales (opened
rows, DEEP values, binding rows, pins, final words; "nc" below) and 14
fold-coefficient rows, two per fold. Only the coefficient rows depend on the
scales and on the first batching scalar $`\gamma_0`$, through weights of the
form $`\gamma_0 \cdot \mathrm{ext}_s(q) + (\text{scale-free})`$. $`T_0`$ is the
view at $`\gamma_0 = 0`$, which is scale-free. Every row of $`T_0`$ and every
lane of every row of either tree is a functional $w$ of one of three types:

- type 0: arbitrary, with *lane slices* $a \mapsto w[16a + l]$ (opened level-0
  rows, lanes of a level-0 row, binding rows, level-0 DEEP rows and fold
  coefficients);
- type 1: $`w[16a + l] = e_0[l]\, g(a)`$ for a functional $g$ on the level-1
  message, with *block slices* $k \mapsto g(8k + l')$ (everything at level 1);
- type 2: $`e_0 \otimes e_1 \otimes \delta_k`$ (final words).

$D$ is the span of the lane slices of the type-0 rows in play, and $`D_1`$ is
the span of the block slices of the type-1 rows and of the block slices of
the elements of $D$. With the lanes of one unopened row included,
$\dim D \le 62$ and $`\dim D_1 \le 108`$ for every position set (explicit
spanning sets, [hall-review-algebra §1](../formal/notes/hall-review-algebra.md)).

**Theorem FT (fold-through). PAPER**
(Theorem F of [hall-specialize §2](../formal/notes/hall-specialize.md);
re-derived line by line in
[hall-review-algebra §2.1](../formal/notes/hall-review-algebra.md)).
Assume (N): no entry of $`e_0`$ or $`e_1`$ is zero, that is, no fold challenge
is 0 or 1. Let $T$ be a set of functionals of types 0, 1, 2 and let
$\Sigma \subseteq U$ be such that

- (a) there is a set $`A_0`$ of words with all 16 coordinates in $\Sigma$ and
  $`D \to F^{A_0}`$ injective;
- (b) there is a set $`K_1`$ of blocks such that every word of every block of
  $`K_1`$ has a coordinate in $\Sigma$ ("is covered"), and
  $`D_1 \to F^{K_1}`$ is injective;
- (c) every nonzero block contains a covered word.

Then every element of $\operatorname{span}(T)$ that vanishes on $\Sigma$
vanishes on $U$, so
$`\operatorname{rank}(T|_\Sigma) = \operatorname{rank}_U(T)`$.

*Proof sketch.* Let $f$ vanish on $\Sigma$. For each lane $l$ the
combination $`e_0[0] f(\cdot, l) - e_0[l] f(\cdot, 0)`$ cancels the type-1
and type-2 parts and lies in $D$; it vanishes on $`A_0`$, so it is zero by
(a). Hence $`f = e_0 \otimes g`$ for a functional $g$ on the level-1 message,
and $g$ vanishes at every covered word because $`e_0[l] \ne 0`$. The same
step one level up, with $`e_1`$, $`D_1`$ and (b), gives
$`g = e_1 \otimes t`$, and (c) gives $t = 0$ on every nonzero block.
$\square$

The theorem replaces the 32,256 coordinates by a set $\Sigma$ of about 2,000
that can be chosen to meet every pad cluster at most once. For such a
$\Sigma$, the transversal lower bound of §5.3 (called Lemma L below and in
the notes; **LEAN** in abstract form, `HinokiZK.transversal_le_genericRank`)
gives: the generic pad-rank of a scale-free $T$ is at least
$`\operatorname{rank}(T|_\Sigma)`$. Here $D$ and $`D_1`$ are read as spaces
of functions on the words and blocks of $U$; the zero region plays no part.

**The choice of $\Sigma$.**

- $`A_0`$ is the set of words $a < 62$, that is, the 992 pads $[0, 992)$.
  These pads are *reserved*; the other 1,056 pads are *spendable*.
  Injectivity of $D$ on this prefix is not automatic: 11 of the 62 slice
  vectors are evaluations in twisted bases. It holds outside a
  Schwartz–Zippel event $`E_D`$ in the DEEP points of probability at most
  $2074/2^{128}$ per unopened row, plus the event that a challenge-derived
  point coincides with another point (about $2^{-107}$); together below
  $2^{-99.9}$ over the 131,035 unopened level-0 rows
  (**PAPER**, [hall-review-algebra §2.1](../formal/notes/hall-review-algebra.md),
  which also exhibits field points where it fails; the degree count
  $6 \cdot 244 + 5 \cdot 122$ was not re-derived in the consolidated note,
  and the $2^{-107}$ figure is quoted from it without a derivation). The original justification in
  hall-specialize was wrong.
- $`K_1`$ consists of the 16 pad blocks and a set $`K_{\mathrm{mix}}`$ of at
  most 92 mixed blocks that completes an information set of $`D_1`$. This
  always exists: the 28 opened level-1 rows give 28 evaluation vectors at
  distinct points, which have rank 16 on the 16 pad blocks, and
  $`\dim D_1 \le 108`$. $`K_1`$ depends on the positions, the challenges
  and the row $x$ under test, not on the pad selection. Any such choice is
  called *admissible*.
- The remaining coordinates come from a bipartite graph
  $`M(\pi, K_1)`$. Left vertices: the 66 pad words $62, \dots, 127$ (each
  adjacent to its own 16 pads); each of the 8 words of each block of
  $`K_{\mathrm{mix}}`$ (16 coordinates, adjacent to the pad of each coordinate
  if that pad is spendable); one vertex for each other mixed block (128
  coordinates). Right vertices: the 1,056 spendable pads. A matching picks
  one coordinate per matched left vertex, with distinct pads. Let
  $`t = t(\pi, K_1)`$ be the *deficiency*: the number of left vertices that a
  maximum matching leaves unmatched.

**Lemma LN (lanes). PAPER**
([row-condition §4](../formal/notes/row-condition.md)). Let $T$ be a span of
rows of types 0, 1, 2 and $x$ an unopened level-0 row. Assume (N) and that
the evaluation vector of $x$, restricted to the words $a < 62$, is not in the
span of the lane slices of $T$ restricted to those words (implied by
$`\lnot E_D`$). Then

```math
\operatorname{rank}_U(T + \text{lanes of } x) \;\ge\; \operatorname{rank}_U(T) + 15 .
```

*Proof.* Lane $l$ of $x$ is a type-0 functional whose lane slice $l$ is the
evaluation vector $`\mathrm{ev}_x`$ and whose other lane slices are 0. Let
$`f = \sum_l \lambda_l\, \mathrm{lane}_l - \tau`$ vanish on $U$ with
$\tau \in T$. As in Theorem FT,
$`e_0[0] f(\cdot, l) - e_0[l] f(\cdot, 0) = (e_0[0]\lambda_l - e_0[l]\lambda_0)\, \mathrm{ev}_x - (\text{an element of the slice span of } T)`$,
and this is zero on the prefix. By the hypothesis
$`e_0[0]\lambda_l = e_0[l]\lambda_0`$ for every $l$, so $\lambda$ is
proportional to $`e_0`$. The lanes of $x$ meet $T$ in dimension at most 1.
$\square$

The one direction that can be lost is the $`e_0`$-fold of the row. The lemma holds for
every position set. In 25 of 25 model runs the gain was 15 or 16, with 15
exactly in the configurations of §6.3 where an identity fixes the fold
(**MODEL**).

**Lemma CF (coefficient rows). PAPER**
([row-condition §4](../formal/notes/row-condition.md)). If all batching
scalars are nonzero, the generic pad-rank of the view satisfies
$`a_{\mathrm{gen}}(V) \le \operatorname{rank}_U(\mathrm{nc}) + 13`$.

*Proof.* The verifier's final check is an identity
$`\sum_i \mu_i R_i = \Gamma \cdot \mathrm{ext}_s(q)`$ among view rows as
functionals of $m$, in which the first coefficient row of the last fold has
as its coefficient the leading batching scalar drawn after that fold, hence
a nonzero one. The functional
$`\mathrm{ext}_s(q)`$ is pad-free. So on the pad image the 14 coefficient
rows are dependent modulo the nc rows, also over the function field
$`F(s, \gamma_0)`$, and the pad-rank of the nc rows is at most
$`\operatorname{rank}_U(\mathrm{nc})`$. $\square$

The form of the final check is **READ** from `prove_or_verify`, re-read in
the final audit: the claim starts as $`\gamma_0 \cdot \text{target}`$ plus
batched pin values (`pcs/beep/mod.rs:802`); each fold replaces it by
$`c_0 + x\,(\text{claim} + (x + 1)\,c_1)`$ with $`c_0, c_1`$ the two
coefficient values (`:873`), multiplies by a leading batching scalar and
adds batched DEEP values (`:881`); the level switch adds batched pin values
and folded opened rows; the last step tests the claim against the final
message (`:902`). All other terms are nc values, the target is
$`\mathrm{ext}_s(q)`$ applied to $m$ (`compact_mask.rs`, `extend_weights`),
and the identity holds for every message because each step preserves
claim $=$ weights $\cdot$ message. Only the last leading batching scalar
has to be nonzero. The count is also matched exactly in the model: pad-rank
$`= \operatorname{rank}_U(\mathrm{nc}) + 13`$ in every paired run
($1126 = 1113 + 13$, $1125 = 1112 + 13$, $1122 = 1109 + 13$; **MODEL**).

Define $`\kappa_0 = 13 - \operatorname{rank}_U(\text{coefficient rows of } T_0 \text{ modulo nc}) \in [0, 13]`$.
($`\kappa_0 \ge 0`$ for all challenge values, with no condition on any
batching scalar: Theorem K0 (a) below.)
Then $`\dim_U T_0 = \operatorname{rank}_U(\mathrm{nc}) + 13 - \kappa_0`$ and
Lemma CF reads $`a_{\mathrm{gen}}(V) \le \dim_U T_0 + \kappa_0`$.

> **(K0).** $`\kappa_0 = 0`$: the 14 fold-coefficient rows of $`T_0`$
> have rank 13 modulo the 1,150 other view rows, as functionals on $F^U$.

(K0) involves positions and challenges only; the pad selection and the
scales do not enter. It is not true for all challenges, and it is proved
outside a small challenge event:

**Theorem K0. PAPER**
([k0](../formal/notes/k0.md); proofs in
[k0-alt](../formal/notes/k0-alt.md) and
[k0-tri](../formal/notes/k0-tri.md), re-derived in
[k0-review](../formal/notes/k0-review.md)). Recovery stand-in,
$`\gamma_0 = 0`$, ranks on $F^U$.

- (a) For all positions and all challenge values the first coefficient row
  of the last fold lies in the span of the nc rows and the other 13
  coefficient rows. So $`\kappa_0 \ge 0`$ always.
- (b) For every pair of position sets (37 level-0, 28 level-1 positions)
  there are polynomials in the challenge points and fold challenges, none
  identically zero, of total degree at most 116,539, and, for each value of
  those challenges at which none of them vanishes, a nonzero polynomial of
  degree at most 61 in the batching scalars, such that $`\kappa_0 = 0`$
  whenever none of these vanishes. Twenty of them are written out (a
  $61 \times 61$ determinant and 19 conditions of degree at most 18); the
  other two are minors that are proved to exist and are not specified
  further: which columns they use depends on the position set and, for the
  last one, on the challenge values.
- (c) If the challenges (the 2 header binding points, the 37 DEEP points,
  the 2 level-1 pin points, the fold challenges and the batching scalars)
  are uniform, mutually independent and independent of the positions, then
  $`\Pr[\kappa_0 \ne 0] \le 116{,}600 / 2^{128} < 2^{-111.1}`$.
- (d) A second, independent proof gives one polynomial of degree at most
  2,689,786 per position set, hence $`\Pr[\kappa_0 \ne 0] < 2^{-106.6}`$
  under the same assumption.
- (e) $`\kappa_0 \ge 1`$ on 17 explicit hypersurfaces (up to
  lower-dimensional side conditions), for every position set: a batching scalar of a header binding row is 0; the two header
  binding points $`z_1, z_2`$ satisfy $`z_1 = z_2`$ or $`z_1 z_2 = 1`$; a
  DEEP point of the first fold equals $`z_1^2`$ or $`z_2^2`$; the leading
  batching scalar after the sixth fold is 0. Under the assumption of (c),
  $`\Pr[\kappa_0 \ge 1] > 2^{-123.92}`$.

*Proof of (a).* With $`L_f`$ the current weights applied to the $f$ times
folded message, expanding one fold gives
$`\langle \mathrm{bind}\, m_f, \mathrm{bind}\, w_f \rangle = c_0 + x\,(L_f + (x+1)\,c_1)`$
(`pcs/beep/mod.rs:873`), and the weight update adds only multiples of nc
rows, so modulo nc
$`L_{f+1} = G_f\,(c_{0,f} + x_f L_f + x_f (x_f + 1)\, c_{1,f})`$ with
$`G_f`$ the leading batching scalar, and $`L_0 = 0`$. For the last fold
$`\langle \mathrm{bind}\, m_6, \mathrm{bind}\, w_6 \rangle`$ is a
combination of final words, which are nc rows, because
$`\mathrm{bind}\, m_6`$ is the final message:
$`c_{0,6} + x_6 L_6 + x_6 (x_6 + 1)\, c_{1,6} = 0`$ modulo nc, with
coefficient 1 on $`c_{0,6}`$. $\square$

*Proof of (b), (c), first proof, in outline* ([k0 §4](../formal/notes/k0.md)
has it in full). Each vector batched into the weights (a *source*: a header
binding row, a DEEP row, a level-1 pin row, an opened row) has odd half
equal to a scalar $\rho$ times its even half, at the fold where it enters
and after every later fold. For a source $s$ entering before fold $f$ let
$`O_s`$ be its even half applied to the odd half of the folded message. Then
modulo nc the source contributes $`A_s O_s`$ to $`L_{f+1}`$ and
$`B_s O_s`$ to $`c_{1,f}`$, with
$`A_s = \rho_s + x_f (1 + x_f)(1 + \rho_s)^2`$ and
$`B_s = (1 + \rho_s)^2`$. Choose 13 sources: the two header binding rows,
two DEEP points of each of the first four folds, three of the fifth.

1. *The 13 functionals $`O_s`$ are independent modulo nc.* A relation is
   restricted to the words of $U$ and sorted by lane slice; if the 61 slice
   vectors in play (24 from challenge points, 37 from opened positions) are
   independent on the words $a < 61$ (condition A), every lane coefficient
   is a multiple of $`e_0`$. For the header sources and the sources of the
   first two folds this forces their coefficients to vanish, unless a fold
   challenge satisfies one explicit equation in the source's point
   (condition C). The same step one level up, on 106 blocks and modulo the
   span of the 65 positional block slices (condition B: the 41 challenge
   block slices are independent modulo that span), does the same for the
   other seven sources. Positions enter only through A and through
   working modulo the positional span, so no position set is exceptional.
2. *A, B, C hold generically for every position set.* The 37 positional
   slice vectors are independent because the opened points are distinct and
   $`\deg X_a = a`$; each challenge vector has entries of pairwise distinct
   degrees in its own point and so leaves any proper subspace. This gives a
   nonzero $61 \times 61$ determinant of degree at most 7,140, a nonzero
   minor of degree at most 109,327, and 13 conditions C of degree 3.
3. *From the $`O_s`$ to the coefficient rows.* Set the batching scalar of a
   chosen source that enters before fold $f$ to $\lambda^f$, the leading
   scalars to 1 and all other scalars to 0. The 13 rows
   $`L_1, \dots, L_6, c_{1,0}, \dots, c_{1,6}`$, which lie in the span of
   the coefficient rows by the recursion in the proof of (a), are then
   polynomials in $\lambda$ whose leading forms are the combinations
   $`\sum A_s O_s`$, $`\sum B_s O_s`$ of the sources of one fold. These
   are independent if $`(\rho_s + \rho_{s'})(1 + \rho_s \rho_{s'}) \ne 0`$
   for the two sources of each fold (5 conditions of degree 3) and a
   $3 \times 3$ determinant of degree at most 18 is nonzero for the three of
   the fifth fold. So the rank is 13 at some value of the batching scalars.
   The span of the nc rows does not depend on the batching scalars, so a
   $13$-row minor that is nonzero there is a nonzero polynomial in them, of
   degree at most 61.

$7{,}140 + 109{,}327 + 39 + 15 + 18 + 61 = 116{,}600$. $\square$

The order of specialisation matters, because rank modulo a subspace is not
semicontinuous when the subspace moves. Only batching scalars are
specialised, and the nc span is constant in them; the conditions on points
and fold challenges are proved at each point where the polynomials do not
vanish.

*Second proof, (d), in outline* ([k0-tri](../formal/notes/k0-tri.md)). On
the space $`W_f`$ of messages killed by the nc rows and by $f + 1$ folds,
the coefficient rows of later folds vanish, so the rank is at least the rank
of the rows of folds 0, 1, 2 on $`W_2`$ plus the ranks of the two rows of
fold $f$ on $`W_f`$ for $f = 3, \dots, 6$. Over the function field of the
challenges these are 5 and 2, 2, 2, 2, shown with explicit families of test
messages that use only the *number* of opened rows, not their positions
(it needs $252 - 28 - 37 \ge 79$ nonzero final blocks to spare, which is
profile-specific). A minor that contains a generic basis of the constraint
rows turns this into a statement at every point where the minor is nonzero.

*On (e).* Modulo nc the two coefficient rows of the first fold are
$`d_1 z_1 O_1 + d_2 z_2 O_2`$ and
$`d_1 (1 + z_1)^2 O_1 + d_2 (1 + z_2)^2 O_2`$, with determinant
$`d_1 d_2 (z_1 + z_2)(1 + z_1 z_2)`$. When it vanishes there is a second
relation besides that of (a). So (K0) is a statement about challenges as
well as positions, and both proofs use the two header binding points as two
independent uniform variables in an essential way.

**Evidence for (K0). MODEL** (logs and sources in
[`../formal/experiments/models/k0/`](../formal/experiments/models/k0);
exact ranks over $`\mathbb{F}_{2^{128}}`$ in C models with three row
builders written separately from the source: the earlier `rk.c`, which the
triangular model and the lab models reuse; `k0alt.c`, which takes its field
arithmetic and helper routines from `rk.c`; and the reviewer's `kr.c`, which
shares no code with the others. None runs the crate's code). $`\kappa_0 = 0`$ in 341 of 341
runs with unspecialised challenges: 220 random position sets, 69
adversarial ones (aliases, octets, shells, cosets, consecutive runs,
positions shared between the trees), 30 dense low-index sets and others,
each certified on all 32,256 coordinates of $U$. All 40 runs with
$`\kappa_0 > 0`$ are challenge specialisations of the kind in (e) or set
every batching scalar of the first five folds and of the level switch to 0;
no position set with $`\kappa_0 > 0`$ was found. The reviewer's model,
which shares no code with the others, reproduces the ranks, the identities
of the first proof on all of $U$ and both specialisations of the second
proof, including with the opened rows replaced by arbitrary functionals.
That the listed specialisations are the only failures is measured, not
proved, and neither proof needs it.

**Theorem RC0 (level-0 rows). PAPER**
(Theorem 5.1 of [row-condition](../formal/notes/row-condition.md)). Assume
(N), nonzero batching scalars and $`\lnot E_D`$. For every unopened level-0
row $x$ and every admissible $`K_1`$, the generic excess over
$`F(s, \gamma_0)`$ satisfies

```math
d_x^{\mathrm{gen}} \;\ge\; 15 - \kappa_0 - t(\pi, K_1) \;\ge\; 2 - t(\pi, K_1) .
```

*Proof.* Let $`T' = T_0 + \text{lanes of } x`$. Take $`\Sigma^\ast`$ = all
coordinates of the words $a < 62$, plus one coordinate for every left vertex
of $`M(\pi, K_1)`$, the matched one where there is one. It satisfies (a),
(b), (c), so
$`\operatorname{rank}(T'|_{\Sigma^\ast}) = \operatorname{rank}_U(T')`$ by
Theorem FT. Deleting the $t$ unmatched coordinates leaves a partial
transversal $\Sigma$ with
$`\operatorname{rank}(T'|_\Sigma) \ge \operatorname{rank}_U(T') - t`$.
Specialising $`\gamma_0 = 0`$ can only lower a generic rank, so with Lemma L
the extended view has generic pad-rank at least
$`\operatorname{rank}_U(T') - t \ge \dim_U T_0 + 15 - t`$, the last step by
Lemma LN. The view has generic pad-rank at most $`\dim_U T_0 + \kappa_0`$ by
Lemma CF. Subtract. $\square$

Note the two directions. The view rank is bounded from above by an identity
that holds for all scales, and the extended rank from below at a
specialisation. This is the only sound order, because the excess is a
difference of ranks and is not semicontinuous (§5.3).

**Lemma M (matching). PAPER, numbers by script**
([row-condition §6](../formal/notes/row-condition.md), `matchbound.py`).
For the ideal mixer, the probability over the pad selection that
$`t(\pi, K_1) \ge t`$ for *some* set $`K_{\mathrm{mix}}`$ of at most 92 mixed
blocks is at most:

| $t$ | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 12 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| bound | $2^{-5.83}$ | $2^{-12.65}$ | $2^{-20.07}$ | $2^{-27.90}$ | $2^{-44.46}$ | $2^{-61.92}$ | $2^{-80.05}$ | $2^{-98.71}$ | $2^{-127.44}$ |

The real mixer draws pads as `u64 % remaining`, which multiplies every such
probability by at most $1 + 2^{-38}$
([hall-review-probability §1](../formal/notes/hall-review-probability.md)).

*Proof sketch.* Deficiency $\ge t$ means some left set $S$ has
$|N(S)| \le |S| - t$. For a minimal such $S$, $|N(S)| = |S| - t$ and every
vertex of $N(S)$ has at least two neighbours in $S$. The bound is a union
over the shape of $S$ (numbers of pad words, mixed words and blocks), over
$S$, over the target set, and over all admissible $`K_{\mathrm{mix}}`$ at
once; each term is the probability that all edges out of $S$ land in the
reserved pads or the target set, bounded as a product over independent final
lanes, with draws without replacement inside a lane. $\square$

Because the union runs over all $`K_{\mathrm{mix}}`$, the bound needs no
independence between the pad selection and the positions. The dominant
event for small $t$ is a *dead word*: a mixed word all 16 of whose
coordinates drew reserved pads, probability about $9.3 \cdot 10^{-6}$ per
word; $t$ dead words among the 1,888 mixed words give the first entries of
the table. With 100 instead of 92 mixed blocks the union bound is vacuous, so
the argument depends on $`\dim D_1 \le 108`$, which is specific to this
profile.

**Corollary (level-0 tree, unconditional). PAPER.** In
$`D_{\mathrm{int}}`$ for the Recovery stand-in,

```math
\Pr[\text{some unopened level-0 row is class B}]
 \;\le\; \underbrace{1.551 \cdot 10^{-4}\,(1 + 2^{-38})}_{t \ge 2}
 + \underbrace{2^{-99.9}}_{E_D}
 + \underbrace{2^{-99.4}}_{\text{Theorem R}}
 + \Pr[\lnot \mathrm{N}] + \Pr[\text{a batching scalar is } 0]
 \;\le\; 1.56 \cdot 10^{-4} \;=\; 2^{-12.65} .
```

On the complementary event every unopened level-0 row is generically class
H by Theorem RC0 with $t \le 1$, and Theorem R (in the variant with
$`\gamma_0`$ as a variable) transfers this to the actual scales. The last
two probabilities are a few multiples of $2^{-128}$. The statement holds for
every position set; none of the exceptional position events of §6.3 enters.

**How to read $2^{-12.65}$.** It is the probability of two dead words,
measured against a slack of 2. Both are artefacts of the proof. The dead
words come from reserving 992 pads for the prefix; in every paired model run
the true pad-rank equals $`\dim_U T_0`$ (**MODEL**; whether any of those
runs contained a dead word was not recorded, so this does not test the
dead-word case directly). The slack is 2 instead of 15 because this
corollary does not use Theorem K0 and charges all 13 coefficient rows
against the row. Nothing suggests that level-0 rows are class B with
probability anywhere near $2^{-12.65}$. Without Theorem K0, nothing proved
excludes it beyond this bound; with it, the next corollary applies.

**Corollary (level-0 tree, with Theorem K0). PAPER.** In
$`D_{\mathrm{int}}`$, with the challenges independent of the positions as
in Theorem K0 (c), for the Recovery stand-in:

```math
\Pr[\text{some unopened level-0 row is class B}]
 \;\le\; \underbrace{2^{-111.1}}_{\kappa_0 \ne 0}
 + \underbrace{2^{-127.44}\,(1 + 2^{-38})}_{t \ge 15}
 + \underbrace{2^{-99.9}}_{E_D}
 + \underbrace{2^{-99.4}}_{\text{Theorem R}}
 + \Pr[\lnot \mathrm{N}] + \Pr[\text{a batching scalar is } 0]
 \;\le\; 2^{-98.6} .
```

With $`\kappa_0 = 0`$, Theorem RC0 gives
$`d_x^{\mathrm{gen}} \ge 15 - t`$, so a level-0 row can be generically
class B only if the matching deficiency is $t \ge 15$, the last column of
the table of Lemma M. (Without Theorem K0 the failure event was $t \ge 2$.)
The bound is a union bound over the six events. Its size is set by
$`E_D`$ and Theorem R, which together are 99.98% of it; both are field-size
terms of the older argument. What the number inherits: the caveats on
$`E_D`$ above (degree count and point-collision figure not re-derived), the
single audit of Lemmas LN, CF, M and Theorem RC0, and the independence
assumption. It is a statement about one tree and one clause of the row
condition in an idealised model, not a bound on $\beta$.

**Theorem RC1 (level-1 rows). PAPER**
(Theorem 5.2 of [row-condition](../formal/notes/row-condition.md)). Under
the assumptions of Theorem RC0, for an unopened level-1 row $x$ put
$`d_x^U = \operatorname{rank}_U(T_0 + \text{lanes of } x) - \dim_U T_0`$.
Then $`d_x^{\mathrm{gen}} \ge d_x^U - \kappa_0 - t`$. Moreover, if

> **$`(\mathrm{K}_x)`$.** The coefficient rows of $`T_0`$ have rank 13
> modulo the nc rows and the lanes of $x$,

then $`d_x^U = 0`$ implies that every lane of $x$ is a combination of nc rows
on $F^U$, an identity for all scales and all $`\gamma_0`$: the row is class S.

So class B at a level-1 row is excluded when $`(\mathrm{K}_x)`$ holds and
$`d_x^U`$ is 0 or larger than $t$. A bound needs two more things:

1. $`(\mathrm{K}_x)`$. This is **PAPER** for the Recovery stand-in:
   the lanes of a fixed row $x$ have the form of an opened row, so the
   second proof of Theorem K0 applies with 38 (or 29) opened rows, and
   $`(\mathrm{K}_x)`$ holds outside a challenge event of probability below
   $2^{-106.6}$ for one row and below $2^{-90.6}$ over all $2^{16}$ level-1
   rows, under the independence assumption of Theorem K0 (c)
   ([k0 §5](../formal/notes/k0.md); one proof, reviewed). It held for all
   6,371 probe rows of the first lab and for all 42,711,216 rows of the
   level-1 lab (**MODEL**). It fails at 3,072 data words,
   where the rank is 12 and the proof's dimension condition is violated, so
   small data is not covered;
2. a description of $`d_x^U`$ for all position sets. Generically it
   is 7, at most lanes $- 1$. Rows with $`d_x^U`$ between 1 and 6 occur with
   probability about $2^{-7.8}$ (an opened level-0 position below 16, §6.3).
   Theorem P1 below is such a description, outside an explicit set of
   position sets. The conditional classification of
   [hall-exceptional §5](../formal/notes/hall-exceptional.md) and its four
   general-position hypotheses are not used.

With the coordinate set $\Sigma$ of Theorem RC0 (992 reserved pads) these
give $2^{-48.6}$ for the level-1 tree
([l1-rank](../formal/notes/l1-rank.md)); the earlier **HEURISTIC** estimate
"about $2^{-51}$" is superseded. The bound below uses a smaller reserve.

**Level-1 rows: positional objects. READ**
(`commitment.rs:204-219`, `:266-304`; `compact_mask.rs:47-50`; checked by
the reviewer and in three models). Row $y$ of a tree is `basis.at` of the
field element with the bits of $y$, the same code for both trees. Write
$K = [0, 16) \cup [20, 256)$ for the 252 nonzero blocks. With
$`c(y) = (X_k(y))_{k < 256}`$, $`b(P) = (X_{8k}(8P))_{k < 256}`$ and
$`a(p) = (X_{l'}(p))_{l' < 8}`$, lane $\lambda$ of level-1 row $y$ is
$`e_0 \otimes e_\lambda \otimes c(y)`$, and the $`e_0`$-combination of the
16 lanes of an opened level-0 row $p$ is
$`e_0 \otimes a(p) \otimes b(p \gg 3)`$. $P = p \gg 3$ is the *octet* of
$p$. The *shell* of a row or octet index is $\{0\}$, $\{1\}$, or
$[2^s, 2^{s+1})$. The normalised subspace polynomial $`W_i(y)`$ depends
only on $y \gg i$ and is 0 or 1 exactly when $y \gg i$ is; hence
$c(0) = b(0)$ and $c(1) = b(1)$ (the aliases of §6.3), and for $P < 64$,
$b(P)$ is a combination of the $c(y)$, $y$ in the shell of $P$, with all
coefficients nonzero (exhaustive, **MODEL**).

For an unopened level-1 row $x$ and opened sets $`Q_0`$, $`Q_1`$ define

```math
n(x) \;=\; \#\{\, p \in Q_0 : p \gg 3 \in \operatorname{shell}(x) \,\}
\quad\text{if } x < 16 \text{ and } \operatorname{shell}(x) \setminus \{x\} \subseteq Q_1 ,
\qquad n(x) = 0 \text{ otherwise,}
```

and let $`k_{\mathrm{pos}}(x)`$ be the dimension of the space of
$`\bar v \in F^8 / F e_1`$ for which
$`\bar v \otimes c(x) + \sum_{q \in Q_1} \bar w_q \otimes c(q) = \sum_{p \in Q_0} t_p\, \bar a(p) \otimes b(p \gg 3)`$
on $K$ has a solution. It depends on the positions and on $`e_1`$ only.

**Theorem P1 (free dimensions of a level-1 row). PAPER, with exhaustive
exact computations**
([level1 §3–7](../formal/notes/level1.md); Theorems A–D of
[l1-rank](../formal/notes/l1-rank.md), re-derived in
[l1-review §2](../formal/notes/l1-review.md)). Recovery stand-in.

- (a) For all positions and challenges,
  $`d_x^U \le 7 - k_{\mathrm{pos}}(x)`$.
- (b) If $`(\mathrm{K}_x)`$ holds, condition A of Theorem K0 holds, and the
  41 challenge block slices are independent on $K$ modulo the 66 positional
  ones (condition $`\mathrm{B}_x`$), then
  $`d_x^U = 7 - k_{\mathrm{pos}}(x)`$. For every position set and row,
  $`\mathrm{B}_x`$ is the non-vanishing of a nonzero polynomial of degree at
  most 255,765 in the challenges.
- (c) Let $`n_P`$ be the number of opened positions in octet $P$, $r$ the
  number of linear relations among the vectors $b(P)$ of the occupied
  octets modulo the opened $c(q)$ on $K$, $`N_m`$ the sum of the $m$ largest
  $`n_P`$ and $`N'_m`$ the same after removing one largest. Outside the
  challenge event $`E_{e_1}`$ (some 7 opened level-0 positions have
  $`a(p)`$ dependent modulo $`e_1`$) and for every position set outside
  $`E_{\mathrm{GP}} = \{N'_{r+2} \ge 8\} \cup \{N_{r+2} \ge 8 \text{ and two occupied octets are below } 32\}`$
  (called $`E_{\mathrm{GP}'}`$ in the notes) and
  $`E_{\mathrm{L1}} = \{\text{at least 11 opened level-1 rows in } [16, 32)\}`$:
  either $c(x)$ lies in the span of the opened $c(q)$ on $K$, and then
  $`k_{\mathrm{pos}}(x) = 7`$; or $`k_{\mathrm{pos}}(x) \le n(x)`$.

So when the conditions of (b) hold for the row, $`E_{e_1}`$ does not occur
and the position set is outside $`E_{\mathrm{GP}} \cup E_{\mathrm{L1}}`$,
an unopened level-1 row has $`d_x^U = 0`$ (and
is class S by Theorem RC1) or $`d_x^U \ge 7 - n(x)`$: a row can lose
dimensions without being class S only if it is below 16, the rest of its
shell is opened, and level-0 positions are opened in the octets of its
shell.

*Proof sketch.* (a), (b): a solution of the system lifts to a combination
of opened rows and final words equal to $`e_0 \otimes v \otimes c(x)`$;
conversely, a relation between the lanes of $x$ and the nc rows is sorted
by lane slice and then by block slice as in the first proof of Theorem K0,
and conditions A and $`\mathrm{B}_x`$ force the challenge rows out of it.
(c) is three steps. *Tensor lemma:* reading the system modulo the opened
$c(q)$, the coefficients form a tensor whose column space has dimension at
most $r + 1$; either every octet in it has $b(P)$ proportional to $c(x)$
modulo the opened rows, or the spans of the $`\bar a(p)`$ of at most
$r + 2$ octets are not independent, which outside $`E_{e_1}`$ needs 8
positions in them. *One and two octets, for all position sets:* writing the
block index as $j + 32\kappa$ splits $c(y)$ and $b(P)$ as tensors, and a
relation between one or two $b(P)$ and at most 29 vectors $c(y)$ on $K$
forces all points below 32; this uses the kernel of one $`\mathbb{F}_2`$-linear
map on the whole domain, an enumeration of 268,959,744 class triples, and
the non-vanishing of all $2 \times 2$ minors of two transition matrices.
*Low region:* for points below 32 the relations on $K$ form a
4-dimensional space (the four missing blocks 16 to 19) which is MDS on the
indices $[16, 32)$, checked on all 1,820 and 69,888 minors; outside
$`E_{\mathrm{L1}}`$ this leaves only the shell relations. $\square$

No general-position assumption on the positions is used: each positional
statement is for all position sets or excludes an explicit event. The
exhaustive computations were run in `pos.c` and repeated by the reviewer
with separately written field and basis code (**MODEL**, logs in
[`../formal/experiments/models/l1/`](../formal/experiments/models/l1)).
The exception is real: with positions 16 to 19 and 24 to 27 opened and
neither of the rows 2, 3 opened, those two rows lose one dimension although
$n = 0$ (**MODEL**).

*Probabilities.* Under the independence assumption on the challenges,
$`\mathrm{B}_x`$ fails for some row with probability below $2^{-94.0}$ and
$`\Pr[E_{e_1}] < 2^{-103.1}`$. If $`Q_0`$ and $`Q_1`$ are uniform and
independent, $`\Pr[E_{\mathrm{L1}}] = 2^{-114.3}`$ and

```math
\Pr[E_{\mathrm{GP}}] \;\le\; 2^{-42.97} .
```

The last bound (**PAPER**, [level1 §7](../formal/notes/level1.md)) comes
from an exact enumeration of the 6,630 occupancy profiles of the octets
and from a count for $r$: when the opened level-1 rows are drawn one at a
time, at most 41 of the remaining rows can create a new relation, so each
draw does so with probability at most $2^{-10.6}$. That count is weak. In
20,000 uniform position sets no relation occurred at all (**MODEL**). A
proof that $r = 0$ outside a low-region event would replace $2^{-42.97}$ by
about $2^{-64.1}$; this is the **OPEN** general-position statement for
three or more octets.

**Theorem FT$'$ (fold-through with a smaller reserve). PAPER**
([level1 §8](../formal/notes/level1.md); Theorem F$'$ and Proposition A$'$
of [l1-match](../formal/notes/l1-match.md), re-derived in
[l1-review §4](../formal/notes/l1-review.md)). Let $T$ be a set of
functionals whose type-0 members are the 646 type-0 rows of $`T_0`$ (as for
$`T_0`$ plus the lanes of a level-1 row; not for a level-0 row, whose lanes
are type 0), and let $`D_1`$ contain the block slices of the type-1 members
of $T$ and of every element of $D$. Then in Theorem FT hypothesis (a)
can be replaced by: $\Sigma$ contains the 662 pads
$`\Sigma_0`$ = all 16 lanes of the words $a < 37$ and lanes
$\{0, 1, 2, 4, 8\}$ of the words $37 \le a < 51$, and

- (a$'$) for every $f$ in the span of the type-0 rows of $`T_0`$: if
  $`e_0[0] f(a, l) + e_0[l] f(a, 0) = 0`$ for the pairs $(l, a)$ readable
  on $`\Sigma_0`$, then it is 0 for all lanes and all words of $U$.

For every position set, (a$'$) holds outside a challenge event $`E'_D`$
with $`\Pr[E'_D] \le 19{,}216 / (2^{128} - 1) < 2^{-113.7}`$ under the
independence assumption. The event does not depend on the row $x$, so
there is no union over rows.

*Proof sketch.* The classes
$`f \mapsto (e_0[0] f(\cdot, l) + e_0[l] f(\cdot, 0))_l`$ of the 646 type-0
rows span a space of dimension at most 603 for all challenge values (43
explicit relations). (a$'$) holds as soon as the 611 equations on
$`\Sigma_0`$ already have rank 603, that is, wherever one 603-minor is
nonzero. That
minor is not identically zero for any set of 37 distinct opened positions:
the opened rows give rank 555 on the 37 full words, and on the 14 further
words four lane functionals, one per level-0 fold, separate 8, 14, 14 and
12 challenge rows, by the distinct-degree argument of Theorem K0. This is a
rank with a proved upper bound, so the direction of semicontinuity is the
safe one. $\square$

The sizes are sharp for this construction: with 13 further words instead
of 14 the rank is 602, and without lane 4 or 8 it is 591 (**MODEL**). The
equality $`\operatorname{rank}(T'|_{\Sigma^\ast}) = \operatorname{rank}_U(T')`$
was confirmed on all 32,256 coordinates of $U$ in 33 of 33 probe rows
(**MODEL**). A more economical $\Sigma$ was listed as needing Conjecture X
below; Theorem FT$'$ gets one without it, by asking injectivity only on the
classes that the view rows produce.

**Lemma M$'$ (matching, smaller reserve). PAPER, numbers by script**
([level1 §8.3](../formal/notes/level1.md)). With $`\Sigma_0`$ reserved, the
graph of Lemma M has 77 pad words and 1,386 spendable pads, and a final
lane is allowed at most 658 reserved pads. The same union bound gives, for
the probability that the deficiency $t'$ is at least $r$ for some
admissible $`K_1`$:

| $r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| bound | $2^{-15.14}$ | $2^{-31.29}$ | $2^{-48.02}$ | $2^{-65.17}$ | $2^{-82.64}$ | $2^{-100.37}$ | $2^{-118.33}$ |

times $1 + 2^{-38}$. A mixed word is dead with probability at most
$1.47 \cdot 10^{-8}$ instead of about $9.3 \cdot 10^{-6}$. The sum was evaluated
by three scripts with the same result, and its leading terms in exact
rationals.

**Theorem RC1$'$. PAPER.** Assume (N), nonzero batching scalars and
$`\lnot E'_D`$. For every unopened level-1 row $x$ and every admissible
$`K_1`$, $`d_x^{\mathrm{gen}} \ge d_x^U - \kappa_0 - t'(\pi, K_1)`$. (Proof
of Theorem RC0 with Theorem FT$'$ in place of Theorem FT and without
Lemma LN.)

**Theorem L1 (level-1 tree). PAPER**
([level1 §9](../formal/notes/level1.md)). For the Recovery stand-in, in
$`D_{\mathrm{int}}`$, with the challenges independent of each other and of
the positions, the two position sets uniform and independent of each
other, and the pad selection independent of positions and challenges:

```math
\Pr[\text{some unopened level-1 row is class B}]
 \;\le\; \underbrace{2^{-80.3}}_{\text{alias and shell rows}}
 + \underbrace{2^{-15.14} \cdot 2^{-42.97}}_{\text{one dead word and } E_{\mathrm{GP}}}
 + \underbrace{2^{-90.5}}_{\text{challenge events, Theorem R}}
 \;\le\; 3.2 \cdot 10^{-18} \;<\; 2^{-58.1} .
```

*Proof.* Outside the challenge events ($`(\mathrm{K}_x)`$ and
$`\mathrm{B}_x`$ for all rows, condition A, $`E_{e_1}`$, $`E'_D`$, (N), a
zero batching scalar; together below $2^{-90.5}$ with the $2^{-99.4}$ of
Theorem R), $`\kappa_0 = 0`$ and a level-1 row can be generically class B
only if $`1 \le d_x^U \le t'`$ (Theorems RC1 and RC1$'$). By Theorem P1,
outside $`E_{\mathrm{GP}} \cup E_{\mathrm{L1}}`$ this needs
$`t' \ge \max(1, 7 - \max_x n(x))`$, and on that event it needs
$t' \ge 1$. Which $`K_1`$ are admissible depends on the row, the positions
and the challenges, but the bound of Lemma M$'$ is for the largest
deficiency over all choices of at most 92 mixed blocks, which is a function
of the pad selection alone; the other quantities are functions of the
positions. Since the pad selection is assumed independent of the positions,
the probabilities multiply:
$`\Pr[t' \ge 7] + \sum_{j=1}^{6} \Pr[\max_x n(x) \ge j]\, \Pr[t' \ge 7 - j]`$
for the first term, with $`\Pr[\max_x n(x) \ge j]`$ equal to
$2^{-7.79}$, $2^{-17.81}$, $2^{-28.68}$, $2^{-40.26}$, $2^{-52.51}$,
$2^{-65.39}$ for $j = 1, \dots, 6$ (exact hypergeometric values, union over
the five shells below 16), and
$`\Pr[t' \ge 1]\,(\Pr[E_{\mathrm{GP}}] + \Pr[E_{\mathrm{L1}}])`$ for the
second. $\square$

The theorem also uses, without a new audit, the inherited results named
under "Review status" above (Theorem R, Lemmas L and CF, the second part
of Theorem RC1, $`(\mathrm{K}_x)`$ and condition A of Theorem K0).

Without the assumption on the law of the positions and without Theorem P1
the same argument stops at one dead word:
$`\Pr[\text{some unopened level-1 row is class B}] \le 2.76 \cdot 10^{-5} = 2^{-15.1}`$
(**PAPER**).

**How to read $2^{-58.1}$.** It is one dead word times the position event
$`E_{\mathrm{GP}}`$. Neither is an observed failure. In the level-1 lab the
pad-rank excess of a row equalled $`d_x^U`$ in all 85,422,432 sampled
(row, pad selection) pairs, including 613 with $`1 \le d_x^U \le 6`$, and
$`d_x^U`$ equalled $`7 - k_{\mathrm{pos}}(x)`$ in all 42,711,216 rows of
652 position sets (**MODEL**). $`E_{\mathrm{GP}}`$ is charged in full
because nothing is proved about the row on it, and most of its bound comes
from the weak count for $r$. With the open general-position statement the
bound would be about $2^{-78.7}$, and then the leading event is an alias
row with 6 opened positions in its octet together with one dead word
(about $2^{-80.5}$); that row exists (positions 8 to 13 opened,
row 1 unopened, $`d_x^U = 1`$; **MODEL**). Getting further needs a
coordinate set without dead words. The number is not a cryptographic bound
and is not of the size of the level-0 bound.

**What is known from below.** Part (a) of Theorem P1 holds always, so
reduced rows are real: outside $`E_{e_1}`$ an unopened row 0 with 5 or 6
opened positions in $[0, 8)$ has $`d_x^U \le 2`$, and such rows occur with
probability about
$2^{-52.6}$ ([l1-alt §8](../formal/notes/l1-alt.md)). The list of
identities in the conditional classification of §6.3 is incomplete as a
statement for all position sets: on $K$ the shells of rows 0, 1, 2 to 3 and
16 to 31 merge, because the zero blocks 16 to 19 are the coordinates that
separate them, and if the 16 level-1 rows 16 to 31 are opened then rows 0
to 3 are class S with no opened level-0 position
([l1-lab §5](../formal/notes/l1-lab.md); **PAPER** and **MODEL**). That
position set lies in $`E_{\mathrm{L1}}`$, so it does not contradict
Theorem P1.

**The two-tier target: $`d_x \ge 2`$ and larger pad regions. PAPER**
([target100](../formal/notes/target100.md); statements and proofs in the
sections cited). The bad event is $`E_2`$ of §4.6: some unopened row is not
class S and has $`d_x \le 1`$. Pad regions of 2,048 words (the code) and
2,560, 3,072, 4,096 words (the constant `PAD_WORDS` changed).

*Not established, first.* The target $`\Pr[E_2] \le 2^{-100}`$: it is
false for the present protocol by Proposition FL. An upper bound better
than $2^{-51.04}$ with an adversarial review, or better than $2^{-59.88}$
at all. Anything for $2^{16}$ message words, in either direction: the
upper bounds and the floor are both derived for $2^{15}$ message words
only. (The two identities behind the floor, that level-1 rows 0 and 1
have the evaluation vectors of level-0 octets 0 and 1, do not involve the
message size; they were rechecked on all 256 coordinates in the final
audit. So there is no reason to expect the floor to vanish there, but its
value was not computed.) Anything on the position
event's part that no statement about relations can remove (two low octets
holding 8 opened positions, probability $2^{-64.10}$): whether rows
actually lose dimensions there is not examined.

*The pad region in the code.* **READ** (`pcs/beep/compact_mask.rs`,
`pcs/beep/mod.rs`). `PAD_WORDS = 2048` is a constant. It is not bound into
the frame, the key digest or the mixer's domain string, so changing it is
a silent protocol change. The layout needs the pad region to end at or
below the block of the first data word, and `Policy::new` raises the
message size to hold data and pads. With the stand-in's 30,100 data words:
2,560 pads fit and leave no zero region; 3,072 or 4,096 pads give
$30{,}100 + 3{,}072 > 2^{15}$, so the policy becomes one with $2^{16}$
message words, twice the rows in both trees and other query counts. The
largest data size at $2^{15}$ words is 30,720, 30,208, 29,696, 28,672 for
2,048, 2,560, 3,072, 4,096 pads. The bounds below for 3,072 and 4,096 pads
are for a $2^{15}$-word layout whose data fills the message up to the last
block (29,569 to 29,696 words, resp. 28,545 to 28,672), so that there is no
zero region; they are not bounds for the stand-in.

*Proposition FL (a floor for the bad event). PAPER, reviewed; uses
Theorems P1 and RC1$'$, Lemma M$'$ and Theorem R.*
$`\Pr[E_2] \ge 2^{-65.70}`$, at each of the four pad sizes in the layouts
named above. For every public datum
and every unopened level-1 row, $`d_x \le 7 - k_{\mathrm{pos}}(x)`$
(part (a) of Theorem P1: the identities are between view rows and lanes
of the row, so no pad selection, scale or pad count can raise the
excess). Level-1 rows 0 and 1 have the evaluation vectors of level-0
octets 0 and 1. If exactly 6 of the 37 opened level-0 positions lie in
such an octet and the row is unopened, then
$`k_{\mathrm{pos}} \ge 6`$ outside $`E_{e_1}`$, and by Theorem P1 the row
has $`d_x^U = 1`$ and is not class S; with no dead word it is class H
with excess exactly 1. The probability of exactly 6 positions in a fixed
octet is $2^{-66.553}$ (exact); with the deductions for the other
conditions and two octets, $2^{-65.70}$. For the larger pad regions the
same follows from the transfer lemma below. **MODEL**: positions 0 to 5
with row 0 unopened, and 8 to 13 with row 1 unopened, give excess 1 and
class H at 2,048 and at 3,072 pads; in the final audit the same was found
on new seeds at all four pad sizes (one run each, model rebuilt from
source).

*Theorem L0+ (level-0 tree). PAPER, one adversarial review*
([t100-lvl0 §3–7](../formal/notes/t100-lvl0.md)). For every position set,
with $`d_x`$ at the actual scales and the actual $`\gamma_0`$, and with
$\rho = 1/(2^{128}-1)$:

```math
\Pr[\text{some unopened level-0 row has } d_x \le 1]
 \;\le\; c\,\rho + (1 + 2^{-37})\Big( p_{14} + \Pr[E_D]\, p_{11} + \sum_{j \ge 1} (p_{14-j} + p_{11-j})\, Q_j \Big)
 \;\le\; 2^{-114.13} ,
```

with $c = 13{,}768$ (two determinant conditions in the challenge points,
of degrees 7,140 and 6,540, and small terms), $`p_t`$ the tail of Lemma M
and $`Q_j = 131{,}035 \binom{1192}{j} \rho^j`$. From 2,560 pads on,
$c = 13{,}528$ and the bound is $2^{-114.27}$, with no use of $`E_D`$. The
proof replaces Theorem R and Lemma L by a graded statement (a scale-free
row space loses $d$ units of rank through the mixer with probability at
most $`\binom{k}{d} \rho^d`$, because the columns of the pad matrix are
independent), brings in the 14 fold-coefficient rows at the actual
$`\gamma_0`$ by a second graded bound over 13 batching scalars in place of
(K0), and shows that a row still gains 12 lanes on $`E_D`$. No leading
term has a union over rows. Outside the challenge conditions every
unopened level-0 row has excess at least
$16 - 1 - t - (\text{graded losses})$, with 4 in place of 1 on $`E_D`$ for
that row. At 2,048 pads the bound needs the inherited bound
$`\Pr[E_D] \le 2^{-99.97}`$; without it the total would be $2^{-89.3}$.
Inherited:
Theorem FT, Lemma M, the row tables and Proposition 4.3 of the (K0) proof.
For 3,072 and 4,096 pads the reviewer found no further use of the pad
count in the proof, but nothing beyond the matching tail was re-derived.

*Theorem B$^\circ$ and Theorems GP7, GP6$'$ (the position event of the
level-1 tree). PAPER with exhaustive exact computations (**MODEL**)*
([target100 §5](../formal/notes/target100.md)). Octets whose vector lies
in the span of the opened level-1 vectors (alias type) are removed before
the relation count $r$ of Theorem P1 is taken; call the result $r^\circ$
and the position event $`E_{\mathrm{GP}}^\circ`$. Theorem P1 holds with it.
A relation between occupied octet vectors and opened level-1 vectors that
is not confined to rows and octets below 256 yields further relations one
level down in the tensor structure of the basis: one more at level 7
(Theorem GP7), two more at level 6 (Theorem GP6$'$). So $\rho$ relations
cost $\rho + 1$, resp. $\rho + 2$, dependent steps in the count over the
random level-1 positions, instead of $\rho$. Relations confined to the
region below 256 are described exactly by the shell structure. With
$`A_\rho`$ the occupancy event of Theorem P1 for $r = \rho$:

```math
\Pr[E_{\mathrm{GP}}^\circ] \le 2^{-51.04} \ \text{(GP7)}, \qquad
\Pr[E_{\mathrm{GP}}^\circ] \le 2^{-59.92} \ \text{(GP6}'\text{)}, \qquad
\Pr[A_0] = 2^{-64.10} .
```

Theorem GP7 was reviewed and found correct. Theorem GP6 as first written
rested on a finite statement that had not been run and is false: the four
level-6 class vectors of the points in $[128, 256)$ lie in one plane, so
four triples among the 1,277 class vectors are dependent (all others are
independent; exhaustive, three computations). Theorem GP6$'$ is the
reviewer's repair: the low region is taken up to 256 instead of 128, and
the level-6 steps are counted on the rows from 64 on, conditionally on the
low rows. It was re-derived by one further reader and has had no
adversarial review. The last term, $`\Pr[A_0]`$, is outside the reach of
any statement about relations.

*Transfer to a larger pad region. PAPER, reviewed*
([t100-mask §2–4](../formal/notes/t100-mask.md)). If the nonzero
coordinates of one layout contain those of another and the rows are the
same functionals, every rank of one row set modulo another can only grow.
For the layouts without zero region this carries (K0),
$`(\mathrm{K}_x)`$, Lemma LN, $`E_D`$, $`E'_D`$ and the lower bound of
Theorem P1 over with the same events and probabilities. Theorems FT and
FT$'$ hold by re-reading their proofs, the reserves of 992 and 662 pads
are unchanged, and at most $108 - \min(B, 28)$ mixed blocks are needed
with $B$ pad blocks. The tails of Lemmas M and M$'$ were recomputed
(three implementations): one dead word of the 662-pad reserve has
probability $2^{-15.14}$, $2^{-20.29}$, $2^{-24.52}$, $2^{-31.21}$ at 2,048,
2,560, 3,072, 4,096 pads. A layout with more pads and a zero region
elsewhere is not covered.

*Composition for the level-1 tree.* Outside the challenge events, a row
that is not class S and has generic excess at most 1 has
$`1 \le d_x^U \le 1 + t'`$. With the pad selection independent of the
positions, and Theorem R for the step to the actual scales:

```math
\Pr[\text{some unopened level-1 row is not S and has } d_x \le 1]
 \;\le\; \Pr[t' \ge 6] + \sum_{j=1}^{5} \Pr[\max_x n(x) \ge j]\,\Pr[t' \ge 6 - j]
 + \Pr[\max_x n(x) \ge 6] + \Pr[E_{\mathrm{GP}}^\circ] + \Pr[E_{\mathrm{L1}}] + 2^{-90.50} .
```

| Term ($\log_2$) | 2,048 | 2,560 | 3,072 | 4,096 | Nature |
| --- | --- | --- | --- | --- | --- |
| dead words with positions in a low shell | $-67.55$ | $-72.79$ | $-77.03$ | $-83.72$ | proof; the only term the pad count moves |
| $`\Pr[\max_x n(x) \ge 6]`$ | $-65.38$ | $-65.38$ | $-65.38$ | $-65.38$ | real (Proposition FL) |
| position event, GP7 | $-51.04$ | $-51.04$ | $-51.04$ | $-51.04$ | proof artefact |
| position event, GP6$'$ | $-59.92$ | $-59.92$ | $-59.92$ | $-59.92$ | proof artefact |
| challenge events and Theorem R | $-90.50$ | $-90.50$ | $-90.50$ | $-90.50$ | proof artefact (union of $`(\mathrm{K}_x)`$ over rows) |
| level-0 tree (Theorem L0+) | $-114.13$ | $-114.27$ | $-114.27$ | $-114.27$ | |
| **both trees, GP7** | $-51.04$ | $-51.04$ | $-51.04$ | $-51.04$ | |
| **both trees, GP6$'$** | $-59.88$ | $-59.88$ | $-59.88$ | $-59.88$ | |
| lower bound | $-65.70$ | $-65.70$ | $-65.70$ | $-65.70$ | |

Every entry is rounded so that it is an upper bound (the last row: a
lower bound). The same composition for class B (one more dead word
everywhere, and the position event multiplied by one dead word) gives
$2^{-66.18}$, $2^{-71.33}$, $2^{-75.57}$, $2^{-82.25}$ with Theorem GP7 and
$2^{-75.02}$, $2^{-80.18}$, $2^{-84.39}$, $2^{-89.77}$ with Theorem GP6$'$.

*Adaptive reserve. PAPER, reviewed; 2,048 pads only*
([t100-dead](../formal/notes/t100-dead.md)). One reserved pad may be
exchanged against a column of 64 pads outside the reserve, unless a whole
shell of level-0 positions is opened (probability $2^{-95.50}$). A dead
word then costs rank only together with one of three further events, and
the tail of one unit of deficiency drops from $2^{-15.14}$ to $2^{-28.90}$.
For class B this gives $2^{-79.94}$ (GP7) and $2^{-88.39}$ (GP6$'$). It does
not enter the two-tier event, where no dead word is needed.

*How to read these numbers.* Under the two-tier criterion the level-1
bound is no longer a product with a dead word: on the position event
nothing is known about the rows, and a row with one free element is
already a failure, so the event is charged in full. That is why the pad
count does not matter. Between the proved $2^{-51.04}$ and the floor
$2^{-65.70}$ lie two things: the open general-position statement, which
would bring the proved bound to about $2^{-63.5}$, and the event
$`A_0`$ ($2^{-64.10}$), on which the positional theorem says nothing and
which would need a sharper theorem or a proof that rows do lose
dimensions there. Below the floor there is nothing to prove for this
protocol. What could remove the floor
is a change that makes the alias rows impossible (never opening the 128
lowest level-0 positions, another evaluation domain, always opening the
16 lowest level-1 rows), none of which was analysed, or keeping the salts
on the level-1 tree (§8.2).

*Cut in consolidation.* Theorem GP6 and Lemmas 5.1, 5.2 of t100-gp as
written, and the hand arithmetic of that note; the level-1 chain of
t100-lvl0 §8 (a reduction without a total, so the challenge events stay
at $2^{-90.50}$); the bracketed "re-derived" figures and the unmixed
reserve of t100-mask §9 (a change of the mixer rule, not reviewed); any
figure for $2^{16}$ message words.

**Relation to $\mathrm{Hall}(\omega)$ of §5.3.** Theorem RC0 does not prove
$\mathrm{Hall}(\omega)$ as defined there. It replaces the bound $`b_{\mathrm{up}}`$,
which counts a fixed list of identities and misses some (the coset and octet
identities of §6.3), by the bound of Lemma CF, and it uses all lanes of the
row instead of one. A proposal to redefine $`b_{\mathrm{up}}`$ by a rank
measured at a specialisation was rejected in review: a measured rank is a
lower bound, and an upper bound is needed.

**Other routes tried. PAPER unless marked.**

- *One good point suffices*
  ([hall-matroid §2](../formal/notes/hall-matroid.md), Theorem A). For fixed
  layout, pad selection and positions, one specialisation of scales and
  challenges at which the extended view has rank at least (rows $-$
  identities) $+ 1$ makes the row class H outside a Schwartz–Zippel event of
  $2^{19.8}/(2^{128} - 1)$, as in L8. Scales may be set to 0 and fold
  challenges to bits at that point. This is valid for the redundant 8-lane
  view of §2.5; for the literal wire view with one omitted level-1 lane a
  boolean point can lose rank (1,098 instead of 1,126 in one **MODEL** run).
- *Boolean fold points*
  ([hall-matroid §3–4](../formal/notes/hall-matroid.md), Theorem B and
  Proposition C). With all fold challenges set to bits the view is block
  triangular over 8 coordinate groups, and the 16 choices of the surviving
  level-0 lane give 16 attempts that are independent in the pad selection.
  No per-attempt failure bound below 1 was proved, so this gives no number.
  It also has a built-in exceptional set: with 4 or more opened level-0
  positions in $\{0, \dots, 7\}$, probability $2^{-41.28}$, boolean points
  lose level-1 row 0, which is hidden at generic folds (**COMPUTED**,
  `logs/r3_spec_boolean_low_positions_seed3700.log`). A route through
  boolean points therefore cannot do better than $2^{-41.28}$ unless the
  point is chosen as a proved function of the positions.
- *Punctured windows* ([hall-matroid §5–6](../formal/notes/hall-matroid.md)).
  Lemma D reduces independence of $n$ evaluation functionals on a window
  with holes to a rank condition on a remainder matrix, and Lemma E gives
  explicit low-weight dependencies, so no MDS-like statement holds
  unconditionally. Theorem FT$'$ above lowers the reserve from 992 to 662
  pads without any such statement. What a $\Sigma$ that adapts to the pad
  selection would need is Conjecture X
  (**OPEN**): outside an explicit small set of position sets, every nonzero
  combination of the 37 row-evaluation vectors has weight at least about 60
  on the 128-pad window of a level-0 lane. Using only prefix windows and
  random matching succeeds with probability only about $e^{-131}$ per attempt
  (**HEURISTIC**, Proposition G), so that combination gives no bound.
- *Evaluation matrices of the novel basis* (**PAPER** and **COMPUTED**,
  `logs/r3_eval_seed1.log`). $`X_j(p) = 0`$ exactly when
  $`p < 2^{\mathrm{msb}(j)}`$; a prefix index set gives a nonsingular matrix
  at distinct points; an aligned window $`k_0 + [0, n)`$ has rank equal to
  the number of points $`\ge 2^{\mathrm{msb}(k_0)}`$, capped at $n$; a stride
  set has rank equal to the number of distinct classes. No rule is known for
  arbitrary index sets.

**Machine-checked in this round. LEAN**
([`GenericRank.lean`](../formal/HinokiZK/GenericRank.lean), namespace
`HinokiZK`; no `sorry`, standard axioms only; build re-run by a reviewer).
The model is an abstract pad matrix
`padMatrix ΦP ΦM π` $`= \Phi_P + \sum_{p:\,\pi(p) = j} X_p \Phi_M`$ with one
scale variable per mixed position, and `genericRank`, the rank over the
fraction field.

- `det_add_smul_columns`, `coeff_det_optionX`, `det_optionX_ne_zero`:
  multilinear expansion of a determinant and extraction of the coefficient
  of a product of distinct scale variables.
- `transversal_minor_ne_zero`, `transversal_le_genericRank`: if the
  scale-free matrix on a partial transversal has a nonzero $k \times k$
  minor, the pad matrix has generic rank at least $k$ (Lemma L, step (ii) of
  Theorem T).
- `card_eval_eq_zero_grid_le`, `card_rank_lt_grid_le`,
  `card_rank_lt_univ_le`, `card_rank_lt_units_le`,
  `card_rank_lt_genericRank_le`, `card_excess_lt_le`,
  `rank_eval_ext_le_of_generic_eq`: the counting core of Theorem R (§5.2).
- `transversal_card_rank_lt_le`: the two combined for the pad matrix.
- `exists_minor_ne_zero`, `le_rank_of_minor_ne_zero`,
  `rank_map_eval_le_genericRank`: rank and minors, specialisation.

Not in Lean: anything about the pad selection, positions or $\beta$;
Theorem FT, Lemmas LN, CF, M and Theorems RC0, RC1, K0; the level-1 results
(Theorems P1, FT$'$, RC1$'$, L1 and Lemma M$'$); everything of the block
on the two-tier target (Proposition FL, Theorems L0+, B$^\circ$, GP7,
GP6$'$, the transfer lemma, the adaptive reserve) and Proposition IND and
Lemma K of §4.6; the equality in
Theorem T (Rado), Theorem C, Proposition F; the union bound over rows; that
the Hinoki view is an instance of `padMatrix` (the fold-coefficient rows are
not of that form when $`\gamma_0 q \ne 0`$).

**Corrections made by the reviews.** Besides those already mentioned
(prefix injectivity, the pair-count figures, the 8-lane view, the rejected
redefinition of $`b_{\mathrm{up}}`$): hypothesis (H1) of hall-specialize was
wrong as stated and unproved, and is replaced by Lemma LN and (K0); the
guess in hall-matroid that a boolean route would end near $2^{-70}$ to
$2^{-80}$ is withdrawn; the class-B probabilities of hall-lab ignored
distinctness of pads within a lane and are corrected in §6.4; the mixer's
modulo bias was unaccounted and now enters as the factor $1 + 2^{-38}$.

**Not covered by anything in this subsection.** The two-tier target; the
level-1 tree at a
cryptographic level; general position for three or more octets; the pair
clause; the independence of the challenges, positions and pad selection
outside the ideal-hash model of §4.6; $2^{16}$ message words and any
layout with a larger pad region other than those named in the last block;
agreement of the row models with the running prover (since tested for the
opening layer of the stand-in, §4.7); any other profile, including
`Policy::new(16,[6,7],18,4,33427,None)` of the crate's own recovery-geometry
test, where $\dim D$, $`\dim D_1`$ and the reserved/spendable split all
change; small data; the derivation of $`D_{\mathrm{int}}`$ itself, in
particular the independence of the packed weights $q$ from the scales, which
is inherited from §2.1 and was not re-read in this round.

### 5.7 Round 3: computed evidence

All of this subsection is **COMPUTED** with round 3 of the harness
(`src/experiment3.rs`, modes `r3-*`; commands and details in the
[harness README](../formal/experiments/rank/README.md), analysis in
[hall-lab](../formal/notes/hall-lab.md)). Round 3 builds the view from
chosen challenges, positions, pad selection and scales, using the crate's
field, basis, layout and code parameters, instead of running the prover. On
3 real proofs the replayed 135 challenges give a plan identical to the one
traced from the crate's `prove` and `verify`
(`logs/r3_validate_seed3001.log`). Everything is for the Recovery stand-in.
Most adversarial configurations are single instances. Summary:
`logs/r3_summary.txt`.

| Run | Log | Result |
| --- | --- | --- |
| Baseline | `r3_baseline_qzero_seed3400.log`, `r3_baseline_qrandom_seed3401.log` | 40 instances with zero weights and 10 with random weights: pad-rank 1126, no leak, $d = 16$ and $7$ on every unopened row, no class S or B |
| Fold challenges set to bits | `r3_spec_boolean_one_level_seed3410.log`, `r3_spec_boolean_all_folds_seed3412.log` | Level-0 folds only: 30 of 30; level-1 folds only: 7 of 7 (stopped by hand at 7 of 30); all folds: 24 of 24. Pad-rank stays 1126 and every unopened row reaches rank at least 1131 with the view, above the identity bound 1127, so each row is certified generically hidden |
| Other specialisations | `r3_spec_gamma_deep_seed3420.log`, `r3_spec_scales_seed3430.log` | Rank 1126 is kept with leading batching scalars 1, DEEP points in the domain, random weights. It is lost with unit batching vectors (1113), all DEEP points equal (1064 to 1070), scales supported on pads only (731), on one final lane, or on a fixed one-word-per-pad rule at boolean folds (858 to 1053) |
| Boolean folds with low positions | `r3_spec_boolean_low_positions_seed3700.log` | With 4, 5 or 6 opened level-0 positions in $\{0..7\}$ the certificate for level-1 rows fails at most boolean points (extended rank 1119 to 1126, below 1127); the rows are hidden at generic folds |
| Transversals without scales | `r3_trans_seed3800.log` | An exchange construction finds a partial transversal of 1126 coordinates (about 664 pads and 462 mixed words) with rank 1126 in 7 of 7 instances, 2 at boolean folds; about 3,100 sampled unopened rows are certified by a one-step extension. Fixed rules (pads only: 731; one final lane: 252; greedy at boolean folds: 1023, 1033) fail |
| Evaluation matrices | `r3_eval_seed1.log` | The rules of §5.6: vanishing rule exhaustive for $p, j < 512$; prefix, window and stride rules 2,000 of 2,000 each |
| Adversarial positions, crate pad selection | `r3_adv_positions_seed3500.log`, `r3_adv_positions_coset_seed3560.log` | 43 configurations: no class B; level-0 rows never below $d = 15$; class S exactly at the low-position events of §6.3 |
| Enumeration of class-S events | `r3_sfamily_rlog5.log`, `r3_sfamily_rlog5_all.log`, `r3_probabilities.txt` | Level-1 rows below 32, level-0 positions below 256, at most 3 opened level-1 rows: 8 minimal events, §6.3 |
| Adversarial pad selections obeying both mixer rules | `r3_adv_pads_seed3600.log`, `r3_adv_pads_cheapest_b_seed3670.log` | 34 configurations. Ranks are unaffected down to 512 pads in use and under maximal collisions; with 384 or 256 pads the clear view itself leaks. Class B with a leak-free clear view in six hand-built designs, §6.4 |

What this evidence does and does not show:

- It confirms on instances that the generic picture is the expected one:
  pad-rank equal to rows minus identities, full excess for every row, and a
  scale-free transversal of full rank. A transversal found by exchange
  certifies its own instance and gives no rule.
- It shows which simplifications a proof cannot use: boolean fold points
  have an exceptional set of probability $2^{-41.28}$, and any fixed rule
  for choosing one word per pad loses rank.
- It does not bound $\beta$. The searches are hand-chosen families plus one
  exhaustive enumeration of a single mechanism; no optimiser over pad
  selections was run.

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
`Policy::new` distinguishes this policy from a generic one.

The transition values have an explanation by counting
([hall-exceptional §8](../formal/notes/hall-exceptional.md)). With
$|K| = 16 + B$ nonzero blocks, the message after 4, 5 and 6 folds has $7|K|$,
$3|K|$ and $|K|$ dimensions modulo the final message, and the view contains
$`n_4, n_5, n_6`$ functionals native to these levels (163, 68, 40 for the
Recovery slack). The rank of the view on the 4-times-folded message is at
most $`r_4`$, where $`r_6 = \min(n_6, |K|)`$,
$`r_5 = \min(n_5 + r_6, 3|K|)`$, $`r_4 = \min(n_4 + r_5, 7|K|)`$
(**PAPER**). If equality holds, the free dimension $`7|K| - r_4`$ is 0, 3, 9,
16 at $B = 22, 23, 24, 25$: all level-1 rows class S; $d = 3$ (the total
freedom); $d = 6$ at $B = 24$ because $`n_6 = |K|`$ there, so the
6-times-folded message is fully determined and each row loses two
combinations instead of one; then $d = 7$. The default slack
($`n_6 = 42`$) gives 1, 6, 7 at $B = 25, 26, 27$ in the same way. Equality
is matched numerically only (**MODEL**, pad and message-space ranks equal,
so no class B there), and the third profile was not checked. These are
capacity effects, the same for every position set.

The Recovery stand-in has 236 occupied blocks and is far from these
boundaries.

### 6.3 Where it fails literally: position clustering

Round 3 replaced the two estimates that stood here by a theory of
position-driven identities
([hall-exceptional](../formal/notes/hall-exceptional.md)) and an enumeration
in the harness (`logs/r3_sfamily_rlog5_all.log`,
`logs/r3_probabilities.txt`). Positions are exactly uniform subsets in
$`D_{\mathrm{int}}`$ (37 of $2^{17}$, 28 of $2^{16}$, independent), so the
probabilities below are exact hypergeometric values; both reviewers
recomputed them.

**One principle. PAPER.** In the coordinates of §5.6, lane $\mu$ of level-0
row $p$ is $`e_\mu \otimes a(p) \otimes b(\lfloor p/8 \rfloor)`$, lane
$\lambda$ of level-1 row $y$ is $`e_0 \otimes e_\lambda \otimes c(y)`$, and a
final word is $`e_0 \otimes e_1 \otimes \delta_k`$, where $a$, $b$, $c$ are
vectors of multilinear monomials in $`\mathbb{F}_2`$-linear functions of the
position. Every position-dependent identity says that a point, or a linear
dependency among points, is shared between level-0 octets, level-1 rows and
final words. The families, each proved as an identity on the whole message
space and each confirmed in a model run (**MODEL**, 19 forced
configurations):

- **Octet.** The final message fixes one combination of the $`e_0`$-folds of
  the 8 rows of every aligned level-0 octet. With 7 of them opened the 8th
  row has $d = 15$; with all 8 opened the view has one more identity.
- **Alias.** Level-1 rows 0 and 1 share their point with level-0 octets 0
  and 1. Each opened level-0 position in $[0, 8)$ or $[8, 16)$ removes one
  dimension from level-1 row 0 or 1; with 7 the row is class S. In the other
  direction, an opened level-1 row 0 or 1 contains the $`e_0`$-fold of every
  level-0 row of its octet, so those 8 rows have $d = 15$. This explains the
  8 level-0 leaves with $d = 15$ observed in §5.4.
- **Shell.** For $c \ge 1$, level-1 rows in $[2^c, 2^{c+1})$ and level-0
  octets in the same range have their points in a common
  $2^c$-dimensional space. Example: level-1 row 3 opened and $n$ opened
  level-0 positions in $[16, 32)$ leave level-1 row 2 with rank $7 - n$.

| Event | Probability |
| --- | --- |
| some opened level-0 position below 16 (level-1 row 0 or 1 loses a dimension) | $4.5 \cdot 10^{-3} = 2^{-7.79}$ |
| level-1 row 0 or 1 opened (8 level-0 rows at $d = 15$) | $8.5 \cdot 10^{-4} = 2^{-10.19}$ |
| 4 or more opened level-0 positions in $[0, 8)$ | $2^{-41.28}$ |
| some level-0 octet with 7 or more opened | $\le 2^{-66.41}$ |
| level-1 row 0 is class S (7 of $[0, 8)$ opened); the same for row 1 | $2^{-80.41}$ each |
| level-1 row 2 or 3 is class S | $2^{-80.12}$ |
| some unopened row is class S by one of these | $2.01 \cdot 10^{-24} = 2^{-78.72}$ |

So "every unopened leaf is hidden" fails with probability at least
$2^{-78.72}$ per Recovery proof (**PAPER**; the earlier figures
$2^{-80.4}$ and $2^{-80.1}$ were two of the terms). These leaves are class
S, because the relations behind them are identities on the message space,
and they are harmless only because the simulator computes class-S leaves.

Three limits of this theory:

- $2^{-78.72}$ is a lower bound for class S. That no *other*
  position-driven identity exists (Theorem E2 of the note) is proved only
  under four hypotheses: nonvanishing of all minors of the shell matrices
  (verified exhaustively for shells 1 to 3, sampled for 4 to 7), general
  position of lane vectors (verified for one octet pair), independence of
  the points of rows and octets from 256 upward, and that the
  challenge-dependent rows add no row-specific relation. All four are
  **OPEN**.
- Proved without these hypotheses (Theorem E1): relative to the opened rows
  of both trees, the final words and all level-1 functionals, every unopened
  level-0 row keeps rank at least 15, for all positions. Lemma LN of §5.6
  extends this to the whole view at $`\gamma_0 = 0`$.
- The theory is about ranks on the message space. That pad-rank equals
  message-space rank for non-identity rows is the absence of class B, which
  is the open problem; in the 16 configurations computed on both spaces the
  row ranks agree (**MODEL**).

### 6.4 Where class B could come from

A relation that arises from positions alone is an identity on the message
space, and a row whose lanes are all fixed by such identities is class S
(**PAPER**, direct from the definitions). Class B needs
a relation that holds on the pad image $G F^{2048}$ but not on $U$, that is,
a coincidence created by the mixer. Position-driven identities are still
relevant to class B: a row that has lost some of its free dimensions to
them leaves the mixer fewer to remove, which is the difficulty with level-1
rows in §5.6. Theorem C (§5.3) describes the only
generic mechanism for a scale-free view: the view pins a set of pads through
data-carrying values, and a row lives on words mixed with those pads.

Round 3 built such events in the harness with pad selections that obey both
mixer rules (**COMPUTED**, `logs/r3_adv_pads_seed3600.log`,
`logs/r3_adv_pads_cheapest_b_seed3670.log`). In each the clear view has no
leak and pad-rank 1126, one or more unopened rows are class B, and with one
block fewer steered the rows are hidden again:

| Design | Class-B rows | $`\log_2`$ of the probability, harness figure |
| --- | --- | --- |
| 31 opened level-0 positions in $[0, 32)$, and 15 occupied blocks draw all pads from pads below 512 | the unopened level-0 row below 32 | $-4151$; corrected $-4180$ |
| 7 opened in $[0, 8)$, and 15 blocks into pad block 0 | the unopened level-0 row below 8 | $-7683$ |
| level-1 row 0 opened, and 15 blocks into pads below 16 | level-0 row 0 | $-13352$ |
| 6 opened in $[0, 8)$, and 31 blocks into pad block 0 | level-1 row 0, 2 level-0 rows | $-15810$ |
| 5 opened in $[0, 8)$, and 47 blocks | level-1 row 0, 3 level-0 rows | $-23952$ |
| 127 blocks into pad block 0 | level-1 row 0, level-0 rows 0 to 7 | $-64789$; corrected about $-86{,}900$ |

The probabilities are **HEURISTIC**. The harness figures
(`logs/r3_probabilities.txt`) let each word draw its pad independently and
ignore that pads within a final lane are distinct. The review computed the
correction for the first and the last design
([hall-review-probability §3.3](../formal/notes/hall-review-probability.md));
the middle four are uncorrected and therefore too large. These are the
cheapest events *found* by hand-designed families, not proved minima. Every
design needs at least 15 whole blocks steered into a small pad set; that
this is necessary is observed, not proved.

So $\beta > 0$, and the known contributions are far below $2^{-128}$. For
non-generic scales Theorem R gives $2^{-99.4}$. What is missing is a proof
that nothing else contributes: §5.6 has it for the level-0 tree, down to
$2^{-114.13}$ on paper in the ideal-hash model, and for the level-1 tree
only down to $2^{-66.18}$ (or $2^{-75.02}$).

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
| $\gamma$ if $`d_x \ge 2`$ for every hidden row (tier 2 of Theorem 2T) | $196{,}543 \cdot 2^{-256} < 2^{-238.4}$ position-free; $2^{-256}$ per query position-bound; salts: $196{,}608 \cdot 2^{-256}$ | hop **LEAN** for one public datum; theorem **PAPER**, conditional on A4, §4.6 |
| Averaged per-query coefficient with a position-bound leaf hash (Corollary G) | $\le 2^{-179.04}$ (Theorem GP7) or $2^{-187.88}$ (Theorem GP6$'$), the $2^{-256}$ included; the corollary also has the additive term $`\Pr[E_1]`$, bounded only by $2^{-66.18}$ or $2^{-75.02}$ | **PAPER**, conditional on A4, no adversarial review, §4.6 |
| $\delta$ at pair rank $\ge 1$ | $(\binom{131035}{2} + \binom{65508}{2}) \cdot 2^{-128} < 2^{-94}$ | arithmetic **LEAN** `delta_pair_rank_one`; pair rank $\ge 1$ **COMPUTED** on the 21 transcripts where it was checked (§5.4) |
| $\delta$ at the sampled pair ranks 16 and 7 | at most (pairs) $\cdot 2^{-896}$ | **COMPUTED** on sampled pairs only |
| $`k_0`$ | $`2^{-k_0} \le 2^{-256}(1 + 2^{-760})`$ with no rank hypothesis (Lemma K, §4.6); rank 16 on every sampled mixer would give 2,048 bits | **PAPER**, reviewed; the rank-16 figure **COMPUTED** on samples |
| $`\varepsilon_{\mathrm{prg}}`$, $`\varepsilon_{\mathrm{fs}}`$ | order $Q/2^{256}$ | **PAPER** |
| Schwartz–Zippel term of L8 | $< 2^{-90.6}$ | arithmetic **LEAN** `sz_union`; applies per certified combinatorial datum |
| Schwartz–Zippel term of Theorem R | $< 2^{-99.4}$ | arithmetic **LEAN** `scale_sz_union`; theorem **PAPER** |
| **Two-tier bad event** (some unopened row not class S with $`d_x \le 1`$), both trees | $\ge 2^{-65.70}$ and $\le 2^{-51.04}$ (Theorem GP7) or $\le 2^{-59.88}$ (Theorem GP6$'$); the same at 2,048, 2,560, 3,072, 4,096 pad words; target $2^{-100}$ **not met** | **PAPER**; ideal-hash model; GP7 one adversarial review, GP6$'$ second reader only; larger pad regions only for the layouts of §5.6 |
| The same event, level-0 tree alone (Theorem L0+) | $\le 2^{-114.13}$; $2^{-114.27}$ from 2,560 pads on | **PAPER**, one adversarial review, §5.6; re-derived by a second reader, §4.7 |
| **Hybrid, stand-in, first tier**: some unopened level-0 row has $`d_x \le 1`$ | $\le 2^{-114.13} + 2^{-217}$ | **PAPER**, §4.7 |
| **Hybrid, pinned circuits, first tier**, 2,048 pads | no bound | **not proved**, §4.7 |
| **Hybrid, pinned circuits, first tier, 3,072 pads**: some unopened level-0 row has $`d_x \le 1`$ | $2^{-113.188}$ (pinned Recovery, 30,916 words); $2^{-113.275}$ (OrchardRecovery); $2^{-113.792}$ (SaplingRecovery); $2^{-114.220}$ (payment, first key); $2^{-112.649}$ (IronwoodJoinSplit with 5 inputs, the worst); $2^{-113.274}$ (payment, second key); $2^{-113.673}$ (key-switch validity); $2^{-114.949}$ (key-switch authorization, Theorem KS); each plus $`\varepsilon_{\mathrm{coll}} \le 2^{-215}`$ | **PAPER**, modulo Proposition IND; re-derived by an adversarial reviewer; `PAD_WORDS` = 3,072 is not the crate's constant; stock prover path, §4.7 |
| The same for $`d_x \le 2`$ | unchanged for the seven Recovery-ladder circuits; $2^{-111.72}$ for key-switch authorization | **PAPER**; the last value computed in the consolidation only, §4.7 |
| **Hybrid, pinned circuits, first tier, 3,072 pads with the changed mixer rule of §10.4** | the same eight values; the same for $`d_x \le 10`$ (seven circuits) and $`d_x \le 8`$ (key-switch authorization) | **PAPER**, one author, recomputed by the reviewer; matching part **LEAN** in abstract form; the rule is not in the code, §4.7 |
| Hybrid, pinned circuits, 3,072 pads, second tier relative to the salted protocol, at $Q = 2^{64}$, $2^{100}$, $2^{128}$, position-free leaf | $2^{16}$ message words: $2^{-172.2}$, $2^{-136.2}$, $2^{-108.2}$; $2^{17}$: $2^{-171.2}$, $2^{-135.2}$, $2^{-107.2}$; $2^{13}$: $2^{-176.8}$, $2^{-140.8}$, $2^{-112.8}$; with the fallback $`n_{\mathrm{fin}} \le 2^{20}`$: $2^{-170.5}$, $2^{-170.1}$, $2^{-171.0}$ at $2^{64}$ | **PAPER**, one author, light review; no A4; leaf hop **LEAN** `HybridReal.hybrid_mixed`; integer brackets of the totals **LEAN** `HybridReal.Numbers`, §4.7 |
| The same, absolute, hash part | $2^{-173.4}$, $2^{-172.4}$, $2^{-177.8}$ at $2^{64}$, plus $`\varepsilon_{\mathrm{int}}`$ | **PAPER**, conditional on A4, §4.7 |
| Hybrid, pinned circuits, leaf terms outside the bad event, per leaf-hash query and constant | $2^{-238.0}$ and $2^{-223.0}$ ($2^{16}$); $2^{-237.0}$ and $2^{-221.0}$ ($2^{17}$); $2^{-243.0}$ and $2^{-231.0}$ ($2^{13}$); both trees salted: $2^{-237.4}$ and $2^{-219.8}$; $2^{-236.4}$ and $2^{-217.8}$; $2^{-242.0}$ and $2^{-229.0}$ | hop **LEAN** for one public datum; arithmetic by exact script, §4.7 |
| Hybrid, stand-in, leaf terms outside the bad event | position-bound: $`(Q_A + 28)\,2^{-240.0} + 2^{-225.0} + (Q_B + 37)\,2^{-256}`$; position-free with its own domain: $`(Q_A + 28)\,2^{-240.0} + 2^{-225.0} + (Q_B + 37)\,2^{-239.0} + 2^{-853.6}`$; both trees salted: $`(Q + 65)\,2^{-238.42} + 2^{-221.83}`$ | hops **LEAN** for one public datum; theorem **PAPER**; arithmetic **LEAN** `HybridNumbers.lean` in part, exact script for the rest, §4.7 |
| Hybrid, stand-in, second tier relative to the salted protocol, at $Q = 2^{64}$, $2^{100}$, $2^{128}$ | $2^{-170.8}$, $2^{-134.8}$, $2^{-106.8}$ | **PAPER**, no A4, §4.7 |
| Hybrid, stand-in, second tier absolute, hash part, at the same $Q$ | $2^{-171.9}$, $2^{-135.9}$, $2^{-107.9}$, plus $`\varepsilon_{\mathrm{int}}`$ | **PAPER**, conditional on A4, §4.7 |
| Level-0 pair collision term $`\delta_0`$ (position-free leaf) | $\le 2^{-853.6}$ | **PAPER**, §4.7 |
| Level-1 position event | $\le 2^{-51.04}$ (GP7), $\le 2^{-59.92}$ (GP6$'$); was $2^{-42.97}$; part outside the reach of relation counts $2^{-64.10}$ | **PAPER** with exhaustive computations (**MODEL**), §5.6 |
| Class-B part of $\beta$, both trees, with these | $\le 2^{-66.18}$ (GP7), $\le 2^{-75.02}$ (GP6$'$); adaptive reserve $2^{-79.94}$, $2^{-88.39}$; at 3,072 pads (layout of §5.6) $2^{-75.57}$, $2^{-84.39}$ | **PAPER**; not a cryptographic bound, §5.6 |
| Class-B part of $\beta$, level-1 tree (Theorem L1) | $\le 3.2 \cdot 10^{-18} < 2^{-58.1}$; $2^{-15.14}$ (one dead word, 662 reserved pads) times $2^{-42.97}$ (position event), plus $2^{-80.3}$ and $2^{-90.5}$ | **PAPER**; independence now derived in the ideal-hash model (§4.6); combining step not adversarially reviewed; superseded by the row above; not a cryptographic bound, §5.6 |
| The same with no assumption on the law of the positions | $\le 2.76 \cdot 10^{-5} = 2^{-15.1}$ | **PAPER**, §5.6 |
| The same if general position for three or more octets were proved | about $2^{-78.7}$ | **OPEN**, §5.6 |
| Class-B part of $\beta$, level-0 tree, without Theorem K0 | $\le 1.56 \cdot 10^{-4} = 2^{-12.65}$ | **PAPER**, audited once, no second adversarial review, §5.6 |
| $`\Pr[\kappa_0 \ne 0]`$, that is, (K0) fails | $< 2^{-111.1}$ and $> 2^{-123.92}$ | **PAPER**, two proofs, one adversarial review; assumes challenges independent of each other and of the positions, §5.6 |
| Class-B part of $\beta$, level-0 tree, with Theorem K0 | $\le 2^{-98.6}$, at matching deficiency $t \ge 15$ | **PAPER**; same audit caveat and same assumption; $`E_D`$ ($2^{-99.9}$) and Theorem R ($2^{-99.4}$) make up 99.98% of it, §5.6 |
| Class-B part of $\beta$, both trees, before the last round | $< 2^{-58.1}$ (sum of the level-0 and level-1 bounds) | **PAPER**; all caveats of the two bounds; superseded, §5.6 |
| Pair clause of $\beta$ | level-1 tree: no bound; Schwartz–Zippel part $2^{-83.68}$ if generic pair ranks are $\ge 1$. Level-0 tree: not needed, §4.7 | **OPEN** for level 1 |
| $\beta$ | no cryptographic bound; sampled class-B rate $\le 0.39\%$ at 95% | **OPEN** / **COMPUTED** |
| Probability that some unopened row is class S | $\ge 2^{-78.72}$ | **PAPER**, §6.3 |
| $`\varepsilon_{\mathrm{int}}`$ | no cryptographic bound for the protocol as it is ($2^{-17.12}$, $2^{-16.87}$ for seven circuits at 3,072 pads, §10); with the changed mixer rule of §10.4, $2^{-112.58}$ or better for the seven large circuits and none for key-switch authorization | **OPEN**; the last figures **PAPER**, about a protocol that is not in the code |

A correction to the consolidated analysis: it quotes $2^{-118.5}$ for
$746 \cdot 2^{-128}$. The exact value is about $2^{-118.46}$, so $2^{-118.5}$
is a rounding and not an upper bound; `Numbers.gamma_per_node` proves
$< 2^{-118.4}$.

None of these figures can be used as $\beta$ in Theorem 1. There is no
bound for the pair clause, so $\beta$ as defined in §2.7 is unbounded; with
a position-bound leaf hash (§8.2) the pair clause is not needed and the
class-B figure for both trees, $2^{-66.18}$ (or $2^{-75.02}$), is what the
arguments of §5.6 give. That figure is not negligible at a cryptographic
level. It is set by the level-1 tree, where it is the product of two
artefacts of the proof (§5.6), and it rests on an open general-position
statement being replaced by a weaker count.

For the two-tier target the situation is different in kind. The bad event
"some unopened row is not class S and has $`d_x \le 1`$" is bounded above
by $2^{-51.04}$ (or $2^{-59.88}$) and below by $2^{-65.70}$. The lower
bound is not an artefact: it is the probability that 6 opened level-0
positions fall in one of the two octets that alias a level-1 row. A first
tier of $2^{-100}$ is therefore not reachable for this event and this
protocol, at any of the pad sizes and layouts examined (for $2^{16}$
message words only the level-0 tree was treated). The level-0 tree alone
is at $2^{-114.13}$ for the stand-in and between $2^{-112.65}$ and
$2^{-114.95}$ for the pinned circuits at 3,072 pads, of the size of the
other Schwartz–Zippel terms of this table.

All of these hold in the ideal-hash model (§4.6), on paper. Except for the
rows marked "pinned circuits", they are for the stand-in profile or, for
the larger pad regions, the layouts named in §5.6, and are not statements
about a pinned production circuit: those have $2^{13}$, $2^{16}$ or
$2^{17}$ message words (§2.1). The rows for the pinned circuits assume
`PAD_WORDS` = 3,072, which is not the crate's constant. The row formulas
were compared with a running prover for the opening layer only (§4.7).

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
   sufficient. The partial proof of §5.6 is specific to one profile: it uses
   $`\dim D_1 \le 108`$ and a split of 992 reserved and 1,056 spendable
   pads (662 and 1,386 for the level-1 tree), and its matching bound is
   vacuous already at 100 blocks in place of 92.
7. For the hash terms to be at the level of salts (tier 2 of Theorem 2T),
   every unopened row that is not class S must have $`d_x \ge 2`$, and
   the leaf hash must include the row position. For the present protocol
   the first fails with probability at least $2^{-65.70}$ (§5.6); the
   second is not implemented. For the hybrid of §4.7 the requirement
   concerns the level-0 rows only, the position is optional, and a
   personalisation for the unsalted leaf that differs from the salted
   leaf's is required.
8. `PAD_WORDS` is a protocol constant that is not bound into the frame,
   the key digest or the mixer's domain: key digests are bit-identical at
   2,048 and 3,072 pads, and a 2,048-pad proof fails under a 3,072-pad
   verifier only through the opening equations (**READ**, executed on a
   scratch build). If it is changed, prover and verifier must change
   together, the pad count or a version byte should enter the frame, and
   the policy for a given data size may change with it (§5.6): a circuit
   whose data size lies within 3,072 words below a power of two doubles
   its message, and a ladder that was refused because its view did not
   fit in 2,048 pads can be accepted.
9. For the hybrid at 3,072 pads the first-tier bounds are per circuit
   layout (§4.7). A circuit whose data size or message size changes needs
   its bound recomputed; inside $2^{16}$ and $2^{17}$ message words with
   at least 84 or 86 mixed blocks the bound stays below $2^{-111.9}$;
   circuits with $2^{18}$ message words are not covered, and neither is
   key-switch authorization above 4,480 pads.
10. If the changed mixer rule of §10.4 is adopted, its analysis covers
    the eight pinned policies and no others. The check that the diff
    adds to `Policy::new` (no more mixed blocks than a lane has
    selectable pads, 1,778) is what the mixer needs to run; the proofs
    need more: the number of level-0 slice vectors (level-0 queries
    plus 2 plus the DEEP points of the first four folds; 63, 64, 80 for
    the pinned profiles) times 16 must be at most the reserve of 1,280
    pads, which holds with no slack for key-switch authorization; the
    matching needs at most 1,792 groups (112 pad words, 8 words for
    each of at most 84 or 86 special blocks, one per other mixed
    block), which fails from about 1,100 mixed blocks on, a size that
    only circuits with $2^{18}$ message words reach;
    and a circuit of the Recovery ladder needs at least 84 mixed
    blocks. The reserve bound and the pad count enter neither the
    frame nor the key digest: a prover and a verifier on different
    sides of the change hold identical keys and disagree on every
    proof (**COMPUTED** on scratch builds).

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
   witness. For the two-tier form this recommendation is a requirement:
   Theorem 2T reaches $2^{-256}$ per query only with a position-bound leaf
   hash, and for the position-free hash its bad event contains a pair
   clause with no bound (§4.6). For the hybrid of §4.7 it is not a
   requirement: the level-0 pair clause is not needed, and the position
   buys 17 bits in the per-query coefficient, a hop that is
   machine-checked as it stands, and robustness for several proofs.
   Whether BLAKE2s parameter-block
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
5. **The hybrid: keep salts on the level-1 tree only (§4.7).** Level 1 is
   the tight tree: no fresh randomness, lanes $- 1$ free dimensions, two
   alias rows, entirely class S for small data (on the key-switch
   authorization circuit every unopened level-1 row is class S at 2,048
   pads, **COMPUTED**). Level 0 holds two thirds of the leaves. The saving
   is 32 bytes per level-0 query: 1,184 of 2,080 bytes for the stand-in,
   1,216 of 2,112 for the seven pinned circuits of the Recovery ladder,
   1,856 of 2,912 for key-switch authorization. The theorem is written
   and reviewed for the stand-in at 2,048 pads and, on paper, for the
   eight pinned circuits at 3,072 pads (§4.7). At 2,048 pads no pinned
   circuit has a first-tier bound. Before the hybrid can be adopted for
   the pinned circuits with the two-tier criterion:
   - `PAD_WORDS` = 3,072 (2,944 is the smallest value supported by two
     computations; neither that nor a candidate of 2,816 was reviewed).
     It costs no proof bytes and no measurable prover time at $2^{16}$
     and $2^{17}$ message words; it changes a protocol constant, 5 proof
     fixtures of this crate and at least 2 of `orchard`, four unit-test
     constants and one boundary test; key digests do not change by
     themselves, which is the reason to put the pad count or a version
     byte into the frame at the same time (§8.1 item 8);
   - an independent re-derivation of Proposition IND for the real
     transcript schedule, on which every first-tier number rests;
   - for key-switch authorization, an examination of the device and
     low-memory prover paths, on which that circuit is proved; until
     then its bound is for the stock path;
   - A4, if an absolute statement is wanted (§10; a prover-side check
     of the rank condition would supply its open part and is the
     recommended route, §10.8 and §10.10: proved on paper in the
     ideal-transcript model, not implemented, and for key-switch
     authorization dependent on 3,072 pads and on a measurement on the
     device; the changed mixer rule of §10.4 would
     supply it on paper for the seven large circuits and is compatible
     with the hybrid, §4.7); the relative statement "the
     hybrid is zero knowledge whenever the salted protocol is" needs only
     the first-tier bound;
   - the implementation: a personalisation of its own for the unsalted
     level-0 leaf (required), the row position in that leaf (optional;
     the diff has it), no level-0 salts on the wire or in the transcript,
     the proof-length check, a frame flag; then regenerated key digests
     and proof fixtures, and a code review. The diff of
     [hybrid §9](../formal/notes/hybrid.md) compiles and passes the copied
     unit tests on a scratch copy and is not applied;
   - tests that pin the layout of every pinned circuit (message size,
     first mixed block, number of mixed blocks) and digest fixtures for
     OrchardRecovery and SaplingRecovery, so that a circuit change that
     moves a bound is noticed; the payment circuit's first key is 184
     words below the next message size.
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
7. **Do not expect a larger pad region to give the two-tier target for
   both trees.** **PAPER**, §5.6. (For the level-0 tree alone, which is
   what the hybrid needs, 3,072 pads are what makes the pinned circuits
   provable, §4.7.) Raising `PAD_WORDS` from 2,048 to 2,560, 3,072 or 4,096
   leaves the proved bound for the bad event at $2^{-51.04}$ (or
   $2^{-59.88}$) and its true probability at $2^{-65.70}$ or more. It
   lowers only the dead-word terms, which bind for the class-B clause
   ($2^{-66.18}$ becomes $2^{-75.57}$ at 3,072 pads, with Theorem GP7) and
   not for $`d_x \ge 2`$. With the stand-in's 30,100 data words, 3,072
   pads force $2^{16}$ message words, a different policy for which the
   level-1 statements of this document do not hold; the costs for the
   pinned circuits are in §8.3;
   2,560 is the largest pad count that keeps the stand-in's geometry, and
   only if the real `data_words` is at most 30,208.
8. **If the two-tier target is wanted for both trees, the alias rows have
   to go.** Not analysed; listed as leads only. The floor of $2^{-65.70}$
   needs 6 opened level-0 positions below 16, and the whole mechanism
   charged at $2^{-65.38}$ needs opened positions below 128. Candidates:
   never open the positions below 128 (soundness must then account for
   128 untested positions of $2^{17}$, and every positional statement has
   to be re-read for the changed position law); evaluate on a coset on
   which the aliases do not exist (changes every positional statement of
   §5.6); always open the 16 lowest level-1 rows. Each
   changes the protocol and the view. Even then the proved bound stays at
   $2^{-51.04}$ until the general-position problem of §9 is solved, and
   the challenge events cap it at $2^{-90.5}$ until a union over level-1
   rows is removed (§9). The alternative is to keep the protocol and state
   the guarantee in graded form (Corollary G, §4.6), which is an average
   over proofs and not a statement outside a bad event.
9. **For the salted protocol itself (A4, §10.8).** Independently of any
   decision on salts: add a prover-side check of the rank condition
   (CV) with a full restart on failure, which removes the unproved term
   $`\varepsilon_{\mathrm{CV}}`$ in the ideal-transcript model (the
   attempt to prove it small reached $2^{-17}$ for seven circuits and
   nothing for the eighth; the changed mixer rule of §10.8 reaches
   $2^{-112.58}$ or better on paper for the seven and still nothing for
   the eighth). §10.10 gives the check, its theorem and its costs: the
   exact check for the seven large circuits at either pad count; for
   key-switch authorization a cheap check that exists only at 3,072
   pads and whose cost on the device is not measured;
   reject Boolean fold challenges at all seven folds; never run the
   protocol interactively; and do not describe the salted protocol as
   proved zero knowledge.

### 8.3 Cost and benefit of removing the salts

- **Benefit.** 65 salts of 32 bytes are 2,080 bytes, between 3.3% and 3.4% of
  the reported 62,894-byte Recovery proof (**LEAN** `Numbers.salt_bytes`,
  `salt_fraction`; proof size from
  [`protocol.md` §9](protocol.md#9-application-circuits-and-reported-performance)).
  Leaf hashing gets shorter inputs; an estimate of about 31% fewer tree-hash
  compressions was derived by counting and not measured. The hybrid of §4.7
  saves 1,184 of these bytes for the stand-in and 1,216 of 2,112 for the
  pinned circuits of the Recovery ladder and 1,856 of 2,912 for key-switch
  authorization (**LEAN** `HybridNumbers.salt_bytes`, `salt_bytes_real`,
  `HybridReal.Numbers.salt_bytes`), with an unchanged number of
  compressions in its position-bound form.
- **Cost of 3,072 pads** (needed by the hybrid for the pinned circuits;
  **COMPUTED** on scratch builds, [r3k-run](../formal/notes/r3k-run.md)).
  Proof bytes: none; pads are committed and never sent, and no pinned
  circuit changes its message size (opening sizes at 2,048 and 3,072 pads
  agree within the spread of the Merkle multiproofs, 24 openings per
  cell). Prover: 1,024 more random field elements; no difference resolved
  at $2^{16}$ and $2^{17}$ message words on a shared machine; at $2^{13}$
  a few milliseconds on 7 to 15, inside the noise. Tests of this crate
  with the constant alone: 198 pass, 11 fail (4 unit-test constants, 1
  boundary test, 6 tests on 5 stored proofs); with those edited and the
  fixtures regenerated, 212 pass. `orchard`, recovery subset: 2 stored
  proofs fail, every pinned key-digest test passes, 7 long tests were not
  finished; other crates were not run.
- **Cost of the changed mixer rule of §10.4**, on top of 3,072 pads
  (**COMPUTED** on scratch builds,
  [rp-impl](../formal/notes/rp-impl.md)). Code: two changed lines in the
  mixer, one in `Policy::new`, one constant with a helper function and
  a compile-time assertion. Proof bytes, prover and
  verifier time, peak memory: no difference from the builds with 2,048
  or 3,072 pads that the measurements resolve (4 to 12 proofs per
  circuit and build on a shared machine, scatter 5% to 25%; no benchmark
  harness); the mask step takes 0.7 to 8.5 ms. Tests of this crate: with
  the 5 proof fixtures regenerated, 212 pass; with fixtures made under
  the old rule, the 6 tests that verify a stored proof fail and nothing
  else. `orchard`, recovery subset: 2 stored proofs and the pinned
  digest of the deterministic device proof must be regenerated; all
  pinned key digests pass unchanged. These are the same 8 files that
  3,072 pads alone change. Capacity: the same accepted data sizes as
  with 3,072 pads up to $2^{17}$ message words; at $2^{18}$ with
  128-word final blocks at most 227,584 data words in place of 259,072,
  and the analysis does not cover that size. Against the crate's 2,048
  pads the largest data size for a given message size is 1,024 words
  smaller, with or without the rule. The two bare-metal builds of the
  continuous integration compile; the device code path made a proof in
  a host build; nothing was run on a device.
- **Cost.** One more unproved hypothesis, A5, on top of A4. With salts, the
  Merkle layer is hiding for any row contents; without them, hiding depends
  on a rank property of the compact mask that no check enforces, that fails
  for some accepted policies, and for which there is sampled evidence and a
  partial proof on paper for one profile: for the class-B clause
  $2^{-114.13}$ for one tree and $2^{-66.18}$ (or $2^{-75.02}$) for the
  other (§5.6). With salts the hash terms are $2^{-256}$ per query; without
  them that level needs two free elements in every hidden row, which the
  level-1 tree misses with probability at least $2^{-65.70}$.
- **Assessment.** Round 3, Theorem K0, Theorem L1 and the last round do not
  change the assessment: A5 is still open. The last round adds a negative
  result: the two-tier target (bad event at most $2^{-100}$, salt-level
  hash terms outside it) cannot be met for both trees by the present
  protocol in the layouts examined, and a larger pad region does not help
  there. The level-1 bound is not
  cryptographic, the
  pair clause has no bound, and every number is in an ideal-hash model. If the goal is a
  proved zero-knowledge statement, the
  current evidence does not justify removing the salts: the saving is 3.3% of
  the proof and the price is an open hypothesis that salts make unnecessary.
  If the goal is a design that is expected to be zero knowledge in practice,
  the sampled ranks for Recovery are consistent with large entropy margins,
  and recommendations 1 to 4 reduce the exposure. The hiding lane of
  recommendation 6 keeps half the saving and removes A5. Keeping the salts
  on the level-1 tree only (recommendation 5, §4.7) keeps 57% of the saving.
  It is the one partly unsalted variant with a two-tier theorem: for the
  stand-in profile the bad event is at most $2^{-114.13}$ and outside it
  the hybrid is as hiding as the salted protocol up to hash terms of the
  size of the salted protocol's own, without A4. For the pinned circuits
  the first tier is not proved at 2,048 pads, so there the hybrid replaces
  an unconditional step by an unproved one, exactly as full removal does,
  only for one tree and with much stronger measured margins. With 3,072
  pads the same two-tier statement holds on paper for all eight pinned
  circuits (first tier $2^{-112.65}$ or better, second tier relative to
  the salted protocol $2^{-171}$ at $2^{64}$ queries), at no cost in
  proof bytes. What then stands between the paper statement and a
  deployed one is listed in recommendation 5: Proposition IND for the
  real schedule, the device prover path for the hardware-wallet circuit,
  the implementation, and A4 for an absolute claim (§10).

## 9. Open problems

0. **The two-tier target.** Not met; in order of leverage
   ([target100 §10](../formal/notes/target100.md)):
   1. **The alias rows.** $`\Pr[E_2] \ge 2^{-65.70}`$ for the present
      protocol (Proposition FL). Needs a protocol change that removes
      them, a hybrid with salts on the level-1 tree, or a graded target
      (recommendations 5 and 8 of §8.2). The hybrid is analysed in §4.7;
      its open items are item 0a below. The others are not analysed.
   2. **The level-1 position event**, $2^{-51.04}$ (GP7) or $2^{-59.92}$
      (GP6$'$). Open: general position for three or more octets (item
      1.2), which would leave $2^{-64.10}$; and a graded form of the
      positional theorem ("$`k_{\mathrm{pos}}(x) \ge 6`$ forces 6 opened
      positions in the shell of $x$, outside an event of probability
      $2^{-100}$"), which is what the two-tier target actually needs and
      for which nothing is proved. A growth of $2\dim + 1$ instead of
      $\dim + 2$ in the level-6 step would give about $2^{-63.5}$.
   3. **A4** (§10), and a position-bound leaf hash (or a bound on pair rank
      $\ge 2$, for which nothing exists).
   4. **The union of $`(\mathrm{K}_x)`$ over the level-1 rows**,
      $2^{-90.5}$. Binding once items 1 and 2 are solved. A reduction
      that would avoid it is sketched in
      [t100-lvl0 §8](../formal/notes/t100-lvl0.md); it has no total and
      needs Theorem FT$'$ for a larger row set.
   5. **The dead-word line**, $2^{-67.55}$ at 2,048 pads and $2^{-77.03}$
      at 3,072. Binding after items 1, 2 and 4. The adaptive reserve is
      proved for the class-B clause at 2,048 pads only; a reserve that is
      never mixed into the data is a lead with a recomputed tail and no
      review, and it changes the mixer rule.
   6. **$2^{16}$ message words**, which is what 3,072 pads mean for the
      stand-in's data size, and the real Recovery `data_words`: treated
      for the level-0 tree (§4.7), not for the level-1 tree.
   7. **Reviews.** Theorem GP6$'$ has no adversarial review; Corollary G
      and the consolidation's own corrections have none at all; Theorem
      L0+ was not re-derived for the larger pad regions; the inherited
      results (item 1.5) were read, not re-proved; the fact that the
      layers before the opening do not read the mask was re-read in the
      last round by one author (§4.7); the matching tails are
      floating-point sums.
0a. **The hybrid of §4.7.** In order of leverage
   ([real3072 §10](../formal/notes/real3072.md)):
   1. **Proposition IND for the real transcript schedule.** Every
      first-tier and second-tier number at 3,072 pads is a bound in, or
      modulo, the product experiment. The restatement for the real
      schedule has one author and was read by the reviewer; its
      within-transcript lemma is inherited from the stand-in round. Open:
      an independent re-derivation against the transcript code, and a
      derived bound on the expected number of finalisations (it is
      measured).
   2. **The device and low-memory prover paths.** Not read. The
      key-switch authorization circuit is proved on the device path:
      which seeds the device supplies, and that the low-memory commit
      computes the same rows.
   3. **Implementation and code review**: `PAD_WORDS` = 3,072, the
      unsalted level-0 leaf, the pad count or a version byte in the
      frame, regenerated fixtures.
   4. **A4**, for the absolute form (§10.7). With the changed mixer
      rule of §10.4 it would be proved on paper for the seven large
      circuits and not for key-switch authorization.
   5. **Machine checking** of the first tier: Theorems G and KS and what
      they use (the rank-loss lemmas, the coefficient-row structure, the
      fold-through theorem, the lane lemma, the matching union bound),
      Proposition IND, Lemma KP, Theorem PF, the Fiat–Shamir hop and the
      conversion. The matching tails of the seven large circuits are
      floating-point sums; they have about 50 bits of slack. For the
      changed mixer rule of §10.4 the matching bound is machine-checked
      for an abstract model (`PrivateReserve.lean`); the theorems of
      the hybrid under that rule are not.
   6. **$2^{17}$ message words**: a second full write-up, a separately
      written model of the row tables (the check of the final audit
      reuses the model for $2^{16}$ on two transcripts), and a full
      replay of the prover, as exist for $2^{16}$ and $2^{13}$.
   7. **Pinning the layout**: digest fixtures for OrchardRecovery and
      SaplingRecovery; a test of message size and first mixed block per
      pinned circuit.
   8. **The first tier at 2,048 pads.** No bound for any pinned circuit.
      Five circuits fail by counting, for every pad selection, so no
      sharper tail helps them. For the circuits with 30,916 and 34,525
      data words a sharper count of the union
      ([r3k-cert](../formal/notes/r3k-cert.md), Theorem U) converges,
      conditional on an inherited cap and not reviewed. Not pursued,
      since the pad count is to change.
   9. **A smaller pad count than 3,072**: 2,944 by two computations,
      2,816 by one; neither reviewed.
   10. **Circuits outside the table**: $2^{18}$ message words (3,072 pads
      do not cover them in general, by counting); key-switch
      authorization above 4,480 pads; the direct evaluation form of the
      committed rows as a proved statement.
   11. **Comparison with the prover** beyond the opening layer and
      synthetic claims; several proofs; chosen seeds. Soundness of the
      changed protocol is now covered relative to the salted protocol
      (§11); its open items are in §11.7.
1. **$\beta$ (A5).** No cryptographic bound. In order of leverage
   ([row-condition §10](../formal/notes/row-condition.md)):
   1. **What Theorem K0 leaves open** (§5.6,
      [k0 §10](../formal/notes/k0.md)). (K0) itself is proved for the
      Recovery stand-in outside a challenge event, and the level-0 bound is
      $2^{-98.6}$ with it ($2^{-114.13}$ by Theorem L0+, which no longer
      uses (K0)). The derivation of the independence of the challenges
      from each other and from the opened positions is now written for
      the honest prover of one proof in an ideal-hash model (Proposition
      IND, §4.6); open there: several openings of one commitment, which
      share the two header binding points, several proofs, a prover that
      chooses its seeds. The pre-opening code fact was read since by
      one author (§4.7). Done since for the opening layer of the stand-in: a comparison of the row model with the executing prover (§4.7);
      the same theorem for other profiles (the counts 61, 106 and
      $252 - 28 - 37 \ge 79$ are specific to the stand-in, and the second
      proof does not apply at 3,072 data words); whether the 17 known
      hypersurfaces are the only failures.
   2. **Level-1 rows: general position for three or more octets**
      (§5.6, [level1 §13](../formal/notes/level1.md)). The level-1 bound
      for class B is $2^{-58.1}$ (Theorem L1), and $2^{-66.18}$ or
      $2^{-75.02}$ with the partial substitutes GP7 and GP6$'$. Open: that the vectors $b(P)$ of the
      occupied level-0 octets are independent modulo the opened level-1
      vectors $c(q)$ on the nonzero blocks, outside an explicit low-region
      event. One and two octets are proved for all position sets; the
      tensor argument used for them does not extend as it stands. With
      this statement the same proof gives about $2^{-78.7}$. Also open:
      what happens to a row on the excluded position event, where the
      bound charges the event in full although it contains rows that lose
      only one dimension.
   3. **A coordinate set without dead words.** After item 2 the level-1
      bound would be one dead word ($2^{-15.14}$) times an alias event.
      The reserve is 662 fixed pads (Theorem FT$'$); the construction is
      sharp for a fixed reserve. Unproved leads
      ([l1-match §7](../formal/notes/l1-match.md)): the 14 partly reserved
      words can be any 14 pad words, so they could be moved away from a
      dead word (about 2.5 bits per unit of deficiency); a reserve that
      adapts to the pad selection, which needs independence of evaluation
      functionals of the novel basis on index sets punctured by the pad
      selection (Conjecture X of §5.6) or a positional price; a direct
      proof that a dead word does not cost rank, which is what every
      model run shows. The adaptive reserve is now proved in a weaker
      form that pays a positional price (§5.6: $2^{-28.90}$ in place of
      $2^{-15.14}$, 2,048 pads); Conjecture X itself is still open. A
      larger pad region lowers the dead-word probability ($2^{-24.52}$ at
      3,072 pads) for the layouts of §5.6 only, and does not affect the
      two-tier event.
   4. **The assumptions behind the level-1 bound.** Besides the
      independence of the challenges (item 1), Theorem L1 needs the two
      position sets to be uniform and independent of each other and the
      pad selection to be independent of both. In the protocol the
      level-1 positions are drawn after the level-1 challenges from the
      same transcript. Derived in the ideal-hash model by Proposition IND
      (§4.6), for the honest prover of one proof.
      The step that combines the positional theorem with the matching
      bound has had no adversarial review, and the level-1 results
      inherit $`(\mathrm{K}_x)`$, which has one proof.
   5. **A second, adversarial review** of Lemmas LN, CF, M and Theorem RC0,
      on which the level-0 bound rests with or without Theorem K0
      (the final audit re-derived them once and re-read the final-check
      identity from the source), and a formal statement of
      the $`\gamma_0`$-variant of Theorem R. The degree count and the
      point-collision figure behind $`E_D`$ were re-derived in the last
      round ($2^{-99.97}$); Theorem L0+ needs $`E_D`$ only at 2,048 pads
      and does not need Theorem R for the level-0 tree.
   6. **The pair clause.** Level-1 tree: untouched. Level-0 tree: not
      needed, and proved (§4.7). Not needed with a position-bound leaf
      hash.
   7. **Other profiles and small data.** The argument, Theorem K0
      included, is written for one stand-in policy. $`(\mathrm{K}_x)`$
      fails at 3,072 data words.
   8. **$`D_{\mathrm{int}}`$.** Independence of pad selection, scales,
      positions, challenges and packed weights is derived in the
      ideal-hash model for the honest prover of one proof (Proposition
      IND); the independence of the packed weights from the scales rests
      on the fact that the layers before the opening do not read the
      masked message, which one author has since read in the bodies of
      those layers (§4.7). Outside that model it is an assumption.
2. **$`\varepsilon_{\mathrm{int}}`$ (A4).** Clear-view zero knowledge with
   the compact mask, open with salts as well. §10 reduces it to
   $`\varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$ and proves
   $`\varepsilon_{\mathrm{CV}} \le 2^{-17.12}`$ ($2^{16}$ message
   words) and $2^{-16.87}$ ($2^{17}$) at 3,072 pads, and nothing for
   key-switch authorization; what is open is a bound of $2^{-100}$ for
   every circuit (obstructions in §10.4, list in §10.7). A changed
   mixer rule gives $2^{-112.58}$ or better on paper for the seven
   large circuits (machine-checked in part, in abstract form; not in
   the code) and no bound for key-switch authorization, where the
   missing lemma is false for explicit position sets (§10.4). A
   prover-side check with restart replaces $`\varepsilon_{\mathrm{CV}}`$
   by a residual of at most $2^{-115.77}$ per attempt (zero for the
   exact check) on paper, in the ideal-transcript model; open there:
   the passage to the proof string with discarded attempts, the device
   cost for key-switch authorization, and the implementation (§10.10).
   The harness finds no clear-view leak in
   any sampled honest transcript; with the certificates of §10.4 this is
   evidence for the condition itself, per sampled pad selection and
   position sets, and for nothing beyond the sample.
3. **Minimum pair rank.** Certified $\ge 1$ on 21 transcripts (16 round-1 openings
   of several geometries and 5 pair-rank runs) and measured on sampled pairs. Not needed with a position-bound leaf hash.
4. **The real Recovery `data_words` and the key-switch geometry.** The
   sizes are now established (§2.1): none of the pinned circuits has the
   stand-in's geometry. At the crate's 2,048 pads no proved bound of this
   document applies to them; at 3,072 pads the hybrid's bounds of §4.7
   do. See item 0a.
5. **Lowmem and device prover paths.** Read only for the placement of
   a retry loop (§10.10: the seed counter restarts in every call of
   `prove_with_device`, and the witness values are dropped before a
   check can run); not exercised, and not examined for zero knowledge.
   The key-switch authorization circuit is proved on the device path
   (item 0a.2).
6. **Several proofs.** A sketch exists
   ([synthesis note §5.4](../formal/notes/synthesis.md)): apply L5 to the
   union of all proofs' leaves; the hit term gains a factor $T$ for $T$
   proofs and cross-proof row pairs enter the collision term. It is not
   written out as hybrids. A per-proof tag in the leaf hash removes the
   cross-proof terms.
7. **Formalisation gaps.** The averaging step, the PRG and Fiat–Shamir hops,
   node-hash accounting, the multi-lane form of L10, the equality in
   Theorem T, Theorem C, Proposition F and everything of §5.6 except the
   abstract tools in `GenericRank.lean` (so also Theorem K0 and the
   level-1 results, including their exhaustive computations, and
   everything of the last round: Proposition IND, Lemma K, the reduction
   in Theorem 2T, Theorems L0+, GP7, GP6$'$, Proposition FL; and of §4.7
   everything except the leaf hops for one public datum, the abstract
   composition and the arithmetic) are not machine-checked. Theorem R
   is machine-checked only as a counting statement about abstract
   polynomial matrices; its union bound and its application to Hinoki are
   not. Rado's theorem is cited. The degree fact behind Theorem R is read
   from the code and not asserted by the harness.
8. **Computations explained only in part.** The value $d = 6$ in the
   small-data transitions has a counting explanation whose equality case is
   matched numerically and not proved, and the third profile was not checked
   (§6.2). The 8 level-0 leaves with $d = 15$ are explained by the alias
   identity (§6.3), confirmed in a model, not row by row on that transcript.
9. **The per-node refinement.** Its equality event rests on one paper
   derivation and should be either formalised or left unused.
10. **Reproducibility of the round-3 models.** The C and Python models
   behind the **MODEL** marks (`rk.c`, `rk2.c`, `hall.c`, `exc.c`, `rv.c`,
   `matchbound.py` and their logs) are in a session scratch directory named
   in the notes, not in this repository. The harness logs `r3_*` are in the
   repository. The models and logs behind Theorem K0 are in
   [`../formal/experiments/models/k0/`](../formal/experiments/models/k0)
   (sources and logs, no binaries; the lab's per-run logs are kept as one
   file per experiment). Of these, only the reviewer's `kr.c` was rebuilt
   from that directory and re-run, on seven configurations, in the final
   audit (`audit/`); the other models were not re-run from it. The models
   and logs behind the level-1 results are in
   [`../formal/experiments/models/l1/`](../formal/experiments/models/l1)
   (sources and logs, no binaries). Of these, only the reviewer's
   `exh.c`, `kp.c` and `krv.c`, the two matching scripts and
   `l1numbers.py` were rebuilt from that directory and re-run in the
   final audit (`audit/`, with a third field implementation `third.py`);
   the other models, the lab among them, were not re-run from it. The
   scripts, models and logs of the last round are in
   [`../formal/experiments/models/t100/`](../formal/experiments/models/t100)
   (sources and logs, no binaries). The logs there are those of the
   session runs, and the notes cite the session paths. The final audit of
   that round (`t100/audit/`) recomputed the matching tails for the four
   pad sizes and every composed bound with separately written scripts
   (same values to the printed digits), rebuilt the rank model from source
   and ran three transcripts at each pad size, re-ran the corrected
   exhaustive statement EXH-G3 from source, and ran `lake build`. It did
   not re-run the other exhaustive inputs, the Monte Carlo of the mixer,
   the transcript model or the earlier batteries of rank runs. The
   scripts, models and logs behind §4.7 are in
   [`../formal/experiments/models/hyb/`](../formal/experiments/models/hyb)
   (sources and logs, no binaries, no build directories; its README lists
   what was left out and how to regenerate it), and the harness additions
   that run the real prover on every profile and replay its transcript are
   in [`../formal/experiments/rank/`](../formal/experiments/rank) (round
   4 of its README). In the consolidation of that round the exact script
   `hyb/consolidate/nums.py` was run (every number of §4.7), the diff was
   checked with `git apply --check`, and `lake build` was run after the
   repair of `HybridNumbers.tier1_total` (6703 jobs, no `sorry`, standard
   axioms only). The adversarial reviewer had re-run the matching tail for
   the stand-in and for the pinned Recovery parameters, the arithmetic,
   and separate field code for Lemma KP. The rank batteries, the replay
   of the real prover and the Orchard test runs were not re-run from that
   directory. The final audit of that round (`hyb/audit/`) recomputed,
   with a separately written script, the matching tails $`p_8`$ and $`p_{10}`$ to $`p_{16}`$ (float64
   sums, equal to the certificate to four decimals), the bound of Theorem
   L0+ and every number of §4.7 in exact rationals; rebuilt the harness
   and the C model from the repository and ran one new stand-in
   transcript (seed 4242): $`d_x = 16`$ on all 131,035 unopened level-0
   rows, view rank 1,126, model equal to the harness matrices, and a full
   replay of the real prover with 0 mismatches in $1{,}164 \times 2{,}048$
   view entries and $80 \times 16 \times 2{,}048$ row symbols; and ran
   `lake build` (6703 jobs, 97 axiom lines, all standard). It did not
   re-derive Theorem L0+, Proposition IND or the transfers to other
   profiles, and it ran nothing at $2^{16}$ or $2^{17}$ message words.
   The scripts, models and logs behind the 3,072-pad results of §4.7 are
   in [`../formal/experiments/models/r3k/`](../formal/experiments/models/r3k)
   (sources and logs, no binaries, no build directories, no copies of the
   crate beyond diffs; its README lists what was left out and how to
   regenerate it). To reproduce a run at 3,072 pads: apply
   `r3k/run/pad3072.diff` to a copy of the workspace, apply
   `r3k/run/harness_changes.diff` and add `r3k/run/harness/experiment5.rs`
   to a copy of the rank harness, and build the harness with
   `HINOKI_SRC` pointing at the patched `crates/hinoki/src`. The
   adversarial reviewer of that round recomputed every matching tail at
   3,072 pads with separate code (`r3k/review/match.py`, `ksmatch.py`)
   and the totals in exact rationals (`totals.py`), ran the real prover
   on 13 further forced position sets, recomputed rank and $`d_x`$ on 12
   dumps with separate field code (`rk.c`), and ran `lake build` (6,705
   jobs, 103 axiom lines, all standard). The consolidation re-ran
   `totals.py` (identical), evaluated the event $`d_x \le 2`$
   (`r3k/consolidate/totals_dx2.py`), evaluated the stated form of
   Theorem G at pad counts from 2,048 to 2,944
   (`r3k/consolidate/scan_simple.sh`, one script, not reviewed),
   recomputed the tail of Theorem KS at 2,816 and 2,688 pads in exact
   rationals, and ran `lake build`. It did not re-run the rank batteries,
   the replays, the timings, the test suites at 3,072 pads, the
   certificate of [r3k-cert](../formal/notes/r3k-cert.md) or the
   transcript counts of [r3k-tier2](../formal/notes/r3k-tier2.md).
   A final audit, by a reader who wrote none of the above, read the two
   opening profiles in the callers' code; re-ran the `orchard` tests on a
   copy of the workspace with 3,072 pads to obtain the eight data sizes
   and message sizes; re-derived the composition of Theorem G for the
   pinned Recovery circuit and of Theorem KS line by line and found no
   flaw; recomputed with code of its own every matching tail (floating
   point for the seven large circuits, exact rationals for key-switch
   authorization), every total in exact rationals (identical to three
   decimals; the event $`d_x \le 2`$ for key-switch authorization is
   $2^{-111.73}$, inside the $2^{-111.72}$ stated) and the second-tier
   totals from their stated formula; ran the real prover at 3,072 pads on
   three new transcripts (30,916 data words with a full replay of all
   3,072 pad columns, 0 mismatches in $1{,}438 \times 3{,}072$ entries;
   69,332; 114,581 with 128 columns), with $`d_x = 16`$ on every unopened
   level-0 row and exact ranks recomputed by the reviewer's `rk.c`
   (1,158, 1,462 and 1,816, each in agreement); ran the model check at
   $2^{17}$ described in §4.7; and ran `lake build` (6,705 jobs, 103
   axiom lines, all standard; no `sorry`, `admit`, `native_decide` or
   `axiom` in the sources). It did not re-derive Proposition IND, the
   second-tier hops or the level-5 algebra of Proposition C beyond
   reading them, did not re-run the certificate, the timings or the test
   suites of `hinoki` at 3,072 pads, and its logs are in a scratch
   directory, not in the repository.

## 10. Clear-view zero knowledge of the salted protocol (A4)

This section is about the protocol as the crate runs it, with both trees
salted. It asks whether hypothesis A4 of §2.8 holds at the real geometries
with `PAD_WORDS` = 3,072. The consolidated note is
[clearview](../formal/notes/clearview.md); the attack notes are
`cv-reduce.md`, `cv-layers.md`, `cv-rank.md`, `cv-geoms.md`,
`cv-redteam.md`, and the adversarial review is `cv-review.md`, in the same
directory. Where they differ, `clearview.md` is the corrected version.
A later round tried to prove the rank statement of §10.4 with error
$2^{-100}$ and did not reach it; its consolidated note is
[rankstmt](../formal/notes/rankstmt.md) (attack notes `rs-geoms.md`,
`rs-mixer.md`, `rs-cross.md`, `rs-special.md`, `rs-force.md`, review
`rs-review.md`), and §10.4 to §10.8 state its results. Where it differs
from `clearview.md` on the rank statement, `rankstmt.md` is the
corrected version. A third round took the changed mixer rule of §10.4,
machine-checked what could be machine-checked, implemented the rule on
scratch copies and examined its effect on the rest of the system; its
consolidated note is [rulep](../formal/notes/rulep.md) (line notes
`rp-leanhall.md`, `rp-leanrank.md`, `rp-impl.md`, `rp-hybrid.md`,
`rp-system.md`, `rp-ks13.md`, review `rp-review.md`). Where it differs
from `rankstmt.md` on that rule or on key-switch authorization,
`rulep.md` is the corrected version. A fourth round designed and
proved the prover-side check of §10.8; its consolidated note is
[rankcheck](../formal/notes/rankcheck.md) (line notes `rc-theorem.md`,
`rc-exact.md`, `rc-cheap.md`, `rc-lean.md`, `rc-redteam.md`, review
`rc-review.md`), and §10.10 states its results. It also examined the
crate's 2,048 pads for the first time, and corrects `rulep.md` on the
failing position sets of key-switch authorization.

Model: one proof, honest prover, honest verifier, stock prover path,
statistical distance against a distinguisher that knows the witness, in
the ideal-transcript game $`G_{\mathrm{int}}`$ (every squeezed value and
every work-hash value fresh; seven independent uniform seeds with
idealised streams). The passage to the non-interactive proof in the
programmable random-oracle model uses the hops of §4 and Proposition IND;
it is inherited and was not re-derived in this round.

### 10.1 What was found, and what is not proved

- **A4 is not proved with a cryptographically small error for any pinned
  circuit.** It is reduced to a rank condition on the opening, (CV)
  below. A round whose target was failure probability at most
  $2^{-100}$ for every circuit, with a complete proof, did not reach it
  for any circuit. Under the current rules the failure probability of
  (CV) is proved to be at most $2^{-17.12}$ for the four circuits with
  $2^{16}$ message words and $2^{-16.87}$ for the three with $2^{17}$,
  and is not bounded for key-switch authorization ($2^{13}$).
  **PAPER**, modulo inherited lemmas
- **(CV) does fail on explicit configurations, all of them far below
  $2^{-100}$ for an honest verifier.** The cheapest found: at $2^{13}$
  message words, a fully opened shell of 32 level-1 rows, four low
  level-0 rows and one mixed word whose 16 pads are among the first 64,
  with generic challenges, probability $2^{-405.27}$; at $2^{16}$ and
  $2^{17}$, two Boolean last fold challenges, level-0 rows 0 to 3 and a
  quarter block on the first 64 pads, about $2^{-476}$ and $2^{-479}$
  ($2^{-659}$ to $2^{-675}$ with generic challenges). So the true
  failure probability is not zero. That these are the cheapest is not
  proved. **PAPER**, **MODEL**
- **No leak was found for an honest verifier.** Five independent lines
  and the review computed the condition exactly on several hundred
  transcripts of the real prover and of models of it, with honest and
  with adversarial position sets and pad selections. Apart from the
  forced configurations of the previous item, which exist only in
  models and combine a forced pad selection with forced positions or
  Boolean fold challenges, every pad-free combination of view rows was
  an identity valid for every message, or the public claim.
  **COMPUTED**, **MODEL**; evidence only.
- **The interactive protocol is not zero knowledge against a malicious
  verifier.** A verifier that sends 1 for all seven fold challenges and
  queries level-0 row 0 reads committed data words in the clear: each
  final word is then a single message word, a data word plus a public
  multiple of one pad, and row 0 is the first 16 pads. The code rejects
  only a first fold challenge equal to 0. Reproduced by the reviewer on
  7 instances with 30,916 data words: 5 leak, in agreement with the
  predicted probability 0.72; and by the final audit on 4 more: 4 leak,
  and a control with generic fold challenges does not. This is outside the model of this document
  and is not an attack on the deployed non-interactive proof: an honest
  Fiat–Shamir transcript has seven Boolean fold challenges with
  probability $2^{-890}$. It shows that no proof of A4 can hold for all
  challenge values. **COMPUTED** (lab), **READ**
- **A failure of (CV) would be a leak, not a failed proof.** The proof
  would still verify, and it would reveal at least one $F$-linear
  functional of the committed data beyond the claim. The inner masks of
  the earlier layers give no protection there: given the witness and the
  transcript they are determined up to a set of size $2^{128}$. So the
  failure probability is charged in full. **PAPER**
- For a fixed public datum, (CV) is false for a suitably chosen claim
  vector $q$ (paper argument of the review; constructed and computed
  in a later round on 8 honest public data, **MODEL**, §10.10). For
  the honest prover $q$ is fixed before the opening's
  challenges and is independent of them and of the mixer scales in
  $`G_{\mathrm{int}}`$, so no attack follows. Every statement below is
  "for every $q$, outside a small set of public data", in that order.
- Honest position sets are not in general position with probability
  about $2^{-11.1}$, $2^{-20.9}$, $2^{-22.9}$ for $2^{13}$, $2^{16}$,
  $2^{17}$ message words: a level-0 position below 8 together with
  level-1 position 0 (or 8 to 15 with 1) gives one more relation among
  view elements. In every forced instance the relation is free of the
  data, so this is not a leak. The relations among view elements are now
  classified for every position set (§10.4), and the rank statement is
  formulated relative to them. **PAPER**, **COMPUTED** (lab)
- Outside the model and not analysed: a repeated or stuck random number
  generator (two proofs with the same pads leak), the device and
  low-memory prover paths (read only for where a retry loop can sit,
  §10.10), side channels.

### 10.2 Statement, simulator and reduction

**Clear view.** Everything in a proof other than Merkle digests and
salts: the statement, every prover message of every layer, the opened
rows of both trees, the DEEP and binding evaluations, the fold
coefficients, the final words, every challenge as raw bytes, every nonce,
the mixer seed. The list in transcript order with the emitting call sites
is in [cv-reduce §2](../formal/notes/cv-reduce.md). **READ**

**A4 with error $\varepsilon$.** There is an efficient simulator
$`S_{\mathrm{int}}`$ taking the statement, with access to the mixer stream
only, whose output is within statistical distance $\varepsilon$ of the
clear view of an honest proof in $`G_{\mathrm{int}}`$, for every statement
and witness.

**The opening's linear view.** Write the committed message as
$m = \iota(D) + G r$, with $D$ the committed data (witness words and
inner masks, `data_words` field elements), $r$ the 3,072 pads and $G$
the public pad map of the mixer. For fixed challenges and positions every
field element of the opening is an $F$-linear function of $m$: $n$ =
1,344, 1,438, 1,954 values for $2^{13}$, $2^{16}$, $2^{17}$ message
words, with matrix $V$. The opening proves one public claim
$\langle q, D \rangle = t$; only the 14 fold-coefficient rows of $V$
depend on $q$. **READ**, **COMPUTED** (the harness reproduces every
disclosed value as a functional of $m$)

**Condition (CV)** for a public datum and a claim vector $q$:

```math
V\,\iota(\ker q) \;\subseteq\; V\,G\,(F^{3072}) .
```

Equivalently: every combination of view rows that is free of the pads
sees the data only through a multiple of $q$; equivalently: for two data
vectors with the same claim value the opening views have the same law.
The equivalence of the first and third form and the implication from the
first to the second are **LEAN** (`ClearView.cv_iff_card_fibre_eq`,
`ClearView.CV.row_form`; standard axioms only); the converse of the row
form is **PAPER**.

**Theorem RED. PAPER.** Assume uniform independent seeds (A2), that the
honest prover aborts only on coin events (**READ** for the named checks),
and that no message before the opening depends on the pads, the mixer
seed or the salts (**READ** by three readers). Then for every statement
and witness, in $`G_{\mathrm{int}}`$,

```math
\varepsilon_{\mathrm{int}} \;\le\; \varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}},
\qquad
\varepsilon_{\mathrm{CV}} \;=\; \sup_{q}\ \Pr[\,(\mathrm{CV})\ \text{fails}\,],
```

the probability being over the mixer seed, the field challenges of the
opening (138 for $2^{16}$ message words) and both position sets, and
$`\varepsilon_{\mathrm{pre}}`$ the simulation error of the layers before
the opening. The simulator draws the earlier messages uniformly (§10.3),
computes $(q, t)$ as the verifier does, and runs the honest opening on a
stand-in data vector with claim value $t$ and fresh pads. Two independent
derivations agree; the review re-derived it against the code.

The supremum over $q$ is needed because $q$ is a function of earlier
prover messages, not a coin.

### 10.3 The layers before the opening

**Theorem L. PAPER**, one author's complete reading of the code; the
reviewer did not re-read those files; two other lines read parts. Every
field element or integer sent before the opening (masked Pallas gate and
lookup sumcheck, masked fp64 bit sumcheck, BitZ folds and fingerprints,
masked GKR, masked binary gate sumcheck, masked ring-switch sumcheck,
trace packing) is a clear value plus a committed one-time pad coordinate
that is used as a pad for that message only; products go through a
committed triple and a sacrificed triple. No evaluation of a witness
polynomial and no tensor slice is sent in the clear: every check is
deferred into the one linear claim that the opening proves. Hence, for
uniform masks and for every value of the challenges, the messages before
the opening are jointly uniform on a fixed product set and independent
of the witness, and

```math
\varepsilon_{\mathrm{pre}} \;\le\; n_P \cdot 2^{-260.99},
```

with $`n_P`$ the number of Pallas messages (29, 129, 139 for key-switch
authorization, IronwoodJoinSplit with two inputs and key-switch validity:
below $2^{-253}$; the other five circuits were not measured). On the
executing prover, for these three circuits: every byte of the streams
before the opening is one of the 850, 1,110, 1,376 masked messages or a
nonce, no pad coordinate is used twice, and for two different statements
and witnesses mask values were solved under which the unmodified prover
logic emits the same random target bytes, with proofs that verify under
pinned transcripts. **COMPUTED** on an instrumented scratch copy

A consequence: the committed data $D$ is determined by the witness and
the transcript up to a small set. Hiding of $D$ in the opening rests on
the 3,072 compact pads alone.

### 10.4 The opening: what is proved about (CV)

**Structure. PAPER.** For every public datum the following relations hold
for every message: one per opened level-1 row (the lane the verifier
reconstructs), one per DEEP point of the last fold, one per all-zero
block of final words, and the claim chain, which is the single allowed
combination with data part a multiple of $q$. So the rank of $V G$ is at
most the rank of the non-coefficient rows on the message space plus 13,
and (CV) holds whenever that bound is attained. The view uses 1,158 to
1,816 of the 3,072 pad dimensions (table in §10.5).

**The rank statement. PAPER.** Write nc for the view rows other than the
14 fold coefficients, $M$ for the span of honest messages and $U$ for the
pad and mixed coordinates. For every public datum and every $q$
(**PAPER**, [rs-special §6.2](../formal/notes/rs-special.md)),

```math
\operatorname{rank}(V G) \;\le\; \operatorname{rank}_M(\mathrm{nc}) + 13 \;\le\; \operatorname{rank}_U(\mathrm{nc}) + 13 ,
```

and (CV) holds when the first inequality is an equality. The statement
to prove is: for every fixed $q$, outside a small probability over the
mixer seed, the scales and the challenges,
$`\operatorname{rank}(V G) = \operatorname{rank}_U(\mathrm{nc}) + 13`$.
Three points of form:

- Only this direction holds. Equality implies (CV); the failure of
  equality is not known to imply a failure of (CV).
- The right-hand side is the actual rank, not $n$ minus the relations
  listed under Structure. For position sets not in general position
  (§10.1) there are further relations. They are classified: for every
  position set and every challenge value with no Boolean fold challenge,
  $`\operatorname{rank}_U(\mathrm{nc})`$ is at most an explicit function
  of two small ranks built from the positions, with equality for generic
  challenges at $2^{16}$ and $2^{17}$ message words; every further
  relation is free of the data (Theorem K,
  [rs-special §3](../formal/notes/rs-special.md); equality at $2^{13}$ is
  **OPEN** for general position sets and **COMPUTED** on every set
  tried). No theorem below excludes a position set.
- Each bound is for a fixed $q$ and is uniform in $q$. "Outside the bad
  event (CV) holds for every $q$" is not what is proved: one bad event
  depends on $q$.

**Theorem U. PAPER**, modulo Proposition IND and the lemmas inherited
from [r3k-rederive](../formal/notes/r3k-rederive.md) and
[cv-rank](../formal/notes/cv-rank.md); re-derived by the reviewer of the
round; not machine-checked ([rs-geoms §5](../formal/notes/rs-geoms.md);
obtained independently for $2^{16}$ in
[rs-mixer §3.1](../formal/notes/rs-mixer.md)). Any of the seven circuits
with $2^{16}$ or $2^{17}$ message words, 3,072 pads, the mixer as it is.
For every pair of position sets and every fixed $q$, in the product
experiment,

```math
\Pr[\,(\mathrm{CV})\ \text{fails}\,] \;\le\; 2^{-17.12}\quad(2^{16}),
\qquad 2^{-16.87}\quad(2^{17}).
```

For $2^{17}$ two inherited lemmas were written for $2^{16}$ and were
read for the new parameters with only their parameter-dependent inputs
re-derived. Each number is a union bound over the ways a matching of
the mixer can fail; 99% of it ($2^{-17.132}$, $2^{-16.884}$) is the
event that one of 672 (688) mixed words that the proof must cover has
all 16 pads in a fixed reserve of 973 (982) pads that the proof sets
aside. This is a limit of the proof:
in every forced instance of that event at these sizes the rank was
still correct (**MODEL**). It supersedes Theorem CV-rank of the
earlier round ($2^{-15.57}$, pinned Recovery circuit only).

**Conditional forms. PAPER**, hypotheses **OPEN**. If the positional
distance of the position sets is at least 7, the bound is $2^{-110.48}$,
$2^{-110.59}$, $2^{-111.27}$, $2^{-111.78}$ for the four sizes of
$2^{16}$ and $2^{-109.48}$, $2^{-107.86}$, $2^{-106.71}$ for the three of
$2^{17}$ (Theorem C, [rs-geoms §6](../formal/notes/rs-geoms.md)). The
positional distance is the least number of mixed blocks that can carry a
nonzero combination of the block slices of the opened positions of both
trees. That it is at least 7 for every position set is a statement about
fixed field constants of two different basis towers. It is proved within
each tree for one size, certified by exact computation as at least 8 for
20 of 20 random position sets at each of the seven circuits, and not
proved. Two weaker hypotheses of the same kind were isolated (an
independence statement on all mixed blocks,
[rs-cross §3](../formal/notes/rs-cross.md); an average over positions for
fixed block sets, [rs-mixer §3.3](../formal/notes/rs-mixer.md)); both are
**OPEN**. An exhaustive computation shows that the two towers coincide
only at their bottom, which rules out counterexamples of that one
(tensor) type and proves none of the hypotheses.

**Key-switch authorization ($2^{13}$). OPEN.** Nothing is proved without
hypotheses. One lemma of the chain (the 13 fold-coefficient directions
are independent of the other rows on $U$) has no proof at this geometry:
its proof needs 108 blocks and there are 53. A later round found that
it is false for explicit position sets (20 pairs found by search, each
with a defect of one dimension; exact ranks at random challenge points,
**MODEL**, reproduced by the reviewer; [rp-ks13 §5](../formal/notes/rp-ks13.md)).
Every such pair found in that round has at least 56 of its 58 level-0
positions below 256, which has probability $2^{-278.49}$ for an honest
verifier; a later round found failing pairs outside that family, with
a uniform level-1 set and at least 54 level-0 positions below 64
(probability $2^{-408.86}$; **MODEL**, [rc-cheap §6.3](../formal/notes/rc-cheap.md)).
The failing sets are not classified and the probability that the lemma
fails is not bounded. On the four failing pairs that were computed the
rank statement itself still holds: the loss is in the proof, which
discards terms that carry the missing direction. So the lemma can only
be a hypothesis on the position sets. Under it, the bound is $2^{-12.81}$; under it and
a second hypothesis (no element of the row space is supported on fewer
than 7 mixed words), $2^{-103.21}$ (Theorem 13,
[rs-geoms §8](../formal/notes/rs-geoms.md)). The second hypothesis is
false for some position sets: with level-1 rows 32 to 63 and level-0
rows 0 to 31 opened, (CV) fails with probability at least $2^{-35.21}$
over the mixer seed, for generic challenges (**PAPER**, **MODEL**;
[rs-review §4](../formal/notes/rs-review.md)). So at this size no bound
below $2^{-35.2}$ can hold for every position set, and a proof must use
the joint law of positions and mixer. There is no analogue at $2^{16}$
or $2^{17}$.

**With a changed public rule.** About a protocol that is not in the
code. Source: [rulep](../formal/notes/rulep.md). The rule: `PAD_WORDS`
= 3,072, and for a mixed position of final lane $\lambda$ the mixer
selects among the pads in $[1280, 3072)$ that are not congruent to
$\lambda$ modulo the number of final lanes, in place of those in
$[0, 3072)$. A pad below 1,280 then masks its own message word and
occurs nowhere else; 1,792 pads are selectable, 1,778 in each of the 128
final lanes.

*Theorem.* **PAPER**, modulo Proposition IND and the lemmas inherited
from [r3k-rederive](../formal/notes/r3k-rederive.md); skeleton **LEAN**.
For each of the seven circuits with $2^{16}$ or $2^{17}$ message words,
every pair of position sets and every fixed $q$, in the product
experiment with the pad selection drawn by the changed rule,

```math
\Pr[\,\operatorname{rank}(V G) \ne \operatorname{rank}_U(\mathrm{nc}) + 13\,]
 \;\le\; (c_P + k + 13)\,\rho + (1 + 2^{-36})\,p_{\mathrm{priv}},
```

and (CV) holds on the complement. Here $`c_P`$ is the degree count of
the challenge conditions (the constant of Theorem G, §4.7), $k$ is the
number of view rows minus one (1,437 or 1,953), and
$`p_{\mathrm{priv}} \le 2^{-311}`$ ($2^{16}$) or $2^{-310}$ ($2^{17}$)
bounds the probability that the mixer admits no matching:

| Circuit | Data words | $`c_P + k + 13`$ | Bound on $`\varepsilon_{\mathrm{CV}}`$ |
| --- | --- | --- | --- |
| IronwoodJoinSplit, 2 inputs (pinned Recovery) | 30,916 | 30,219 | $2^{-113.11}$ |
| OrchardRecovery | 34,525 | 28,539 | $2^{-113.19}$ |
| SaplingRecovery | 51,931 | 20,379 | $2^{-113.68}$ |
| Payment, first key | 62,280 | 15,519 | $2^{-114.07}$ |
| IronwoodJoinSplit, 5 inputs | 69,332 | 43,759 | $2^{-112.58}$, by transfer |
| Payment, second key | 100,656 | 29,059 | $2^{-113.17}$, by transfer |
| Key-switch validity | 114,581 | 22,519 | $2^{-113.54}$, by transfer |

The hypotheses are: the changed protocol with the policy of the circuit,
one honest proof, an honest verifier, the stock prover path; Proposition
IND; the row model of the opening and the claim chain; the statement
that, outside the challenge event, a fixed set of coordinates carries
the full rank of the scale-free row space (Theorem F of the notes); the
independence of the 13 fold-coefficient directions (Lemma 5.1) and the
coefficient step (Proposition C), both written for $2^{16}$ and used at
$2^{17}$ by a transfer that nobody re-derived line by line; the degree
counts; and the matching theorem below for the code. The totals were
recomputed in exact rationals by four readers.

*What is machine-checked.* **LEAN**, no `sorry`, standard axioms only;
`lake build` re-run by the reviewer and in the consolidation.
[`PrivateReserve.lean`](../formal/HinokiZK/PrivateReserve.lean): for an
abstract model (112 selectable pad words, mixed blocks, 128 final lanes,
for each lane a uniformly random injection of the blocks into at least
1,778 candidate pads), the fraction of mixers for which some admissible
family of pad words, mixed words and mixed blocks has no matching into
the selectable pads is at most an explicit sum (`theoremP`), which is
at most $2^{-310}$ for up to 896 mixed blocks, $2^{-311}$ for up to 487
and $2^{-319}$ for up to 29 (`theoremP_P80_310`, `_311`, `_319`); the
sum equals its largest term, two mixed words with all 32 coordinates on
one pad, up to $2^{-373}$ ($2^{-400}$ for each of fewer than $2^{27}$
index triples).
[`RuleP.lean`](../formal/HinokiZK/RuleP.lean): a matching together with
the coordinate-set property gives a full-rank transversal, hence at most
a fraction $k \rho$ of the scale vectors lose rank
(`lemma2_transversal`, `matching_card_rank_lt_le`); the inequality
$`\operatorname{rank}(V G) \le \operatorname{rank}_U(\mathrm{nc}) + 13`$,
and that equality implies (CV) (`lemmaU`, `rowCV_imp_CV`); the union
bound that composes these from named hypotheses (`eps_cv_le`); and the
arithmetic of the table (`headline_*`).

*What is not.* No Lean statement mentions Hinoki's encoder, mixer code
or matrices. Three steps between the two files and the crate are
**PAPER**, examined by the reviewer of the round
([rulep §3.2](../formal/notes/rulep.md)): that the patched mixer draws,
for each final lane, a uniform injection into the 1,778 candidates (the
Lean file proves only that every selected pad lies in the candidate
list, and the length of the list); that a mixer outside the bad event
of the first file supplies the matching hypothesis of the second (the
files use different types and no lemma connects them); and the factor
$1 + 2^{-36}$ of the real index sampler. Every algebraic input of the
chain, the hypotheses listed above, is a paper proof of an earlier
round. The matching theorem is stated for 128 final lanes and its sum
is useful only while the number of groups is below the lane capacity:
the certificate for 896 blocks assumes that at most 96 of them carry
single words, and the sum is void if 128 may.

*Key-switch authorization ($2^{13}$): no bound.* The rule removes the
loss through the mixer and the failures described above for that size,
but the missing lemma does not involve the mixer and is false for
explicit position sets (previous paragraph on this circuit). What is
proved (**PAPER**, conditional, one author, read step by step by the
reviewer; [rp-ks13 §4](../formal/notes/rp-ks13.md)): the lemma for a
pair of position sets is equivalent to a public, challenge-free
predicate on $381 \times 424$ word-level matrices; 8 of the 13
directions are independent for every position set; and for every pair
of position sets that satisfies the predicate and every fixed $q$ the
failure probability of (CV) is at most
$16{,}791\,\rho + 2^{-319.9} = 2^{-113.96}$ ($2^{-110.90}$ by the
earlier route). The predicate held on 6,000 of 6,000 uniform position
pairs and on 1,217 of 1,222 structured pairs chosen by the reviewer to
be far more probable than the failing family (**MODEL**), which says
nothing at the level of $2^{-100}$. So

```math
\varepsilon_{\mathrm{CV}} \;\le\; 2^{-113.96} + \Pr_{\text{positions}}[\text{the predicate fails}],
```

and the second term is **OPEN**. A prover that evaluates the
word-level condition at its own transcript and restarts when it fails
does not need that term (§10.10).

*The rule as code.* **COMPUTED** on scratch copies
([rp-impl](../formal/notes/rp-impl.md); diff in
[`../formal/experiments/models/rp/impl/`](../formal/experiments/models/rp/impl),
not applied). The patched selection equals an implementation of the
rule written independently from its specification on 27 layout and seed
cases (1,463,424 positions; pad and scale; no mismatch). The crate's
tests pass after 5 proof fixtures are regenerated; all eight circuits
prove and verify; on 32 transcripts of the patched prover the pad rank
is the same as with the mixer as it is and the only pad-free
combinations of view rows are the structural identities and the claim;
the row model agrees with the patched prover on 11 dumps entry by
entry. The configurations of "Failures found" below that need pads
among the first 512 cannot occur. Soundness and completeness are
unaffected by reading: the opening identity holds for any selection
function, the verifier's check is defined for every committed message
and every seed, and the seed is absorbed before the challenges; the
first 1,280 message words receive weight zero in every opening, which
is harmless because the opened data does not depend on unselected
pads. Soundness was not re-proved. Every proof changes and no frame or
key digest does (§8.1 item 10). The effects on the hybrid are in §4.7,
the costs in §8.3.

*A second rule.* For the pinned Recovery circuit alone, a rule that
redraws the mixer seed until a matching exists gives $2^{-110.50}$
([rs-cross §6](../formal/notes/rs-cross.md)). It is not implemented and
was not examined further.

**Theorem SZ″. PAPER** ([rs-special §6](../formal/notes/rs-special.md);
it replaces Theorem SZ′ of the earlier round and needs no general
position). Fix a pad selection and position sets. If the generic rank of
$V G$ at $q = 0$ equals the generic rank of the nc rows on the message
space plus 13, then for every $q$ the probability over the mixer scales
and the field challenges that (CV) fails is at most $2^{-110.27}$,
$2^{-107.19}$, $2^{-106.18}$ for $2^{13}$, $2^{16}$, $2^{17}$ message
words (Schwartz–Zippel, degree at most 216,676, 1,828,066, 3,678,448).
The hypothesis is certified without error by one exact rank computation
at one point when the rank found there equals the proved upper bound
(for position sets in general position, $n$ minus the relations listed
under Structure), and otherwise at a uniformly random point with error
at most the same Schwartz–Zippel bound. It held on 209 of 209 fresh honest transcripts of the real prover and on
26 more in the final audit of the earlier round, and in the later round
on every one of 4,785 honest-distribution samples of a model whose pad
side agrees with the prover entry by entry (3,200, 1,375, 210 for
$2^{13}$, $2^{16}$, $2^{17}$; pad selection from the ideal law, not
through the hash; one sample, a position set not in general position,
certified at a random point; [rs-force §5](../formal/notes/rs-force.md)).
A sample excludes nothing below about one over its size.

**Failures found. PAPER**, **MODEL**
([rankstmt §6](../formal/notes/rankstmt.md)). A loss of rank through the
mixer needs a set of pads on which the view has more independent
functionals than the set has pads. Three families realise it: low
level-0 rows that put pads in the clear together with a block, or under
Boolean fold challenges part of a block, whose pads are all among them;
at $2^{13}$ the shell family of §10.1; and many whole blocks sharing few
pads (largest term of a union bound: $2^{-7{,}148}$). Their probabilities are in
§10.1. None contradicts a bound above. Under the changed rule the first
two families cannot occur and the third remains: at $2^{13}$ message
words, in every forced run, $j$ mixed words whose coordinates all fall
on $c$ selectable pads lose $\max(0,\, j - 44 - c)$ dimensions (a fit
to 34 forced shapes with $c$ from 2 to 30, not a theorem), for example
52 words on 7 pads, 56 on 11, or 8 whole blocks on 19. The probability
that some $c + 45$ mixed words fall on some $c$ pads, over all $c$, is
at most $2^{-6{,}672}$ (union bound under the ideal law); the most
probable single configuration among those run is at most
$2^{-7{,}019}$. None was found at $2^{16}$ or $2^{17}$ (**MODEL**,
reviewer of the round on the rule and its final audit, which corrected
an earlier figure of $2^{-7{,}262}$ that covered one sub-family only).
These lie inside the event that the matching theorem bounds by
$2^{-310}$.

### 10.5 Status

| Claim | Status | Where |
| --- | --- | --- |
| Reduction $`\varepsilon_{\mathrm{int}} \le \varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$ (Theorem RED) | **PAPER**, two derivations, reviewed; linear core **LEAN** `ClearView` | §10.2 |
| (CV) is equivalent to perfect independence of the opening view from the data given the claim | **LEAN** `ClearView.cv_iff_card_fibre_eq` | §10.2 |
| Layers before the opening: $`\varepsilon_{\mathrm{pre}} \le n_P \cdot 2^{-260.99}`$ (Theorem L) | **PAPER**, one complete reading; **COMPUTED** on 3 of 8 circuits | §10.3 |
| $`\varepsilon_{\mathrm{CV}} \le 2^{-100}`$ for every pinned circuit, current rules | **not reached** for any circuit | §10.4, [rankstmt](../formal/notes/rankstmt.md) |
| Four circuits with $2^{16}$ message words: $`\varepsilon_{\mathrm{CV}} \le 2^{-17.12}`$ for every position set and every fixed $q$ (Theorem U) | **PAPER**, modulo Proposition IND and inherited lemmas; reviewed | §10.4 |
| Three circuits with $2^{17}$ message words: $`\varepsilon_{\mathrm{CV}} \le 2^{-16.87}`$ | **PAPER**, the same, with two inherited lemmas transferred from $2^{16}$ and not re-derived line by line | §10.4 |
| Key-switch authorization ($2^{13}$): any bound on $`\varepsilon_{\mathrm{CV}}`$ | **OPEN**; $2^{-12.81}$ under one unproved lemma; no bound below $2^{-35.2}$ can hold for every position set | §10.4 |
| Seven large circuits with $2^{-110.48}$, $2^{-110.59}$, $2^{-111.27}$, $2^{-111.78}$, $2^{-109.48}$, $2^{-107.86}$, $2^{-106.71}$ | **PAPER**, conditional on positional distance $\ge 7$ (**OPEN**; a statement about fixed field constants) | §10.4 |
| Changed public mixer rule, seven large circuits: $2^{-113.11}$ to $2^{-114.07}$ ($2^{16}$), $2^{-112.58}$ to $2^{-113.54}$ ($2^{17}$, by transfer) | **PAPER**, modulo Proposition IND and inherited lemmas, reviewed; skeleton **LEAN** `RuleP.eps_cv_le` (abstract; every fact about Hinoki is a hypothesis); the rule is not in the crate | §10.4 |
| Matching theorem of the changed rule: failure at most $2^{-310}$, $2^{-311}$, $2^{-319}$ | **LEAN** `PrivateReserve.theoremP_P80_310`, `_311`, `_319`, abstract model, ideal law; three steps to the code **PAPER** | §10.4 |
| Changed public mixer rule, key-switch authorization ($2^{13}$) | **no bound**; $2^{-113.96}$ per position set satisfying a public predicate (**PAPER**, conditional); the predicate, and with it the lemma that was missing, fails on explicit position sets (**MODEL**); probability of failure **OPEN** | §10.4 |
| The changed rule as code: selection equal to an independent implementation (27 cases); tests pass after 5 fixtures are regenerated; eight circuits prove and verify; 32 exact kernel tests without a leak; proofs incompatible, key digests identical | **COMPUTED** on scratch copies; a diff, not applied; no device | §10.4 |
| Relations among view elements for every position set (Theorem K): upper bound for every challenge value with no Boolean fold challenge; equality for generic challenges at $2^{16}$, $2^{17}$ | **PAPER** (the equality was read by the reviewer, not re-derived; no bound uses it); **MODEL** on 213 instances; equality at $2^{13}$ **OPEN** | §10.4 |
| Per pad selection and position sets with a rank certificate: $2^{-110.27}$, $2^{-107.19}$, $2^{-106.18}$ for every $q$ (Theorem SZ″) | **PAPER**; certificates **COMPUTED** on 209 and 26 transcripts, **MODEL** on 4,785 samples | §10.4 |
| Explicit failures of (CV) for an honest verifier: probability $2^{-405.27}$ ($2^{13}$, generic challenges), about $2^{-476}$ ($2^{16}$) and $2^{-479}$ ($2^{17}$) (two Boolean fold challenges) | **PAPER**, **MODEL**; minimality not proved | §10.1, §10.4 |
| No data-seeing kernel direction other than the claim on honest transcripts at 3,072 pads | **COMPUTED**: 209 and 26 ($q = 0$, exact kernel), 83 and 12 (synthetic $q$); **MODEL**: about 80 | [clearview §7](../formal/notes/clearview.md) |
| Two-witness experiment on the real prover: 22 claim-equal pairs made byte-identical in every field element by a pad adjustment; 11 controls with no adjustment | **COMPUTED** | [cv-geoms §6](../formal/notes/cv-geoms.md) |
| Final words alone disclose nothing, given a matching and outside $2^{-118.1}$ over the scales (Proposition D) | **PAPER**; matching **COMPUTED** for 320 mixers, no bound over the seed; subsumed by (CV) | [cv-redteam §4](../formal/notes/cv-redteam.md) |
| Interactive protocol against a malicious verifier | **broken** (seven fold challenges equal to 1 and level-0 row 0); outside the model; $2^{-890}$ under Fiat–Shamir | §10.1 |
| A4 at 2,048 pads | reduction and Theorem L unchanged; no bound on $`\varepsilon_{\mathrm{CV}}`$ for any circuit. **COMPUTED** on scratch builds of the repository's constants: the exact check accepts 88 of 88 honest openings at the sizes of the seven large circuits (made by the crate's opening code on random data and random claim vectors, not the circuits' own witnesses; pad rank 1,150 to 1,808 of 2,048) and 30 of 30 at the size of key-switch authorization, which is rank-degenerate there (pad rank 1,274, 12 further data-free relations; the rank equality of §10.4 is false for every transcript). **MODEL**: for that circuit two mixed words on one pad leak, probability $2^{-326.53}$ | §10.6, §10.10 |
| Prover-side check with restart (not in the crate): Theorem REJ, $`\min(R, 1/p)\,(\varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{res}})`$ jointly for the number of attempts and the released view, in $`G_{\mathrm{int}}`$ | **PAPER**, re-derived by the reviewer; abstract core **LEAN** `RankCheck.released_close`, `releasedAt_close`, `released_or_abort_close`, `capped_composed`, `checked_composed`; passage to the proof string **OPEN** | §10.10 |
| Exact check accepts exactly when (CV) holds, for every public datum and every $q$ (Theorem E) | **PAPER**, given the row model; **COMPUTED**: 53 of 53 against an independent checker, 378 honest transcripts accepted, every forced failure rejected; the row model itself is tested, not proved | §10.10 |
| Seven large circuits with the exact check, 2,048 or 3,072 pads, cap 16: $2^{-249.98}$ (30,916), $2^{-249.87}$ (114,581), below $2^{-244.99}$ (the other five, assuming fewer than 4,096 Pallas messages) | **PAPER**, in $`G_{\mathrm{int}}`$; Theorem L inherited; not in the crate; 1.6 to 6.6 s and 38 to 90 MB per proof on a host | §10.10 |
| Key-switch authorization with the cheap check, 3,072 pads, cap 16: below $2^{-111.77}$ | **PAPER**, in $`G_{\mathrm{int}}`$, conditional on the inherited lemmas of [rp-ks13](../formal/notes/rp-ks13.md) and Proposition IND; **MODEL**: no violation on 20,980 + 84 position pairs; pass rate proved only $\ge 2^{-8.05}$; about 675,000 field multiplications and 0.47 MB on a host, never run on the device; impossible at 2,048 pads | §10.10 |

Pad dimensions used by the view at 3,072 pads (**COMPUTED** on every
honest transcript unless marked):

| Circuit | Data words | Message words | View rows | Pad rank | Free of 3,072 |
| --- | --- | --- | --- | --- | --- |
| Key-switch authorization | 3,692 | $2^{13}$ | 1,344 | 1,294 | 1,778 |
| IronwoodJoinSplit, two inputs (pinned Recovery) | 30,916 | $2^{16}$ | 1,438 | 1,158 | 1,914 |
| OrchardRecovery | 34,525 | $2^{16}$ | 1,438 | 1,186 (**MODEL**; **COMPUTED** on 4 transcripts) | 1,886 |
| SaplingRecovery | 51,931 | $2^{16}$ | 1,438 | 1,322 (**MODEL**; **COMPUTED** on 4 transcripts) | 1,750 |
| Payment, first key | 62,280 | $2^{16}$ | 1,438 | 1,403 | 1,669 |
| IronwoodJoinSplit, five inputs | 69,332 | $2^{17}$ | 1,954 | 1,462 | 1,610 |
| Payment, second key | 100,656 | $2^{17}$ | 1,954 | 1,707 (arithmetic; **COMPUTED** on 4 transcripts) | 1,365 |
| Key-switch validity | 114,581 | $2^{17}$ | 1,954 | 1,816 | 1,256 |

With synthetic extra opened rows the condition first fails exactly when
the pad rank reaches 3,072 and not one row earlier, in every family
tried (116, 120, 105, 79 extra level-0 rows for the first, second, fifth
and last circuit). `Policy::new` checks only that the number of wire
elements is at most `PAD_WORDS`, a counting condition that is necessary
and not sufficient. **COMPUTED**, **READ**

### 10.6 Verdict

- **The target of an error of $2^{-100}$ is not reached for any
  circuit.**
- **The seven circuits with $2^{16}$ or $2^{17}$ message words:** A4 is
  proved on paper, modulo Proposition IND and the inherited lemmas of
  §10.4, with error $2^{-17.12}$ ($2^{16}$) or $2^{-16.87}$ ($2^{17}$,
  by transfer) plus $`\varepsilon_{\mathrm{pre}}`$, which is not a
  cryptographic error. With the open positional hypothesis the
  error would be $2^{-106.71}$ to $2^{-111.78}$; with the changed mixer
  rule, $2^{-112.58}$ to $2^{-114.07}$, on paper with the same inherited
  lemmas, with the matching theorem and the skeleton of the proof
  machine-checked in abstract form.
- **Key-switch authorization:** A4 is not proved with any error. A lemma
  of the proof is missing at that geometry, with or without the changed
  rule, and is false for explicit position sets; with the rule there is
  a bound per position set satisfying a public predicate and no bound on
  the probability that the predicate fails.
- **The changed rule is not in the crate.** It exists as a diff that was
  compiled and run on scratch copies and never on a device.
- **The cheapest failures found** are at $2^{-405}$, $2^{-476}$,
  $2^{-479}$. The gap between $2^{-17}$ and these is a gap of proof, as
  far as anything measured shows.
- **Nothing found is a break of the deployed non-interactive protocol.**
  What was found is that its zero knowledge rests on a rank property of
  the compact mask that the code does not check and that is proved only
  at the level above. The measured margin is large, and on every honest
  transcript and honest-distribution sample the measured behaviour is
  benign; the failures of §10.4 were forced in models.
- **At the crate's 2,048 pads:** the reduction and Theorem L hold
  unchanged, and no bound on the failure probability of (CV) is proved
  for any circuit. The round on the prover-side check ran the exact
  check there: every honest opening run at the eight sizes is accepted
  (118, made by the crate's opening code on random data and random
  claim vectors, not the circuits' own witnesses). The view uses 1,150 of the 2,048
  pad dimensions for the pinned Recovery circuit and 1,808 for
  key-switch validity (**COMPUTED**), leaving 898 and 240, against
  1,914 and 1,256 at 3,072 pads. Key-switch authorization is
  rank-degenerate at 2,048 pads (§10.10): the rank statement of §10.4
  is false there for every transcript, none of the results of §10.4
  for that circuit has a counterpart, and a failure of (CV) of
  probability $2^{-326.5}$ that needs no special position set exists
  in the model.
- **With a prover-side check (§10.10; not in the crate):** in
  $`G_{\mathrm{int}}`$ and on paper, the target of $2^{-100}$ is met
  for the seven large circuits at either pad count with the exact
  check, and for key-switch authorization at 3,072 pads with the cheap
  check, conditional on inherited lemmas. It is not met for key-switch
  authorization at 2,048 pads by any check a device could run, and
  the cost of the cheap check on the device is not measured. The
  passage from $`G_{\mathrm{int}}`$ to the proof string for a prover
  that discards attempts is a sketch.

Consequence for the rest of this document: every statement marked
"conditional on A4" stays conditional. Where
$`\varepsilon_{\mathrm{int}}`$ occurs it may be read as
$`\varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{CV}}`$, for which the
only proved values are $2^{-17.12}$ and $2^{-16.87}$, for seven
circuits, at 3,072 pads. The check of §10.10 would change that only
once it is implemented and its hash-model step is written out. The
relative statements of §4.7 do not use A4 and are unaffected.

### 10.7 Open problems, in order of leverage

1. **The rank statement at $2^{-100}$**
   ([rankstmt §7](../formal/notes/rankstmt.md)). For $2^{16}$ and
   $2^{17}$ message words, one of:
   - independence across the two basis towers of the two trees
     (positional distance $\ge 7$, or one of the two weaker forms of
     §10.4), a statement about fixed field constants; two rounds of
     authors and reviewers tried and failed, and the only general tool
     gives about $2^{-9}$ per position where $2^{-85}$ is needed;
   - a reserve that the proof chooses after seeing the mixer; the
     algebra needs only statements that are proved, the failure
     probability needs a union bound that nobody carried out;
   - a public rule change or the prover-side check (§10.8).

   For $2^{13}$: the lemma on the 13 fold-coefficient directions is
   false for explicit position sets, so what is needed is a bound,
   below $2^{-105}$, on the probability that honest positions violate
   it (which needs a classification of the failing sets; only a family
   found by search is known), or a proof that keeps the terms the
   present one discards; and, under the current rules, a treatment of
   the mixer that uses the joint law of positions and mixer seed (the
   changed rule supplies that part).
2. **A second complete reading of the layers before the opening**, and a
   machine check of the chain-of-pads argument.
3. **Inherited statements**: Proposition IND for the real transcript
   schedule, the lemmas of `r3k-rederive.md` used by Theorem U (line by
   line at $2^{17}$ message words), and
   the hash hops from $`G_{\mathrm{int}}`$ to the proof string.
4. **Measurements**: on the real prover OrchardRecovery,
   SaplingRecovery and the second payment key still have four $q = 0$
   certificates each (the later round added 350, 350 and 70 samples of
   a model with ideal-law pad selection); the data side of the row
   models was never compared with the prover; the forced failures of
   §10.4 exist only in models, because the harness cannot force the
   mixer or the fold challenges. A certificate procedure for position
   sets not in general position now exists (Theorem SZ″).
5. **2,048 pads**: nothing of §10.4 was done, and for key-switch
   authorization none of it can be done as stated, because the rank
   equality is false there (§10.10). The changed rule does not
   fit there: a reserve of 1,280 leaves 768 selectable pads, two pinned
   circuits are refused and the matching cannot exist for five more;
   2,944 is the smallest multiple of 128 at which one author's matching
   certificate covers all eight circuits.
6. **For the changed rule**: the three paper steps between the Lean
   files and the code; a re-derivation of the two transferred lemmas at
   $2^{17}$ message words; a second reader for the hybrid's theorems
   under the rule; the admission conditions and the binding of §8.1
   item 10; a run on the device.
7. **For the prover-side check** ([rankcheck §8](../formal/notes/rankcheck.md)),
   in order: the passage from $`G_{\mathrm{int}}`$ to the proof string
   when attempts are hashed and then discarded; the cheap check in
   Rust inside the low-memory prover, measured on the device, with the
   retry loop placed as §10.10 requires; a bound on the pass rate of
   the cheap check better than $2^{-8.05}$; a second derivation or a
   machine check of the inherited lemmas it uses at $2^{13}$ message
   words; the row model as a theorem, and an independent
   implementation of its data side; a bound on the retry rate of the
   exact check at 2,048 pads; a check for key-switch authorization at
   2,048 pads, if that pad count is kept; a review of the matching
   check for the large circuits.

### 10.8 Recommendations

None of these has been applied. Item 1 was implemented and tested on
scratch copies only (§10.10); the others were not tested.

1. **A prover-side check of (CV), with a full restart on failure.**
   Designed, proved on paper in the ideal-transcript model, implemented
   on scratch copies, attacked and reviewed in §10.10; not applied.
   After the round that tried to prove the rank statement this is the
   recommended route to an error of $2^{-100}$ for all eight circuits:
   under the current rules the proved numbers are $2^{-17}$ for seven
   circuits and nothing for the eighth, the ways to improve them are
   open mathematics, and the rule change of item 2 does not cover
   key-switch authorization. The recommended combination
   ([rankcheck §10](../formal/notes/rankcheck.md)):
   - `PAD_WORDS` = 3,072, bound into the frame or key digest (item 6).
     Without it key-switch authorization has no check a device could
     run, and its layout has no slack at 2,048 pads;
   - the mixer as it is. With the check, the changed rule of item 2
     gives nothing that the seed check below does not give, and it is
     a second change to the verifier;
   - for the seven circuits with $2^{16}$ or $2^{17}$ message words:
     the exact check after the proof, a full restart on failure, at
     most 16 attempts, then abort. It needs no rank theory and no
     change to the verifier, and it can be used at 2,048 pads today.
     It costs 1.6 to 3.4 s and 38 to 60 MB of one host core per proof
     at 2,048 pads and 2.7 to 6.6 s and 58 to 90 MB at 3,072 pads;
   - for key-switch authorization: the matching check on the mixer
     seed before the commitment, redrawing the seed alone, and the
     word-level rank check with the nonzero tests after the proof, a
     full restart on failure, at most 16 attempts, then abort. About
     675,000 field multiplications and 0.47 MB on a host. **This part
     is conditional on a measurement on the device**; if it does not
     fit, that circuit has no checked prover;
   - the implementation rules of §10.10: never retry by taking another
     proof-of-work nonce, never keep masks or pads across a retry,
     never release the last attempt at the cap, release nothing of a
     rejected attempt; on the device, keep the loop inside one call so
     that the seed counter continues, and restart before the first pad
     draw; give the check the signature of a verifier-side function of
     the statement and the proof bytes; test it with forced failing
     public data, because honest runs cannot.

   What this gives is a paper theorem in the ideal-transcript model
   with an abstract machine-checked core, and item 5 still applies.
2. **Or, in addition, change the mixer rule** so that mixed positions
   never select the first 1,280 pads, with `PAD_WORDS` = 3,072 (diff in
   [`../formal/experiments/models/rp/impl/`](../formal/experiments/models/rp/impl),
   compiled and run on scratch copies, not applied; the earlier patch
   in `models/rs/mixer/` is malformed and does not apply). On paper
   this gives $2^{-112.58}$ or better for the seven large circuits and
   no bound for key-switch authorization; it is not a substitute for
   item 1 at $2^{13}$ message words. It is the one route found that
   moves the seven circuits from $2^{-17}$ to below $2^{-112}$ without
   new field mathematics, with no change in proof bytes and no
   difference in time that the measurements resolve (§8.3), and its
   combinatorial core is machine-checked for an abstract model. The
   statements of
   this document that count on the pad map were re-examined under it
   (§4.7, §8.3, [rulep §5](../formal/notes/rulep.md)): the hybrid's
   numbers are unchanged, completeness and soundness are unaffected by
   reading, and the statistics of pad reuse get worse by the factor
   $3072/1792$, which the matching theorem accounts for. If it is
   adopted: bind the reserve bound and the pad count into the frame or
   key digest; document or enforce the conditions of §8.1 item 10 and
   refuse $2^{18}$ message words with 128-word final blocks until that
   size is analysed; regenerate the 8 fixture files; run it on the
   device; have the two transferred lemmas re-derived at $2^{17}$
   message words. The rule does not remove the malicious-verifier leak
   of §10.1: the variant with low level-0 rows becomes impossible, a
   variant with low level-1 rows persists (**COMPUTED**, one line of
   the round, not re-run by its reviewer); item 3 is still needed.
3. **Reject Boolean fold challenges at all seven folds**, not only 0 at
   the first. This costs $14 \cdot 2^{-128}$ completeness and removes
   the malicious-verifier family of §10.1. It does not prove (CV).
4. **Never run the protocol interactively**, or with challenges that any
   party other than the prover's own hash can influence.
5. **Do not describe the salted protocol as proved zero knowledge.**
   State A4 as an assumption with the evidence of this section.
6. If `PAD_WORDS` is raised, bind the pad count or a version byte into
   the frame (§8.1 item 8), and extend the $q = 0$ certificates for the
   three circuits that have only four.

### 10.9 Reproducibility

Sources and logs of this round are in
[`../formal/experiments/models/cv/`](../formal/experiments/models/cv)
(no binaries, no build directories, no copies of the crate beyond diffs;
its README lists what was left out). The Lean file is
[`../formal/HinokiZK/ClearView.lean`](../formal/HinokiZK/ClearView.lean).
The consolidation re-ran `consolidate/check.py` (dominant matching terms,
the three Schwartz–Zippel bounds, the constants of Theorem CV-rank, the
position probabilities, all in exact rationals; the row counts and pad
ranks of all eight circuits), counted the reviewer's 209 certificate
lines in its logs, and ran `lake build` (6,707 jobs, standard axioms
only for the three theorems of `ClearView.lean`). It did not re-run any
rank battery, the forcing runs of §10.3, the lab runs or the positional
certificates. A final audit by a reader who wrote none of it
([clearview §14](../formal/notes/clearview.md)) re-derived the view, the
claim chain, the simulator and the reduction against the source,
recounted masks against messages for two gadgets of the earlier layers,
recomputed the matching tails and the bound of Theorem CV-rank with its
own code, ran 26 fresh $q = 0$ kernel tests on the real prover and 4
fresh lab instances of the malicious-verifier leak (`final/`), and ran
`lake build`. It did not re-read the six large files of the earlier
layers or re-derive the inherited lemmas. Every run at 3,072 pads used a
scratch build that differs
from the repository in the constant `PAD_WORDS`.

Sources and logs of the round on the rank statement are in
[`../formal/experiments/models/rs/`](../formal/experiments/models/rs)
(same exclusions; its README lists them): five row models with their own
$GF(2^{128})$ arithmetic, the matching sums, the exact probabilities of
the failure families, and the reviewer's recomputations. Two of the
models were compared with the pad matrix of the executing prover entry
by entry (15 and 3 dumps, no mismatch); the other three were not; the
data side of the models,
the forced pad selections and the forced fold challenges exist only in
the models. The reviewer recomputed every matching tail and exact
constant quoted in §10.4 with its own code and reproduced the failure
families on a scratch copy of one author's model; it did not repeat that
model's validation against the prover and did not re-derive Proposition
IND or the inherited lemmas. The matching tails are floating-point sums
with outward margins, with leading terms in exact rationals. The
consolidation of that round ([rankstmt](../formal/notes/rankstmt.md))
re-ran nothing. Nothing of that round is machine-checked, and at the
end of that round the rule changes of §10.4 existed only as a patch
that was not compiled (the later round described below replaced the
patch, which does not apply, and compiled and ran the first rule on
scratch copies).

A final audit of that round by a reader who wrote none of it
([rankstmt §11](../formal/notes/rankstmt.md), `rs/audit/`) re-derived
Theorem U for 30,916 and for 114,581 data words from the row table
(stage 1, the block stage, the matching and its union bound, the
constants), read the inherited lemmas it uses line by line with the
parameters of both sizes (the scale and coefficient steps, the
independence of the 13 directions) without finding an error,
recomputed with
its own script every bound of §10.4 and §10.5 of this round and the
leading terms in exact rationals, with no difference in the printed
digits, ran 5 fresh $q = 0$ exact kernel tests on the real prover
(30,916, 62,280 and 114,581 data words; no leak, pad rank as in the
table), compared the model used for the forced runs with 2 fresh prover
dumps entry by entry ($2^{16}$ and $2^{17}$; no mismatch), and re-ran 19
forced instances on fresh seeds (words with all pads in the reserve at
$2^{16}$ and $2^{17}$: rank correct; the three failure families with
their controls, among them all four Boolean patterns: as predicted),
and ran `lake build` (6,707 jobs, no `sorry`). It corrected this
document in nine places (list in the note). It did not re-derive
Proposition IND, Theorem RED, Theorem L or the degree bound of Theorem
SZ″, did not check the conditional theorems beyond their numbers, and
did not examine the rule changes beyond their arithmetic.

Sources, diffs and logs of the round on the changed mixer rule are in
[`../formal/experiments/models/rp/`](../formal/experiments/models/rp)
(same exclusions; its README lists them), the Lean files are
[`PrivateReserve.lean`](../formal/HinokiZK/PrivateReserve.lean) and
[`RuleP.lean`](../formal/HinokiZK/RuleP.lean), and the consolidated note
is [rulep](../formal/notes/rulep.md). Its reviewer, who wrote none of
the six line notes, ran `lake build` (6,727 jobs) and re-elaborated the
two new files from source, audited their axioms (standard only) and
read every headline statement; wrote an implementation of the rule from
its specification, with its own hash, and compared it with the patched
mixer (27 cases, no mismatch); re-ran the crate's tests on a patched
copy; recomputed with its own code the matching sum, every bound of the
rule in §10.4 and the first-tier numbers of the hybrid in exact
rationals; reproduced a failing position pair at $2^{13}$ message words
and ran 1,222 structured position pairs; and ran forced pad selections
and 42 honest samples of a model under the rule. It did not re-run the
`orchard` tests, the timings, the 32 kernel tests on the patched
prover, the malicious-verifier runs or the runs at 2,048 pads; it read
the second tier of the hybrid without checking it; and it recompiled
the authors' row models without writing a second one. The consolidation
re-ran `lake build` after adding comments to the two Lean files and
recomputed the bounds, constants and probabilities quoted here with a
script of its own (`rp/consolidate/check.py`); it re-ran no prover,
model or test suite. Every run of that round used scratch copies of the
crate; the rule is not in the repository's sources. Nobody re-derived
Proposition IND, the two lemmas transferred to $2^{17}$ message words,
or soundness, and nothing was run on a device.

A final audit of the round on the changed rule by a reader who wrote
none of it ([rulep §12](../formal/notes/rulep.md), `rp/audit/`) ran
`lake build` (6,727 jobs), re-elaborated the two new Lean files from
source, searched them for `sorry`, `admit`, `native_decide` and `axiom`
(none; the numeric certificates use `decide +kernel`), printed the
axioms of 46 theorems (standard only) and compared each headline
statement with what this document says of it; re-derived the
composition of the theorem of §10.4 for 30,916 and for 69,332 data
words and of the conditional statement for key-switch authorization
(events, constants, the step from the matching to the coordinate set,
the proof of the coordinate-set property), reading the proofs of the
independence of the 13 directions and of the coefficient step without
re-deriving them and without re-deriving the row table; recomputed
with its own script the candidate counts, the layouts, the matching sum
over its full index set and its leading terms, the eight totals, the
constants and the position probabilities (exact rationals except the
full sum; no difference in a printed digit); rebuilt a patched copy of
the repository from the delivered diff and ran this crate's tests (206
pass and the 6 tests that verify a stored proof fail with the
repository's fixtures; 212 pass with the 5 fixtures regenerated by the
round, which the audit did not regenerate itself); ran 4 fresh $q = 0$
exact kernel tests on the patched prover (3,692, 30,916 and 69,332 data
words: pad rank 1,294, 1,158, 1,462, no leak, left kernel equal to the
structural identities and the claim), compared the row model with one
fresh dump of the patched prover entry by entry ($2^{13}$; no
mismatch), and re-ran on fresh seeds, in the model, two configurations
that leak under the mixer as it is ($2^{13}$ and $2^{16}$): they leak
there, cannot be instantiated under the rule, and hold when moved to
the first selectable pads. It ran 13 further forced pad collapses at
$2^{13}$ and corrected the probability quoted for them in §10.4, and
corrected this document in six other places (list in the note). It did
not re-derive Proposition IND, Theorem RED, the row table, or the two
lemmas at $2^{17}$ message words; it did not examine the hybrid's
theorems under the rule beyond their first-tier numbers, did not run
`orchard`, timings or anything on a device, and did not check the
word-level computations for key-switch authorization beyond their
constants and probabilities.

Sources, diffs and logs of the round on the prover-side check are in
[`../formal/experiments/models/rc/`](../formal/experiments/models/rc)
(same exclusions; its README lists them), the Lean file is
[`RankCheck.lean`](../formal/HinokiZK/RankCheck.lean), and the
consolidated note is [rankcheck](../formal/notes/rankcheck.md). Its
reviewer, who wrote none of the five line notes, re-derived the loop
lemma by hand and tested it on 16,000 random cases in exact rationals;
re-ran the toy model of the kept-mask retry; wrote a kernel checker
with its own field arithmetic and compared it with the exact check on
53 instances (accept, pad rank, kernel dimension, leak dimension: all
agree), among them adversarial claim vectors of its own construction,
and checked that the row model reproduces the view of 5 real proofs;
wrote its own word-level check and compared it with the authors' on
20,980 position pairs and, end to end against the row model, on 84;
ran its own Monte Carlo of the seed check ($10^6$ selections);
recomputed the constants; re-ran the cost measurements at three points;
ran `lake build` (6,731 jobs) and printed the axioms (standard only);
and read `check_work` and the device seed derivation. It did not
re-derive the inherited lemmas, Theorem L, or the sufficiency of the
column-subset form under the changed rule, did not re-run the test
suite of the prover that takes the second valid nonce, and did not
review the matching check for the large circuits beyond its constants.
The consolidation applied the reviewer's seven repairs, added three
arithmetic theorems to the Lean file and re-ran `lake build` (6,731
jobs; 56 `#print axioms` lines, standard axioms only); recomputed every
number quoted in §10.10 with a script of its own
(`rc/consolidate/check.py`, exact rationals except the matching sum)
and the loop lemma on 15,000 more cases; recompiled the two C programs
of the cheap check from source and ran them on fresh seeds (300
uniform and 72 structured position pairs, no disagreement between the
check and the exact word-level ranks; the two memory figures; 400,000
pad selections); and read again the five places of the source that the
requirements cite. It did not re-run the exact check, the 53-instance
comparison, the 20,980 pairs or the attack line's batteries. Every run
of the round used scratch copies; nothing was run on a device, and
neither the checks nor the retry loop nor 3,072 pads are in the
repository's sources.

### 10.10 The prover-side rank check

A fourth round designed the check of §10.8 item 1, proved what a prover
that runs it achieves, implemented it on scratch copies, attacked it and
reviewed it. Consolidated note: [rankcheck](../formal/notes/rankcheck.md);
line notes `rc-theorem.md`, `rc-exact.md`, `rc-cheap.md`, `rc-lean.md`,
`rc-redteam.md`; adversarial review `rc-review.md`. Where they differ,
`rankcheck.md` is the corrected version. **Nothing of this subsection is
in the crate**: no check, no retry loop, and `PAD_WORDS` is 2,048 there.

**What is not established.**

- Every bound below is a statement in $`G_{\mathrm{int}}`$, for one
  proof, an honest prover and an honest verifier. The passage to the
  proof string, with attempts that were hashed and then discarded, is a
  sketch on top of the inherited hops for one proof. **OPEN**
- No machine-checked statement is about Hinoki. The Lean file proves
  the rejection-sampling and composition statements for abstract finite
  experiments.
- **At the crate's 2,048 pads there is no check that the hardware
  wallet could run**, and the wallet result needs `PAD_WORDS` = 3,072,
  a constant that the verifier shares. For key-switch authorization the
  aim "no change to the verifier or the proof format" is therefore not
  met.
- Whether the wallet can afford the cheap check is not established. It
  was measured on an x86 host with carry-less multiply, as a C program;
  it was not written in Rust, not integrated and never run on the
  device or an emulator. The repository states no memory budget for the
  device beyond "a few megabytes".
- No proved liveness for the wallet: the proved lower bound on the pass
  rate of the cheap check is $2^{-8.05}$, which says nothing about 16
  attempts. No rejection was measured on uniform positions. Zero
  knowledge does not depend on this; availability does.
- The wallet bound rests on algebra inherited from the round on the
  changed rule ([rp-ks13](../formal/notes/rp-ks13.md): one author, read
  by one reviewer) and on Proposition IND.

**The checked prover.** One attempt is a complete run of the prover
from the first pad draw on, with all seven seeds fresh. When the proof
is complete, the prover evaluates a predicate on public data only
(statement, mixer seed, challenges, positions, claim vector); it is a
function of the statement and the proof string. If the predicate fails,
the attempt is erased and a new attempt starts with all seven seeds
fresh. After 16 failed attempts the prover returns an error and
releases nothing. Three rules are part of the definition
([rankcheck §1](../formal/notes/rankcheck.md)):

- every coin the rejected view depends on is redrawn. A retry that
  keeps the commitment and takes the next valid proof-of-work nonce
  would verify, because the verifier accepts any valid nonce (**READ**,
  `check_work` in `transcript/mod.rs`), and is not covered. Keeping the
  inner masks is not covered either: the claim vector depends on
  masked messages, and in a toy model of the same shape a retry with
  kept masks is at distance $1/128$ from the simulator where a full
  restart is at distance 0 (exhaustive, exact);
- the one partial redraw that is sound is of the mixer seed alone,
  before anything is committed, for a predicate of the seed alone;
- nothing of a rejected attempt is released, and the last attempt is
  not released at the cap.

**Theorem REJ. PAPER**, re-derived by the reviewer; its probabilistic
core **LEAN**. Under the hypotheses of Theorem RED, fresh independent
seeds for every attempt, and a predicate Good of public data: for every
statement and witness, in $`G_{\mathrm{int}}`$, the pair (number of
attempts, released view), or the abort, of the checked prover with cap
$R$ is within statistical distance

```math
\min\!\Big(R,\ \frac{1}{\max(p_W, p_S)}\Big)\,
\big(\varepsilon_{\mathrm{pre}} + \varepsilon_{\mathrm{res}}\big),
\qquad
\varepsilon_{\mathrm{res}} \;=\; \sup_q\ \Pr[\,\text{Good and (CV) fails}\,],
```

of a simulator that runs the same loop around $`S_{\mathrm{int}}`$;
$`p_W`$, $`p_S`$ are the acceptance probabilities of one real and one
simulated attempt. The form with the factor $R$ uses no lower bound on
the probability of Good; the other form needs one, and the factor is
attained in general. The term $`\varepsilon_{\mathrm{CV}}`$ of Theorem
RED is gone; what remains of it is the retry rate.

**The exact check. PAPER** (Theorem E,
[rc-exact §2](../formal/notes/rc-exact.md)); **COMPUTED**. Left kernel
of the pad matrix $V G$ by one elimination with recorded row
operations; data part of every kernel basis vector, computed through
the tensor structure of the rows without forming the data matrix; test
that it is a multiple of $q$. Given the row model of the view, it
accepts exactly when (CV) holds, for every pad selection, every pair of
position sets, every challenge value and every $q$; it uses no rank
lemma and no pad count, and position sets not in general position need
no special treatment. On scratch builds it accepted 378 of 378 honest
transcripts (openings made by the crate's code at all eight sizes on
random data and random claim vectors, not the circuits' own
witnesses; 2,048 pads, 3,072 pads and the changed rule) and rejected every forced failing configuration with the leak
dimension of the reference; the reviewer's independent checker (own
field arithmetic, rows taken from the harness, dense elimination)
agrees with it on accept, pad rank, kernel dimension and leak dimension
on 53 of 53 instances, among them adversarial claim vectors, and the
row model reproduces every view value of 5 real proofs. That the row
model is the prover's view is tested, not proved. Cost on one core of
an x86 host (process CPU and stored matrix): 1.6 to 3.4 s and 38 to 60
MB at 2,048 pads, 2.7 to 6.6 s and 58 to 90 MB at 3,072 pads, against
0.02 to 0.85 s for the opening it checks; for key-switch authorization
1.8 s and 42 MB, or 2.7 s and 64 MB. It cannot run on the device.

**The cheap check for key-switch authorization, 3,072 pads. PAPER**,
conditional on the inherited lemmas; **MODEL**
([rc-cheap](../formal/notes/rc-cheap.md), with the repairs of the
review). Two parts:

- before the commitment, on the pad selection of the mixer seed: a
  matching of the 232 mixed words and 112 pad words into the pads from
  1,280 up (no field arithmetic, under 20 kB); on failure the seed
  alone is redrawn. It fails with probability at most $2^{-12.10}$
  (**PAPER**, ideal law; measured $2^{-12.2}$ to $2^{-12.6}$ in three
  runs, every failure a mixed word with all 16 pads below 1,280);
- after the proof: no fold challenge is 0 or 1, the nine leading
  batching scalars are nonzero, and the seven word-level targets of
  the round on the changed rule are independent of the word-level
  generators at the transcript's own challenges and positions (an
  exact rank computation on a $7 \cdot 20$-column echelon basis in the
  typical case): about 675,000 field multiplications, and 0.38 MB of
  working memory in the test program on uniform positions, 0.47 MB on
  the lowest positions.

For every pad selection that passes the first part, every pair of
position sets and every fixed $q$, the probability over the scales and
the challenges that the second part passes and (CV) fails is at most
$4{,}746\,\rho + 31 \cdot 2^{-128}$, below $2^{-115.77}$. No law of the pad
selection and no positional lemma is used: the lemma that is false for
some position sets (§10.4) is replaced by its evaluation at the
transcript in hand, which is why no position set has to be excluded.
The check is sufficient, not necessary. The reviewer's own
implementation found no pair that passes with the rank statement
violated among 20,980 position pairs (4,010 uniform, the rest chosen to
be special) and 84 pairs carried end to end through the row model. At
2,048 pads this check rejects every transcript, and so does every
check that compares a rank with a tabulated value (below).

**Bounds per circuit**, all in $`G_{\mathrm{int}}`$, cap of 16 attempts
with abort, no assumption on the retry rate:

| Circuit | Pads | Check | Bound | Status |
| --- | --- | --- | --- | --- |
| Seven circuits with $2^{16}$ or $2^{17}$ message words | 2,048 or 3,072, mixer as it is | exact | $`16\,\varepsilon_{\mathrm{pre}}`$: $2^{-249.98}$ (30,916 data words), $2^{-249.87}$ (114,581), below $2^{-244.99}$ for the other five if their proofs carry fewer than 4,096 Pallas messages | **PAPER** (Theorems REJ and E; Theorem L inherited); abstract core **LEAN** |
| Key-switch authorization | 3,072 only, mixer as it is | cheap, both parts | $`16\,(\varepsilon_{\mathrm{pre}} + 4{,}746\,\rho + 31 \cdot 2^{-128})`$, below $2^{-111.77}$ | **PAPER**, conditional on the inherited lemmas of [rp-ks13](../formal/notes/rp-ks13.md) and Proposition IND |
| Key-switch authorization, on a host | 2,048 or 3,072 | exact | $2^{-252.13}$ | **PAPER**; 42 to 64 MB |

Without the cap the wallet bound is
$`(\varepsilon_{\mathrm{pre}} + 4{,}746\,\rho + 31 \cdot 2^{-128})/p \le 2^{-107.72}`$
with the proved pass rate $p \ge 2^{-8.05}$; the two forms have
different hypotheses and are not to be mixed.

Retry rates. Exact check: at most $2^{-17.12}$ or $2^{-16.87}$ per
attempt for the seven circuits at 3,072 pads (Theorem U); no bound at
2,048 pads and none for key-switch authorization; no honest transcript
was ever rejected. Cheap check: the seed is redrawn about once in 5,000
proofs as measured (**PAPER**, ideal law: at most once in about 4,400);
the second part is proved to pass only with probability at
least $2^{-8.05}$ and passed on 4,010 of 4,010, 7,000 of 7,000 and 300
of 300 uniform position pairs in three independent runs (**MODEL**).

**What is machine-checked. LEAN**
([`RankCheck.lean`](../formal/HinokiZK/RankCheck.lean); `lake build`
6,731 jobs; standard axioms only; no `sorry`). For uniform coins on
finite types and a predicate of the public datum: conditioning on the
predicate costs the joint difference divided by its probability
(`cond_close`, `checked_close`, `checked_sufficient`), and this is
attained; the retry count is geometric and independent of the released
view, and the released view has the conditional law (`pr_retry`,
`retry_view_factorise`, `released_cond`); the loop capped at $n$
attempts changes every event on the retry count and the released view,
and every event on the released view or the abort, by at most $n$
times the difference of one attempt, with no division (`releasedAt_close`,
`released_close`, `released_or_abort_close`; no single theorem states
the retry count, the released view and the abort in one event); the
two compositions
(`capped_composed`, `checked_composed`); and, for abstract linear maps,
that a check implying `ClearView.CV` makes the released pair (datum,
view) have the same law for the real data and for a stand-in with the
same claim value (`opening_checked_exact`, `opening_composed`). The
arithmetic of the three forms above from their constants as hypotheses
is `arith_exact_capped`, `arith_wallet_capped`, `arith_wallet_uncapped`.
Not in Lean: that an attempt of the prover is such an experiment, that
either check implies (CV), every constant, and the hash model.

**Found by the attack line and confirmed by the reviewer.**

- **At 2,048 pads key-switch authorization is rank-degenerate.** Every
  honest transcript has pad rank 1,274 with 12 pad-free combinations
  beyond the structural ones, all free of the data (**COMPUTED**, 30
  and 5 and 12 transcripts; **MODEL**, 206). Cause, by a count: the
  level-1 message has 360 nonzero coordinates and the view has 361
  independent functionals of it. So the equality of §10.4 is false
  there for every transcript, with 7 in place of 13, while (CV) held on
  every transcript; every check that tests that equality rejects with
  probability 1; and the statements of §10.4 about key-switch
  authorization have no counterpart at 2,048 pads. In the model, one
  honest instance each, the equality also fails for a circuit of that
  profile with 46 pad and mixed blocks in place of 45 (5 further
  relations, 8 in place of 13) and holds from 47 blocks on (**MODEL**);
  with 2,049 data words the prover shows 96 further relations
  (**COMPUTED**, 2 transcripts). Other sizes below 45 blocks were not
  run.
- **At 2,048 pads, for key-switch authorization, two mixed words whose
  32 coordinates select one pad leak one functional of the data, for
  generic positions and challenges** (**MODEL**, 5 and 2 forced
  instances; the same selection does not leak at 3,072 pads).
  Probability $2^{-326.53}$ over the mixer seed: no threat at
  $2^{-100}$, and the first failure that needs no special position
  set.
- **A check that ignores $q$ is not exact.** The claim vector for which
  (CV) fails at a fixed public datum (§10.1) was constructed and
  computed: 8 honest data at $2^{16}$ and $2^{17}$ message words, and
  the reviewer's own at $2^{13}$; leak dimension 1; the condition holds
  again when the first batching scalar is redrawn. At most 15 values of
  that scalar are bad for a fixed $q$ (**PAPER**).
- **The device path** (**READ**): the counter that enters every seed
  restarts at 0 in each call of `prove_with_device`, so a retry by a
  second call with a generator that repeats reproduces the same
  attempt; the witness values are dropped before the check can run;
  the proof is returned whole at the end, which a retry loop must
  preserve. Requirements in
  [rankcheck §6 and §7](../formal/notes/rankcheck.md).
- **Honest runs cannot test a check**: a check that always accepts
  passes them. Known-answer instances with forced pad selections,
  positions, challenges and claim vectors, with pairs one step apart,
  are in [rc-redteam §9](../formal/notes/rc-redteam.md).
- The failing position sets of §10.4 for key-switch authorization are
  not the family described there: with a uniform level-1 set the lemma
  fails for a constant fraction of pairs once at least 54 of the 58
  level-0 positions are below 64 (probability $2^{-408.86}$;
  **MODEL**).
- Nothing changes for soundness: the verifier is unchanged and a proof
  of the checked prover is a proof of the unchecked one.

**Not reviewed or conditional.** A matching check for the seven large
circuits at 3,072 pads that would replace the exact check at a small
cost (residual $2^{-112.65}$ to $2^{-114.27}$; one author, no review,
cost estimated). With the changed rule of §10.4, a rank test on a
subset of 432 pad columns for key-switch authorization (0.06 to 0.10 s,
0.75 MB of pivot storage, 430 of 430 honest transcripts accepted and 0
of 30 with 404 columns): it needs the changed rule, hence a changed
verifier, and its proof was not re-derived by the reviewer.

## 11. Soundness of the hybrid

Sources: the consolidated note
[unsalt-sound](../formal/notes/unsalt-sound.md), which is the corrected
version where the notes differ, and
[us-code](../formal/notes/us-code.md),
[us-proof](../formal/notes/us-proof.md),
[us-lean](../formal/notes/us-lean.md),
[us-impl](../formal/notes/us-impl.md),
[us-model](../formal/notes/us-model.md), with the adversarial review
[us-review](../formal/notes/us-review.md). Lean:
[`UnsaltSound.lean`](../formal/HinokiZK/UnsaltSound.lean). Scripts,
harnesses, diffs and logs:
[`../formal/experiments/models/us/`](../formal/experiments/models/us).

This section is about a different property from the rest of the
document. Zero knowledge asks what an honest proof reveals. Soundness
asks whether a cheating prover can make the verifier accept. The
question here: does removing the level-0 leaf salts, as in the hybrid
$`P_h`$ of §4.7 (position-bound form), make cheating easier than in the
salted protocol $`P_s`$?

Executed runs in this section were made on scratch copies of the crate
with the diff applied. They are evidence for those runs only and carry
no status mark of the table at the top.

### 11.1 Result and what it does not say

- **Relative soundness, no additive loss (PAPER).** In the model of
  §11.2, for each of the three pinned profiles, every prover against
  $`P_h`$ that makes $Q$ oracle queries converts into a prover against
  $`P_s`$ that makes $`Q + q_T`$ queries and convinces the salted
  verifier of the same statement with exactly the same probability.
  Here $`q_T`$ is the cost of replaying the transcripts once. So the
  soundness error of $`P_h`$ at $Q$ queries is at most that of $`P_s`$
  at $`Q + q_T`$ queries.
- **The reason.** An unsalted proof is a salted proof whose prover chose
  the salt of row $i$ to be the position tag of $i$. The salted verifier
  accepts any 32 bytes as a salt (**READ**). Taking a choice away from
  the prover cannot help it cheat.
- **Nothing absolute follows.** The repository has no soundness proof of
  the salted protocol (**READ**: [`protocol.md`](protocol.md) §11 says
  that a composed analysis "still needs to establish round-by-round
  soundness, end-to-end classical security in the random-oracle model,
  and zero knowledge"). The statement above compares the two protocols.
  It says nothing about how sound either is.
- **The proof is on paper.** It was derived independently in two notes
  and re-derived by a reviewer. It is not machine-checked. The Lean file
  of §11.3 proves hash-level lemmas around it, not the statement itself.
- **The model is ideal.** BLAKE2s under distinct personalisations is
  treated as independent random functions. Outside that model the claim
  is a heuristic, which the salted protocol already relies on for its
  existing personalisations.
- **Not covered:** quantum queries (a sketch exists); soundness from
  collision resistance alone; simulation soundness, simulation
  extractability and non-malleability (§11.6); the diff as production
  code.

### 11.2 Statement

**Model.** BLAKE2s-256 under the personalisations `HinokiS1`
(transcripts, work checks, mixer, digests), `HinokiA1` (salted leaf) and
`HinokiB1` (the unsalted leaf of the hybrid) are three independent
uniformly random functions on byte strings. Every other hash, including
the node hash `HinokiN1`, is an arbitrary independent oracle and may be
a fixed function. Adversaries are classical, randomised, and bounded
only in the number of oracle queries.

**Hypothesis G.** The level-0 and level-1 leaf inputs differ in byte
length. They are 288 and 160 bytes whenever `recursive_k` is 3, which
holds for every pinned profile (**READ**). With `recursive_k` 4, which
`Policy::new` allows and only test profiles use, both are 288 bytes and
G fails.

**Theorem US (PAPER).** Assume the model and G. Fix a key of $`P_h`$,
and take for $`P_s`$ the key of the same relation and policy. For every
prover $`A_h`$ against $`P_h`$ with at most $Q$ queries there is a
prover $B$ against $`P_s`$ with at most $`Q + q_T`$ queries such that,
for every predicate $W$ on statements,

```math
\Pr[\,V_h \text{ accepts } A_h\text{'s output } (x, \pi_h) \text{ and } W(x)\,]
\;=\;
\Pr[\,V_s \text{ accepts } B\text{'s output } (x, \pi) \text{ and } W(x)\,].
```

$`q_T`$ is the number of hash evaluations in one replay of the
transcripts up to the level-0 position samples. It is 0 if the game
counts the verifier's own queries.

| Profile | Level-0 / level-1 queries | Leaf input bytes | Additive loss |
| --- | --- | --- | --- |
| Recovery `6-8~14-10`, $2^{16}$ message words | 38 / 28 | 288 / 160 | 0 |
| Recovery `6-8~14-10`, $2^{17}$ message words | 38 / 28 | 288 / 160 | 0 |
| Key-switch authorization `4-7~12-11`, $2^{13}$ message words | 58 / 33 | 288 / 160 | 0 |

*Proof idea.* $B$ runs $`A_h`$ and relabels its oracle queries. A
`HinokiB1` query on 288 bytes is answered with $B$'s own `HinokiA1`
oracle. A `HinokiA1` query on 288 bytes is answered from a private
random table; under G the salted verifier never evaluates `HinokiA1` at
that length except for level-0 leaves. A transcript query $\tau$ is
answered with the transcript oracle at $\varphi(\tau)$. The map
$\varphi$ flips the one frame bit that distinguishes the two protocols,
and inserts the salt records after the level-0 siblings. The inserted
salts are the position tags; the positions are in the string itself,
because sampled bytes are written back into the transcript. $\varphi$
is injective, so the relabelled oracle is again uniformly random.
$B$ outputs the proof with the tags inserted as salts. The salted
verifier on that proof then makes, step by step, the images of the
hybrid verifier's queries and reaches the same decision. The full
argument is in [unsalt-sound §1.5](../formal/notes/unsalt-sound.md).

**Without G** ([us-proof](../formal/notes/us-proof.md), Theorem R;
**PAPER**). The comparison holds with an additive loss
$`\delta_R = Q_A \cdot \min(n_0,\, Q_B + q_0) / 2^{256}`$, where $`Q_A`$
counts 288-byte `HinokiA1` queries, $`Q_B`$ counts `HinokiB1` queries
and $`n_0`$ is the number of level-0 rows. For $`Q_A = Q_B = 2^{64}`$
that is $2^{-174}$, $2^{-173}$ and $2^{-179}$ for the three sizes
above. No pinned profile needs this form.

**Knowledge soundness.** The salted protocol claims none in writing;
the applications need it. The reduction transfers it: an extractor for
$`P_s`$ that handles randomised stateful provers, run on $B$, is an
extractor for $`P_h`$ whose knowledge error at $Q$ queries is that of
the given extractor at $`Q + q_T`$ queries (**PAPER**). No extractor
for $`P_s`$ exists in writing.

### 11.3 What is machine-checked

[`UnsaltSound.lean`](../formal/HinokiZK/UnsaltSound.lean) has 50
theorems, no `sorry`, no `native_decide` and no added axiom. They are
abstract statements about hash trees and about a uniformly random
function between finite types (**LEAN**):

- Two accepted openings of one root at one position with different rows
  give a collision of the leaf hash or of the node hash, by an explicit
  procedure: `binding`; with a salted leaf and no assumption on the
  salts, `salted_binding`; with the position-bound leaf of the hybrid,
  `posBound_binding`; for partial trees, which model multiproofs,
  `pt_binding`.
- If the unsalted leaf hash is the salted one at a constant salt, the
  unsalted verifier is the salted verifier with that salt:
  `fixedSalt_accepts_iff`. This holds by unfolding the definitions and
  is for one salt shared by all positions; it records the idea of
  Theorem US and is not a step of its proof.
- Adaptive birthday and guessing bounds for a random function:
  `collision_count`, `guess_count`, `bad_count`.
- A union bound whose hypotheses carry everything specific to Hinoki
  and are not proved: `soundness_compose`.

These theorems do not mention BLAKE2s, bytes, the transcript or the
proximity test. They do not prove $`P_s`$ or $`P_h`$ sound, and none of
them is Theorem US. That the multiproof check of the crate evaluates
such a partial tree is **READ**. The final audit rebuilt the project,
elaborated the file from source and printed the axioms of all 50
theorems: 44 use a subset of `propext`, `Classical.choice` and
`Quot.sound`, 6 use none.

### 11.4 What the proof needs from the implementation

Each item was read in the source by at least two readers
([unsalt-sound §4](../formal/notes/unsalt-sound.md)) and again in the
final audit; all are **READ**.

1. The salted verifier uses a salt in two places only: as the first 32
   bytes of the leaf-hash input, and in one absorption into the
   transcript. It applies no other check to it.
2. The level-0 salts are absorbed directly after the level-0 siblings,
   and no challenge or work check is derived in between. The hybrid
   absorbs nothing there.
3. Everything absorbed or sampled before the level-0 positions has a
   length fixed by the policy, and the position samples are part of the
   transcript.
4. The leaf input is 32 bytes followed by a fixed-length injective
   encoding of the row. The position tag is a function of the position
   alone.
5. The Merkle check fixes the depth, takes left or right from the bits
   of a position that comes from the transcript, and requires the exact
   sibling count. The verifier recomputes every leaf hash.
6. The frames of the two protocols differ in one bit, at an offset the
   key fixes in each transcript that absorbs the frame. In the circuit
   transcript this holds because the key fixes the length of every
   instance column.
7. No other verifier input contains the frame: the key digest does, but
   verification absorbs the relation digest, which does not.
8. Hypothesis G.

If the diff changes, items 2, 3 and 4 have to be read again.

### 11.5 Tests

None of these bounds a probability, and none can find an attack that
needs a designed false codeword or a hash collision.

- **The relabelling, executed on honest proofs.** 80 hybrid proofs made
  under the relabelled oracles (four geometries, among them the three
  above) were converted and given to the unmodified salted verifier,
  which accepted all 80; with either part of $\varphi$ switched off it
  accepted 0 of 16. That run was made by the author of the proof and
  used salts shifted by a fixed constant (the form without G of
  §11.2). The final audit repeated it on fresh copies with the position
  tags themselves as salts, as in Theorem US: 24 of 24 accepted, 0 of
  12 with either part of $\varphi$ switched off. Both runs use honest
  proofs and cover the opening and binding transcripts only. For the
  circuit and exchange transcripts the frame offsets are read, not run.
- **The diff, built.** It applies and compiles. Alone it fails the 8
  tests that pin key digests and stored proofs (201 passed, 8 failed, 1
  ignored). After regenerating 8 pinned key digests and 5 proof
  fixtures the crate's suite passes (209 passed, 1 ignored), in three
  independent builds; the second and third reused the first one's
  regenerated fixtures. The `orchard` tests
  need 6 further digests, one device-proof digest and 2 stored proofs
  regenerated, and then pass (one run).
- **Mutated and malicious proofs.** One line reports 918,724 mutated or
  maliciously produced proofs against the patched verifier and 210,695
  against the stock verifier, none accepted. The reviewer did not
  repeat that run. The reviewer's own attacks, with a prover that
  commits to forged level-0 leaves and then proves normally: nine wrong
  leaf rules, 0 accepted of 4 each; 10,258 proofs with salt-sized
  insertions and 1,152 statement bit flips, 0 accepted; the controls
  were accepted. These ran at the key-switch geometry; at $2^{16}$
  message words only two wrong rules ran, and nothing ran at $2^{17}$.
  The final audit added 148,773 mutants of honest proofs and of their
  statements, none accepted: 75,258 on the opening alone (68,912 at the
  key-switch geometry, 3,667 and 2,679 at $2^{16}$ and $2^{17}$ message
  words) and 73,515 on a complete encoded proof of a test key. Mutants
  of honest proofs are mostly rejected at the first hash check after
  the change.
- **No proof of one protocol verifies under the other**, in either
  direction.

### 11.6 Other notions and interactions

- **Simulation extractability is not settled.** Both deployed uses are
  signatures of knowledge, which need more than soundness: seeing
  honest proofs must not help forge. The adversary's own trees are
  covered by Theorem US. A simulator, however, has to publish level-0
  sibling hashes of rows it does not know, and that is exactly where
  the salt did work. So this notion depends on the zero-knowledge
  results of §4.7 for several proofs under one oracle, which §4.7 lists
  as not covered. It is open for the salted protocol as well.
- **Several proofs.** Equal rows at equal positions give equal level-0
  leaf hashes across proofs and keys. This has no effect on soundness,
  since a salted prover may already reuse one salt everywhere. It is a
  matter of hiding.
- **Proof of work.** The level-0 salts were absorbed before a work
  check, but each was fixed by its leaf under the committed root, so
  they were never a free nonce.
- **Pad count and mixer rule.** One note argues that 3,072 pads and the
  rule of §10.4 do not interact with the salt removal for soundness.
  That argument was not reviewed, and §10.4's "soundness was not
  re-proved" stands.
- **Proof size.** 1,216 bytes less for both Recovery sizes and 1,856
  bytes less for key-switch authorization (measured).

### 11.7 Found about the salted protocol, and open items

Found while reading, independent of the salt removal, none an attack:

- There is no soundness proof and no accounting of hash terms for the
  salted protocol.
- [`protocol.md`](protocol.md) §8 describes the JoinSplit at $2^{15}$
  packed words with 37 queries, and its §11 says other rounds use up to
  17 bits of proof of work. The pinned key has $2^{16}$ words and 38
  queries, and the fold work is 18 and 19 bits at $2^{16}$ and $2^{17}$.
- With `recursive_k` 4 both trees have 288-byte leaves under one
  personalisation. That is not a break, and no pinned profile uses it.
  If one ever does, Theorem US has to be replaced by the form with
  $`\delta_R`$.

Open, in order of leverage:

1. A soundness proof of the salted protocol. Theorem US passes on
   whatever is proved there.
2. A machine check of Theorem US. The natural statement is about two
   abstract verifiers that use a level-0 salt only in the leaf hash and
   in one absorption.
3. The relabelling executed on complete proofs, including the circuit
   and exchange transcripts.
4. Simulation extractability of either protocol.
5. A review of the diff as production code, on the device prover and
   on aarch64, and the forged-leaf attacks at $2^{16}$ and $2^{17}$
   message words.
6. A review of the argument that the pad count and the mixer rule do
   not interact with the salt removal.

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
  $\beta$, the second round of experiments, the third round on the row
  condition (`row-condition.md`, `hall-*.md`), and the notes on (K0)
  (`k0.md`, `k0-*.md`), the notes on the level-1 tree (`level1.md`,
  `l1-*.md`), the notes on the two-tier target (`target100.md`,
  `t100-*.md`), the notes on the hybrid (`hybrid.md`, `hyb-*.md`), the
  notes on the pinned circuits at 3,072 pads (`real3072.md`, `r3k-*.md`),
  the notes on clear-view zero knowledge of the salted protocol
  (`clearview.md`, `cv-*.md`), the notes on the rank statement of
  the opening (`rankstmt.md`, `rs-*.md`), the notes on the changed
  mixer rule (`rulep.md`, `rp-*.md`), the notes on the prover-side
  rank check (`rankcheck.md`, `rc-*.md`), and the notes on soundness of
  the hybrid (`unsalt-sound.md`, `us-*.md`):
  [`../formal/notes/`](../formal/notes).

[bcs]: https://eprint.iacr.org/2016/116
[beep]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf
[bitz]: https://opencryptology.org/2026/2141/versions/20261128T184948Z.pdf
[zook]: https://opencryptology.org/2026/391
