# hyb-review: adversarial review of hyb-thm, hyb-pair, hyb-inherit, hyb-lean, hyb-scope

Reviewed: the five notes in `/tmp/claude-0/s/819529963963/scratchpad/notes/`. I wrote none of them.
Read in full: `target100.md`, `hyb-thm.md`, `hyb-pair.md`, `hyb-scope.md`, `HinokiZK/Hybrid.lean`,
`HinokiZK/TwoTier.lean` (statements), `HinokiZK/HybridNumbers.lean` (statements, proof of `tier1_total`),
`compact_mask.rs` l.1-115; in part: `hyb-inherit.md` (sections 0-2), `hyb-lean.md` (summary),
`commitment.rs` l.186-310, `beep/mod.rs` l.219-283, 432-490, 900-1000, `pcs/mod.rs` l.225-395,
`transcript/mod.rs`, `suite.rs`, `LeafHiding.lean`, `Main.lean`, `PositionBound.lean` (statements used),
the harness `experiment4.rs`, `transcript_replay.rs`, `commitment_access.rs`, `mask_access.rs`, `build.rs`.
No Rust, Lean, doc or repository file was changed; nothing committed.
My scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/hyb/review/`
(`lake.log`, `Repair.lean`, `Repair.log`, `nums.py`, `nums.log`, `kp.py`, `kp.log`, `mbp_copy.py`, `mbp_rerun.log`).

Not done by me (so not vouched for beyond what is said below): a line-by-line re-derivation of Theorem L0+
and of what it inherits (hyb-inherit did that; I checked its formula, constants and the matching tail by
re-running), of Proposition IND, of Theorem PR's inherited chain, and of the 3,072-pad transfers of hyb-scope.

---------------------------------------------------------------------------------------------------
## 0. Verdict in one page

1. **No claimed theorem is WRONG. No counterexample found.** Theorem HYB, Theorem REL, Lemmas S/B/F/N,
   Lemma C, Lemma KP, Theorem PF, the Lean files and the numbers survive. Four repairs, none changes a
   headline number (section 2).
2. **The decisive finding is hyb-scope's, and I confirm it: the theorem is about the unit-test stand-in,
   not about the deployed Recovery circuit.** The repository's own fixture asserts
   `key.packed_words() == (1 << 23)/128 = 65,536` (`crates/orchard/.../ironwood_join_split/tests/fixtures.rs`
   l.19, l.62): N = 2^16, level-0 tree 2^18 rows, **38** level-0 queries. For that profile at the crate's
   2,048 pads **tier 1 has no proof**: the matching union bound of Theorem L0+ is above 1 (I re-ran it with
   my reading of the parameters: log2 p_14 = +240.53, same as their log). Measured d_x = 16 on 24
   transcripts proves nothing about a 2^-100 event.
3. So the hybrid **is a result for the stand-in** (N = 2^15, 30,100 data words, 2,048 pads): tier 1
   2^-114.13 + 2^-217; tier 2 relative to the salted protocol with no A4; tier 2 absolute conditional on
   A4. For the **real profiles it is blocked by exactly one thing besides A4: the matching tail of L0+**
   (hyb-scope 4.4 (M1)/(M2)), or else a larger pad region (3,072 pads: 2^-113.19 by transfer, not
   independently reviewed).
4. The pair clause is **not** assumed away: hyb-pair proves it unnecessary (Lemma KP + Theorem PF,
   re-derived here, exact arithmetic recomputed, own field code agrees on the code facts). A position-bound
   level-0 leaf is therefore optional; a separate personalisation is required.
5. The relative form does **not** silently use A4 (section 1.2).
6. Lean: `lake build` succeeds (6703 jobs), 95 `#print axioms` lines all `[propext, Classical.choice,
   Quot.sound]`, no `sorry`/`admit`/`native_decide`/`axiom` in the three new files. The statements say what
   hyb-lean claims, with **one defect**: hypothesis `h14` of `HybridNumbers.tier1_total` is not satisfied by
   the notes' own p_14 (section 2, R1).
7. Model versus prover: not a self-comparison where it matters (section 1.6), with two labelling caveats.

---------------------------------------------------------------------------------------------------
## 1. Claim by claim

### 1.1 hyb-thm: Theorem HYB (absolute two-tier) — CORRECT WITH REPAIR (R2), conditional on A4

Checked hop by hop.

* G_0 -> G_1 (PRG). Code: every `random_seed()` call is a fresh seed; `suite::salts/masks` are keyed
  BLAKE2Xs with distinct labels. Fine in (M_h).
* G_1 -> G_2 (Lemma F). Checked against `transcript/mod.rs`: a squeeze is `expand(state.finalize())`
  = X(H(P)); the work hash is on (digest, bits, nonce) (`work_seed`, l.93-101), so work points contain g_i
  and not the transcript string, as claimed. Path argument for R_0: any fixed leaf works; for j_0 = 0 the
  row is the 16 pads r_0..r_15 in clear (X_a(0) = 0 for a > 0), so even Lemma K is not needed there.
  Repair R2: the stated inequality needs Q_X + 1 (the note says so inside the proof only).
* G_2 -> G_3 (salted hop, Lemma S). Instance of `LeafHiding.leafHiding_abs` (read: view type and row type
  arbitrary; `hg` is the conditional guessing bound; the collision term `collCount` is an unconditional
  count over prover coins). With rows (salt, row) and the view containing everything except the hidden
  salts, `hg` holds with 2^-256 and no property of level-1 rows. Correct. The same statement is
  machine-checked in the joint form as `Hybrid.hybrid_guess` (salted branch: no hypothesis on `X1`).
* G_3 -> G_4 (Lemma B). Instance of `Main.unsalted_leaf_hiding_position_bound` (read: `hd : forall i,
  d <= excess (Vu o G) (Au i o G)`, `EncInj enc`, conclusion `|#real - #ideal| |F|^d <= q #coins`).
  The order "salted hop first" is necessary and sufficient for the reduction's extra inputs to be
  independent of the pads. Correct. (Alternative, also correct: one joint application, which is what
  `Hybrid.lean` formalises.)
* G_4 -> G_5: A4. OPEN. Stated honestly.
* Tier 1 (Proposition T1): correct modulo Theorem L0+ and Proposition IND. I checked the code order that
  Lemma DI needs: level-1 root absorbed before the level-0 positions are drawn (l.910-913, 937-938), rows
  and siblings absorbed before the next grind (l.943-954, 982).

(i) *Does the view omit something the verifier sees?* Verifier input of the hybrid: 1,134 field elements,
18 nonces, R_1, siblings of both trees, 28 salts, plus R_0, the 2 binding values and the mixer seed from
the commitment. Field elements and binding values: in V (1,164 rows = 2 + 44 + 14 + 2 + 592 + 30 + 256 + 224;
hyb-inherit's table re-read against `mod.rs`; one commit, one `bind`, one `beep::prove` per proof,
`proof/prover.rs` l.75-78, `pcs/mod.rs` l.394). Nonces: functions of transcript digests. Digests and
siblings: the two leaf hops. Salts: independent after the PRG hop. Mixer seed: fresh `random_seed()`
(l.220), public. Nothing omitted **inside the BEEP layer**. What remains a hypothesis: that no pre-BEEP
message depends on the pads (A3; supported by the argument lists of `pcs/mod.rs` l.365-394 only: `bitz`,
`ring_switch` bodies were not read by anyone).

(ii) *Does the simulator need something it cannot compute?* No. S_h = Pi_h o S_int draws every hidden digest
uniformly, classifies no row, never evaluates E_0. It programs H and X at the finalisation and work points
(needs the raw challenge bytes and nonces in z, which A4 includes). The mixer stream is the real oracle at a
public seed. The only non-constructive object is S_int itself, which is A4.

### 1.2 hyb-thm: Theorem REL (relative form) — CORRECT; A4 is not used

(iv) I looked for a hidden use of A4 or of a clear-view simulator. There is none: (R1) compares two real
distributions through the common game G_4 = Pi_h(z), z from D_int; the salted side needs only PRG,
Lemma F for P_s, and the first-hit argument on the discarded salted root R_0 (D never sees the 37 level-0
salts nor R_0, and H(p_i) = g_i is the only residue of the salted run). Conv programs only H(p'_i) := g_i;
X(g_i) and the work points are shared (checked in `transcript/mod.rs`). (R2) is (R1) plus one application
of the definition of eps_s to the distinguisher "Conv, E_0, D", which is a legitimate oracle algorithm.
What must be kept in the statement: it asserts nothing absolute; eps_s is taken against a distinguisher
with about 2^17.6 extra H_N queries; single honest proof; the bad event E_0 still needs Theorem L0+.

### 1.3 hyb-pair — Lemma C, Lemma KP, Theorem PF: CORRECT. Theorem PR: CORRECT modulo what L0+ inherits (not needed)

(iii) The pair clause is not assumed away, it is discharged:

* The Lean hop has the collision term as `collCount = #{prover coins : hidden rows not injective}`,
  unconditional (read in `LeafHiding.leafHiding_abs`, `Main.unsalted_leaf_hiding_weighted`). So the
  quantity needed per public datum is Pr_r[X_x = X_y], and averaging over data outside E_0 is bounded by
  the unrestricted expectation (nonnegative summand). Correct.
* Lemma KP re-derived against the code. `Layout::visit` (l.47-78): one scale per mixed position, read
  from the XOF with zero rejected; pad of position `pos` anywhere in [0, 2048) with pad % 128 != pos % 128;
  `mask` (l.83-96): m[pos] = word + scale * m[pad]. `evaluate_rows` (l.204-219): lane l of row x is
  sum_a m[16a + l] X_a(from_bits x); `NovelBasis` (l.267-296): X_0 = 1, normalizers[0] = from_bits(1), so
  X_1(alpha) = alpha. Hence the k x k minor on lanes L_j and pads {16 + l} is u_1^k != 0 at s = 0, has
  degree <= k in the scales of positions = L_j mod 16, the variable sets of disjoint lane groups are
  disjoint, and Schwartz-Zippel on (F \ {0})^n gives k/(2^128 - 1). No positional exception exists.
* Exact arithmetic (`nums.py`): E|F|^-rho <= 2^-886.634, delta_0 <= 2^-853.634, union of {rho <= 1}
  2^-983.0. Same as the note.
* Own field code (`kp.py`, x^128 + x^7 + x^2 + x + 1, own novel basis, mixer with the rule of `visit`):
  X_1(alpha_x) = from_bits(x); rho_xy = 16 for (0,1), (2,3), (6,7), (100,101), (8,131071) and a random pair.
  Evidence only.
* Theorem PR: I checked Lemma 5.2P (ii) (39 distinct points on a 62-word prefix), Lemma EDP's count
  (C(131,035,2) * 2,074 / 2^128 + ... = 2^-83.983) and the bookkeeping of (b) (union over pairs only in
  terms multiplied by a matching tail: Q'_1 = 2^-84.782, total 2^-114.131). Correct as far as checked;
  inherits everything L0+ inherits. It is not used by any hop.

Consequence for the other notes: hyb-thm section 7 (keeps E_0^pair in the bad event, constant 2^-223.0)
and the header of `Hybrid.lean` / gap list of hyb-lean ("pair clause OPEN, unbounded term") are superseded
on paper by Theorem PF: the term is `TwoTier.pr (not injective X0)` in `hybrid_leaf_hiding_pr`, and
Lemma KP bounds it by 2^-853.6. That last step is paper only.

### 1.4 hyb-inherit — accepted, with my own partial checks: CORRECT (as far as I checked)

Recomputed in exact rationals (`nums.log`): c_P/(2^128 - 1) = 2^-114.2510; Pr[E_D] = 2^-99.9732;
Q_1 = 2^-100.7812; total d >= 2: 2^-114.1310; d >= 3: 2^-108.17; d >= 4: 2^-98.70 (misses 2^-100);
without the E_D bound 2^-89.32. Re-ran `mbp.py` at 2,048 pads: p_14 = 3.5076e-36, p_13 = 2.6840e-33,
p_11 = 1.2917e-27, p_10 = 7.9752e-25, equal to the logs. Checked by hand that the dominant family is
C(1888,14) (985/2032)^224 = e^-81.85 and that A is a valid bound (draws within a final lane are without
replacement). The text repair "h <= 236 - ceil(j/8)" is right: the script has `jmax = min(.., 8 (NMB - h))`.
Its remark that "13 units of slack" is rank slack, not probability slack, is right and matters (see 1.5:
the same proof collapses with two more slice vectors).
Not re-derived by me: Theorem F, Lemma 5.1, Proposition C, the degree counts 39/15/18, Proposition IND.

### 1.5 hyb-scope — CORRECT on the decisive points; transfers at 3,072 pads NOT independently verified

* Real data size: confirmed from the repository itself (fixture assertion above) and from
  `logs/orchard_attrib.log` (30,916 words; 30,916 + 2,048 > 32,768). N = 2^16, 38/28 queries, saving
  38 * 32 = 1,216 bytes on real Recovery-ladder profiles (the user's 1,184 is the stand-in figure).
* "No proved level-0 bound for the real profile at 2,048 pads": confirmed. nu = 2 + 23 + 38 = 63, reserve
  16 * 64 = 1,024, spendable 1,024. My re-run of the union bound with RES = 1,016, SP = 1,024, NP = 64,
  NMB = 242: log2 = +240.527 at t = 14 (their log: +240.53); control with stand-in reserve and 242 blocks:
  -117.26 (theirs: -117.26). The cause is the reserve. In the stand-in the competing family (i, j, h) =
  (14, 736, 0) sits at e^-114.9 against e^-81.8: it is the term that explodes. The stand-in bound is one
  slice vector away from the same failure.
* Counting obstruction for >= 51,931 data words at 2,048 pads: arithmetic checked (64 + 736 + 314 = 1,114 >
  1,024).
* Constants of the transfers: 62 * 121 = 7,502; 353 * 60 = 21,180; 29,250 -> 2^-113.164; 28,770 -> 2^-113.188
  (`nums.log`). The transfer argument itself (which lemmas depend on N) I did not re-derive: status stays
  "PROVED-MOD re-reading, one author".
* (vi) below.

### 1.6 (vi) Model versus prover: is the model compared with itself?

No, for the map pads -> (view, level-0 rows) of the BEEP layer:

* `experiment4.rs` l.66-113, 328-400: the crate's `commit_salted`, `bind`, `prove`, `verify` are re-run with
  the sampled strings replayed (`transcript_replay.rs`; `build.rs` patches one line of
  `fill_sampling_bytes`), on messages `G e_j + iota(D)`; the difference of the disclosed proof values is
  compared with the functional-path matrix. That is prover bytes against model. 1,164 x 2,048 entries, 0
  mismatches (`replay_full_p15_seed7.log`, read).
* In every trial of every profile the harness asserts `dot(functional_i, message) == values[i]` against the
  real proof (`experiment2.rs` l.327, `experiment4.rs` l.202), so the functional path is tied to the prover
  on all 94 transcripts at the actual message, and `mx.c` (own field and basis) equals it entry by entry.
* Independently, hyb-inherit's `model.c` reproduces all 1,164 disclosed elements of 3 real proofs made with
  the crate's own `Layout::mask` (`validate.log`, read).

Caveats (labelling, not substance):
* "all 131,072 committed level-0 rows against the harness encoder": `commitment_access::encode` calls the
  crate's own additive FFT. That line compares two code paths of the crate (direct row evaluation against
  FFT), which is useful (leaves hash the FFT rows) but is not model against prover.
* The harness row functional uses the crate's `NovelBasis::at`; independence of the basis comes only from
  `mx.c` / `model.c` / my `kp.py`.
* `mx.c` was written from `rkx.c`, so it is not independent of the earlier model family.
* The harness proves a synthetic `PackedClaim` (random q, context). `prepare_message`, the pre-BEEP layers
  and the production claim are outside every comparison. Full-column replay exists for one stand-in
  transcript only; nothing replayed at N = 2^16 or 2^17.

### 1.7 hyb-lean — CORRECT WITH REPAIR (R1)

(v) Read against the claims:
* `Hybrid.hybrid_leaf_hiding_pr`: |Pr real - Pr ideal| <= (q + |JS|)(sum e0/M0 + n1/|Salt|)
  + pr(not injective X0) + n1^2/|Salt|. As claimed. View depends on Omega0 only; X1 arbitrary.
* `hybrid_leaf_hiding_explicit_of_injective`: removes the pair term but keeps the SUM over level-0 leaves
  (131,035 * 2^-256 per query). `hybrid_position_bound` needs `EncInj` on J0 + J1, i.e. BOTH leaf hashes
  position-bound, which is not protocol P_h (its level-1 leaf has no position). So no Lean statement gives
  hyb-thm's mixed coefficient (level 0 at 2^-256, level 1 at 65,508 * 2^-256) in one theorem; hyb-thm
  obtains it from two existing theorems in two hops, instantiated on paper. hyb-lean reports this gap.
* `TwoTier.two_tier_composed`: per-datum bound outside E for D and its complement, Pr_r[E] <= eps, gives
  delta + eps. As claimed (sharper than hyb-thm's eps + 2 Delta).
* `HybridNumbers`: `challenge_term`, `ED_term`, `Q_one`, `gamma_*`, `delta_salt` agree with my exact values.
* Defect: R1 below.
* Nothing connects the abstract experiments to Hinoki; L0+ is a hypothesis. Reported honestly.

---------------------------------------------------------------------------------------------------
## 2. Repairs

**R1 (Lean, `HybridNumbers.tier1_total`).** Hypothesis `h14 : p 14 <= 5824/10000/2^117`. The notes' value is
p_14 = 3.5076e-36 (`mbp_2048.log`), certified 3.508769e-36 = 2^-117.7784 (hyb-inherit `cert_2048.log`), and
0.5824 * 2^-117 = 3.5053e-36 < 3.5076e-36. The docstring reads the log's "-117.78" as an upper bound; it is
a rounding to nearest. So the theorem, as stated, cannot be applied to the certified tail.
Machine-checked in `review/Repair.lean` (`lake env lean`, axioms standard):
`p14_logged_exceeds_h14 : 5824/10000/2^117 < 35076/10^40`, and `tier1_total_repaired`, the same statement
and proof with 5832 in place of 5824 (0.5832 * 2^-117 = 3.5101e-36 covers both values); the conclusion
`< 0.9138 * 2^-114` is unchanged. Repair: replace 5824 by 5832 in `h14`, in `hsum`, in the `calc`, and in
`exponent_brackets`. No number of the notes changes. (The repository file was not edited.)

**R2 (hyb-thm, Lemma F and eps_fs).** Write n_fin (Q_X + 1) in eps_fs^h and eps_fs^s (mixer digest), in the
theorem statements and the tables, not only inside the proof. Numerically invisible.

**R3 (hyb-thm section 7, `Hybrid.lean` header, hyb-lean gap "pair clause stays open").** Replace by: for a
position-free level-0 leaf with its own domain the hop costs (Q_B + 37) * 131,035/2^256 + delta_0,
delta_0 <= 2^-853.6 (Theorem PF), bad event E_0 unchanged. Proposition PAIR / Theorem PR are correct but
not needed.

**R4 (scope of every headline).** "Recovery stand-in" must read "unit-test stand-in (N = 2^15); not the
pinned Recovery circuits (N = 2^16 or 2^17, 38 level-0 queries)". 1,184 bytes -> 1,216 bytes on the real
profiles. `hyb-scope` line "against the harness encoder" -> "against the crate's FFT encoder".

---------------------------------------------------------------------------------------------------
## 3. The composed bound I stand behind

### 3.1 Stand-in: `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, 2,048 pads

Hypotheses, all of them: (M_h) ideal hashes with a separate domain for the unsalted level-0 leaf; (A2) fresh
independent uniform seeds; (A3-read) including the unverified fact that pre-BEEP messages do not depend on
the pads; Proposition IND (not re-derived in this round); Theorem L0+ and what it inherits (re-derived by a
second reader in hyb-inherit, formula and matching tail recomputed by me, nothing machine-checked, matching
tail an outward-rounded numerical certificate); honest prover, one proof, stock path.

* Tier 1: Pr[E_0] <= 2^-114.13 + 2^-217, E_0 = {some unopened level-0 row has d_x <= 1}.
* Tier 2, relative, no A4: outside E_0, hybrid versus Conv(salted): Delta_rel of hyb-thm with Q_X + 1;
  2^-170.8 / 2^-134.8 / 2^-106.8 at Q = 2^64 / 2^100 / 2^128 (n_seed = 6, n_g = 64, n_fin = 2^20; recomputed).
* Tier 2, absolute: eps_int + hash part 2^-171.9 / 2^-135.9 / 2^-107.9 (recomputed). **Conditional on A4.**
* Leaf terms alone: position-bound level-0 leaf: (Q_A + 28) 2^-240.0 + 2^-225.0 + (Q_B + 37) 2^-256;
  position-free level-0 leaf with own domain: (Q_A + 28) 2^-240.0 + 2^-225.0 + (Q_B + 37) 2^-239.0 + 2^-853.6.
  Fully salted today: (Q + 65) 2^-238.42 + 2^-221.83. Both hybrid variants are at the salt level.

### 3.2 Real Recovery profile (IronwoodJoinSplit<2>, N = 2^16, 30,916 words), 2,048 pads

* Tier 2 hops are profile-free in form: outside E_0 the same theorems hold with 38 opened level-0 leaves
  and 131,044 hidden level-1 leaves (per query 2^-239.0, constant 2^-223.0 for the salted level-1 hop). This
  is my reading of the proofs, not a re-derivation at N = 2^16.
* **Tier 1: no bound.** Pr[E_0] is not bounded by any proof. Measured d_x = 16 (24 transcripts).
* With 3,072 pads (constant change, N unchanged): 2^-113.19 by hyb-scope's transfer; one author, not
  reviewed by me beyond its constants.

### 3.3 What exactly blocks the hybrid as a result for the deployed circuits

1. Tier 1 on the real profiles at 2,048 pads: a matching tail uniform over admissible K1, or a
   position-independent admissible K1 (hyb-scope (M1)/(M2)); or 3,072 pads plus a review of the transfer;
   for >= 51,931 data words at 2,048 pads and for the small-data profiles (key-switch authorization)
   another route altogether.
2. A4 for the absolute form (the salted protocol needs it too). The relative form stands without it.
3. Implementation: the unsalted level-0 leaf with its own personalisation exists only as an unapplied diff
   (`git apply --check` passes; scratch tests 39 passed; not code-reviewed; fixtures and key digests not
   regenerated).
4. Unverified code fact: pre-BEEP layers never read the pads (argument lists only).
