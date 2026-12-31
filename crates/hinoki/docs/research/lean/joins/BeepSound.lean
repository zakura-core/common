/-
BeepSound • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of FullSided and the modules it needs>
lean -DwarningAsError=true BeepSound.lean

The BEEP opening's soundness as one statement.

In words. Fix the public parameters of a 5×5 payment's opening (below).
An adversary asks a random oracle adaptively, at most `T` times. Every
verifier challenge of the opening, every work word, every tree hash and
every transcript step is one of its asks; a work word and the challenge
it gates are separate asks. Count the outcomes on which the adversary's
record of asks holds an opening that the verifier ACCEPTS, of a claim
that is FALSE for the message that the committed rows and the two
binding values fix, where the committed rows of each tree are the ones
its own tree hashes had fixed when the root was first named. With digests
drawn from `H` values and at most `μ ≥ 1` digests written inside a hashed
point, those outcomes are at most

    T / 2^128  +  T (μ + (μ+1) T) / H

of all outcomes (`beepOpeningSound`). With 256-bit digests, nodes of two
children (`μ = 2`) and `T ≤ 2^126` that is at most `T / 2^127`
(`beepOpeningSound256`).

The first summand is the protocol's: the binding points, the batch of the
statement, four first-level folds at 15 bits of work with the agreement
raised by 64 rows a fold, the pins, 35 opened rows, the switch's batch,
four second-level folds at 17 bits, the final message and 27 opened
rows. The second is the hash's: a birthday bound, and no accounting
removes its square.

Hypotheses (`Setup`), and what each stands for
* `nd sz all`     `dom` lists the field once: 2^128 elements.
* `word`          2^64 work words.
* `gate1 gate2 gateQ gateS`
                  the first level's work checks pass at most 2^49, 2^51,
                  2^46 and 2^55 of them: 15 bits for a fold challenge,
                  13 for a batch (also the first batch), 18 for the
                  queries, 9 for the switch's batch.
* `g1 g2 gq`      the second level's: 17, 9 and 18 bits.
* `nc depth`      the first code's 13 normalizers are not zero.
* `nb depthb`     the binding rows' 13 normalizers.
* `len* np*`      the DEEP rows' normalizers at each first-level fold.
* `uniq* full*`   `msgs16` .. `msgs3` list every message of each fold's
                  size once (the candidates the bounds range over).
* `nr dr`         the first tree has 2^19 distinct row points.
* `nz2 depth2`, `l* q*`, `u* f*`, `nr2 dr2`
                  the same for the second level: 9 normalizers, the DEEP
                  rows' at each fold, every message of each size, 2^17
                  distinct row points.
* `ansNd`         the digests, without repeats (`H` of them).
* `cap one`       a hashed point writes at most `μ` digests, `1 ≤ μ`.
* `leafInj nodeInj nodeMentions`
                  leaves and nodes are different points for different
                  contents, and a node writes its two children.

Accounting
* `T` counts every ask of a side: challenge sides, work sides and digest
  points alike, repeats included, the verifier's own among them.
* One verification asks 30 challenge points, 20 of them with a work side
  (50 sides), and the tree hashes of 35 + 27 opened rows.
* The tape is any length `m`; read with `m ≥ T`.

Still assumed, or outside
* BLAKE2s with its personalization tags is the digest oracle; the
  transcript's expansion and the work hash are the challenge and work
  oracles, independent of it and of each other.
* The multiproof check as single paths (a remark in `MerkleOracle`).
* A challenge point names the partial word it is read against (the first
  tree's defined rows, and for a second-level point the second tree's),
  where the real transcript names only the root. The win ties the chain's
  points to the words read off the memo at the cuts, and a point naming
  another word has its own fresh answer and its own fraction, so in the
  model it gives no advantage. This file does not remove the
  idealization. It could be removed by indexing a challenge point by the
  root alone and letting its error read the word off the memo before it,
  which `MerkleOracle.memoMax` allows (its step reads the memo). That
  needs two things that are not proved: that the word read off a clean
  memo under a root is the same at every later cut once the root is
  named (stability of `Ext` under clean extension, in both directions),
  and a projection of the memo to the opening's points that computes each
  point's word from its position. Neither is cheap.
* The two cuts are any two; that the second root is named after the first
  is not used.
* That the transcript determines each point's data: the chain condition
  of the win (`Fold15Opening.InMemo`, `SwIn`, `MAccept`). In a clean memo
  a transcript state determines what was absorbed to reach it
  (`MerkleOracle.reachUnique`); that lemma is not applied to the chain.
* How the outer protocol's earlier reductions use the committed message.
* That the Rust implements the modeled maps (tested, not proved).
* Sizes: the issue's fixture and the 5×5 payment key (`SUBSTITUTIONS.md`).
-/
import FullSided

namespace BeepSound
open Fold15 Adaptive AgreementLoss L2Sound L2MaskedSound FullHash FullSided

section Sound
open Lean.Grind
variable {K U A D R : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (ans : List A) (mentions : D → List A) (leafP : R → D) (nodeP : A → A → D)
variable (ev ev2 : R → Fin (2*(2*(2*(2*1)))) → K) (idx idx2 : K → List Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
variable (code2 e0 e1 e2 e3 : List K)
  (ms0 : List (Fin (2*(2*(2*399))) → K)) (ms1 : List (Fin (2*(2*399)) → K))
  (ms2 : List (Fin (2*399) → K)) (ms3 : List (Fin 399 → K))

/-- The public parameters of the opening are valid. -/
structure Setup (μ : Nat) : Prop where
  nd : dom.Nodup
  sz : dom.length = q
  all : ∀ x, x ∈ dom
  word : work.length = 2^64
  gate1 : (work.filter pass1).length ≤ 2^49
  gate2 : (work.filter pass2).length ≤ 2^51
  gateQ : (work.filter passQ).length ≤ 2^46
  gateS : (work.filter passS).length ≤ 2^55
  g1 : (work.filter p1).length ≤ 2^47
  g2 : (work.filter p2).length ≤ 2^55
  gq : (work.filter pq).length ≤ 2^46
  nc : ∀ c ∈ code, c ≠ 0
  depth : code.length = 13
  nb : ∀ c ∈ bind, c ≠ 0
  depthb : bind.length = 13
  len0 : deep0.length = 13
  len1 : deep1.length = 15
  len2 : deep2.length = 14
  len3 : deep3.length = 13
  np0 : ∀ c ∈ deep0, c ≠ 0
  np1 : ∀ c ∈ deep1, c ≠ 0
  np2 : ∀ c ∈ deep2, c ≠ 0
  np3 : ∀ c ∈ deep3, c ≠ 0
  uniq16 : msgs16.Nodup
  full16 : ∀ u, u ∈ msgs16
  uniq0 : msgs0.Nodup
  full0 : ∀ u, u ∈ msgs0
  uniq1 : msgs1.Nodup
  full1 : ∀ u, u ∈ msgs1
  uniq2 : msgs2.Nodup
  full2 : ∀ u, u ∈ msgs2
  uniq3 : msgs3.Nodup
  full3 : ∀ u, u ∈ msgs3
  nr : rs.length = n
  dr : rs.Nodup
  nz2 : ∀ c ∈ code2, c ≠ 0
  depth2 : code2.length = 9
  l0 : e0.length = 12
  l1 : e1.length = 11
  l2 : e2.length = 10
  l3 : e3.length = 9
  q0 : ∀ c ∈ e0, c ≠ 0
  q1 : ∀ c ∈ e1, c ≠ 0
  q2 : ∀ c ∈ e2, c ≠ 0
  q3 : ∀ c ∈ e3, c ≠ 0
  u0 : ms0.Nodup
  f0 : ∀ u, u ∈ ms0
  u1 : ms1.Nodup
  f1 : ∀ u, u ∈ ms1
  u2 : ms2.Nodup
  f2 : ∀ u, u ∈ ms2
  u3 : ms3.Nodup
  f3 : ∀ u, u ∈ ms3
  nr2 : rs2.length = AgreementLoss2.n
  dr2 : rs2.Nodup
  ansNd : ans.Nodup
  cap : ∀ d, (mentions d).length ≤ μ
  one : 1 ≤ μ
  leafInj : ∀ r r', leafP r = leafP r' → r = r'
  nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r'
  nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r)

/-- All tapes of length `m`. -/
def tapes (m : Nat) : List (List (HSym U K A)) :=
  OracleRounds.seqs (hanswers dom rs rs2 work ans) m

open Classical in
/-- The tapes on which the strategy's memo holds an accepted opening of a
false claim against the words its own hashes fix (`FullSided.SWin`). -/
noncomputable def accepting [DecidableEq (HPt K A D)]
    (s : OracleRounds.Strat (HPt K A D × Bool) (HSym U K A)) (m : Nat) :
    List (List (HSym U K A)) :=
  (tapes dom rs rs2 work ans m).filter (fun t =>
    decide (SWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
      code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0
      ms1 ms2 ms3 (OracleRounds.run s [] t)))

set_option linter.unusedSectionVars false in
/-- Soundness of the BEEP opening. For valid public parameters and any
strategy of at most `T` asks, `q * H` times the accepting tapes is at
most `T * H + q * T * (μ + (μ+1) T)` times all tapes: a fraction
`T / 2^128 + T (μ + (μ+1) T) / H`, with `q = 2^128` and `H` the number
of digests. -/
theorem beepOpeningSound [DecidableEq (HPt K A D)] (μ : Nat)
    (h : Setup dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP code
      bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2
      ms3 μ)
    (s : OracleRounds.Strat (HPt K A D × Bool) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length * (accepting dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions
      leafP nodeP ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
      msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 s m).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) * (tapes dom rs rs2 work ans m).length :=
  fullHashSided dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP ev ev2
    idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3
    ms0 ms1 ms2 ms3 h.nd h.sz h.all h.word h.gate1 h.gate2 h.gateQ h.gateS h.g1 h.g2 h.gq h.nc
    h.depth h.nb h.depthb h.len0 h.len1 h.len2 h.len3 h.np0 h.np1 h.np2 h.np3 h.uniq16 h.full16
    h.uniq0 h.full0 h.uniq1 h.full1 h.uniq2 h.full2 h.uniq3 h.full3 h.nr h.dr h.nz2 h.depth2
    h.l0 h.l1 h.l2 h.l3 h.q0 h.q1 h.q2 h.q3 h.u0 h.f0 h.u1 h.f1 h.u2 h.f2 h.u3 h.f3 h.nr2 h.dr2
    h.ansNd μ h.cap h.one h.leafInj h.nodeInj h.nodeMentions s T within m

set_option linter.unusedSectionVars false in
/-- With 256-bit digests, at most two digests written in a hashed point,
and at most 2^126 asks: `2^127` times the accepting tapes is at most `T`
times all tapes. -/
theorem beepOpeningSound256 [DecidableEq (HPt K A D)]
    (h : Setup dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP code
      bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2
      ms3 2)
    (digests : ans.length = 2^256)
    (s : OracleRounds.Strat (HPt K A D × Bool) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (few : T ≤ 2^126) (m : Nat) :
    2^127 * (accepting dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP
      ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0
      e1 e2 e3 ms0 ms1 ms2 ms3 s m).length ≤ T * (tapes dom rs rs2 work ans m).length := by
  have main := beepOpeningSound dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions
    leafP nodeP ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
    code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 2 h s T within m
  generalize (accepting dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP
    nodeP ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2
    e0 e1 e2 e3 ms0 ms1 ms2 ms3 s m).length = W at main ⊢
  generalize (tapes dom rs rs2 work ans m).length = N at main ⊢
  rw [digests] at main
  have a : 2 + (2+1) * T ≤ 2^128 := by
    have t3 : (2+1) * T ≤ (2+1) * 2^126 := Nat.mul_le_mul_left _ few
    exact Nat.le_trans (Nat.add_le_add_left t3 2) (by decide)
  have k1 : q * (T * (2 + (2+1) * T)) ≤ T * 2^256 := by
    have b : q * (T * (2 + (2+1) * T)) ≤ q * (T * 2^128) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
    have e : q * (T * 2^128) = T * 2^256 := by
      show 2^128 * (T * 2^128) = T * 2^256
      rw [show (2:Nat)^256 = 2^128 * 2^128 by decide]
      ac_rfl
    rw [e] at b
    exact b
  have k2 : q * 2^256 * W ≤ (T * 2^256 + T * 2^256) * N :=
    Nat.le_trans main (Nat.mul_le_mul_right _ (Nat.add_le_add_left k1 _))
  have e1 : q * 2^256 * W = 2^256 * (2 * (2^127 * W)) := by
    show 2^128 * 2^256 * W = _
    rw [show (2:Nat)^128 = 2 * 2^127 by decide]
    ac_rfl
  have e2 : (T * 2^256 + T * 2^256) * N = 2^256 * (2 * (T * N)) := by
    rw [← Nat.two_mul]
    ac_rfl
  rw [e1,e2] at k2
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left k2 (by decide)) (by decide)

#print axioms beepOpeningSound
#print axioms beepOpeningSound256
end Sound
end BeepSound
