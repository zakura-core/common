/-
RootPoints • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of both levels' modules, FullHash, MerkleStable>
lean -DwarningAsError=true RootPoints.lean

The whole BEEP opening with challenge points that name only what a
transcript has absorbed.

In `FullHash` a challenge point is `chal defined rt p`: it names the
partial word it is read against (`defined`, and the rows inside `p`), and
a second-level point names the second tree's defined rows. A transcript
names no word. It absorbs roots and messages. Here a challenge point is
`chal n`, with `n` in any type `N` the caller chooses for "what the
transcript has absorbed", and the point of the opening that `n` stands
for is computed when it is asked, from the memo before it:

    real : (memo of digests so far) → N → (defined rows) × (point of the opening)

The error of an ask is the error of that computed point (`gstep`), or a
digest that the memo already holds or names, as in `FullHash`.

What the caller owes for `real` is one property, `Stable`: in a clean
memo, what `real` computes for `n` just before `chal n` is asked is what
it computes at the end. The generic theorem `rootFull` then has the bound
of `FullHash.fullHash`,

    q * H * (accepting tapes) ≤ (T * H + q * (T * (μ + (μ+1) * T))) * (tapes),

with a win that reads everything off the memo at the end: no cut, no
word named by a point.

Two instances discharge `Stable`.

1. Named by roots (`rootReal`, `rootStable`, `rootSound`). `N` is any
   type with `root1 : N → A`, `root2 : N → Option A` and
   `interp : word1 → word2 → N → point`. A point mentions its roots. The
   words are read off the memo under those roots, a point with no second
   root getting an empty second word. `Stable` is the stability of a tree
   under a named root (`MerkleStable.definedAsked`, `halfAsked`).

2. Named by the transcript's state (`chainReal`, `chainStable`,
   `chainSound`). `N` is `A`: a challenge point names one digest, the
   state of the transcript. What was absorbed to reach it from the start
   state `d0` is read off the memo (`itemsOf`), the roots are those among
   the absorbed items, the words are read under them, and
   `interpI : word1 → word2 → Option (List I) → point` reads the items.
   `Stable` is `MerkleOracle.reachUnique` with `reachAsked`: once a point
   names a state, the list of items that leads to it neither appears nor
   changes. So "the transcript determines each point's data" is a fact of
   a clean memo, and the win is a condition on the states the memo holds.

The win (`GWin`). There are two roots, each mentioned by some entry of
the memo, such that the challenge points of the memo, each read with
`real` at the end, are an accepted opening of a false claim in the sense
of `FullHash.Body`: the first tree's word and openings read off the memo
under the first root, the second tree's under the second.

What a point is. `interp` and `interpI` are parameters: the theorems
hold for every way of reading a point of the opening out of what was
absorbed and the committed words. That the Rust's verifier is one such
reading, with `FullHash.Body` its accepting condition, is the
correspondence, outside this file. The chain condition inside `Body`
(`Fold15Opening.InMemo`: each point at the history its own answers give)
is then a statement about what `interp` returns for the absorbed items.

Model, otherwise as `FullHash`: one answer of a tape is a pair (the
opening's answer, a digest); one budget `T` for every ask; a work word
and its challenge are one answer of one point (the two-oracle form of
`FullSided` is not redone here).

Assumed or outside
* BLAKE2s with its personalization tags is the digest oracle, and the
  challenge and work oracles are independent of it.
* The multiproof check as single paths.
* That a transcript step's point mentions the roots among the item it
  absorbs (`rootMentions`), and the state it starts from.
* The outer protocol, the Rust-to-model correspondence, sizes other than
  the two checked.
-/
import FullHash
import MerkleStable

namespace RootPoints
open Fold15 Adaptive AgreementLoss L2Sound L2MaskedSound

/-- The points of the oracle: a challenge point names what a transcript
has absorbed; a digest point is a leaf, a tree node or a transcript step. -/
inductive GPt (N D : Type) where
  | chal (n : N) : GPt N D
  | dig (d : D) : GPt N D

section Generic
open Lean.Grind
variable {K U A D R N : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (ans : List A) (mentions : D → List A) (ment : N → List A)
variable (real : List (GPt N D × A) → N → (K → Bool) × MAPt K)

/-- The digests a point mentions. -/
def gment : GPt N D → List A
  | .chal n => ment n
  | .dig d => mentions d

/-- A memo as a memo of digests. -/
def gview (m : List (GPt N D × FullHash.HSym U K A)) : List (GPt N D × A) :=
  m.map (fun e => (e.1,e.2.2))

/-- An answer that is an error of the point of the opening that a
challenge point stands for, computed from the memo before it. -/
noncomputable def gchal (m : List (GPt N D × FullHash.HSym U K A)) (p : GPt N D)
    (x : FullHash.HSym U K A) : Bool :=
  match p with
  | .chal n => mabad dom rs rs2 (real (gview m) n).1 pass1 pass2 passQ passS p1 p2 pq
      (real (gview m) n).2 x.1
  | .dig _ => false

/-- An answer that is such an error, or whose digest is one the memo
before it already holds or names. -/
noncomputable def gstep (m : List (GPt N D × FullHash.HSym U K A)) (p : GPt N D)
    (x : FullHash.HSym U K A) : Bool :=
  gchal dom rs rs2 pass1 pass2 passQ passS p1 p2 pq real m p x ||
    MerkleOracle.cleanStep (gment mentions ment) (gview m) p x.2

set_option linter.unusedSectionVars false in
theorem gmentCap (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (capN : ∀ n, (ment n).length ≤ μ) (p : GPt N D) :
    (gment mentions ment p).length ≤ μ := by
  cases p with
  | chal n => exact capN n
  | dig d => exact cap d

set_option linter.unusedSectionVars false in
/-- The fraction of one ask, at the memo it is asked in. -/
theorem gbound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (capN : ∀ n, (ment n).length ≤ μ)
    (m : List (GPt N D × FullHash.HSym U K A)) (p : GPt N D) :
    2^250 * q * ans.length * ((FullHash.hanswers dom rs rs2 work ans).filter
      (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real m p)).length ≤
      ((2^250 * ans.length + 2^250 * q * μ) + 2^250 * q * (μ+1) * m.length) *
        (FullHash.hanswers dom rs rs2 work ans).length := by
  have f := OpeningHash.filterOr (FullHash.hanswers dom rs rs2 work ans)
    (gchal dom rs rs2 pass1 pass2 passQ passS p1 p2 pq real m p)
    (fun x => MerkleOracle.cleanStep (gment mentions ment) (gview m) p x.2)
  have h1 : 2^250 * q * ((FullHash.hanswers dom rs rs2 work ans).filter
      (gchal dom rs rs2 pass1 pass2 passQ passS p1 p2 pq real m p)).length ≤
      2^250 * (FullHash.hanswers dom rs rs2 work ans).length := by
    cases p with
    | chal nn =>
      have b := mabound dom rs rs2 (real (gview m) nn).1 work pass1 pass2 passQ passS p1 p2 pq
        nd sz all word gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 (real (gview m) nn).2
      have c := Fold15Opening.leftCap (aanswers dom rs rs2 work) ans
        (mabad dom rs rs2 (real (gview m) nn).1 pass1 pass2 passQ passS p1 p2 pq
          (real (gview m) nn).2) _ _ b
      exact Nat.le_trans c (Nat.mul_le_mul_right _ (maeMax _))
    | dig d =>
      have z : ((FullHash.hanswers dom rs rs2 work ans).filter
          (gchal dom rs rs2 pass1 pass2 passQ passS p1 p2 pq real m
            (GPt.dig d : GPt N D))).length = 0 := OpeningHash.filterFalse _
      rw [z]
      exact Nat.zero_le _
  have h2 : ans.length * ((FullHash.hanswers dom rs rs2 work ans).filter
      (fun x => MerkleOracle.cleanStep (gment mentions ment) (gview m) p x.2)).length ≤
      (μ + (μ+1) * m.length) * (FullHash.hanswers dom rs rs2 work ans).length := by
    have fm := MerkleOracle.filterMem ans ansNd
      (MerkleOracle.targets (gment mentions ment) (gview m) p)
    have tl := MerkleOracle.targetsLen (gment mentions ment) μ
      (gmentCap mentions ment μ cap capN) (gview m) p
    have lv : (gview m).length = m.length := List.length_map _
    rw [lv] at tl
    have base : ans.length * (ans.filter
        (MerkleOracle.cleanStep (gment mentions ment) (gview m) p)).length ≤
        (μ + (μ+1) * m.length) * ans.length := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_trans fm tl)
    exact Fold15Opening.rightCap (aanswers dom rs rs2 work) ans
      (MerkleOracle.cleanStep (gment mentions ment) (gview m) p) _ _ base
  exact OpeningHash.arith _ _ _ _ _ μ m.length f h1 h2

set_option linter.unusedSectionVars false in
/-- An entry that was an error at the memo before it. -/
theorem stepAt (step : List (GPt N D × FullHash.HSym U K A) → GPt N D →
      FullHash.HSym U K A → Bool)
    (post pre : List (GPt N D × FullHash.HSym U K A)) (p : GPt N D) (x : FullHash.HSym U K A)
    (b : step pre p x = true) : MerkleOracle.anyStep step (post ++ (p,x)::pre) = true := by
  induction post with
  | nil =>
    show (step pre p x || MerkleOracle.anyStep step pre) = true
    rw [b]
    rfl
  | cons e post ih =>
    obtain ⟨p',x'⟩ := e
    show (step (post ++ (p,x)::pre) p' x' ||
      MerkleOracle.anyStep step (post ++ (p,x)::pre)) = true
    rw [ih]
    simp

set_option linter.unusedSectionVars false in
/-- A memo with no ask in error is clean as a memo of digests. -/
theorem gcleanOf (memo : List (GPt N D × FullHash.HSym U K A))
    (h : MerkleOracle.anyStep
      (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real) memo = false) :
    MerkleOracle.Clean (gment mentions ment) (gview memo) := by
  unfold MerkleOracle.Clean
  induction memo with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨p,x⟩ := e
    have h' : (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real m p x ||
        MerkleOracle.anyStep
          (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real) m) = false := h
    have s1 : gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real m p x =
        false := by
      cases c : gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real m p x
      · rfl
      · rw [c] at h'
        cases h'
    have s2 : MerkleOracle.anyStep
        (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real) m = false := by
      rw [s1] at h'
      simpa using h'
    have c1 : MerkleOracle.cleanStep (gment mentions ment) (gview m) p x.2 = false := by
      unfold gstep at s1
      cases c : MerkleOracle.cleanStep (gment mentions ment) (gview m) p x.2
      · rfl
      · rw [c] at s1
        simp at s1
    show (MerkleOracle.cleanStep (gment mentions ment) (gview m) p x.2 ||
      MerkleOracle.anyStep (MerkleOracle.cleanStep (gment mentions ment)) (gview m)) = false
    rw [c1,ih s2]
    rfl

/-- What `real` owes. In a clean memo of digests, what it computes for
`n` from the memo just before the entry of `chal n` is what it computes
from the whole memo. -/
def Stable : Prop :=
  ∀ (post pre : List (GPt N D × A)) (n : N) (a : A),
    MerkleOracle.Clean (gment mentions ment) (post ++ (GPt.chal n,a)::pre) →
    real pre n = real (post ++ (GPt.chal n,a)::pre) n

/-- The challenge points of a memo, each as the point of the opening that
`real` computes at the end, with the opening's part of its answer; those
read against the defined rows `d1`. -/
noncomputable def projG (d1 : K → Bool) (memo : List (GPt N D × FullHash.HSym U K A)) :
    List (MAPt K × ASym U K) :=
  memo.filterMap (fun e => match e.1 with
    | .chal n =>
      @ite _ ((real (gview memo) n).1 = d1) (Classical.propDecidable _)
        (some ((real (gview memo) n).2,e.2.1)) none
    | .dig _ => none)

set_option linter.unusedSectionVars false in
theorem projGOf (d1 : K → Bool) (memo : List (GPt N D × FullHash.HSym U K A))
    (pa : MAPt K × ASym U K) (h : pa ∈ projG real d1 memo) :
    ∃ (n : N) (x : FullHash.HSym U K A), (GPt.chal n,x) ∈ memo ∧
      (real (gview memo) n).1 = d1 ∧ (real (gview memo) n).2 = pa.1 ∧ pa.2 = x.1 := by
  obtain ⟨⟨pt,x⟩,hm,e⟩ := List.mem_filterMap.mp h
  cases pt with
  | chal n =>
    by_cases c : (real (gview memo) n).1 = d1
    · have t : @ite _ ((real (gview memo) n).1 = d1) (Classical.propDecidable _)
          (some ((real (gview memo) n).2,x.1)) none = some pa := e
      rw [@if_pos _ (Classical.propDecidable _) c] at t
      cases t
      exact ⟨n,x,hm,c,rfl,rfl⟩
    · have t : @ite _ ((real (gview memo) n).1 = d1) (Classical.propDecidable _)
          (some ((real (gview memo) n).2,x.1)) none = some pa := e
      rw [@if_neg _ (Classical.propDecidable _) c] at t
      cases t
  | dig d => cases e

end Generic

section Sound
open Lean.Grind
variable {K U A D R N : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (ans : List A) (mentions : D → List A) (ment : N → List A)
variable (real : List (GPt N D × A) → N → (K → Bool) × MAPt K)
variable (leafP : R → D) (nodeP : A → A → D)
variable (ev ev2 : R → Fin (2*(2*(2*(2*1)))) → K) (idx idx2 : K → List Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
variable (code2 e0 e1 e2 e3 : List K)
  (ms0 : List (Fin (2*(2*(2*399))) → K)) (ms1 : List (Fin (2*(2*399)) → K))
  (ms2 : List (Fin (2*399) → K)) (ms3 : List (Fin 399 → K))

/-- A leaf as a point of the oracle. -/
def leafG (r : R) : GPt N D := .dig (leafP r)
/-- A tree node as a point of the oracle. -/
def nodeG (l r : A) : GPt N D := .dig (nodeP l r)

/-- The rows a memo of digests has a leaf for, under a root. -/
noncomputable def definedV (ix : K → List Bool) (v : List (GPt N D × A)) (rt : A) : K → Bool :=
  MerkleOracle.definedAt (leafG (N := N) leafP) (nodeG (N := N) nodeP) ix v rt

/-- Their sixteen lane values as `e` reads a leaf, zero where there is no
leaf. -/
noncomputable def rowsV (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (v : List (GPt N D × A)) (rt : A) : K → Fin (2*(2*(2*(2*1)))) → K :=
  MerkleOracle.halfAt (leafG (N := N) leafP) (nodeG (N := N) nodeP) ix e v rt

/-- The openings the verifier accepts in a memo of digests under a root. -/
def openedV [DecidableEq (GPt N D)] (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (v : List (GPt N D × A)) (rt : A) :
    K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop :=
  fun r w dv => MerkleOracle.Opened (leafG (N := N) leafP) (nodeG (N := N) nodeP) e
    (fun _ _ => (0 : K)) ix v rt r w dv

set_option linter.unusedSectionVars false in
/-- `Extracts` for a tree, from a clean memo of digests in which some
point mentions the tree's root. The word and the openings are both read
off the whole memo. -/
theorem gExtracts1 [DecidableEq (GPt N D)]
    (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (v : List (GPt N D × A)) (rt : A)
    (clean : MerkleOracle.Clean (gment mentions ment) v)
    (rooted : ∃ p a, (p,a) ∈ v ∧ rt ∈ gment mentions ment p) :
    Fold15.Extracts (definedV leafP nodeP ix v rt) (rowsV leafP nodeP e ix v rt)
      (fun _ _ => (0 : K)) (openedV leafP nodeP e ix v rt) := by
  have clean' : MerkleOracle.Clean (gment mentions ment) (([] : List (GPt N D × A)) ++ v) :=
    clean
  have x := MerkleOracle.extractsRows (gment mentions ment)
    (leafG (N := N) leafP) (nodeG (N := N) nodeP) e ix
    (fun r r' h => leafInj r r' (GPt.dig.inj h))
    (fun l r l' r' h => nodeInj l r l' r' (GPt.dig.inj h))
    (fun l r => nodeMentions l r)
    ([] : List (GPt N D × A)) v clean' rt rooted
  exact x

set_option linter.unusedSectionVars false in
/-- The same for the second level's copy of `Extracts`. -/
theorem gExtracts2 [DecidableEq (GPt N D)]
    (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (v : List (GPt N D × A)) (rt : A)
    (clean : MerkleOracle.Clean (gment mentions ment) v)
    (rooted : ∃ p a, (p,a) ∈ v ∧ rt ∈ gment mentions ment p) :
    Fold152.Extracts (definedV leafP nodeP ix v rt) (rowsV leafP nodeP e ix v rt)
      (fun _ _ => (0 : K)) (openedV leafP nodeP e ix v rt) := by
  have x := gExtracts1 mentions ment leafP nodeP e ix leafInj nodeInj nodeMentions v rt clean
    rooted
  intro r w dv op
  exact x r w dv op

/-- The verifier accepts an opening of a false claim against the words
its own hashes fix. There are two roots, each mentioned by some entry of
the memo, such that the challenge points of the memo, read with `real` at
the end, have the body of `FullHash`: each tree's word and openings are
read off the memo at the end under its root. -/
def GWin [DecidableEq (GPt N D)] (memo : List (GPt N D × FullHash.HSym U K A)) : Prop :=
  ∃ (rt1 rt2 : A),
    (∃ en ∈ memo, rt1 ∈ gment mentions ment en.1) ∧
    (∃ en ∈ memo, rt2 ∈ gment mentions ment en.1) ∧
    FullHash.Body rs rs2 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2 deep3
      msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
      (definedV leafP nodeP idx (gview memo) rt1) (rowsV leafP nodeP ev idx (gview memo) rt1)
      (openedV leafP nodeP ev idx (gview memo) rt1)
      (definedV leafP nodeP idx2 (gview memo) rt2) (rowsV leafP nodeP ev2 idx2 (gview memo) rt2)
      (openedV leafP nodeP ev2 idx2 (gview memo) rt2)
      (projG real (definedV leafP nodeP idx (gview memo) rt1) memo)

set_option linter.unusedSectionVars false in
/-- A win has, somewhere in its memo, an ask in error. -/
theorem gwinBad [DecidableEq (GPt N D)]
    (stable : Stable mentions ment real)
    (nd : dom.Nodup) (sz : dom.length = q)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nb : ∀ c ∈ bind, c ≠ 0) (depthb : bind.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nz2 : ∀ c ∈ code2, c ≠ 0) (depth2 : code2.length = 9)
    (l0 : e0.length = 12) (l1 : e1.length = 11) (l2 : e2.length = 10) (l3 : e3.length = 9)
    (q0 : ∀ c ∈ e0, c ≠ 0) (q1 : ∀ c ∈ e1, c ≠ 0) (q2 : ∀ c ∈ e2, c ≠ 0) (q3 : ∀ c ∈ e3, c ≠ 0)
    (u0 : ms0.Nodup) (f0 : ∀ u, u ∈ ms0) (u1 : ms1.Nodup) (f1 : ∀ u, u ∈ ms1)
    (u2 : ms2.Nodup) (f2 : ∀ u, u ∈ ms2) (u3 : ms3.Nodup) (f3 : ∀ u, u ∈ ms3)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (memo : List (GPt N D × FullHash.HSym U K A))
    (from_tape : ∀ en ∈ memo, en.2 ∈ FullHash.hanswers dom rs rs2 work ans)
    (win : GWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real leafP nodeP ev ev2
      idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2
      e3 ms0 ms1 ms2 ms3 memo) :
    MerkleOracle.anyStep
      (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real) memo = true := by
  cases noErr : MerkleOracle.anyStep
      (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real) memo with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨rt1,rt2,rooted1,rooted2,body⟩ := win
    have clean := gcleanOf dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real memo
      noErr
    have rootedV : ∀ rt : A, (∃ en ∈ memo, rt ∈ gment mentions ment en.1) →
        ∃ p a, (p,a) ∈ gview memo ∧ rt ∈ gment mentions ment p := by
      intro rt ⟨en,he,hr⟩
      exact ⟨en.1,en.2.2,List.mem_map.mpr ⟨en,he,rfl⟩,hr⟩
    have ex1 := gExtracts1 mentions ment leafP nodeP ev idx leafInj nodeInj nodeMentions
      (gview memo) rt1 clean (rootedV rt1 rooted1)
    have ex2 := gExtracts2 mentions ment leafP nodeP ev2 idx2 leafInj nodeInj nodeMentions
      (gview memo) rt2 clean (rootedV rt2 rooted2)
    have tape : ∀ pa ∈ projG real (definedV leafP nodeP idx (gview memo) rt1) memo,
        pa.2 ∈ aanswers dom rs rs2 work := by
      intro pa hpa
      obtain ⟨nn,x,hx,_,_,e⟩ := projGOf real _ memo pa hpa
      rw [e]
      have t := from_tape _ hx
      obtain ⟨x1,x2⟩ := x
      exact (Fold15Oracle.pairsMem _ _ _ _ t).1
    have bad := FullHash.bodyBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq code bind
      deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
      nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0
      uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1
      u2 f2 u3 f3 nr2 dr2 _ _ _ _ _ _ ex1 ex2 _ tape body
    unfold OracleRounds.hasBad at bad
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp bad
    obtain ⟨nn,x,hx,ed,ep,ex⟩ := projGOf real _ memo pa hpa
    obtain ⟨post,pre,cut⟩ := List.append_of_mem hx
    have vcut : gview memo = gview post ++ (GPt.chal nn,x.2)::gview pre := by
      rw [cut]
      simp [gview]
    have st := stable (gview post) (gview pre) nn x.2 (vcut ▸ clean)
    rw [← vcut] at st
    have b : gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real pre
        (GPt.chal nn) x = true := by
      have g : gchal dom rs rs2 pass1 pass2 passQ passS p1 p2 pq real pre (GPt.chal nn) x =
          true := by
        show mabad dom rs rs2 (real (gview pre) nn).1 pass1 pass2 passQ passS p1 p2 pq
          (real (gview pre) nn).2 x.1 = true
        rw [st,ed,ep,← ex]
        exact bpa
      unfold gstep
      rw [g]
      rfl
    have t := stepAt (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real)
      post pre (GPt.chal nn) x b
    rw [← cut,noErr] at t
    cases t

set_option linter.unusedSectionVars false in
/-- The count of tapes with an ask in error. -/
theorem gcombined [DecidableEq (GPt N D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (capN : ∀ n, (ment n).length ≤ μ)
    (s : OracleRounds.Strat (GPt N D) (FullHash.HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^250 * q * ans.length *
      ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter
        (fun t => MerkleOracle.anyStep
          (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real)
          (OracleRounds.run s [] t))).length ≤
      T * ((2^250 * ans.length + 2^250 * q * μ) + 2^250 * q * (μ+1) * T) *
        (OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).length :=
  MerkleOracle.memoMax (FullHash.hanswers dom rs rs2 work ans)
    (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real)
    (2^250 * q * ans.length) (2^250 * ans.length + 2^250 * q * μ) (2^250 * q * (μ+1))
    (gbound dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions ment real nd sz all
      word gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 ansNd μ cap capN)
    s T within m

set_option linter.unusedSectionVars false in
open Classical in
/-- The whole opening, challenge points naming only what a transcript
absorbed. For any `real` that is `Stable`, and any strategy of at most
`T` asks of either kind, `q * H` times the tapes on which the verifier
accepts an opening of a false claim against the words its own hashes fix
is at most `T * H + q * T * (μ + (μ+1) T)` times all tapes. -/
theorem rootFull [DecidableEq (GPt N D)]
    (stable : Stable mentions ment real)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nb : ∀ c ∈ bind, c ≠ 0) (depthb : bind.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nz2 : ∀ c ∈ code2, c ≠ 0) (depth2 : code2.length = 9)
    (l0 : e0.length = 12) (l1 : e1.length = 11) (l2 : e2.length = 10) (l3 : e3.length = 9)
    (q0 : ∀ c ∈ e0, c ≠ 0) (q1 : ∀ c ∈ e1, c ≠ 0) (q2 : ∀ c ∈ e2, c ≠ 0) (q3 : ∀ c ∈ e3, c ≠ 0)
    (u0 : ms0.Nodup) (f0 : ∀ u, u ∈ ms0) (u1 : ms1.Nodup) (f1 : ∀ u, u ∈ ms1)
    (u2 : ms2.Nodup) (f2 : ∀ u, u ∈ ms2) (u3 : ms3.Nodup) (f3 : ∀ u, u ∈ ms3)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (capN : ∀ n, (ment n).length ≤ μ)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (s : OracleRounds.Strat (GPt N D) (FullHash.HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length *
      ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter (fun t =>
        decide (GWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real leafP nodeP ev
          ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0
          e1 e2 e3 ms0 ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) *
        (OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).length := by
  have b := gcombined dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions ment real
    nd sz all word gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 ansNd μ cap capN s T within m
  have sub : ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter (fun t =>
      decide (GWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real leafP nodeP ev
        ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0
        e1 e2 e3 ms0 ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter
        (fun t => MerkleOracle.anyStep
          (gstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions ment real)
          (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply gwinBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions ment real leafP
      nodeP ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
      code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 stable nd sz nc depth nb depthb len0 len1 len2 len3 np0
      np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2 depth2
      l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2 leafInj nodeInj nodeMentions
    · exact OracleRounds.runAns (fun x => x ∈ FullHash.hanswers dom rs rs2 work ans) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  rw [OpeningHash.split] at b
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ sub) b

#print axioms gbound
#print axioms gwinBad
#print axioms rootFull
end Sound
end RootPoints
