/-
OpeningHash • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of the Fold15 modules, MerkleOracle and MerkleExtracts>
lean -DwarningAsError=true OpeningHash.lean

The digest oracle among the opening's points. `Fold15Sound.soundMasked`
bounds an adversary against a commitment that fixes only some rows, and
takes as a hypothesis `Extracts`: an opening the verifier accepts is of a
row that was fixed with the root, and carries its values. `MerkleOracle`
proves that of a clean memo of a digest oracle. Here the two oracles are
one: one adversary, one tape, one count of asks. The hypothesis is gone,
and the hash's part is a second summand.

The model
* Points (`CPt`). `chal defined rt p` is a point `p` of the opening
  (`Fold15Sound.SPt`: the binding points, the first batch, the three
  messages of each fold, the pins, the queried rows, the switch's batch)
  of a transcript that has absorbed the root `rt`, for the partial word
  whose defined rows are `defined`. `dig d` is a point of the digest
  oracle: a leaf, a tree node, a transcript step.
* Answers (`CSym`): a pair of the opening's answer and a digest, uniform
  on `pairs (sanswers ..) ans`, `ans` the digests without repeats. A
  challenge point reads the first part and a digest point the second. The
  digest of an answer at a challenge point is read by nothing, and is
  still kept apart from every other digest by cleanliness (below), which
  costs that ask the same fraction as a digest ask.
* Mentions (`cment`). A challenge point mentions its root. A digest point
  mentions what `mentions` gives: a node its two children, a transcript
  step the state it starts from. At most `μ` each, `1 ≤ μ`.
* One budget: `T` counts every ask of the strategy, of either kind,
  repeats included. The verifier's own asks, its tree hashes among them,
  are asks of the strategy.
* Time. A memo lists its entries newest first, and the memo at an earlier
  moment of a run is a tail of the memo at the end. "The root is fixed" at
  a cut `memo = ext ++ m0` whose older part `m0` has a point that mentions
  the root: the first challenge point of that root (the binding points'
  transcript absorbs it), or a digest point that carries it.

The win (`CWin`). There is a cut `ext ++ m0` of the memo at the end and a
root `rt` that a point of `m0` mentions, such that with
  `defined := definedAt .. (view m0) rt`   the rows `m0` has a leaf for,
  `rows    := halfAt .. ev (view m0) rt`   their values,
  `opened  := Opened .. (view memo) rt`    the openings whose tree hashes
                                           are in the memo at the end and
                                           lead to `rt`,
the challenge points of the memo that carry (`defined`, `rt`) are a win
`Fold15Sound.MSWin`: the binding points, a claim that is false for the
message they bind among those near the partial word, the first level's
chain, the switch with 35 rows that open in the sense of `opened`, every
work word passing, and a second level that does not start doomed. Any cut
that has the root in its older part will do; the moment the root is first
mentioned is one. `idx r` is the place of the row point `r` in the tree,
as a list of turns from the root, and `ev` reads a leaf's sixteen lane
values; both are the caller's.

Proved
* `cbound`       at a memo `m`, the answers that are an error of the
                 point or break cleanliness:
                 `2^250 q H * (errors) ≤
                    (2^250 H + 2^250 q μ + 2^250 q (μ+1) |m|) * (answers)`.
* `combined`     for at most `T` asks, the tapes on which some ask was
                 such an answer: `1/q` and `(μ + (μ+1) T)/H` for each ask.
* `cleanOf`, `extractsOf`
                 a memo with no such answer is clean in the sense of
                 `MerkleOracle`, and then `Fold15.Extracts` holds for
                 `defined`, `rows`, `opened` as above.
* `cwinBad`      a win has such an answer in its memo.
* `openingHash`  `q * H * (winning tapes) ≤
                    (T * H + q * (T * (μ + (μ+1) * T))) * (tapes)`,
                 that is `T / 2^128 + T (μ + (μ+1) T) / H`. The two
                 summands are kept apart: the first is `soundMasked`'s,
                 the second is `MerkleOracle.cleanBound`'s with `T` now
                 counting every ask.
* `numbers`      with tree nodes and nothing longer, `μ = 2`: the second
                 summand is `T (2 + 3 T) / H`.

With 256-bit digests the second summand is about `3 T^2 / 2^256`, which
is below `T / 2^128` only while `T` is below about `2^126`. It is a
birthday bound and no accounting removes the square.

Assumed or outside
* That BLAKE2s with its personalization tags is the digest oracle, and
  the transcript's expansion the challenge oracle, independent of it.
* That the real transcript's points are these: a challenge point here
  names its partial word, where the real one names a root. In a clean
  memo a root has one extracted word at a cut, and the win asks the
  points to carry that word. That an adversary gains nothing by a point
  that names another word is what the per-point errors give: every such
  point has its own fresh answer and its own fraction.
* `leafP`, `nodeP` injective, a node mentioning its children; a salted
  leaf's row data includes its salt.
* The multiproof check as single paths (a remark in `MerkleOracle`).
* The second tree's word is the adversary's (`defined2`, `recv2` inside
  `MSWin`): the statement stops at the second level's start, as
  `soundMasked` does. The second level's own openings are not extracted
  here.
* A work word and its challenge are one answer (`Fold15Sided` treats them
  apart for `soundMasked`; not combined with this file).
-/
import Fold15Sound
import MerkleExtracts

namespace OpeningHash
open Fold15 Adaptive AgreementLoss Fold15Sound

/-- The points of the combined oracle. -/
inductive CPt (K A D : Type) where
  | chal (defined : K → Bool) (rt : A) (p : SPt K) : CPt K A D
  | dig (d : D) : CPt K A D

/-- One answer of the tape: the opening's part and a digest. -/
abbrev CSym (U K A : Type) := SSym U K × A

/-! ### Counting -/

section Counting
variable {B : Type}

theorem filterOr (l : List B) (f g : B → Bool) :
    (l.filter (fun x => f x || g x)).length ≤ (l.filter f).length + (l.filter g).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    cases hf : f x <;> cases hg : g x <;> simp <;> omega

theorem filterFalse (l : List B) : (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp

end Counting

section Points
open Lean.Grind
variable {K U A D R : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
variable (ans : List A) (mentions : D → List A)

/-- The digests a point mentions: a challenge point its root. -/
def cment : CPt K A D → List A
  | .chal _ rt _ => [rt]
  | .dig d => mentions d

/-- The answers, uniform. -/
def canswers : List (CSym U K A) := pairs (sanswers dom rs work) ans

/-- A memo as a memo of digests: every entry with the digest of its
answer. -/
def view (m : List (CPt K A D × CSym U K A)) : List (CPt K A D × A) :=
  m.map (fun e => (e.1,e.2.2))

/-- An answer that is an error of a challenge point, for the partial word
the point names. -/
noncomputable def chalBad (p : CPt K A D) (x : CSym U K A) : Bool :=
  match p with
  | .chal defined _ p => msbad dom rs defined pass1 pass2 passQ passS p x.1
  | .dig _ => false

/-- An answer that is an error of its point, or whose digest is one the
memo before it already holds or names. -/
noncomputable def cstep (m : List (CPt K A D × CSym U K A)) (p : CPt K A D)
    (x : CSym U K A) : Bool :=
  chalBad dom rs pass1 pass2 passQ passS p x ||
    MerkleOracle.cleanStep (cment mentions) (view m) p x.2

set_option linter.unusedSectionVars false in
theorem cmentCap (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (p : CPt K A D) : (cment mentions p).length ≤ μ := by
  cases p with
  | chal defined rt p => exact one
  | dig d => exact cap d

set_option linter.unusedSectionVars false in
theorem arith (H N F F1 F2 μ L : Nat) (f : F ≤ F1 + F2)
    (h1 : 2^250 * q * F1 ≤ 2^250 * N) (h2 : H * F2 ≤ (μ + (μ+1) * L) * N) :
    2^250 * q * H * F ≤ ((2^250 * H + 2^250 * q * μ) + 2^250 * q * (μ+1) * L) * N := by
  have a1 : 2^250 * q * H * F ≤ 2^250 * q * H * (F1 + F2) := Nat.mul_le_mul_left _ f
  have a2 : 2^250 * q * H * (F1 + F2) = H * (2^250 * q * F1) + 2^250 * q * (H * F2) := by
    simp only [Nat.mul_add]
    ac_rfl
  have a3 : H * (2^250 * q * F1) ≤ H * (2^250 * N) := Nat.mul_le_mul_left _ h1
  have a4 : 2^250 * q * (H * F2) ≤ 2^250 * q * ((μ + (μ+1) * L) * N) :=
    Nat.mul_le_mul_left _ h2
  have a5 : H * (2^250 * N) + 2^250 * q * ((μ + (μ+1) * L) * N) =
      ((2^250 * H + 2^250 * q * μ) + 2^250 * q * (μ+1) * L) * N := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    ac_rfl
  rw [a2] at a1
  exact Nat.le_trans a1 (a5 ▸ Nat.add_le_add a3 a4)

set_option linter.unusedSectionVars false in
/-- The fraction of one ask, at the memo it is asked in: `1/q` for an
error of the point, and `(μ + (μ+1) |m|) / H` for a digest the memo
already holds or names. -/
theorem cbound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nr : rs.length = n) (dr : rs.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (m : List (CPt K A D × CSym U K A)) (p : CPt K A D) :
    2^250 * q * ans.length * ((canswers dom rs work ans).filter
      (cstep dom rs pass1 pass2 passQ passS mentions m p)).length ≤
      ((2^250 * ans.length + 2^250 * q * μ) + 2^250 * q * (μ+1) * m.length) *
        (canswers dom rs work ans).length := by
  have f := filterOr (canswers dom rs work ans)
    (chalBad dom rs pass1 pass2 passQ passS p)
    (fun x => MerkleOracle.cleanStep (cment mentions) (view m) p x.2)
  have h1 : 2^250 * q * ((canswers dom rs work ans).filter
      (chalBad dom rs pass1 pass2 passQ passS p)).length ≤
      2^250 * (canswers dom rs work ans).length := by
    cases p with
    | chal defined rt p =>
      have b := msbound dom rs defined work pass1 pass2 passQ passS nd sz all word gate1 gate2
        gateQ gateS nr dr p
      have c := Fold15Opening.leftCap (sanswers dom rs work) ans
        (msbad dom rs defined pass1 pass2 passQ passS p) _ _ b
      exact Nat.le_trans c (Nat.mul_le_mul_right _ (seMax p))
    | dig d =>
      have z : ((canswers dom rs work ans).filter
          (chalBad dom rs pass1 pass2 passQ passS (CPt.dig d : CPt K A D))).length = 0 :=
        filterFalse _
      rw [z]
      exact Nat.zero_le _
  have h2 : ans.length * ((canswers dom rs work ans).filter
      (fun x => MerkleOracle.cleanStep (cment mentions) (view m) p x.2)).length ≤
      (μ + (μ+1) * m.length) * (canswers dom rs work ans).length := by
    have fm := MerkleOracle.filterMem ans ansNd
      (MerkleOracle.targets (cment mentions) (view m) p)
    have tl := MerkleOracle.targetsLen (cment mentions) μ (cmentCap mentions μ cap one)
      (view m) p
    have lv : (view m).length = m.length := List.length_map _
    rw [lv] at tl
    have base : ans.length * (ans.filter
        (MerkleOracle.cleanStep (cment mentions) (view m) p)).length ≤
        (μ + (μ+1) * m.length) * ans.length := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_trans fm tl)
    exact Fold15Opening.rightCap (sanswers dom rs work) ans
      (MerkleOracle.cleanStep (cment mentions) (view m) p) _ _ base
  exact arith _ _ _ _ _ μ m.length f h1 h2

set_option linter.unusedSectionVars false in
/-- A memo with an error of a challenge point has an ask in error. -/
theorem stepMem (memo : List (CPt K A D × CSym U K A)) (p : CPt K A D) (x : CSym U K A)
    (h : (p,x) ∈ memo) (b : chalBad dom rs pass1 pass2 passQ passS p x = true) :
    MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) memo = true := by
  induction memo with
  | nil => cases h
  | cons e m ih =>
    obtain ⟨p',x'⟩ := e
    show (cstep dom rs pass1 pass2 passQ passS mentions m p' x' ||
      MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) m) = true
    rcases List.mem_cons.mp h with e | t
    · cases e
      simp [cstep,b]
    · rw [ih t]
      simp

set_option linter.unusedSectionVars false in
/-- A memo with no ask in error is clean as a memo of digests. -/
theorem cleanOf (memo : List (CPt K A D × CSym U K A))
    (h : MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) memo = false) :
    MerkleOracle.Clean (cment mentions) (view memo) := by
  unfold MerkleOracle.Clean
  induction memo with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨p,x⟩ := e
    have h' : (cstep dom rs pass1 pass2 passQ passS mentions m p x ||
        MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) m) = false := h
    have s1 : cstep dom rs pass1 pass2 passQ passS mentions m p x = false := by
      cases c : cstep dom rs pass1 pass2 passQ passS mentions m p x
      · rfl
      · rw [c] at h'
        cases h'
    have s2 : MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) m = false := by
      rw [s1] at h'
      simpa using h'
    have c1 : MerkleOracle.cleanStep (cment mentions) (view m) p x.2 = false := by
      unfold cstep at s1
      cases c : MerkleOracle.cleanStep (cment mentions) (view m) p x.2
      · rfl
      · rw [c] at s1
        simp at s1
    show (MerkleOracle.cleanStep (cment mentions) (view m) p x.2 ||
      MerkleOracle.anyStep (MerkleOracle.cleanStep (cment mentions)) (view m)) = false
    rw [c1,ih s2]
    rfl

/-- The challenge points of a memo that carry a partial word and a root,
each with the opening's part of its answer. -/
noncomputable def proj (defined : K → Bool) (rt : A)
    (memo : List (CPt K A D × CSym U K A)) : List (SPt K × SSym U K) :=
  memo.filterMap (fun e => match e.1 with
    | .chal d r p =>
      @ite _ (d = defined ∧ r = rt) (Classical.propDecidable _) (some (p,e.2.1)) none
    | .dig _ => none)

set_option linter.unusedSectionVars false in
theorem projOf (defined : K → Bool) (rt : A) (memo : List (CPt K A D × CSym U K A))
    (pa : SPt K × SSym U K) (h : pa ∈ proj defined rt memo) :
    ∃ x : CSym U K A, (CPt.chal defined rt pa.1,x) ∈ memo ∧ pa.2 = x.1 := by
  obtain ⟨⟨pt,x⟩,hm,e⟩ := List.mem_filterMap.mp h
  cases pt with
  | chal d r p =>
    by_cases c : d = defined ∧ r = rt
    · have e' : some (p,x.1) = some pa := by
        have t : @ite _ (d = defined ∧ r = rt) (Classical.propDecidable _) (some (p,x.1)) none =
            some pa := e
        rw [@if_pos _ (Classical.propDecidable _) c] at t
        exact t
      cases e'
      obtain ⟨rfl,rfl⟩ := c
      exact ⟨x,hm,rfl⟩
    · have t : @ite _ (d = defined ∧ r = rt) (Classical.propDecidable _) (some (p,x.1)) none =
          some pa := e
      rw [@if_neg _ (Classical.propDecidable _) c] at t
      cases t
  | dig d => cases e

end Points

section Sound
open Lean.Grind
variable {K U A D R : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
variable (ans : List A) (mentions : D → List A) (leafP : R → D) (nodeP : A → A → D)
variable (ev : R → Fin (2*(2*(2*(2*1)))) → K) (idx : K → List Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))

/-- A leaf as a point of the combined oracle. -/
def leafC (r : R) : CPt K A D := .dig (leafP r)
/-- A tree node as a point of the combined oracle. -/
def nodeC (l r : A) : CPt K A D := .dig (nodeP l r)

/-- The rows the older memo has a leaf for, under the root. -/
noncomputable def definedOf (m0 : List (CPt K A D × CSym U K A)) (rt : A) : K → Bool :=
  MerkleOracle.definedAt (leafC (K := K) (A := A) leafP) (nodeC (K := K) nodeP) idx (view m0) rt

/-- Their sixteen lane values, zero where there is no leaf. -/
noncomputable def rowsOf (m0 : List (CPt K A D × CSym U K A)) (rt : A) :
    K → Fin (2*(2*(2*(2*1)))) → K :=
  MerkleOracle.halfAt (leafC (K := K) (A := A) leafP) (nodeC (K := K) nodeP) idx ev (view m0) rt

/-- The openings the verifier accepts in a memo: a leaf at the row's
place whose tree hashes are in the memo and lead to the root. -/
def openedOf [DecidableEq (CPt K A D)] (memo : List (CPt K A D × CSym U K A)) (rt : A) :
    K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop :=
  fun r v dv => MerkleOracle.Opened (leafC (K := K) (A := A) leafP) (nodeC (K := K) nodeP) ev
    (fun _ _ => (0 : K)) idx (view memo) rt r v dv

set_option linter.unusedSectionVars false in
/-- `Extracts` from a memo with no ask in error, cut where a point of the
older part mentions the root. -/
theorem extractsOf [DecidableEq (CPt K A D)]
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (CPt K A D × CSym U K A)) (rt : A)
    (noErr : MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions)
      (ext ++ m0) = false)
    (rooted : ∃ e ∈ m0, rt ∈ cment mentions e.1) :
    Fold15.Extracts (definedOf leafP nodeP idx m0 rt) (rowsOf leafP nodeP ev idx m0 rt)
      (fun _ _ => (0 : K)) (openedOf leafP nodeP ev idx (ext ++ m0) rt) := by
  have clean := cleanOf dom rs pass1 pass2 passQ passS mentions (ext ++ m0) noErr
  have split : view (ext ++ m0) = view ext ++ view m0 := List.map_append
  rw [split] at clean
  have rooted' : ∃ p a, (p,a) ∈ view m0 ∧ rt ∈ cment mentions p := by
    obtain ⟨e,he,hr⟩ := rooted
    exact ⟨e.1,e.2.2,List.mem_map.mpr ⟨e,he,rfl⟩,hr⟩
  have x := MerkleOracle.extractsRows (cment mentions) (leafC (K := K) (A := A) leafP)
    (nodeC (K := K) nodeP) ev idx
    (fun r r' h => leafInj r r' (CPt.dig.inj h))
    (fun l r l' r' h => nodeInj l r l' r' (CPt.dig.inj h))
    (fun l r => nodeMentions l r)
    (view ext) (view m0) clean rt rooted'
  unfold openedOf
  rw [split]
  exact x

/-- The adversary wins from a false claim against the word the memo
fixes: at a cut whose older part has a point that mentions the root, the
challenge points that carry the extracted word and the root are a win of
`Fold15Sound.MSWin`, with the openings read in the memo at the end. -/
def CWin [DecidableEq (CPt K A D)] (code2 rs2 : List K)
    (memo : List (CPt K A D × CSym U K A)) : Prop :=
  ∃ (ext m0 : List (CPt K A D × CSym U K A)) (rt : A),
    memo = ext ++ m0 ∧ (∃ e ∈ m0, rt ∈ cment mentions e.1) ∧
    MSWin rs (definedOf leafP nodeP idx m0 rt) (openedOf leafP nodeP ev idx memo rt)
      pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
      (rowsOf leafP nodeP ev idx m0 rt) code2 rs2 (proj (definedOf leafP nodeP idx m0 rt) rt memo)

set_option linter.unusedSectionVars false in
/-- A win has, somewhere in its memo, an ask in error. -/
theorem cwinBad [DecidableEq (CPt K A D)]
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
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (memo : List (CPt K A D × CSym U K A))
    (from_tape : ∀ e ∈ memo, e.2 ∈ canswers dom rs work ans)
    (win : CWin rs pass1 pass2 passQ passS mentions leafP nodeP ev idx code bind deep0 deep1
      deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 rs2 memo) :
    MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) memo = true := by
  cases noErr : MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions) memo with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨ext,m0,rt,cut,rooted,w⟩ := win
    subst cut
    have ex := extractsOf dom rs pass1 pass2 passQ passS mentions leafP nodeP ev idx leafInj
      nodeInj nodeMentions ext m0 rt noErr rooted
    have tape : ∀ pa ∈ proj (definedOf leafP nodeP idx m0 rt) rt (ext ++ m0),
        pa.2 ∈ sanswers dom rs work := by
      intro pa hpa
      obtain ⟨x,hx,e⟩ := projOf _ rt _ pa hpa
      rw [e]
      have t := from_tape _ hx
      obtain ⟨x1,x2⟩ := x
      exact (Fold15Oracle.pairsMem _ _ _ _ t).1
    have bad := mswinBad dom rs (definedOf leafP nodeP idx m0 rt)
      (openedOf leafP nodeP ev idx (ext ++ m0) rt) work pass1 pass2 passQ passS code bind deep0
      deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 (rowsOf leafP nodeP ev idx m0 rt) nd sz
      nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1
      full1 uniq2 full2 uniq3 full3 nr dr ex code2 rs2 nz2 fits nr2 dr2 _ tape w
    unfold OracleRounds.hasBad at bad
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp bad
    obtain ⟨x,hx,e⟩ := projOf _ rt _ pa hpa
    have b : chalBad dom rs pass1 pass2 passQ passS
        (CPt.chal (definedOf leafP nodeP idx m0 rt) rt pa.1 : CPt K A D) x = true := by
      show msbad dom rs _ pass1 pass2 passQ passS pa.1 x.1 = true
      rw [← e]
      exact bpa
    have t := stepMem dom rs pass1 pass2 passQ passS mentions (ext ++ m0) _ x hx b
    rw [noErr] at t
    cases t

set_option linter.unusedSectionVars false in
/-- The combined count. For at most `T` asks of either kind, `2^250 q H`
times the tapes on which some ask was an error of its point or a digest
the memo already held or named is at most
`T * (2^250 H + 2^250 q μ + 2^250 q (μ+1) T)` times all tapes. -/
theorem combined [DecidableEq (CPt K A D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nr : rs.length = n) (dr : rs.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (s : OracleRounds.Strat (CPt K A D) (CSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^250 * q * ans.length * ((OracleRounds.seqs (canswers dom rs work ans) m).filter
      (fun t => MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions)
        (OracleRounds.run s [] t))).length ≤
      T * ((2^250 * ans.length + 2^250 * q * μ) + 2^250 * q * (μ+1) * T) *
        (OracleRounds.seqs (canswers dom rs work ans) m).length :=
  MerkleOracle.memoMax (canswers dom rs work ans)
    (cstep dom rs pass1 pass2 passQ passS mentions) (2^250 * q * ans.length)
    (2^250 * ans.length + 2^250 * q * μ) (2^250 * q * (μ+1))
    (cbound dom rs work pass1 pass2 passQ passS ans mentions nd sz all word gate1 gate2 gateQ
      gateS nr dr ansNd μ cap one)
    s T within m

set_option linter.unusedSectionVars false in
theorem split (H T μ : Nat) :
    T * ((2^250 * H + 2^250 * q * μ) + 2^250 * q * (μ+1) * T) =
      2^250 * (T * H + q * (T * (μ + (μ+1) * T))) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  ac_rfl

set_option linter.unusedSectionVars false in
open Classical in
/-- The first level's masked statement with the hash inside. A commitment
of valid geometry, 2^64 work words of which the fold, batch, query and
switch gates pass at most 2^49, 2^51, 2^46 and 2^55, digests uniform on
`ans` without repeats, a tree whose leaves and nodes are injective points
and whose nodes mention their children, every digest point mentioning at
most `μ ≥ 1` digests, and any strategy of at most `T` asks of either
kind. `q * H` times the tapes on which it wins from a false claim against
the word its own hashes fix is at most `T * H + q * T * (μ + (μ+1) T)`
times all tapes: a fraction `T / 2^128 + T (μ + (μ+1) T) / H`. -/
theorem openingHash [DecidableEq (CPt K A D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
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
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (s : OracleRounds.Strat (CPt K A D) (CSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length * ((OracleRounds.seqs (canswers dom rs work ans) m).filter (fun t => decide
      (CWin rs pass1 pass2 passQ passS mentions leafP nodeP ev idx code bind deep0 deep1 deep2
        deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 rs2 (OracleRounds.run s [] t)))).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) *
        (OracleRounds.seqs (canswers dom rs work ans) m).length := by
  have b := combined dom rs work pass1 pass2 passQ passS ans mentions nd sz all word gate1 gate2
    gateQ gateS nr dr ansNd μ cap one s T within m
  have sub : ((OracleRounds.seqs (canswers dom rs work ans) m).filter (fun t => decide
      (CWin rs pass1 pass2 passQ passS mentions leafP nodeP ev idx code bind deep0 deep1 deep2
        deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 rs2 (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (canswers dom rs work ans) m).filter
        (fun t => MerkleOracle.anyStep (cstep dom rs pass1 pass2 passQ passS mentions)
          (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply cwinBad dom rs work pass1 pass2 passQ passS ans mentions leafP nodeP ev idx code bind
      deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 nd sz nc depth nb depthb len0 len1
      len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr
      dr leafInj nodeInj nodeMentions code2 rs2 nz2 fits nr2 dr2
    · exact OracleRounds.runAns (fun x => x ∈ canswers dom rs work ans) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  rw [split] at b
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  have e1 : 2^250 * (q * ans.length * ((OracleRounds.seqs (canswers dom rs work ans) m).filter
      (fun t => decide (CWin rs pass1 pass2 passQ passS mentions leafP nodeP ev idx code bind
        deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 rs2
        (OracleRounds.run s [] t)))).length) =
      2^250 * q * ans.length * ((OracleRounds.seqs (canswers dom rs work ans) m).filter
      (fun t => decide (CWin rs pass1 pass2 passQ passS mentions leafP nodeP ev idx code bind
        deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 rs2
        (OracleRounds.run s [] t)))).length := by
    simp only [Nat.mul_assoc]
  rw [e1,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ sub) b

end Sound

/-- With tree nodes the longest mention, `μ = 2`: the hash's summand is
`T (2 + 3 T) / H`. With 256-bit digests and `T ≤ 2^126` it is below
`T / 2^128`: `2 + 3 * 2^126 ≤ 2^128`. -/
theorem numbers (T : Nat) :
    T * (2 + (2+1) * T) = 2 * T + 3 * (T * T) ∧ 2 + 3 * 2^126 ≤ 2^128 ∧ q = 2^128 := by
  refine ⟨?_,by decide,by decide⟩
  rw [Nat.mul_add]
  congr 1
  · exact Nat.mul_comm _ _
  · show T * (3 * T) = 3 * (T * T)
    ac_rfl

#print axioms cbound
#print axioms combined
#print axioms extractsOf
#print axioms cwinBad
#print axioms openingHash
end OpeningHash
