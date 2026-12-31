/-
FullHash • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of both levels' modules, OpeningHash, MerkleExtracts>
lean -DwarningAsError=true FullHash.lean

The whole BEEP opening, to the verifier's last check, with the digest
oracle among its points and no `Extracts` anywhere.

`L2MaskedSound.fullSoundMasked` bounds an adversary against a commitment
whose roots fix only some rows. It takes `Fold15.Extracts` for the first
tree as a hypothesis, and its win names a partial word under the second
root together with `Fold152.Extracts` for it. `OpeningHash` showed, for
the first level alone, how the first becomes a fact of a clean memo of a
digest oracle. Here both do, for the whole opening: one adversary, one
tape, one count of asks, two roots.

The model
* Points (`HPt`). `chal defined rt p` is a point `p` of the opening
  (`L2MaskedSound.MAPt`: every verifier message of both levels) of a
  transcript that has absorbed the first root `rt`, for the first tree's
  partial word whose defined rows are `defined`. A second-level point
  inside it (`MAPt.two d q`) carries the second tree's defined rows `d`
  as before. `dig d` is a point of the digest oracle: a leaf, a tree
  node, a transcript step.
* Answers (`HSym`): a pair of the opening's answer and a digest, uniform
  on `pairs (aanswers ..) ans`, `ans` the digests without repeats.
* Mentions (`hment`). A challenge point mentions its first root. A digest
  point mentions what `mentions` gives. At most `μ` each, `1 ≤ μ`.
* One budget: `T` counts every ask, of either kind, repeats included, the
  verifier's own tree hashes among them.

Two cuts. A memo lists its entries newest first.
* The first root `rt1` is fixed at a cut `memo = ext1 ++ m0` whose older
  part `m0` has a point that mentions `rt1`. The first tree's word is
  read off `m0`: `definedOf .. m0 rt1`, `rowsOf .. m0 rt1`.
* The second root `rt2` is fixed at a cut `memo = ext2 ++ m1` whose older
  part `m1` has a point that mentions `rt2` (the transcript step that
  absorbs it, or any point carrying it). The second tree's word is read
  off `m1`: `definedOf2 .. m1 rt2`, `rowsOf2 .. m1 rt2`.
* Nothing relates the two cuts: the statement holds for any two. In a
  run of the protocol the second is the later one.
* The opened rows of each tree are the openings that verify in the memo
  at the end against that tree's root (`openedOf`, `openedOf2`).

The win (`HWin`): at two such cuts, the challenge points that carry the
first tree's extracted word and `rt1` are an accepted opening of a false
claim as in `L2MaskedSound.MFullWin`, with the first tree's word and
openings as above, and with the second tree's word and openings the ones
extracted at the second cut (they were the adversary's choice in
`MFullWin`, under `Fold152.Extracts`; here they are read off the memo and
the condition is proved).

Theorems
* `hbound`      the fraction of one ask at the memo it is asked in.
* `hcombined`   for at most `T` asks, the tapes with an ask in error.
* `hExtracts1`, `hExtracts2`
                `Fold15.Extracts` and `Fold152.Extracts` for the words
                and openings read off a memo with no ask in error.
* `hwinBad`     a win has an ask in error.
* `fullHash`    `q * H * (accepting tapes) ≤
                   (T * H + q * (T * (μ + (μ+1) * T))) * (tapes)`,
                a fraction `T / 2^128 + T (μ + (μ+1) T) / H`. The two
                summands are kept apart.

Assumed or outside: as `OpeningHash`, and the header of `BeepSound.lean`.
-/
import L2MaskedSound
import OpeningHash

namespace FullHash
open Fold15 Adaptive AgreementLoss L2Sound L2MaskedSound

/-- The points of the combined oracle. -/
inductive HPt (K A D : Type) where
  | chal (defined : K → Bool) (rt : A) (p : MAPt K) : HPt K A D
  | dig (d : D) : HPt K A D

/-- One answer of the tape: the opening's part and a digest. -/
abbrev HSym (U K A : Type) := ASym U K × A

section Points
open Lean.Grind
variable {K U A D R : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (ans : List A) (mentions : D → List A)

/-- The digests a point mentions: a challenge point its first root. -/
def hment : HPt K A D → List A
  | .chal _ rt _ => [rt]
  | .dig d => mentions d

/-- The answers, uniform. -/
def hanswers : List (HSym U K A) := pairs (aanswers dom rs rs2 work) ans

/-- A memo as a memo of digests. -/
def view (m : List (HPt K A D × HSym U K A)) : List (HPt K A D × A) :=
  m.map (fun e => (e.1,e.2.2))

/-- An answer that is an error of a challenge point, for the partial
first word the point names. -/
noncomputable def chalBad (p : HPt K A D) (x : HSym U K A) : Bool :=
  match p with
  | .chal defined _ p => mabad dom rs rs2 defined pass1 pass2 passQ passS p1 p2 pq p x.1
  | .dig _ => false

/-- An answer that is an error of its point, or whose digest is one the
memo before it already holds or names. -/
noncomputable def hstep (m : List (HPt K A D × HSym U K A)) (p : HPt K A D)
    (x : HSym U K A) : Bool :=
  chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p x ||
    MerkleOracle.cleanStep (hment mentions) (view m) p x.2

set_option linter.unusedSectionVars false in
theorem hmentCap (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (p : HPt K A D) : (hment mentions p).length ≤ μ := by
  cases p with
  | chal defined rt p => exact one
  | dig d => exact cap d

set_option linter.unusedSectionVars false in
/-- The fraction of one ask, at the memo it is asked in: `1/q` for an
error of the point, and `(μ + (μ+1) |m|) / H` for a digest the memo
already holds or names. -/
theorem hbound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (m : List (HPt K A D × HSym U K A)) (p : HPt K A D) :
    2^250 * q * ans.length * ((hanswers dom rs rs2 work ans).filter
      (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions m p)).length ≤
      ((2^250 * ans.length + 2^250 * q * μ) + 2^250 * q * (μ+1) * m.length) *
        (hanswers dom rs rs2 work ans).length := by
  have f := OpeningHash.filterOr (hanswers dom rs rs2 work ans)
    (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p)
    (fun x => MerkleOracle.cleanStep (hment mentions) (view m) p x.2)
  have h1 : 2^250 * q * ((hanswers dom rs rs2 work ans).filter
      (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p)).length ≤
      2^250 * (hanswers dom rs rs2 work ans).length := by
    cases p with
    | chal defined rt p =>
      have b := mabound dom rs rs2 defined work pass1 pass2 passQ passS p1 p2 pq nd sz all word
        gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 p
      have c := Fold15Opening.leftCap (aanswers dom rs rs2 work) ans
        (mabad dom rs rs2 defined pass1 pass2 passQ passS p1 p2 pq p) _ _ b
      exact Nat.le_trans c (Nat.mul_le_mul_right _ (maeMax p))
    | dig d =>
      have z : ((hanswers dom rs rs2 work ans).filter
          (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq (HPt.dig d : HPt K A D))).length =
          0 := OpeningHash.filterFalse _
      rw [z]
      exact Nat.zero_le _
  have h2 : ans.length * ((hanswers dom rs rs2 work ans).filter
      (fun x => MerkleOracle.cleanStep (hment mentions) (view m) p x.2)).length ≤
      (μ + (μ+1) * m.length) * (hanswers dom rs rs2 work ans).length := by
    have fm := MerkleOracle.filterMem ans ansNd
      (MerkleOracle.targets (hment mentions) (view m) p)
    have tl := MerkleOracle.targetsLen (hment mentions) μ (hmentCap mentions μ cap one)
      (view m) p
    have lv : (view m).length = m.length := List.length_map _
    rw [lv] at tl
    have base : ans.length * (ans.filter
        (MerkleOracle.cleanStep (hment mentions) (view m) p)).length ≤
        (μ + (μ+1) * m.length) * ans.length := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_trans fm tl)
    exact Fold15Opening.rightCap (aanswers dom rs rs2 work) ans
      (MerkleOracle.cleanStep (hment mentions) (view m) p) _ _ base
  exact OpeningHash.arith _ _ _ _ _ μ m.length f h1 h2

set_option linter.unusedSectionVars false in
/-- A memo with an error of a challenge point has an ask in error. -/
theorem stepMem (memo : List (HPt K A D × HSym U K A)) (p : HPt K A D) (x : HSym U K A)
    (h : (p,x) ∈ memo) (b : chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p x = true) :
    MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) memo =
      true := by
  induction memo with
  | nil => cases h
  | cons e m ih =>
    obtain ⟨p',x'⟩ := e
    show (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions m p' x' ||
      MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) m) = true
    rcases List.mem_cons.mp h with e | t
    · cases e
      simp [hstep,b]
    · rw [ih t]
      simp

set_option linter.unusedSectionVars false in
/-- A memo with no ask in error is clean as a memo of digests. -/
theorem cleanOf (memo : List (HPt K A D × HSym U K A))
    (h : MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) memo =
      false) :
    MerkleOracle.Clean (hment mentions) (view memo) := by
  unfold MerkleOracle.Clean
  induction memo with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨p,x⟩ := e
    have h' : (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions m p x ||
        MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) m) =
        false := h
    have s1 : hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions m p x = false := by
      cases c : hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions m p x
      · rfl
      · rw [c] at h'
        cases h'
    have s2 : MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions)
        m = false := by
      rw [s1] at h'
      simpa using h'
    have c1 : MerkleOracle.cleanStep (hment mentions) (view m) p x.2 = false := by
      unfold hstep at s1
      cases c : MerkleOracle.cleanStep (hment mentions) (view m) p x.2
      · rfl
      · rw [c] at s1
        simp at s1
    show (MerkleOracle.cleanStep (hment mentions) (view m) p x.2 ||
      MerkleOracle.anyStep (MerkleOracle.cleanStep (hment mentions)) (view m)) = false
    rw [c1,ih s2]
    rfl

/-- The challenge points of a memo that carry a partial first word and a
first root, each with the opening's part of its answer. -/
noncomputable def proj (defined : K → Bool) (rt : A)
    (memo : List (HPt K A D × HSym U K A)) : List (MAPt K × ASym U K) :=
  memo.filterMap (fun e => match e.1 with
    | .chal d r p =>
      @ite _ (d = defined ∧ r = rt) (Classical.propDecidable _) (some (p,e.2.1)) none
    | .dig _ => none)

set_option linter.unusedSectionVars false in
theorem projOf (defined : K → Bool) (rt : A) (memo : List (HPt K A D × HSym U K A))
    (pa : MAPt K × ASym U K) (h : pa ∈ proj defined rt memo) :
    ∃ x : HSym U K A, (HPt.chal defined rt pa.1,x) ∈ memo ∧ pa.2 = x.1 := by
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

/-- A leaf as a point of the combined oracle. -/
def leafC (r : R) : HPt K A D := .dig (leafP r)
/-- A tree node as a point of the combined oracle. -/
def nodeC (l r : A) : HPt K A D := .dig (nodeP l r)

/-- The rows the older memo has a leaf for, under a root, the row's place
given by `ix`. -/
noncomputable def definedOf (ix : K → List Bool) (m0 : List (HPt K A D × HSym U K A)) (rt : A) :
    K → Bool :=
  MerkleOracle.definedAt (leafC (K := K) (A := A) leafP) (nodeC (K := K) nodeP) ix (view m0) rt

/-- Their sixteen lane values as `e` reads a leaf, zero where there is no
leaf. -/
noncomputable def rowsOf (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (m0 : List (HPt K A D × HSym U K A)) (rt : A) : K → Fin (2*(2*(2*(2*1)))) → K :=
  MerkleOracle.halfAt (leafC (K := K) (A := A) leafP) (nodeC (K := K) nodeP) ix e (view m0) rt

/-- The openings the verifier accepts in a memo under a root. -/
def openedOf [DecidableEq (HPt K A D)] (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (memo : List (HPt K A D × HSym U K A)) (rt : A) :
    K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop :=
  fun r v dv => MerkleOracle.Opened (leafC (K := K) (A := A) leafP) (nodeC (K := K) nodeP) e
    (fun _ _ => (0 : K)) ix (view memo) rt r v dv

set_option linter.unusedSectionVars false in
/-- `Extracts` for a tree, from a memo with no ask in error, cut where a
point of the older part mentions the tree's root. -/
theorem hExtracts1 [DecidableEq (HPt K A D)]
    (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (HPt K A D × HSym U K A)) (rt : A)
    (noErr : MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions)
      (ext ++ m0) = false)
    (rooted : ∃ en ∈ m0, rt ∈ hment mentions en.1) :
    Fold15.Extracts (definedOf leafP nodeP ix m0 rt) (rowsOf leafP nodeP e ix m0 rt)
      (fun _ _ => (0 : K)) (openedOf leafP nodeP e ix (ext ++ m0) rt) := by
  have clean := cleanOf dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions (ext ++ m0) noErr
  have split : view (ext ++ m0) = view ext ++ view m0 := List.map_append
  rw [split] at clean
  have rooted' : ∃ p a, (p,a) ∈ view m0 ∧ rt ∈ hment mentions p := by
    obtain ⟨en,he,hr⟩ := rooted
    exact ⟨en.1,en.2.2,List.mem_map.mpr ⟨en,he,rfl⟩,hr⟩
  have x := MerkleOracle.extractsRows (hment mentions) (leafC (K := K) (A := A) leafP)
    (nodeC (K := K) nodeP) e ix
    (fun r r' h => leafInj r r' (HPt.dig.inj h))
    (fun l r l' r' h => nodeInj l r l' r' (HPt.dig.inj h))
    (fun l r => nodeMentions l r)
    (view ext) (view m0) clean rt rooted'
  unfold openedOf
  rw [split]
  exact x

set_option linter.unusedSectionVars false in
/-- The same for the second level's copy of `Extracts`. -/
theorem hExtracts2 [DecidableEq (HPt K A D)]
    (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (HPt K A D × HSym U K A)) (rt : A)
    (noErr : MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions)
      (ext ++ m0) = false)
    (rooted : ∃ en ∈ m0, rt ∈ hment mentions en.1) :
    Fold152.Extracts (definedOf leafP nodeP ix m0 rt) (rowsOf leafP nodeP e ix m0 rt)
      (fun _ _ => (0 : K)) (openedOf leafP nodeP e ix (ext ++ m0) rt) := by
  have x := hExtracts1 dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP e ix
    leafInj nodeInj nodeMentions ext m0 rt noErr rooted
  intro r v dv op
  exact x r v dv op

/-- The body of `L2MaskedSound.MFullWin` with the second tree's word and
openings given, not chosen: for a first tree with defined rows `d1`, rows
`r1` and accepted openings `o1`, and a second tree with `d2`, `r2`, `o2`,
the memo `pm` of the opening's points holds the binding points, a claim
that is false for the message the first word binds, the first level's
run and the switch with every work word passing and every queried
first-tree row opening, and the second level's run and last point
accepted with every queried second-tree row opening. -/
def Body (d1 : K → Bool) (r1 : K → Fin (2*(2*(2*(2*1)))) → K)
    (o1 : K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop)
    (d2 : K → Bool) (r2 : K → Fin (2*(2*(2*(2*1)))) → K)
    (o2 : K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop)
    (pm : List (MAPt K × ASym U K)) : Prop :=
  ∃ (Bn : Fold15Sound.SSym U K) (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K)
    (vals : List K),
    (Fold15Sound.SPt.bind (Fold15Sound.theCommit rs code bind msgs16 r1),Bn) ∈ proj1 pm ∧
    vals.length = 2 ∧
    Fold15Sound.mClaimFalse rs d1 code bind msgs16 r1 W0 target Bn.2 vals ∧
    ∃ (r : Fold15Opening.Run U K) (P Q B : Fold15Opening.OSym U K) (cl : Fin 2 → K)
      (nq nb : Nat),
      Fold15Opening.InMemo rs pass1 pass2 code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 r1 (Fold15Sound.claimEqs bind W0 target Bn.2 vals)
        (Fold15Sound.projO (proj1 pm)) r ∧
      Fold15Opening.SwIn passQ passS (Fold15Sound.projO (proj1 pm))
        (Fold15MaskedOpening.mTheSw d1 o1 code deep0 deep1 deep2 deep3 r1
          (Fold15Sound.claimEqs bind W0 target Bn.2 vals)
          (Fold15Sound.mList2 msgs3 code2 rs2 d2 r2) r)
        P Q B cl nq nb ∧
      (∀ row ∈ Q.2.2.2.1.2,
        Fold15Masked.openedB (Fold15MaskedOpening.opened3 o1 r) row = true) ∧
      Fold152MaskedOpening.MAccept rs2 d2
        (Fold152Masked.nextOpened (V := 2*(2*(2*1))) o2 0)
        p1 p2 pq code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
        (Fold152Reject.startHist (2*(2*(2*399))) (2*(2*(2*1))) r2
          (claim2 code deep0 deep1 deep2 deep3 r1
            (Fold15Sound.claimEqs bind W0 target Bn.2 vals) r P Q B cl).1
          (claim2 code deep0 deep1 deep2 deep3 r1
            (Fold15Sound.claimEqs bind W0 target Bn.2 vals) r P Q B cl).2)
        (proj2 d2 pm)

set_option linter.unusedSectionVars false in
/-- Under `Extracts` for both trees, a memo of the opening's points with
such a body has an error at one of them. -/
theorem bodyBad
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
    (d1 : K → Bool) (r1 : K → Fin (2*(2*(2*(2*1)))) → K)
    (o1 : K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop)
    (d2 : K → Bool) (r2 : K → Fin (2*(2*(2*(2*1)))) → K)
    (o2 : K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop)
    (ex1 : Fold15.Extracts d1 r1 (fun _ _ => 0) o1)
    (ex2 : Fold152.Extracts d2 r2 (fun _ _ => 0) o2)
    (pm : List (MAPt K × ASym U K))
    (tape : ∀ pa ∈ pm, pa.2 ∈ aanswers dom rs rs2 work)
    (body : Body rs rs2 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2 deep3
      msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 d1 r1 o1 d2 r2 o2 pm) :
    OracleRounds.hasBad (mabad dom rs rs2 d1 pass1 pass2 passQ passS p1 p2 pq) pm = true := by
  obtain ⟨Bn,W0,target,vals,mB,lv,wrong,r,P,Q,B,cl,nq,nb',inMemo,swIn,openAll,acc⟩ := body
  have w : MFullWin rs rs2 d1 o1 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2
      deep3 msgs16 msgs0 msgs1 msgs2 msgs3 r1 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 pm :=
    ⟨Bn,W0,target,vals,mB,lv,wrong,r,d2,r2,o2,P,Q,B,cl,nq,nb',ex2,inMemo,swIn,openAll,acc⟩
  exact mFullBad dom rs rs2 d1 o1 work pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1
    deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 r1 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 nd sz nc
    depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1
    uniq2 full2 uniq3 full3 nr dr ex1 nz2 depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3
    nr2 dr2 pm tape w

/-- The verifier accepts an opening of a false claim against the words
the memo fixes. At a cut whose older part mentions the first root, and a
cut whose older part mentions the second root, the challenge points that
carry the first tree's extracted word and its root have the body above,
with each tree's word read off the older part of its cut and each tree's
openings read in the memo at the end. -/
def HWin [DecidableEq (HPt K A D)] (memo : List (HPt K A D × HSym U K A)) : Prop :=
  ∃ (ext1 m0 ext2 m1 : List (HPt K A D × HSym U K A)) (rt1 rt2 : A),
    memo = ext1 ++ m0 ∧ (∃ en ∈ m0, rt1 ∈ hment mentions en.1) ∧
    memo = ext2 ++ m1 ∧ (∃ en ∈ m1, rt2 ∈ hment mentions en.1) ∧
    Body rs rs2 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2 deep3 msgs16 msgs0
      msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
      (definedOf leafP nodeP idx m0 rt1) (rowsOf leafP nodeP ev idx m0 rt1)
      (openedOf leafP nodeP ev idx memo rt1)
      (definedOf leafP nodeP idx2 m1 rt2) (rowsOf leafP nodeP ev2 idx2 m1 rt2)
      (openedOf leafP nodeP ev2 idx2 memo rt2)
      (proj (definedOf leafP nodeP idx m0 rt1) rt1 memo)

set_option linter.unusedSectionVars false in
/-- A win has, somewhere in its memo, an ask in error. -/
theorem hwinBad [DecidableEq (HPt K A D)]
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
    (memo : List (HPt K A D × HSym U K A))
    (from_tape : ∀ en ∈ memo, en.2 ∈ hanswers dom rs rs2 work ans)
    (win : HWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
      code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1
      ms2 ms3 memo) :
    MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) memo =
      true := by
  cases noErr : MerkleOracle.anyStep
      (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) memo with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨ext1,m0,ext2,m1,rt1,rt2,cut1,rooted1,cut2,rooted2,body⟩ := win
    have noErr1 : MerkleOracle.anyStep
        (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) (ext1 ++ m0) = false := by
      rw [← cut1]
      exact noErr
    have noErr2 : MerkleOracle.anyStep
        (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) (ext2 ++ m1) = false := by
      rw [← cut2]
      exact noErr
    have ex1 := hExtracts1 dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev
      idx leafInj nodeInj nodeMentions ext1 m0 rt1 noErr1 rooted1
    have ex2 := hExtracts2 dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev2
      idx2 leafInj nodeInj nodeMentions ext2 m1 rt2 noErr2 rooted2
    rw [← cut1] at ex1
    rw [← cut2] at ex2
    have tape : ∀ pa ∈ proj (definedOf leafP nodeP idx m0 rt1) rt1 memo,
        pa.2 ∈ aanswers dom rs rs2 work := by
      intro pa hpa
      obtain ⟨x,hx,e⟩ := projOf _ rt1 _ pa hpa
      rw [e]
      have t := from_tape _ hx
      obtain ⟨x1,x2⟩ := x
      exact (Fold15Oracle.pairsMem _ _ _ _ t).1
    have bad := bodyBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1
      deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 nd sz nc
      depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1
      uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3
      nr2 dr2 _ _ _ _ _ _ ex1 ex2 _ tape body
    unfold OracleRounds.hasBad at bad
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp bad
    obtain ⟨x,hx,e⟩ := projOf _ rt1 _ pa hpa
    have b : chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq
        (HPt.chal (definedOf leafP nodeP idx m0 rt1) rt1 pa.1 : HPt K A D) x = true := by
      show mabad dom rs rs2 _ pass1 pass2 passQ passS p1 p2 pq pa.1 x.1 = true
      rw [← e]
      exact bpa
    have t := stepMem dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions memo _ x hx b
    rw [noErr] at t
    cases t

set_option linter.unusedSectionVars false in
/-- The combined count for the whole opening. -/
theorem hcombined [DecidableEq (HPt K A D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (s : OracleRounds.Strat (HPt K A D) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^250 * q * ans.length * ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter
      (fun t => MerkleOracle.anyStep (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions)
        (OracleRounds.run s [] t))).length ≤
      T * ((2^250 * ans.length + 2^250 * q * μ) + 2^250 * q * (μ+1) * T) *
        (OracleRounds.seqs (hanswers dom rs rs2 work ans) m).length :=
  MerkleOracle.memoMax (hanswers dom rs rs2 work ans)
    (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions) (2^250 * q * ans.length)
    (2^250 * ans.length + 2^250 * q * μ) (2^250 * q * (μ+1))
    (hbound dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions nd sz all word gate1
      gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 ansNd μ cap one)
    s T within m

set_option linter.unusedSectionVars false in
open Classical in
/-- The whole opening with the hash inside. For any strategy of at most
`T` asks of either kind, `q * H` times the tapes on which the verifier
accepts an opening of a false claim against the words its own hashes fix
is at most `T * H + q * T * (μ + (μ+1) T)` times all tapes: a fraction
`T / 2^128 + T (μ + (μ+1) T) / H`. No `Extracts` hypothesis. -/
theorem fullHash [DecidableEq (HPt K A D)]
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
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (s : OracleRounds.Strat (HPt K A D) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length * ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter (fun t =>
      decide (HWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
        code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0
        ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) *
        (OracleRounds.seqs (hanswers dom rs rs2 work ans) m).length := by
  have b := hcombined dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions nd sz all
    word gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 ansNd μ cap one s T within m
  have sub : ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter (fun t =>
      decide (HWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
        code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0
        ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter
        (fun t => MerkleOracle.anyStep
          (hstep dom rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions)
          (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply hwinBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP ev
      ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1
      e2 e3 ms0 ms1 ms2 ms3 nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16
      full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1
      q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2 leafInj nodeInj nodeMentions
    · exact OracleRounds.runAns (fun x => x ∈ hanswers dom rs rs2 work ans) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  rw [OpeningHash.split] at b
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ sub) b

#print axioms hbound
#print axioms hcombined
#print axioms hExtracts1
#print axioms hExtracts2
#print axioms bodyBad
#print axioms hwinBad
#print axioms fullHash
end Sound
end FullHash
