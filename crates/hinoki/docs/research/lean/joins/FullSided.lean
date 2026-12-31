/-
FullSided • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of FullHash and the modules it needs, L2Sided>
lean -DwarningAsError=true FullSided.lean

`FullHash.fullHash` for a work word and its challenge asked apart.

In `FullHash` a work-gated message of the opening is one point whose
answer holds the work word and the challenge. Here, as in `OracleSides`,
every point has two sides: `(p,false)`, the work word, and `(p,true)`,
the challenge, each answered by its own fresh answer of the tape when it
is first asked, in any order or one only. A digest point (leaf, node,
transcript step) has no work check: its digest is the answer of its
challenge side.

The model
* Points: `HPt K A D × Bool`. Answers `HSym`, as in `FullHash`: every
  answer of the tape has an opening part and a digest.
* The opening's memo is the one the sides make (`joined`,
  `OracleSides.asm`): a gated point is in it once both its sides are
  asked, with the challenge side's answer and the work side's word.
* The digests are those of the sides as they were asked (`viewS`): every
  ask of a side has a digest, and cleanliness is asked of all of them.
  The trees are read in that memo: a leaf is the challenge side of its
  digest point (`leafS`), a node likewise (`nodeS`), and a side mentions
  what its point mentions (`hmentS`).
* The two cuts are cuts of the two-sided memo.
* One budget: `T` counts every ask of a side, of either kind, repeats
  included.

The win (`SWin`) is `FullHash.Body` at two such cuts: the words read off
the older parts of the cuts in the sides' memo, the openings read in it
at the end, the opening's points read in the joined memo.

Theorems
* `mfactor`, `mplain`, `mslot`  the errors of the masked opening's points
                 factor into the work side's gate and the challenge
                 side's error (`L2Sided.factor` for `mabad`).
* `sidedOpening` the tapes on which the joined memo has an error of a
                 challenge point: `T / q`, by `OracleSides.mixMax`.
* `sidedClean`   the tapes on which some side's digest was one the memo
                 already held or named: `T (μ + (μ+1) T) / H`.
* `swinBad`      a win has one or the other.
* `fullHashSided` `q * H * (accepting tapes) ≤
                    (T * H + q * (T * (μ + (μ+1) * T))) * (tapes)`.
-/
import FullHash
import L2Sided

namespace FullSided
open Fold15 Adaptive AgreementLoss L2Sound L2MaskedSound FullHash
open Fold15Sided (mFst mL mR Slot sFst sL sR yes and3 and4 and5)

section Masked
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)

/-- The points with a work check. -/
def mgated : MAPt K → Bool
  | .one p => Fold15Sided.gated p
  | .two _ (.lvl (_,.fold ..)) => true
  | .two _ (.lvl (_,.batch ..)) => true
  | .two _ (.fin ..) => true
  | _ => false

/-- The answer `a` with the work word that `b` has for the point. -/
def mmix : MAPt K → ASym U K → ASym U K → ASym U K
  | .one p => mL (Fold15Sided.mix p)
  | .two _ (.lvl (_,.fold ..)) => mR (mL (mR (mL mFst)))
  | .two _ (.lvl (_,.batch ..)) => mR (mL (mR (mR mFst)))
  | .two _ (.fin ..) => mR (mR mFst)
  | _ => fun _ a => a

/-- The work side's answer passes the point's gate. -/
def mpassA : MAPt K → ASym U K → Bool
  | .one p, b => Fold15Sided.passA pass1 pass2 passQ passS p b.1
  | .two _ (.lvl (_,.fold ..)), b => p1 b.2.1.2.1.1
  | .two _ (.lvl (_,.batch ..)), b => p2 b.2.1.2.2.1
  | .two _ (.fin ..), b => pq b.2.2.1
  | _, _ => true

/-- The challenge side's answer is an error at the point: `mabad` with
every gate open. -/
noncomputable def mbadO (defined : K → Bool) (p : MAPt K) (x : ASym U K) : Bool :=
  mabad dom rs rs2 defined (yes (U := U)) yes yes yes yes yes yes p x

set_option linter.unusedSectionVars false in
theorem mfactor (defined : K → Bool) (p : MAPt K) (b a : ASym U K) :
    mabad dom rs rs2 defined pass1 pass2 passQ passS p1 p2 pq p (mmix p b a) =
      (mpassA pass1 pass2 passQ passS p1 p2 pq p b && mbadO dom rs rs2 defined p a) := by
  cases p with
  | one p => exact Fold15Sided.mFactor dom rs pass1 pass2 passQ passS defined p b.1 a.1
  | two d p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep =>
        simp [mabad,mmix,mpassA,mbadO,Fold152MaskedOpening.mqbad,Fold152MaskedOracle.mBadL,
          Fold152MaskedOracle.mBadAt]
      | fold s r df c sq nn => exact and5 _ _ _ _ _
      | batch s r df c sq x nn nn' => exact and4 _ _ _ _
    | fin f nn => exact and3 _ _ _

set_option linter.unusedSectionVars false in
theorem mmixSelf (p : MAPt K) (g : mgated p = false) (b a : ASym U K) : mmix p b a = a := by
  cases p with
  | one p =>
    show (Fold15Sided.mix p b.1 a.1,a.2) = a
    have m : Fold15Sided.mix p b.1 a.1 = a.1 := by
      cases p with
      | bind c => rfl
      | op p =>
        cases p with
        | lvl hp =>
          obtain ⟨h,pt⟩ := hp
          cases pt with
          | deep => rfl
          | fold s r df c sq nn => cases g
          | batch s r df c sq x nn nn' => cases g
        | init i nn => cases g
        | pins sw => rfl
        | query sw s cl nn => cases g
        | sbatch sw s cl t nn nn' => cases g
    rw [m]
  | two d p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => rfl
      | fold s r df c sq nn => cases g
      | batch s r df c sq x nn nn' => cases g
    | fin f nn => cases g

set_option linter.unusedSectionVars false in
theorem mpassOpen (p : MAPt K) (g : mgated p = false) (a : ASym U K) :
    mpassA pass1 pass2 passQ passS p1 p2 pq p a = true := by
  cases p with
  | one p =>
    show Fold15Sided.passA pass1 pass2 passQ passS p a.1 = true
    cases p with
    | bind c => rfl
    | op p =>
      cases p with
      | lvl hp =>
        obtain ⟨h,pt⟩ := hp
        cases pt with
        | deep => rfl
        | fold s r df c sq nn => cases g
        | batch s r df c sq x nn nn' => cases g
      | init i nn => cases g
      | pins sw => rfl
      | query sw s cl nn => cases g
      | sbatch sw s cl t nn nn' => cases g
  | two d p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => rfl
      | fold s r df c sq nn => cases g
      | batch s r df c sq x nn nn' => cases g
    | fin f nn => cases g

set_option linter.unusedSectionVars false in
theorem mplain (defined : K → Bool) (p : MAPt K) (g : mgated p = false) (a : ASym U K) :
    mabad dom rs rs2 defined pass1 pass2 passQ passS p1 p2 pq p a =
      mbadO dom rs rs2 defined p a := by
  have t := mfactor dom rs rs2 pass1 pass2 passQ passS p1 p2 pq defined p a a
  rw [mmixSelf p g a a,mpassOpen pass1 pass2 passQ passS p1 p2 pq p g a,Bool.true_and] at t
  exact t

set_option linter.unusedSectionVars false in
/-- The work word of a gated point is one coordinate of the answers. -/
theorem mslot (p : MAPt K) (g : mgated p = true) :
    Slot (aanswers dom rs rs2 work) (mmix (U := U) p) := by
  cases p with
  | one p => exact sL _ _ _ (Fold15Sided.slotOf dom rs work p g)
  | two d p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => cases g
      | fold s r df c sq nn => exact sR _ _ _ (sL _ _ _ (sR _ _ _ (sL _ _ _ (sFst _ _))))
      | batch s r df c sq x nn nn' => exact sR _ _ _ (sL _ _ _ (sR _ _ _ (sR _ _ _ (sFst _ _))))
    | fin f nn => exact sR _ _ _ (sR _ _ _ (sFst _ _))

end Masked

section Points
open Lean.Grind
variable {K U A D R : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (ans : List A) (mentions : D → List A)

/-- The points of the combined oracle with a work check. -/
def hgated : HPt K A D → Bool
  | .chal _ _ p => mgated p
  | .dig _ => false

/-- The answer `a` with the work word that `b` has for the point. -/
def hmix : HPt K A D → HSym U K A → HSym U K A → HSym U K A
  | .chal _ _ p => mL (mmix p)
  | .dig _ => fun _ a => a

def hpassA : HPt K A D → HSym U K A → Bool
  | .chal _ _ p, b => mpassA pass1 pass2 passQ passS p1 p2 pq p b.1
  | .dig _, _ => true

noncomputable def hbadO : HPt K A D → HSym U K A → Bool
  | .chal defined _ p, x => mbadO dom rs rs2 defined p x.1
  | .dig _, _ => false

/-- The fraction of a challenge point's errors, over `2^250 q`. -/
def he : HPt K A D → Nat
  | .chal _ _ p => mae p
  | .dig _ => 0

set_option linter.unusedSectionVars false in
theorem heMax (p : HPt K A D) : he p ≤ 2^250 := by
  cases p with
  | chal d rt p => exact maeMax p
  | dig d => exact Nat.zero_le _

set_option linter.unusedSectionVars false in
theorem hfactor (p : HPt K A D) (b a : HSym U K A) :
    chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p (hmix p b a) =
      (hpassA pass1 pass2 passQ passS p1 p2 pq p b && hbadO dom rs rs2 p a) := by
  cases p with
  | chal d rt p => exact mfactor dom rs rs2 pass1 pass2 passQ passS p1 p2 pq d p b.1 a.1
  | dig d => rfl

set_option linter.unusedSectionVars false in
theorem hplain (p : HPt K A D) (g : hgated p = false) (a : HSym U K A) :
    chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p a = hbadO dom rs rs2 p a := by
  cases p with
  | chal d rt p => exact mplain dom rs rs2 pass1 pass2 passQ passS p1 p2 pq d p g a.1
  | dig d => rfl

set_option linter.unusedSectionVars false in
theorem hslot (p : HPt K A D) (g : hgated p = true) :
    Slot (hanswers dom rs rs2 work ans) (hmix (U := U) (A := A) p) := by
  cases p with
  | chal d rt p => exact sL _ _ _ (mslot dom rs rs2 work p g)
  | dig d => cases g

set_option linter.unusedSectionVars false in
theorem hclosed (p : HPt K A D) :
    OracleSides.Closed (hanswers dom rs rs2 work ans) (hmix (U := U) (A := A) p) := by
  cases g : hgated p
  · intro b _ a ha
    have same : hmix p b a = a := by
      cases p with
      | chal d rt p =>
        show (mmix p b.1 a.1,a.2) = a
        rw [mmixSelf p g b.1 a.1]
      | dig d => rfl
    rw [same]
    exact ha
  · exact (hslot dom rs rs2 work ans p g).2

set_option linter.unusedSectionVars false in
/-- The errors of a challenge point among the answers. -/
theorem chalBound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup) (p : HPt K A D) :
    2^250 * q * ((hanswers dom rs rs2 work ans).filter
      (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p)).length ≤
      he p * (hanswers dom rs rs2 work ans).length := by
  cases p with
  | chal defined rt p =>
    have b := mabound dom rs rs2 defined work pass1 pass2 passQ passS p1 p2 pq nd sz all word
      gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 p
    exact Fold15Opening.leftCap (aanswers dom rs rs2 work) ans
      (mabad dom rs rs2 defined pass1 pass2 passQ passS p1 p2 pq p) _ _ b
  | dig d =>
    have z : ((hanswers dom rs rs2 work ans).filter
        (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq (HPt.dig d : HPt K A D))).length =
        0 := OpeningHash.filterFalse _
    rw [z]
    exact Nat.zero_le _

/-- The one-oracle memo that the sides make. -/
def joined [DecidableEq (HPt K A D)] (M : List ((HPt K A D × Bool) × HSym U K A)) :
    List (HPt K A D × HSym U K A) :=
  OracleSides.asm hgated hmix M

/-- The digests a side mentions: those of its point. -/
def hmentS (pb : HPt K A D × Bool) : List A := hment mentions pb.1

/-- The sides' memo as a memo of digests. -/
def viewS (M : List ((HPt K A D × Bool) × HSym U K A)) : List ((HPt K A D × Bool) × A) :=
  M.map (fun e => (e.1,e.2.2))

/-- A side's digest is one the memo before it already holds or names. -/
def stepS (m : List ((HPt K A D × Bool) × HSym U K A)) (pb : HPt K A D × Bool)
    (x : HSym U K A) : Bool :=
  MerkleOracle.cleanStep (hmentS mentions) (viewS m) pb x.2

set_option linter.unusedSectionVars false in
theorem cleanS (M : List ((HPt K A D × Bool) × HSym U K A))
    (h : MerkleOracle.anyStep (stepS mentions) M = false) :
    MerkleOracle.Clean (hmentS mentions) (viewS M) := by
  unfold MerkleOracle.Clean
  induction M with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨p,x⟩ := e
    have h' : (stepS mentions m p x || MerkleOracle.anyStep (stepS mentions) m) = false := h
    have s1 : stepS mentions m p x = false := by
      cases c : stepS mentions m p x
      · rfl
      · rw [c] at h'
        cases h'
    have s2 : MerkleOracle.anyStep (stepS mentions) m = false := by
      rw [s1] at h'
      simpa using h'
    show (MerkleOracle.cleanStep (hmentS mentions) (viewS m) p x.2 ||
      MerkleOracle.anyStep (MerkleOracle.cleanStep (hmentS mentions)) (viewS m)) = false
    have s1' : MerkleOracle.cleanStep (hmentS mentions) (viewS m) p x.2 = false := s1
    rw [s1',ih s2]
    rfl

set_option linter.unusedSectionVars false in
/-- The tapes on which some side's digest was one the memo already held
or named. -/
theorem sidedClean [DecidableEq (HPt K A D)]
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ) (one : 1 ≤ μ)
    (s : OracleRounds.Strat (HPt K A D × Bool) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    ans.length * ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter
      (fun t => MerkleOracle.anyStep (stepS mentions) (OracleRounds.run s [] t))).length ≤
      T * (μ + (μ+1) * T) * (OracleRounds.seqs (hanswers dom rs rs2 work ans) m).length := by
  apply MerkleOracle.memoMax (hanswers dom rs rs2 work ans) (stepS mentions) ans.length μ (μ+1)
    _ s T within m
  intro mm pb
  have fm := MerkleOracle.filterMem ans ansNd
    (MerkleOracle.targets (hmentS mentions) (viewS mm) pb)
  have tl := MerkleOracle.targetsLen (hmentS mentions) μ
    (fun pb => hmentCap mentions μ cap one pb.1) (viewS mm) pb
  have lv : (viewS mm).length = mm.length := List.length_map _
  rw [lv] at tl
  have base : ans.length * (ans.filter
      (MerkleOracle.cleanStep (hmentS mentions) (viewS mm) pb)).length ≤
      (μ + (μ+1) * mm.length) * ans.length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans fm tl)
  exact Fold15Opening.rightCap (aanswers dom rs rs2 work) ans
    (MerkleOracle.cleanStep (hmentS mentions) (viewS mm) pb) _ _ base

set_option linter.unusedSectionVars false in
/-- The tapes on which the joined memo has an error of a challenge point. -/
theorem sidedOpening [DecidableEq (HPt K A D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (s : OracleRounds.Strat (HPt K A D × Bool) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter (fun t =>
      OracleRounds.hasBad (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq)
        (joined (OracleRounds.run s [] t)))).length ≤
      T * 2^250 * (OracleRounds.seqs (hanswers dom rs rs2 work ans) m).length :=
  OracleSides.mixMax (hanswers dom rs rs2 work ans) hgated hmix
    (hpassA pass1 pass2 passQ passS p1 p2 pq) (hbadO dom rs rs2)
    (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq) (2^250 * q) he (2^250) heMax
    (chalBound dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans nd sz all word gate1 gate2
      gateQ gateS g1 g2 gq nr dr nr2 dr2)
    (hfactor dom rs rs2 pass1 pass2 passQ passS p1 p2 pq)
    (fun p g a => hplain dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p g a)
    (fun p g => OracleSides.unifBad _ _ (hslot dom rs rs2 work ans p g).1 _) s T within m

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

/-- A leaf: the challenge side of its digest point. -/
def leafS (r : R) : HPt K A D × Bool := (.dig (leafP r),true)
/-- A tree node likewise. -/
def nodeS (l r : A) : HPt K A D × Bool := (.dig (nodeP l r),true)

noncomputable def definedS (ix : K → List Bool)
    (m0 : List ((HPt K A D × Bool) × HSym U K A)) (rt : A) : K → Bool :=
  MerkleOracle.definedAt (leafS (K := K) (A := A) leafP) (nodeS (K := K) nodeP) ix (viewS m0) rt

noncomputable def rowsS (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (m0 : List ((HPt K A D × Bool) × HSym U K A)) (rt : A) : K → Fin (2*(2*(2*(2*1)))) → K :=
  MerkleOracle.halfAt (leafS (K := K) (A := A) leafP) (nodeS (K := K) nodeP) ix e (viewS m0) rt

def openedS [DecidableEq (HPt K A D)] (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (M : List ((HPt K A D × Bool) × HSym U K A)) (rt : A) :
    K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop :=
  fun r v dv => MerkleOracle.Opened (leafS (K := K) (A := A) leafP) (nodeS (K := K) nodeP) e
    (fun _ _ => (0 : K)) ix (viewS M) rt r v dv

set_option linter.unusedSectionVars false in
/-- `Extracts` for a tree read in the sides' memo. -/
theorem extractsS [DecidableEq (HPt K A D)]
    (e : R → Fin (2*(2*(2*(2*1)))) → K) (ix : K → List Bool)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List ((HPt K A D × Bool) × HSym U K A)) (rt : A)
    (noErr : MerkleOracle.anyStep (stepS mentions) (ext ++ m0) = false)
    (rooted : ∃ en ∈ m0, rt ∈ hment mentions en.1.1) :
    Fold15.Extracts (definedS leafP nodeP ix m0 rt) (rowsS leafP nodeP e ix m0 rt)
      (fun _ _ => (0 : K)) (openedS leafP nodeP e ix (ext ++ m0) rt) := by
  have clean := cleanS mentions (ext ++ m0) noErr
  have split : viewS (ext ++ m0) = viewS ext ++ viewS m0 := List.map_append
  rw [split] at clean
  have rooted' : ∃ p a, (p,a) ∈ viewS m0 ∧ rt ∈ hmentS mentions p := by
    obtain ⟨en,he',hr⟩ := rooted
    exact ⟨en.1,en.2.2,List.mem_map.mpr ⟨en,he',rfl⟩,hr⟩
  have x := MerkleOracle.extractsRows (hmentS mentions) (leafS (K := K) (A := A) leafP)
    (nodeS (K := K) nodeP) e ix
    (fun r r' h => leafInj r r' (HPt.dig.inj (Prod.mk.inj h).1))
    (fun l r l' r' h => nodeInj l r l' r' (HPt.dig.inj (Prod.mk.inj h).1))
    (fun l r => nodeMentions l r)
    (viewS ext) (viewS m0) clean rt rooted'
  unfold openedS
  rw [split]
  exact x

/-- The verifier accepts an opening of a false claim against the words
the sides' memo fixes: `FullHash.Body` at two cuts of that memo, the
opening's points read in the memo the sides make. -/
def SWin [DecidableEq (HPt K A D)] (M : List ((HPt K A D × Bool) × HSym U K A)) : Prop :=
  ∃ (ext1 m0 ext2 m1 : List ((HPt K A D × Bool) × HSym U K A)) (rt1 rt2 : A),
    M = ext1 ++ m0 ∧ (∃ en ∈ m0, rt1 ∈ hment mentions en.1.1) ∧
    M = ext2 ++ m1 ∧ (∃ en ∈ m1, rt2 ∈ hment mentions en.1.1) ∧
    Body rs rs2 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2 deep3 msgs16 msgs0
      msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
      (definedS leafP nodeP idx m0 rt1) (rowsS leafP nodeP ev idx m0 rt1)
      (openedS leafP nodeP ev idx M rt1)
      (definedS leafP nodeP idx2 m1 rt2) (rowsS leafP nodeP ev2 idx2 m1 rt2)
      (openedS leafP nodeP ev2 idx2 M rt2)
      (proj (definedS leafP nodeP idx m0 rt1) rt1 (joined M))

set_option linter.unusedSectionVars false in
/-- A win has a side whose digest the memo already held or named, or an
error of a challenge point in the joined memo. -/
theorem swinBad [DecidableEq (HPt K A D)]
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
    (M : List ((HPt K A D × Bool) × HSym U K A))
    (from_tape : ∀ en ∈ M, en.2 ∈ hanswers dom rs rs2 work ans)
    (win : SWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
      code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1
      ms2 ms3 M) :
    (OracleRounds.hasBad (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq) (joined M) ||
      MerkleOracle.anyStep (stepS mentions) M) = true := by
  cases noErr : MerkleOracle.anyStep (stepS mentions) M with
  | true => simp
  | false =>
    rw [Bool.or_false]
    obtain ⟨ext1,m0,ext2,m1,rt1,rt2,cut1,rooted1,cut2,rooted2,body⟩ := win
    have noErr1 : MerkleOracle.anyStep (stepS mentions) (ext1 ++ m0) = false := by
      rw [← cut1]
      exact noErr
    have noErr2 : MerkleOracle.anyStep (stepS mentions) (ext2 ++ m1) = false := by
      rw [← cut2]
      exact noErr
    have ex1 := extractsS mentions leafP nodeP ev idx leafInj nodeInj nodeMentions ext1 m0 rt1
      noErr1 rooted1
    have ex2' := extractsS mentions leafP nodeP ev2 idx2 leafInj nodeInj nodeMentions ext2 m1 rt2
      noErr2 rooted2
    rw [← cut1] at ex1
    rw [← cut2] at ex2'
    have ex2 : Fold152.Extracts (definedS leafP nodeP idx2 m1 rt2)
        (rowsS leafP nodeP ev2 idx2 m1 rt2) (fun _ _ => (0 : K))
        (openedS leafP nodeP ev2 idx2 M rt2) := fun r v dv op => ex2' r v dv op
    have jtape : ∀ pa ∈ joined M, pa.2 ∈ hanswers dom rs rs2 work ans :=
      OracleSides.asmAns (hanswers dom rs rs2 work ans) hgated hmix
        (hclosed dom rs rs2 work ans) M from_tape
    have tape : ∀ pa ∈ proj (definedS leafP nodeP idx m0 rt1) rt1 (joined M),
        pa.2 ∈ aanswers dom rs rs2 work := by
      intro pa hpa
      obtain ⟨x,hx,e⟩ := projOf _ rt1 _ pa hpa
      rw [e]
      have t := jtape _ hx
      obtain ⟨x1,x2⟩ := x
      exact (Fold15Oracle.pairsMem _ _ _ _ t).1
    have bad := bodyBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1
      deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 nd sz nc
      depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1
      uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3
      nr2 dr2 _ _ _ _ _ _ ex1 ex2 _ tape body
    unfold OracleRounds.hasBad at bad ⊢
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp bad
    obtain ⟨x,hx,e⟩ := projOf _ rt1 _ pa hpa
    apply List.any_eq_true.mpr
    refine ⟨_,hx,?_⟩
    show mabad dom rs rs2 _ pass1 pass2 passQ passS p1 p2 pq pa.1 x.1 = true
    rw [← e]
    exact bpa

set_option linter.unusedSectionVars false in
theorem tally (H N W F1 F2 T μ : Nat) (f : W ≤ F1 + F2)
    (h1 : 2^250 * q * F1 ≤ T * 2^250 * N) (h2 : H * F2 ≤ T * (μ + (μ+1) * T) * N) :
    q * H * W ≤ (T * H + q * (T * (μ + (μ+1) * T))) * N := by
  have a1 : q * F1 ≤ T * N := by
    have pos : 0 < 2^250 := by decide
    apply Nat.le_of_mul_le_mul_left _ pos
    have e1 : 2^250 * (q * F1) = 2^250 * q * F1 := by rw [Nat.mul_assoc]
    have e2 : 2^250 * (T * N) = T * 2^250 * N := by
      rw [← Nat.mul_assoc,Nat.mul_comm (2^250) T]
    rw [e1,e2]
    exact h1
  have b1 : q * H * W ≤ q * H * (F1 + F2) := Nat.mul_le_mul_left _ f
  have b2 : q * H * (F1 + F2) = H * (q * F1) + q * (H * F2) := by
    simp only [Nat.mul_add]
    ac_rfl
  have b3 : H * (q * F1) ≤ H * (T * N) := Nat.mul_le_mul_left _ a1
  have b4 : q * (H * F2) ≤ q * (T * (μ + (μ+1) * T) * N) := Nat.mul_le_mul_left _ h2
  have b5 : H * (T * N) + q * (T * (μ + (μ+1) * T) * N) =
      (T * H + q * (T * (μ + (μ+1) * T))) * N := by
    simp only [Nat.add_mul]
    ac_rfl
  rw [b2] at b1
  exact Nat.le_trans b1 (b5 ▸ Nat.add_le_add b3 b4)

set_option linter.unusedSectionVars false in
open Classical in
/-- The whole opening with the hash inside, for a work word and its
challenge asked apart. For any strategy of at most `T` asks of sides, of
either kind, `q * H` times the tapes on which the verifier accepts an
opening of a false claim against the words its own hashes fix is at most
`T * H + q * T * (μ + (μ+1) T)` times all tapes. -/
theorem fullHashSided [DecidableEq (HPt K A D)]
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
    (s : OracleRounds.Strat (HPt K A D × Bool) (HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length * ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter (fun t =>
      decide (SWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
        code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0
        ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) *
        (OracleRounds.seqs (hanswers dom rs rs2 work ans) m).length := by
  have b1 := sidedOpening dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans nd sz all word
    gate1 gate2 gateQ gateS g1 g2 gq nr dr nr2 dr2 s T within m
  have b2 := sidedClean dom rs rs2 work ans mentions ansNd μ cap one s T within m
  have sub : ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter (fun t =>
      decide (SWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions leafP nodeP ev ev2 idx idx2
        code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2 e3 ms0
        ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (hanswers dom rs rs2 work ans) m).filter (fun t =>
        OracleRounds.hasBad (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq)
          (joined (OracleRounds.run s [] t)) ||
        MerkleOracle.anyStep (stepS mentions) (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply swinBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP ev
      ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1
      e2 e3 ms0 ms1 ms2 ms3 nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16
      full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1
      q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2 leafInj nodeInj nodeMentions
    · exact OracleRounds.runAns (fun x => x ∈ hanswers dom rs rs2 work ans) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  have f := OpeningHash.filterOr (OracleRounds.seqs (hanswers dom rs rs2 work ans) m)
    (fun t => OracleRounds.hasBad (chalBad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq)
      (joined (OracleRounds.run s [] t)))
    (fun t => MerkleOracle.anyStep (stepS mentions) (OracleRounds.run s [] t))
  exact tally _ _ _ _ _ T μ (Nat.le_trans sub f) b1 b2

/-- The asks of one verification: its 30 challenge points, 20 of them
with a work side, so 50 sides, and the tree hashes of its 62 opened rows
as challenge sides of digest points. -/
theorem asks : 30 + 20 = 50 ∧ 35 + 27 = 62 := by decide

#print axioms mfactor
#print axioms sidedOpening
#print axioms sidedClean
#print axioms swinBad
#print axioms fullHashSided
end Sound
end FullSided
