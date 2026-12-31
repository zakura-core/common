/-
Fold15Sided • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of the Fold15 modules>:. lean -DwarningAsError=true Fold15Sided.lean
(`OracleSides.olean` is beside this file.)

`Fold15Sound.sound` and `soundMasked` for an adversary that asks the work
word and the challenge of a work-gated message separately.

In `Fold15Opening` and `Fold15Sound` a work-gated message is one oracle
point whose answer holds both the work word and the challenge. In the
code they are two hashes: the work check hashes a seed made from the
transcript digest and the bit count with the nonce (`work_seed`,
`valid_work`), and the challenge is expanded from the transcript state
after the nonce is absorbed (`grind`, `check_work`, then `field`).

The model (`OracleSides`)
* Every point `p` of `Fold15Sound.SPt` has two oracle points, `(p,false)`
  for its work word and `(p,true)` for its challenge. A strategy is any
  `OracleRounds.Strat (SPt K × Bool) (SSym U K)`: it asks either side of
  any point in any order, or one side only, and goes on with the answer.
* Each side is answered once, by the next answer of the tape, when first
  asked. So the work word and the challenge of an attempt are two
  independent lazily sampled answers, and nothing is drawn for a side
  that is not asked. The work side reads the work word of its answer and
  the challenge side reads everything else; the rest of each answer is
  never read.
* `gated` marks the points with a work check: the first batch, each
  fold's challenge and each fold's batch, the queried rows and the
  switch's batch. The DEEP points, the pins and the binding points have
  no work side: only their challenge side is read.
* `asm` turns a two-sided memo into the memo of the one-oracle
  statements. A gated point is in it once both of its sides are in the
  memo, with the challenge side's answer and the work side's word
  (`mix`). A point without a work check is in it once its challenge side
  is.

Proved
* `soundSided`        the win is `Fold15Sound.SWin2` of the assembled
                      memo: the same condition as in `sound`, read with
                      the work word of each attempt taken from its work
                      side. For at most `T` asks of sides,
                      `2^128 * (winning tapes) ≤ T * (tapes)`.
* `soundSidedCost`    each side first asked is charged the fraction of
                      its point, `Fold15Sound.se`.
* `soundMaskedSided`, `soundMaskedSidedCost`
                      the same for a commitment that fixes only some
                      rows (`Fold15Sound.MSWin`), under `Extracts`.

`T` counts every ask of a side, repeats included. An attempt asked on
both sides counts twice, and both asks are charged in the finer forms.
One verification asks 17 points, 11 of them on two sides: 28 asks.

How it follows. The one-oracle error of a gated point is its gate on the
work word and an error of the rest (`factor`), and the answers are a
product in which the work word is one coordinate (`slotOf`). So over two
independent answers the attempt is in error on the product of the two
fractions, which is the fraction `Fold15Sound.sbound` gives. A strategy
that sees one side before it asks for the other is covered by
`OracleSides.sidesFrom`: the side that came out in its favour leaves the
other side's fraction as a debt, already paid for by the product charged
at the first ask.

Not proved here: that the two-oracle model and the one-oracle model of
`OracleRounds` give the same count for every event. That is not needed:
these theorems are proved in the two-oracle model directly.

Outside, as in `Fold15Sound`: the hash (`Extracts`, collisions), that the
transcript determines each point's data, the second level's own
argument, the outer protocol, and the Rust-to-model correspondence.
-/
import Fold15Sound
import OracleSides

namespace Fold15Sided
open Fold15 Adaptive AgreementLoss Fold15Sound

/-! ### Words in the answers -/

section Slots
variable {A B : Type}

/-- The word is the first coordinate. -/
def mFst : A × B → A × B → A × B := fun b a => (b.1,a.2)
/-- The word is inside the first coordinate. -/
def mL (m : A → A → A) : A × B → A × B → A × B := fun b a => (m b.1 a.1,a.2)
/-- The word is inside the second coordinate. -/
def mR (m : B → B → B) : A × B → A × B → A × B := fun b a => (a.1,m b.2 a.2)

/-- `m` takes every answer equally often, and keeps the answers. -/
def Slot (xs : List A) (m : A → A → A) : Prop := OracleSides.Unif xs m ∧ OracleSides.Closed xs m

theorem sFst (xs : List A) (ys : List B) : Slot (pairs xs ys) (mFst (A := A) (B := B)) :=
  ⟨OracleSides.unifFst xs ys,OracleSides.closedFst xs ys⟩

theorem sL (xs : List A) (ys : List B) (m : A → A → A) (h : Slot xs m) :
    Slot (pairs xs ys) (mL (B := B) m) :=
  ⟨OracleSides.unifL xs ys m h.1,OracleSides.closedL xs ys m h.2⟩

theorem sR (xs : List A) (ys : List B) (m : B → B → B) (h : Slot ys m) :
    Slot (pairs xs ys) (mR (A := A) m) :=
  ⟨OracleSides.unifR xs ys m h.1,OracleSides.closedR xs ys m h.2⟩

end Slots

/-! ### The sides of the opening's points -/

section Points
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)

/-- The points with a work check. -/
def gated : SPt K → Bool
  | .op (.lvl (_,.fold ..)) => true
  | .op (.lvl (_,.batch ..)) => true
  | .op (.init ..) => true
  | .op (.query ..) => true
  | .op (.sbatch ..) => true
  | _ => false

/-- The answer `a` with the work word that `b` has for the point. -/
def mix : SPt K → SSym U K → SSym U K → SSym U K
  | .op (.lvl (_,.fold ..)) => mL (mL (mR (mL mFst)))
  | .op (.lvl (_,.batch ..)) => mL (mL (mR (mR mFst)))
  | .op (.init ..) => mL (mR (mL mFst))
  | .op (.query ..) => mL (mR (mR (mR (mL mFst))))
  | .op (.sbatch ..) => mL (mR (mR (mR (mR mFst))))
  | _ => fun _ a => a

/-- The work side's answer passes the point's gate. -/
def passA : SPt K → SSym U K → Bool
  | .op (.lvl (_,.fold ..)), b => pass1 b.1.1.2.1.1
  | .op (.lvl (_,.batch ..)), b => pass2 b.1.1.2.2.1
  | .op (.init ..), b => pass2 b.1.2.1.1
  | .op (.query ..), b => passQ b.1.2.2.2.1.1
  | .op (.sbatch ..), b => passS b.1.2.2.2.2.1
  | _, _ => true

/-- A gate that every word passes. -/
def yes : U → Bool := fun _ => true

/-- The challenge side's answer is an error at the point: the error of
`Fold15Sound.sbad` with every gate open. -/
noncomputable def badO (p : SPt K) (x : SSym U K) : Bool :=
  sbad dom rs (yes (U := U)) yes yes yes p x

/-- The same for a commitment that fixes only some rows. -/
noncomputable def mBadO (defined : K → Bool) (p : SPt K) (x : SSym U K) : Bool :=
  msbad dom rs defined (yes (U := U)) yes yes yes p x

theorem swap3 (x y z : Nat) : x * (y * z) = z * (y * x) := by ac_rfl

theorem and5 (d t nb pw l : Bool) :
    (d && (t && (nb && (pw && l)))) = (pw && (d && (t && (nb && (true && l))))) := by
  cases d <;> cases t <;> cases nb <;> cases pw <;> cases l <;> rfl

theorem and4 (d nb pw l : Bool) :
    (d && (nb && (pw && l))) = (pw && (d && (nb && (true && l)))) := by
  cases d <;> cases nb <;> cases pw <;> cases l <;> rfl

theorem and3 (d pw l : Bool) : (d && (pw && l)) = (pw && (d && (true && l))) := by
  cases d <;> cases pw <;> cases l <;> rfl

omit [IsCharP K 2] [DecidableEq K] in
/-- The one-oracle error of an answer made of two is the work side's gate
and the challenge side's error. -/
theorem factor (p : SPt K) (b a : SSym U K) :
    sbad dom rs pass1 pass2 passQ passS p (mix p b a) =
      (passA pass1 pass2 passQ passS p b && badO dom rs p a) := by
  cases p with
  | bind c => simp [sbad,mix,passA,badO]
  | op p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => simp [sbad,mix,passA,badO,Fold15Opening.obad,Fold15Oracle.badL,Fold15Oracle.badAt]
      | fold s r df c sq nn => exact and5 _ _ _ _ _
      | batch s r df c sq x nn nn' => exact and4 _ _ _ _
    | init i nn => exact and3 _ _ _
    | pins sw => simp [sbad,mix,passA,badO,Fold15Opening.obad]
    | query sw s cl nn => exact and5 _ _ _ _ _
    | sbatch sw s cl t nn nn' => exact and5 _ _ _ _ _

omit [IsCharP K 2] [DecidableEq K] in
theorem plain (p : SPt K) (g : gated p = false) (a : SSym U K) :
    sbad dom rs pass1 pass2 passQ passS p a = badO dom rs p a := by
  have t := factor dom rs pass1 pass2 passQ passS p a a
  have m : mix p a a = a := by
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
  have ps : passA pass1 pass2 passQ passS p a = true := by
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
  rw [m,ps,Bool.true_and] at t
  exact t

omit [IsCharP K 2] [DecidableEq K] in
theorem mFactor (defined : K → Bool) (p : SPt K) (b a : SSym U K) :
    msbad dom rs defined pass1 pass2 passQ passS p (mix p b a) =
      (passA pass1 pass2 passQ passS p b && mBadO dom rs defined p a) := by
  cases p with
  | bind c => simp [msbad,mix,passA,mBadO]
  | op p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep =>
        simp [msbad,mix,passA,mBadO,Fold15MaskedOpening.mObad,Fold15MaskedOracle.mBadL,
          Fold15MaskedOracle.mBadAt]
      | fold s r df c sq nn => exact and5 _ _ _ _ _
      | batch s r df c sq x nn nn' => exact and4 _ _ _ _
    | init i nn => exact and3 _ _ _
    | pins sw => simp [msbad,mix,passA,mBadO,Fold15MaskedOpening.mObad]
    | query sw s cl nn => exact and5 _ _ _ _ _
    | sbatch sw s cl t nn nn' => exact and5 _ _ _ _ _

omit [IsCharP K 2] [DecidableEq K] in
theorem mPlain (defined : K → Bool) (p : SPt K) (g : gated p = false) (a : SSym U K) :
    msbad dom rs defined pass1 pass2 passQ passS p a = mBadO dom rs defined p a := by
  have t := mFactor dom rs pass1 pass2 passQ passS defined p a a
  have m : mix p a a = a := by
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
  have ps : passA pass1 pass2 passQ passS p a = true := by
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
  rw [m,ps,Bool.true_and] at t
  exact t

set_option linter.unusedSectionVars false in
/-- In the answers the work word of a gated point is one coordinate of a
product: replacing it takes every answer equally often and keeps the
answers. -/
theorem slotOf (p : SPt K) (g : gated p = true) :
    Slot (sanswers dom rs work) (mix (U := U) p) := by
  cases p with
  | bind c => cases g
  | op p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => cases g
      | fold s r df c sq nn => exact sL _ _ _ (sL _ _ _ (sR _ _ _ (sL _ _ _ (sFst _ _))))
      | batch s r df c sq x nn nn' => exact sL _ _ _ (sL _ _ _ (sR _ _ _ (sR _ _ _ (sFst _ _))))
    | init i nn => exact sL _ _ _ (sR _ _ _ (sL _ _ _ (sFst _ _)))
    | pins sw => cases g
    | query sw s cl nn =>
      exact sL _ _ _ (sR _ _ _ (sR _ _ _ (sR _ _ _ (sL _ _ _ (sFst _ _)))))
    | sbatch sw s cl t nn nn' =>
      exact sL _ _ _ (sR _ _ _ (sR _ _ _ (sR _ _ _ (sR _ _ _ (sFst _ _)))))

set_option linter.unusedSectionVars false in
theorem closedOf (p : SPt K) : OracleSides.Closed (sanswers dom rs work) (mix (U := U) p) := by
  cases g : gated p
  · have m : ∀ b a : SSym U K, mix p b a = a := by
      intro b a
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
    intro b _ a ha
    rw [m]
    exact ha
  · exact (slotOf dom rs work p g).2

end Points

/-! ### The headline for two-sided strategies -/

section Sound
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)

/-- The one-oracle memo of a two-sided memo. -/
def joined [DecidableEq (SPt K)] (M : List ((SPt K × Bool) × SSym U K)) :
    List (SPt K × SSym U K) :=
  OracleSides.asm gated mix M

set_option linter.unusedSectionVars false in
/-- A win of `Fold15Sound.SWin2` on the assembled memo is an error of the
assembled memo. -/
theorem sidedBad [DecidableEq (SPt K)]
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
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (M : List ((SPt K × Bool) × SSym U K))
    (from_tape : ∀ e ∈ M, e.2 ∈ sanswers dom rs work)
    (win : SWin2 rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1
      msgs2 msgs3 rows code2 rs2 (joined M)) :
    OracleRounds.hasBad (sbad dom rs pass1 pass2 passQ passS) (joined M) = true := by
  have w' := swin2 dom rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0
    msgs1 msgs2 msgs3 rows nd sz uniq3 code2 rs2 nz2 fits nr2 dr2 _ win
  exact swinBad dom rs work pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
    msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3
    uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr (joined M)
    (OracleSides.asmAns (sanswers dom rs work) gated mix (closedOf dom rs work) M from_tape) w'

set_option linter.unusedSectionVars false in
open Classical in
/-- The finer form for two-sided strategies. `2^250 q` times the tapes on
which the adversary wins from a false claim is at most the sum over the
tapes of `Fold15Sound.se p` over the sides of points `p` that the run
first asks. -/
theorem soundSidedCost [DecidableEq (SPt K)]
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
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (s : OracleRounds.Strat (SPt K × Bool) (SSym U K)) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (SWin2 rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows code2 rs2 (joined (OracleRounds.run s [] t))))).length ≤
      OracleRounds.sumN (OracleRounds.seqs (sanswers dom rs work) m)
        (fun t => OracleRounds.cost (fun sd : SPt K × Bool => se sd.1) s [] t) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (OracleSides.mixCost (sanswers dom rs work) gated mix (passA pass1 pass2 passQ passS)
      (badO dom rs) (sbad dom rs pass1 pass2 passQ passS) (2^250 * q) se
      (sbound dom rs work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS nr dr)
      (factor dom rs pass1 pass2 passQ passS)
      (fun p g a => plain dom rs pass1 pass2 passQ passS p g a)
      (fun p g => OracleSides.unifBad _ _ (slotOf dom rs work p g).1 _) s m)
  intro t ht win
  apply sidedBad dom rs work pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
    msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3
    uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr code2 rs2 nz2 fits nr2 dr2
  · exact OracleRounds.runAns (fun x => x ∈ sanswers dom rs work) s [] t
      (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
  · simpa using win

set_option linter.unusedSectionVars false in
open Classical in
/-- The headline for two-sided strategies. A commitment of valid
geometry, 2^64 work words of which the fold, batch, query and switch
gates pass at most 2^49, 2^51, 2^46 and 2^55 (15, 13, 18 and 9 bits), and
any strategy that asks the work word and the challenge of each attempt
as two oracle points, at most `T` asks of sides in all: `2^128` times the
tapes on which it wins from a false claim is at most `T` times all
tapes. The win is `Fold15Sound.SWin2` of the memo its two-sided memo
makes. -/
theorem soundSided [DecidableEq (SPt K)]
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
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (s : OracleRounds.Strat (SPt K × Bool) (SSym U K)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^128 * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (SWin2 rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows code2 rs2 (joined (OracleRounds.run s [] t))))).length ≤
      T * (OracleRounds.seqs (sanswers dom rs work) m).length := by
  have c := soundSidedCost dom rs work pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3
    msgs16 msgs0 msgs1 msgs2 msgs3 rows nd sz all word gate1 gate2 gateQ gateS nc depth nb depthb
    len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3
    full3 nr dr code2 rs2 nz2 fits nr2 dr2 s m
  have u := OracleRounds.sumLe (OracleRounds.seqs (sanswers dom rs work) m) _
    (fun _ => T * 2^250)
    (fun tape _ => OracleRounds.costWithin (fun sd : SPt K × Bool => se sd.1) (2^250)
      (fun sd => seMax sd.1) s T within [] tape)
  rw [OracleRounds.sumConst] at u
  have b := Nat.le_trans c u
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  rw [swap3]
  exact b

end Sound

/-! ### A commitment that fixes only some rows -/

section Masked
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (defined : K → Bool)
  (opened : K → (Fin (2*(2*(2*(2*1)))) → K) → (Fin (2*(2*(2*(2*1)))) → K) → Prop)
  (work : List U) (pass1 pass2 passQ passS : U → Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)

set_option linter.unusedSectionVars false in
open Classical in
/-- The finer form for two-sided strategies and a commitment that fixes
only some rows. -/
theorem soundMaskedSidedCost [DecidableEq (SPt K)]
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
    (extracts : Fold15.Extracts defined rows (fun _ _ => 0) opened)
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (s : OracleRounds.Strat (SPt K × Bool) (SSym U K)) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (MSWin rs defined opened pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
        msgs0 msgs1 msgs2 msgs3 rows code2 rs2 (joined (OracleRounds.run s [] t))))).length ≤
      OracleRounds.sumN (OracleRounds.seqs (sanswers dom rs work) m)
        (fun t => OracleRounds.cost (fun sd : SPt K × Bool => se sd.1) s [] t) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (OracleSides.mixCost (sanswers dom rs work) gated mix (passA pass1 pass2 passQ passS)
      (mBadO dom rs defined) (msbad dom rs defined pass1 pass2 passQ passS) (2^250 * q) se
      (msbound dom rs defined work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS
        nr dr)
      (mFactor dom rs pass1 pass2 passQ passS defined)
      (fun p g a => mPlain dom rs pass1 pass2 passQ passS defined p g a)
      (fun p g => OracleSides.unifBad _ _ (slotOf dom rs work p g).1 _) s m)
  intro t ht win
  apply mswinBad dom rs defined opened work pass1 pass2 passQ passS code bind deep0 deep1 deep2
    deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0
    np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr extracts
    code2 rs2 nz2 fits nr2 dr2
  · exact OracleSides.asmAns (sanswers dom rs work) gated mix (closedOf dom rs work) _
      (OracleRounds.runAns (fun x => x ∈ sanswers dom rs work) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht))
  · simpa [joined] using win

set_option linter.unusedSectionVars false in
open Classical in
/-- The headline for two-sided strategies and a commitment that fixes
only some rows, under `Extracts` for the first tree's rows. -/
theorem soundMaskedSided [DecidableEq (SPt K)]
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
    (extracts : Fold15.Extracts defined rows (fun _ _ => 0) opened)
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (s : OracleRounds.Strat (SPt K × Bool) (SSym U K)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^128 * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (MSWin rs defined opened pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
        msgs0 msgs1 msgs2 msgs3 rows code2 rs2 (joined (OracleRounds.run s [] t))))).length ≤
      T * (OracleRounds.seqs (sanswers dom rs work) m).length := by
  have c := soundMaskedSidedCost dom rs defined opened work pass1 pass2 passQ passS code bind
    deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows nd sz all word gate1 gate2 gateQ
    gateS nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1
    full1 uniq2 full2 uniq3 full3 nr dr extracts code2 rs2 nz2 fits nr2 dr2 s m
  have u := OracleRounds.sumLe (OracleRounds.seqs (sanswers dom rs work) m) _
    (fun _ => T * 2^250)
    (fun tape _ => OracleRounds.costWithin (fun sd : SPt K × Bool => se sd.1) (2^250)
      (fun sd => seMax sd.1) s T within [] tape)
  rw [OracleRounds.sumConst] at u
  have b := Nat.le_trans c u
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  rw [swap3]
  exact b

end Masked

/-- The asks of one verification. Its 17 points are the binding points,
the first batch, three for each of the four folds, and the switch's
three. The 11 with a work side are the first batch, each fold's
challenge and batch, the queried rows and the switch's batch. So it asks
28 sides. -/
theorem asks : 1 + 1 + 4 * 3 + 3 = 17 ∧ 1 + 4 * 2 + 2 = 11 ∧ 17 + 11 = 28 := by decide

#print axioms factor
#print axioms mFactor
#print axioms slotOf
#print axioms sidedBad
#print axioms soundSidedCost
#print axioms soundSided
#print axioms soundMaskedSidedCost
#print axioms soundMaskedSided
end Fold15Sided
