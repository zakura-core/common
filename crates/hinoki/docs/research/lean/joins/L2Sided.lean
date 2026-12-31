/-
L2Sided • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of every module of both levels, with OracleSides and
Fold15Sided> lean -DwarningAsError=true L2Sided.lean

`L2Sound.fullSound`, the whole opening to the verifier's last check, for
an adversary that asks the work word and the challenge of a work-gated
message separately.

In `L2Sound` a work-gated message is one oracle point whose answer holds
both the work word and the challenge. In the code they are two hashes:
the work check hashes a seed made from the transcript digest and the bit
count with the nonce, and the challenge is expanded from the transcript
state after the nonce is absorbed. `Fold15Sided` restated the first
level's theorems for the two-oracle model of `OracleSides`. This file
does the same for both levels together.

The model (`OracleSides`)
* Every point `p` of `L2Sound.APt` has two oracle points, `(p,false)` for
  its work word and `(p,true)` for its challenge. A strategy is any
  `OracleRounds.Strat (APt K × Bool) (ASym U K)`: it asks either side of
  any point in any order, or one side only.
* Each side is answered once, by the next answer of the tape, when first
  asked. The two sides of an attempt are two independent lazily sampled
  answers, and nothing is drawn for a side that is not asked.
* `gated` marks the points with a work check. In the first level: the
  first batch, each fold's challenge and each fold's batch, the queried
  rows and the switch's batch (`Fold15Sided.gated`). In the second level:
  each fold's challenge, each fold's batch, and the last point with its
  27 rows. The DEEP points of both levels, the pins and the binding
  points have no work side.
* `joined` turns a two-sided memo into the memo of `L2Sound`: a gated
  point is in it once both of its sides are in the memo, with the
  challenge side's answer and the work side's word.

Proved
* `fullSided`      the win is `L2Sound.FullWin` of the assembled memo, the
                   same condition as in `fullSound`. For at most `T` asks
                   of sides, `2^128 * (winning tapes) ≤ T * (tapes)`.
* `fullSidedCost`  each side first asked is charged the fraction of its
                   point, `L2Sound.ae`, over the denominator `2^250 q`.

`T` counts every ask of a side, repeats included. One verification asks
30 points, 20 of them on two sides: 50 asks (`asks`).

For another size the literals 6384 (first-level lane degree) and 399
(second-level lane degree, a sixteenth of it) are replaced together.

Outside, as in `L2Sound`: a commitment that fixes only some rows, the
hash, that the transcript determines each point's data, the outer
protocol, and the Rust-to-model correspondence.
-/
import L2Sound
import Fold15Sided

namespace L2Sided
open Fold15 Adaptive AgreementLoss L2Sound
open Fold15Sided (mFst mL mR Slot sFst sL sR yes and3 and4 and5 swap3)

section Points
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)

/-- The points with a work check. -/
def gated : APt K → Bool
  | .one p => Fold15Sided.gated p
  | .two (.lvl (_,.fold ..)) => true
  | .two (.lvl (_,.batch ..)) => true
  | .two (.fin ..) => true
  | _ => false

/-- The answer `a` with the work word that `b` has for the point. -/
def mix : APt K → ASym U K → ASym U K → ASym U K
  | .one p => mL (Fold15Sided.mix p)
  | .two (.lvl (_,.fold ..)) => mR (mL (mR (mL mFst)))
  | .two (.lvl (_,.batch ..)) => mR (mL (mR (mR mFst)))
  | .two (.fin ..) => mR (mR mFst)
  | _ => fun _ a => a

/-- The work side's answer passes the point's gate. -/
def passA : APt K → ASym U K → Bool
  | .one p, b => Fold15Sided.passA pass1 pass2 passQ passS p b.1
  | .two (.lvl (_,.fold ..)), b => p1 b.2.1.2.1.1
  | .two (.lvl (_,.batch ..)), b => p2 b.2.1.2.2.1
  | .two (.fin ..), b => pq b.2.2.1
  | _, _ => true

/-- The challenge side's answer is an error at the point: the error of
`L2Sound.abad` with every gate open. -/
noncomputable def badO (p : APt K) (x : ASym U K) : Bool :=
  abad dom rs rs2 (yes (U := U)) yes yes yes yes yes yes p x

set_option linter.unusedSectionVars false in
/-- The one-oracle error of an answer made of two is the work side's gate
and the challenge side's error. -/
theorem factor (p : APt K) (b a : ASym U K) :
    abad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p (mix p b a) =
      (passA pass1 pass2 passQ passS p1 p2 pq p b && badO dom rs rs2 p a) := by
  cases p with
  | one p => exact Fold15Sided.factor dom rs pass1 pass2 passQ passS p b.1 a.1
  | two p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep =>
        simp [abad,mix,passA,badO,Fold152Opening.qbad,Fold152Oracle.badL,Fold152Oracle.badAt]
      | fold s r df c sq nn => exact and5 _ _ _ _ _
      | batch s r df c sq x nn nn' => exact and4 _ _ _ _
    | fin f nn => exact and3 _ _ _

set_option linter.unusedSectionVars false in
theorem mixSelf (p : APt K) (g : gated p = false) (b a : ASym U K) : mix p b a = a := by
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
  | two p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => rfl
      | fold s r df c sq nn => cases g
      | batch s r df c sq x nn nn' => cases g
    | fin f nn => cases g

set_option linter.unusedSectionVars false in
theorem passOpen (p : APt K) (g : gated p = false) (a : ASym U K) :
    passA pass1 pass2 passQ passS p1 p2 pq p a = true := by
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
  | two p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => rfl
      | fold s r df c sq nn => cases g
      | batch s r df c sq x nn nn' => cases g
    | fin f nn => cases g

set_option linter.unusedSectionVars false in
theorem plain (p : APt K) (g : gated p = false) (a : ASym U K) :
    abad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p a = badO dom rs rs2 p a := by
  have t := factor dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p a a
  rw [mixSelf p g a a,passOpen pass1 pass2 passQ passS p1 p2 pq p g a,Bool.true_and] at t
  exact t

set_option linter.unusedSectionVars false in
/-- In the answers the work word of a gated point is one coordinate of a
product: replacing it takes every answer equally often and keeps the
answers. -/
theorem slotOf (p : APt K) (g : gated p = true) :
    Slot (aanswers dom rs rs2 work) (mix (U := U) p) := by
  cases p with
  | one p => exact sL _ _ _ (Fold15Sided.slotOf dom rs work p g)
  | two p =>
    cases p with
    | lvl hp =>
      obtain ⟨h,pt⟩ := hp
      cases pt with
      | deep => cases g
      | fold s r df c sq nn => exact sR _ _ _ (sL _ _ _ (sR _ _ _ (sL _ _ _ (sFst _ _))))
      | batch s r df c sq x nn nn' => exact sR _ _ _ (sL _ _ _ (sR _ _ _ (sR _ _ _ (sFst _ _))))
    | fin f nn => exact sR _ _ _ (sR _ _ _ (sFst _ _))

set_option linter.unusedSectionVars false in
theorem closedOf (p : APt K) : OracleSides.Closed (aanswers dom rs rs2 work) (mix (U := U) p) := by
  cases g : gated p
  · intro b _ a ha
    rw [mixSelf p g b a]
    exact ha
  · exact (slotOf dom rs rs2 work p g).2

end Points

section Sound
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)
variable (code2 e0 e1 e2 e3 : List K)
  (ms0 : List (Fin (2*(2*(2*399))) → K)) (ms1 : List (Fin (2*(2*399)) → K))
  (ms2 : List (Fin (2*399) → K)) (ms3 : List (Fin 399 → K))

/-- The one-oracle memo of a two-sided memo. -/
def joined [DecidableEq (APt K)] (M : List ((APt K × Bool) × ASym U K)) :
    List (APt K × ASym U K) :=
  OracleSides.asm gated mix M

set_option linter.unusedSectionVars false in
open Classical in
/-- The finer form for two-sided strategies. `2^250 q` times the tapes on
which the verifier accepts an opening of a false claim is at most the sum
over the tapes of `L2Sound.ae p` over the sides of points `p` that the
run first asks. -/
theorem fullSidedCost [DecidableEq (APt K)]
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
    (s : OracleRounds.Strat (APt K × Bool) (ASym U K)) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (aanswers dom rs rs2 work) m).filter (fun t => decide
      (FullWin rs rs2 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2 deep3
        msgs16 msgs0 msgs1 msgs2 msgs3 rows code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
        (joined (OracleRounds.run s [] t))))).length ≤
      OracleRounds.sumN (OracleRounds.seqs (aanswers dom rs rs2 work) m)
        (fun t => OracleRounds.cost (fun sd : APt K × Bool => ae sd.1) s [] t) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (OracleSides.mixCost (aanswers dom rs rs2 work) gated mix
      (passA pass1 pass2 passQ passS p1 p2 pq) (badO dom rs rs2)
      (abad dom rs rs2 pass1 pass2 passQ passS p1 p2 pq) (2^250 * q) ae
      (abound dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq nd sz all word gate1 gate2 gateQ
        gateS g1 g2 gq nr dr nr2 dr2)
      (factor dom rs rs2 pass1 pass2 passQ passS p1 p2 pq)
      (fun p g a => plain dom rs rs2 pass1 pass2 passQ passS p1 p2 pq p g a)
      (fun p g => OracleSides.unifBad _ _ (slotOf dom rs rs2 work p g).1 _) s m)
  intro t ht win
  apply fullBad dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2
    deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 nd sz nc depth
    nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2
    full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2
  · exact OracleSides.asmAns (aanswers dom rs rs2 work) gated mix (closedOf dom rs rs2 work) _
      (OracleRounds.runAns (fun x => x ∈ aanswers dom rs rs2 work) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht))
  · simpa [joined] using win

set_option linter.unusedSectionVars false in
open Classical in
/-- The whole opening for two-sided strategies. A commitment of valid
geometry at both levels, 2^64 work words of which the gates pass at most
2^49, 2^51, 2^46, 2^55 (the first level's fold, batch, query and switch:
15, 13, 18 and 9 bits) and 2^47, 2^55, 2^46 (the second level's fold,
batch and query: 17, 9 and 18 bits), and any strategy that asks the work
word and the challenge of each attempt as two oracle points, at most `T`
asks of sides in all: `2^128` times the tapes on which the verifier
accepts an opening of a false claim is at most `T` times all tapes. The
win is `L2Sound.FullWin` of the memo its two-sided memo makes. -/
theorem fullSided [DecidableEq (APt K)]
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
    (s : OracleRounds.Strat (APt K × Bool) (ASym U K)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    2^128 * ((OracleRounds.seqs (aanswers dom rs rs2 work) m).filter (fun t => decide
      (FullWin rs rs2 pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1 deep2 deep3
        msgs16 msgs0 msgs1 msgs2 msgs3 rows code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
        (joined (OracleRounds.run s [] t))))).length ≤
      T * (OracleRounds.seqs (aanswers dom rs rs2 work) m).length := by
  have c := fullSidedCost dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq code bind deep0 deep1
    deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3 nd sz all
    word gate1 gate2 gateQ gateS g1 g2 gq nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3
    uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3
    q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2 s m
  have u := OracleRounds.sumLe (OracleRounds.seqs (aanswers dom rs rs2 work) m) _
    (fun _ => T * 2^250)
    (fun tape _ => OracleRounds.costWithin (fun sd : APt K × Bool => ae sd.1) (2^250)
      (fun sd => aeMax sd.1) s T within [] tape)
  rw [OracleRounds.sumConst] at u
  have b := Nat.le_trans c u
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  rw [swap3]
  exact b

end Sound

/-- The asks of one verification. Its 30 points are the first level's 17
and the second level's 13: three for each of its four folds, and the last
point. The 20 with a work side are the first level's 11, and each
second-level fold's challenge and batch, and the last point. So it asks
50 sides. -/
theorem asks : 17 + (4 * 3 + 1) = 30 ∧ 11 + (4 * 2 + 1) = 20 ∧ 30 + 20 = 50 := by decide

#print axioms factor
#print axioms slotOf
#print axioms fullSidedCost
#print axioms fullSided
end L2Sided
