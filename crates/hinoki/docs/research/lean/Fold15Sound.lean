/-
Fold15Sound • Lean 4.24.0 • Std only • imports Fold15Opening, Fold15Init,
Fold15List2 and Fold15MaskedOpening (generated, with Fold15MaskedOracle, by
genm.py from Fold15Opening.lean and Fold15Oracle.lean)

  LEAN_PATH=<dir of the compiled modules> \
    lean -DwarningAsError=true Fold15Sound.lean

The pieces of the first level of the BEEP opening and of the switch to
the second tree, joined into one statement.

The statement, in words

Fix a commitment: the code, the binding normalizers, the row points and
the sixteen-lane rows under the first root. An adversary asks a lazily
sampled oracle adaptively, at most `T` times, repeats included. It WINS on
a tape if the memo of its run holds all of:

  1. the binding points of the commitment (one oracle point, no work);
  2. a claim: weights `W0`, a target and two binding values, chosen in any
     way after anything it has asked, that is FALSE at the answered
     points: the message of the commitment's list that the two values
     name has an inner product with `W0` that is not the target, or the
     values name no message of the list (`Fold15Init.FalseClaim`);
  3. the opening of that claim, each point following the answers before
     it: the first batch, the three points of each of the four folds, the
     pins, the queried rows and the switch's batch, with all eleven work
     words passing;
  4. a second level that does not start doomed: some member of the second
     level's list passes the claim batched from the last fold's equation,
     the pins and the queried rows.

Then the tapes on which it wins are at most `T / 2^128` of all tapes.

* `sound128` : the statement with the switch's list any list of at most
  2^9 messages (`SWin`, the form `Fold15Opening.Win` has).
* `sound` : the same with the list the second level's own: the messages
  within the second level's agreement of a word the adversary names under
  the new root (`SWin2`, `Fold15List2.list2`). No bound on the list is
  asked; `Fold15List2.list2Small` supplies it. This is the summary with
  plain numbers: `2^128 * |winning tapes| ≤ T * |tapes|`.
* `soundMasked` : the same for a commitment that fixes only some rows
  (`MSWin`). Agreement is counted on the rows `defined` marks, in the
  commitment's list (`mList`), in every state of the folds, and in the
  second level's list (`Fold15List2.maskedList2`, for a partial word
  under the new root). A queried row must open, and `Fold15.Extracts`
  for the first tree's rows is a hypothesis.
* `soundCost`, `soundMaskedCost` : the finer form. `2^250 q` times the
  winning tapes is at most the sum over the tapes of `se p` over the
  points first asked: `2^54 q` at binding points (`2^-196`), `q` at DEEP
  points (`2^-250`), `2^44 q` at pins (`2^-206`), `2^121 q` at queried
  rows (`2^-129`), and `2^250` at every work-gated batch or fold attempt
  (`1/q`).
* `swinBad`, `mswinBad` : a win puts an error in the memo.
* `sbound`, `msbound` : the fraction of the errors at every point.
* `mInitOfFalse` : a false claim about the message a partial commitment
  binds gives the masked first state. The binding points' exception is
  that of the rows read as a total word; it covers the partial word's
  list, which is inside it (`mListSub`, `Fold15Init.bindBadSub`).

The hypotheses of `sound`, one by one

* `nd sz all` : `dom` lists the field once, 2^128 elements.
* `word`, `gate1 gate2 gateQ gateS` : 2^64 work words, of which the fold
  check passes at most 2^49 (15 bits), the first batch and the folds'
  batches 2^51 (13 bits), the query check 2^46 (18 bits) and the switch's
  batch 2^55 (9 bits).
* `nc depth`, `nb depthb`, `len0..3`, `np0..3` : the code's and the
  binding rows' thirteen normalizers and the DEEP normalizers of the four
  folds (13, 15, 14, 13 of them) are nonzero.
* `uniq* full*` : the message universes of 16, 8, 4, 2 and 1 lanes list
  every message once.
* `nr dr` : the first tree has `n = 2^19` distinct row points.
* `nz2 fits nr2 dr2` : the second code's normalizers are nonzero and
  enough for its lane degree, and the second tree has 131072 distinct
  row points.
* `extracts` (masked only) : every accepted opening of a first-tree row
  is of a defined row and carries its values.

How the masked statement was obtained

`Fold15Rounds` fixes the total agreement inside its definitions, so the
total theorems cannot be instantiated with a mask, and filling in the
undefined rows is not sound for the states (a completion can have a
witness the partial word lacks). The route taken is the one
`Fold15Masked` took for the rounds: `genm.py` re-emits the parts of
`Fold15Oracle` and `Fold15Opening` that name a state, with the states of
`Fold15Masked` in their place and `defined` one more parameter. The
points, answers, fractions, runs, chains and the switch's points are
reused unchanged; the proofs are the same text. The only new steps are
`opened3`/`ext3` (extraction carried through the four folds, so the
switch's rows open only if defined) and, here, `mInitOfFalse`.

The second level's size

`D2`, `A2` and `L2` are read off the first level's lane degree: 399,
7360 and 455 at the fixture's 6384, and 394, 7315 and 454 otherwise,
which `cert2` proves from `Fold15List2.fixture2` or `key2`, whichever
fits. So at the key's size this file needs only the replacement of 6384
by 6304 that the files it imports need; no second literal changes.

Accounting

* `T` counts every ask, of any kind of point, repeats included. The
  finer forms charge first asks only.
* The verifier's asks count: 1 + 16 = 17 points for one verification.
* A point is everything hashed to get its answer; its answer is one draw
  of the tape, and the point reads its own part of it.
* Tapes have any length `m`; a run stops when its tape runs out, so read
  the bounds with `m ≥ T`.

What remains assumed or outside

* The hash. That a root lets the committed rows be extracted and that an
  accepted opening is of a defined row with its values (`Extracts`), and
  that no two transcripts share a point (collisions). Their probability
  is not bounded here.
* The transcript determines each point's data: the commitment at the
  binding points, the claim and the earlier answers at the later ones.
  In the statement this is the chain condition of the memo; that the
  Rust's transcript enforces it is not shown.
* A work word and the challenge after it are one answer of one point.
  `OracleRounds.sidedMax` treats asking them separately; the two are not
  combined here.
* The second level's own folds, queries and final check. A win stops at
  the second level's start state.
* The outer protocol: how the earlier reductions arrive at the weights
  and target, and that they speak of the same committed message.
* That the Rust's field, normalizers, padding, row order, binding rows
  and encoders are the modeled maps.
* The masked statement takes the rows `rows` as a total function and
  reads them on defined rows only where agreement is counted; the binding
  points' exception is computed for `rows` as written, which is why it is
  stated for the total list.

The constants are the base file's fixture. At the key's size replace
7175 and 6384 in the imported files and 6384 here.
-/
import Fold15Opening
import Fold15Init
import Fold15List2
import Fold15MaskedOpening

namespace Fold15Sound
open Fold15 Adaptive AgreementLoss

/-! ### The second level's size, read off the first level's lane degree -/

/-- The second level's lane degree: a sixteenth of the first level's. -/
def D2 : Nat := 6384/16

/-- The second level's agreement, for the two sizes the files cover. -/
def A2 : Nat := if 6384/16 = 399 then 7360 else 7315

/-- The second level's list bound, for the two sizes the files cover. -/
def L2 : Nat := if 6384/16 = 399 then 455 else 454

/-- The certificate of `Fold15List2` at this file's size. -/
theorem cert2 : Fold15List2.Level2 131072 D2 A2 L2 50 650 ∧ L2 ≤ 2^9 ∧ 6384 = D2*16 := by
  first
  | exact ⟨Fold15List2.fixture2,by decide,by decide⟩
  | exact ⟨Fold15List2.key2,by decide,by decide⟩

/-- The oracle points: the binding points of a commitment, and the points
of the first level and the switch. -/
inductive SPt (K : Type) where
  | bind (c : Fold15Init.Commit K (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1))))) : SPt K
  | op (p : Fold15Opening.OPt K) : SPt K

/-- One answer of the tape: the opening's part and two binding points. -/
abbrev SSym (U K : Type) := Fold15Opening.OSym U K × List K

section Points
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)

/-- The answers, uniform. -/
def sanswers : List (SSym U K) :=
  pairs (Fold15Opening.oanswers dom rs work) (tuples dom 2)

/-- An answer that is an error at a point. -/
noncomputable def sbad (p : SPt K) (x : SSym U K) : Bool :=
  match p with
  | .bind c => Fold15Init.bindErr c x.2
  | .op p => Fold15Opening.obad dom rs pass1 pass2 passQ passS p x.1

/-- The fraction of a point's errors, over the denominator `2^250 q`. -/
def se (p : SPt K) : Nat :=
  match p with
  | .bind _ => 2^54 * q
  | .op p => Fold15Opening.oe p

/-- The errors at every point, over the denominator `2^250 q`: `2^-196`
at the binding points, and the fractions of `Fold15Opening.obound` at the
others. -/
theorem sbound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nr : rs.length = n) (dr : rs.Nodup) (p : SPt K) :
    2^250 * q * ((sanswers dom rs work).filter
      (sbad dom rs pass1 pass2 passQ passS p)).length ≤ se p * (sanswers dom rs work).length := by
  cases p with
  | bind c =>
    have b := Fold15Init.bindPoint dom nd sz c
    rw [Nat.one_mul] at b
    have sc := Fold15Opening.scaleCap _ _ (2^196) (2^54 * q) (2^250 * q) (by decide) b
    exact Fold15Opening.rightCap (Fold15Opening.oanswers dom rs work) _
      (Fold15Init.bindErr c) _ _ sc
  | op p =>
    have b := Fold15Opening.obound dom rs work pass1 pass2 passQ passS nd sz all word gate1 gate2
      gateQ gateS nr dr p
    exact Fold15Opening.leftCap _ (tuples dom 2)
      (Fold15Opening.obad dom rs pass1 pass2 passQ passS p) _ _ b

omit [Field K] [IsCharP K 2] [DecidableEq K] in
/-- No point's fraction is above `1/q`. -/
theorem seMax (p : SPt K) : se p ≤ 2^250 := by
  cases p with
  | bind c => show 2^54 * q ≤ 2^250; decide
  | op p => exact Fold15Opening.oeMax p

/-- The opening's points of a memo, each with the part of its answer it
reads. -/
def projO (memo : List (SPt K × SSym U K)) :
    List (Fold15Opening.OPt K × Fold15Opening.OSym U K) :=
  memo.filterMap (fun pa => match pa.1 with
    | .op p => some (p,pa.2.1)
    | _ => none)

omit [Field K] [IsCharP K 2] [DecidableEq K] in
theorem projMem (memo : List (SPt K × SSym U K)) (p : Fold15Opening.OPt K) (x : SSym U K)
    (h : (SPt.op p,x) ∈ memo) : (p,x.1) ∈ projO memo :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

omit [Field K] [IsCharP K 2] [DecidableEq K] in
theorem projOf (memo : List (SPt K × SSym U K))
    (pa : Fold15Opening.OPt K × Fold15Opening.OSym U K) (h : pa ∈ projO memo) :
    ∃ x : SSym U K, (SPt.op pa.1,x) ∈ memo ∧ pa.2 = x.1 := by
  obtain ⟨⟨pt,x⟩,hm,e⟩ := List.mem_filterMap.mp h
  cases pt with
  | op p =>
    have e' : some (p,x.1) = some pa := e
    cases e'
    exact ⟨x,hm,rfl⟩
  | bind c => cases e

omit [IsCharP K 2] [DecidableEq K] in
/-- A memo with no error has none among its opening points. -/
theorem projClean (memo : List (SPt K × SSym U K))
    (clean : OracleRounds.hasBad (sbad dom rs pass1 pass2 passQ passS) memo = false) :
    OracleRounds.hasBad (Fold15Opening.obad dom rs pass1 pass2 passQ passS) (projO memo) =
      false := by
  cases hb : OracleRounds.hasBad (Fold15Opening.obad dom rs pass1 pass2 passQ passS)
      (projO memo) with
  | false => rfl
  | true =>
    unfold OracleRounds.hasBad at hb
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp hb
    obtain ⟨x,hx,e⟩ := projOf memo pa hpa
    have c := Fold15Opening.cleanAt _ memo clean _ hx
    have c' : Fold15Opening.obad dom rs pass1 pass2 passQ passS pa.1 x.1 = false := c
    rw [e,c'] at bpa
    cases bpa

omit [Field K] [IsCharP K 2] in
theorem projTape (memo : List (SPt K × SSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ sanswers dom rs work) :
    ∀ pa ∈ projO memo, pa.2 ∈ Fold15Opening.oanswers dom rs work := by
  intro pa hpa
  obtain ⟨x,hx,e⟩ := projOf memo pa hpa
  rw [e]
  have m := from_tape _ hx
  exact (Fold15Oracle.pairsMem _ _ x.1 x.2 m).1

end Points

section Sound
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)

/-- The commitment: the code, the binding normalizers, the row points,
the committed sixteen-lane rows and the universe of messages. -/
def theCommit : Fold15Init.Commit K (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) :=
  ⟨code,bind,rs,rows,msgs16⟩

/-- The equations of the opening's first batch for a claim: the weights
with the target, then the two binding rows with their claimed values. -/
def claimEqs (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (s vals : List K) :
    List (Equation (Fin (2*(2*(2*(2*6384))))) K) :=
  Fold15Init.bindEqs (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind W0 target s vals

/-- The claim is false at the binding points `s`: the message the root and
the binding values `vals` name has an inner product with `W0` that is not
`target`, or they name none. -/
def claimFalse (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (s vals : List K) : Prop :=
  Fold15Init.FalseClaim (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind
    (theCommit rs code bind msgs16 rows).list W0 target s vals

/-- The adversary wins from a false claim. Its memo holds the binding
points of the commitment; a claim (weights, target, two binding values),
chosen in any way, that is false at the answered points; and a complete
accepting chain of the opening of that claim (`Fold15Opening.Win`): every
work word passes and the second level does not start doomed, for some
second-level list of at most 2^9 messages. -/
def SWin (memo : List (SPt K × SSym U K)) : Prop :=
  ∃ (Bn : SSym U K) (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (vals : List K),
    (SPt.bind (theCommit rs code bind msgs16 rows),Bn) ∈ memo ∧ vals.length = 2 ∧
    claimFalse rs code bind msgs16 rows W0 target Bn.2 vals ∧
    Fold15Opening.Win rs pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0
      msgs1 msgs2 msgs3 rows (claimEqs bind W0 target Bn.2 vals) (projO memo)

set_option linter.unusedSectionVars false in
/-- A false claim is won only through an error at some point: at the
binding points, or at a point of the opening's chain. -/
theorem swinBad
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
    (memo : List (SPt K × SSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ sanswers dom rs work)
    (win : SWin rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1
      msgs2 msgs3 rows memo) :
    OracleRounds.hasBad (sbad dom rs pass1 pass2 passQ passS) memo = true := by
  classical
  obtain ⟨Bn,W0,target,vals,mB,lv,wrong,owin⟩ := win
  cases clean : OracleRounds.hasBad (sbad dom rs pass1 pass2 passQ passS) memo with
  | true => rfl
  | false =>
    have valid : (theCommit rs code bind msgs16 rows).valid :=
      ⟨by decide,by decide,by decide,nc,depth,nb,depthb,uniq16,nr,dr⟩
    have ls : Bn.2.length = 2 :=
      tupleLen dom 2 _ (Fold15Oracle.pairsMem _ _ Bn.1 Bn.2 (from_tape _ mB)).2
    have bB := Fold15Opening.cleanAt _ memo clean _ mB
    have bB' : Fold15Init.bindErr (theCommit rs code bind msgs16 rows) Bn.2 = false := bB
    have doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows
        (claimEqs bind W0 target Bn.2 vals) := by
      apply Classical.byContradiction
      intro alive
      have e := Fold15Init.bindSound (theCommit rs code bind msgs16 rows) valid full16 W0 target
        Bn.2 vals (by rw [ls,lv]) wrong alive
      rw [bB'] at e
      cases e
    have bad := Fold15Opening.winBad dom rs work pass1 pass2 passQ passS code deep0 deep1 deep2
      deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows (claimEqs bind W0 target Bn.2 vals) nd sz nc
      depth len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2
      uniq3 full3 nr dr
      (Fold15Init.bindEqsLen (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind W0 target Bn.2 vals ls lv)
      doomed (projO memo) (projTape dom rs work memo from_tape) owin
    rw [projClean dom rs pass1 pass2 passQ passS memo clean] at bad
    cases bad

set_option linter.unusedSectionVars false in
open Classical in
/-- The finer form. `2^250 q` times the tapes on which the adversary wins
from a false claim is at most the sum over the tapes of `se p` over the
points the run first asks: `2^54 q` for binding points (`2^-196`), and
`Fold15Opening.oe` for the others. -/
theorem soundCost [DecidableEq (SPt K)]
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
    (s : OracleRounds.Strat (SPt K) (SSym U K)) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (SWin rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows (OracleRounds.run s [] t)))).length ≤
      OracleRounds.sumN (OracleRounds.seqs (sanswers dom rs work) m)
        (fun t => OracleRounds.cost se s [] t) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (OracleRounds.oracleCost (sanswers dom rs work) (sbad dom rs pass1 pass2 passQ passS)
      (2^250 * q) se
      (sbound dom rs work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS nr dr)
      s m)
  intro t ht win
  apply swinBad dom rs work pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
    msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3
    uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
  · exact OracleRounds.runAns (fun x => x ∈ sanswers dom rs work) s [] t
      (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
  · simpa using win

set_option linter.unusedSectionVars false in
open Classical in
/-- The headline from a false claim. For a valid commitment and a
strategy of at most `T` asks, of any points in any order and repeats
included: the tapes on which it wins from a false claim are at most
`T / 2^128` of all tapes. -/
theorem sound128 [DecidableEq (SPt K)]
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
    (s : OracleRounds.Strat (SPt K) (SSym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    2^128 * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (SWin rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (sanswers dom rs work) m).length := by
  have b := OracleRounds.oracleMax (sanswers dom rs work) (sbad dom rs pass1 pass2 passQ passS)
    (2^250 * q) (2^250) (fun p =>
      Nat.le_trans
        (sbound dom rs work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS
          nr dr p)
        (Nat.mul_le_mul_right _ (seMax p)))
    s T within m
  have sub : ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (SWin rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t =>
        OracleRounds.hasBad (sbad dom rs pass1 pass2 passQ passS)
          (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply swinBad dom rs work pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
      msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3
      uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
    · exact OracleRounds.runAns (fun x => x ∈ sanswers dom rs work) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  have e : 2^250 * (T * (OracleRounds.seqs (sanswers dom rs work) m).length) =
      T * 2^250 * (OracleRounds.seqs (sanswers dom rs work) m).length := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2^250) T]
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ sub) b

/-! ### The second level's list as a fact -/

/-- The second level's list for a word `recv2` under the new root: the
one-lane messages of the last fold, read as sixteen lanes of the second
code, within the second level's agreement of that word. -/
noncomputable def theList2 (code2 rs2 : List K) (recv2 : K → Fin 16 → K) :
    List (Fin 6384 → K) :=
  Fold15List2.list2 D2 6384 A2 code2 recv2 msgs3 rs2

/-- `SWin` with the switch's list the second level's own: the adversary
names a word `recv2` under the second root, and the list is the messages
within the second level's agreement of it. No bound on the list is asked
of the adversary. -/
def SWin2 (code2 rs2 : List K) (memo : List (SPt K × SSym U K)) : Prop :=
  ∃ (Bn : SSym U K) (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (vals : List K),
    (SPt.bind (theCommit rs code bind msgs16 rows),Bn) ∈ memo ∧ vals.length = 2 ∧
    claimFalse rs code bind msgs16 rows W0 target Bn.2 vals ∧
    ∃ (r : Fold15Opening.Run U K) (recv2 : K → Fin 16 → K)
      (P Q B : Fold15Opening.OSym U K) (cl : Fin 2 → K) (nq nb : Nat),
      Fold15Opening.InMemo rs pass1 pass2 code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows (claimEqs bind W0 target Bn.2 vals) (projO memo) r ∧
      Fold15Opening.SwIn passQ passS (projO memo)
        (Fold15Opening.theSw code deep0 deep1 deep2 deep3 rows
          (claimEqs bind W0 target Bn.2 vals) (theList2 msgs3 code2 rs2 recv2) r)
        P Q B cl nq nb ∧
      Fold15Opening.swPass
        (Fold15Opening.theSw code deep0 deep1 deep2 deep3 rows
          (claimEqs bind W0 target Bn.2 vals) (theList2 msgs3 code2 rs2 recv2) r)
        P Q B cl = true

set_option linter.unusedSectionVars false in
/-- The second level's list is within the 2^9 that the switch asks, so a
win with it is a win of `SWin`. -/
theorem swin2 (nd : dom.Nodup) (sz : dom.length = q) (uniq3 : msgs3.Nodup)
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (memo : List (SPt K × SSym U K))
    (win : SWin2 rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1
      msgs2 msgs3 rows code2 rs2 memo) :
    SWin rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1
      msgs2 msgs3 rows memo := by
  obtain ⟨Bn,W0,target,vals,mB,lv,wrong,r,recv2,P,Q,B,cl,nq,nb,inMemo,swIn,pass⟩ := win
  exact ⟨Bn,W0,target,vals,mB,lv,wrong,r,theList2 msgs3 code2 rs2 recv2,P,Q,B,cl,nq,nb,inMemo,
    Fold15List2.list2Small cert2.1 cert2.2.1 6384 cert2.2.2 code2 nz2 fits dom nd sz msgs3 uniq3
      rs2 nr2 dr2 recv2,swIn,pass⟩

set_option linter.unusedSectionVars false in
open Classical in
/-- The summary, with plain numbers. A commitment of valid geometry, 2^64
work words of which the fold, batch, query and switch gates pass at most
2^49, 2^51, 2^46 and 2^55 (15, 13, 18 and 9 bits), and any strategy of at
most `T` asks: `2^128` times the tapes on which it wins from a false
claim, with the second level's list the one its own agreement gives, is
at most `T` times all tapes. -/
theorem sound [DecidableEq (SPt K)]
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
    (s : OracleRounds.Strat (SPt K) (SSym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    2^128 * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (SWin2 rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows code2 rs2 (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (sanswers dom rs work) m).length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (sound128 dom rs work pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0
      msgs1 msgs2 msgs3 rows nd sz all word gate1 gate2 gateQ gateS nc depth nb depthb len0 len1
      len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr
      dr s T within m)
  intro t _ win
  have w : SWin2 rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1
      msgs2 msgs3 rows code2 rs2 (OracleRounds.run s [] t) := by simpa using win
  have w' := swin2 dom rs pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16 msgs0
    msgs1 msgs2 msgs3 rows nd sz uniq3 code2 rs2 nz2 fits nr2 dr2 _ w
  simpa using w'

/-- The numbers: the binding points' fraction over `2^250 q`, the
largest fraction `1/q = 2^-128`, the seventeen points of one
verification, and the second level's sizes at this file's lane degree. -/
theorem numbers :
    2^250 * q = 2^196 * (2^54 * q) ∧ 2^54 * q ≤ 2^250 ∧ q = 2^128 ∧ 1 + 16 = 17 ∧
    D2 * 16 = 6384 ∧ L2 ≤ 2^9 ∧ D2 ≤ 2^9 := by decide

end Sound

/-! ### A commitment that fixes only some rows -/

section MaskedPoints
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (defined : K → Bool) (work : List U)
  (pass1 pass2 passQ passS : U → Bool)

/-- An answer that is an error at a point, with agreement counted on the
rows `defined` marks. The binding points' error is the one of the total
word: its exception covers the list of every partial word inside it. -/
noncomputable def msbad (p : SPt K) (x : SSym U K) : Bool :=
  match p with
  | .bind c => Fold15Init.bindErr c x.2
  | .op p => Fold15MaskedOpening.mObad dom rs defined pass1 pass2 passQ passS p x.1

/-- The fractions of `sbound`, for the masked errors. -/
theorem msbound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nr : rs.length = n) (dr : rs.Nodup) (p : SPt K) :
    2^250 * q * ((sanswers dom rs work).filter
      (msbad dom rs defined pass1 pass2 passQ passS p)).length ≤
      se p * (sanswers dom rs work).length := by
  cases p with
  | bind c =>
    have b := Fold15Init.bindPoint dom nd sz c
    rw [Nat.one_mul] at b
    have sc := Fold15Opening.scaleCap _ _ (2^196) (2^54 * q) (2^250 * q) (by decide) b
    exact Fold15Opening.rightCap (Fold15Opening.oanswers dom rs work) _
      (Fold15Init.bindErr c) _ _ sc
  | op p =>
    have b := Fold15MaskedOpening.mObound dom rs defined work pass1 pass2 passQ passS nd sz all
      word gate1 gate2 gateQ gateS nr dr p
    exact Fold15Opening.leftCap _ (tuples dom 2)
      (Fold15MaskedOpening.mObad dom rs defined pass1 pass2 passQ passS p) _ _ b

omit [IsCharP K 2] [DecidableEq K] in
/-- A memo with no masked error has none among its opening points. -/
theorem mProjClean (memo : List (SPt K × SSym U K))
    (clean : OracleRounds.hasBad (msbad dom rs defined pass1 pass2 passQ passS) memo = false) :
    OracleRounds.hasBad (Fold15MaskedOpening.mObad dom rs defined pass1 pass2 passQ passS)
      (projO memo) = false := by
  cases hb : OracleRounds.hasBad
      (Fold15MaskedOpening.mObad dom rs defined pass1 pass2 passQ passS) (projO memo) with
  | false => rfl
  | true =>
    unfold OracleRounds.hasBad at hb
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp hb
    obtain ⟨x,hx,e⟩ := projOf memo pa hpa
    have c := Fold15Opening.cleanAt _ memo clean _ hx
    have c' : Fold15MaskedOpening.mObad dom rs defined pass1 pass2 passQ passS pa.1 x.1 =
        false := c
    rw [e,c'] at bpa
    cases bpa

end MaskedPoints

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

/-- The list the partial commitment fixes: the messages with at least
`a` defined agreeing rows. -/
noncomputable def mList : List (Fin (2*(2*(2*(2*6384)))) → K) :=
  Fold15Masked.mInitList (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs defined rows msgs16

/-- The claim is false at the binding points, for the partial word: the
message of `mList` that the binding values name has the wrong inner
product, or they name none. -/
def mClaimFalse (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (s vals : List K) : Prop :=
  Fold15Init.FalseClaim (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind
    (mList rs defined code msgs16 rows) W0 target s vals

omit [IsCharP K 2] [DecidableEq K] in
/-- The masked list is inside the list of the rows read as a total word:
a defined agreeing row agrees with the values written for it. -/
theorem mListSub (u : Fin (2*(2*(2*(2*6384)))) → K)
    (hu : u ∈ mList rs defined code msgs16 rows) :
    u ∈ (theCommit rs code bind msgs16 rows).list := by
  obtain ⟨mem,near⟩ := List.mem_filter.mp hu
  refine List.mem_filter.mpr ⟨mem,_root_.decide_eq_true
    (Nat.le_trans (of_decide_eq_true near) ?_)⟩
  apply leN
  intro r _
  cases h : Fold15Masked.mHit (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code defined rows
      (fun _ _ => 0) 0 u r
  · exact Nat.zero_le _
  · have t := Fold15Masked.mHitNear _ _ code defined rows (fun _ _ => 0) 0 u r h
    have t' : Fold15Rounds.hitRow (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rows
        (fun _ _ => 0) 0 u r = true := t
    show bit true ≤ bit (Fold15Rounds.hitRow (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rows
      (fun _ _ => 0) 0 u r)
    rw [t']
    exact Nat.le_refl _

omit [DecidableEq K] in
/-- A false claim about the message a partial commitment binds leaves the
opening doomed before its first batch, in the masked sense, when the
binding points separate the list of the rows read as a total word. -/
theorem mInitOfFalse (full16 : ∀ u, u ∈ msgs16)
    (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (s vals : List K)
    (len : s.length = vals.length)
    (good : Fold15Init.bindBad (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind
      (theCommit rs code bind msgs16 rows).list s = false)
    (wrong : mClaimFalse rs defined code bind msgs16 rows W0 target s vals) :
    Fold15Masked.MInitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs defined rows
      (claimEqs bind W0 target s vals) := by
  intro ⟨u,eqs,ag⟩
  have hu : u ∈ mList rs defined code msgs16 rows :=
    List.mem_filter.mpr ⟨full16 u,_root_.decide_eq_true ag⟩
  have good' : Fold15Init.bindBad (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind
      (mList rs defined code msgs16 rows) s = false := by
    cases h : Fold15Init.bindBad (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind
        (mList rs defined code msgs16 rows) s
    · rfl
    · have t := Fold15Init.bindBadSub _ _ bind _ _
        (fun v hv => mListSub rs defined code bind msgs16 rows v hv) s h
      rw [good] at t
      cases t
  have cu : Fold15Init.Consistent (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind s vals u := by
    intro p hp
    exact eqs (Fold15Init.bindRow _ _ bind p.1,p.2)
      (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have claim : dot u W0 (List.finRange (2*(2*(2*(2*6384))))) = target :=
    eqs (W0,target) (by simp [claimEqs,Fold15Init.bindEqs])
  rcases wrong with ⟨v,hv,cv,ne⟩|none
  · have e := Fold15Init.committedUnique _ _ bind _ s vals len good' u v hu hv cu cv
    rw [e] at claim
    exact ne claim
  · exact none u hu cu

/-- The second level's list for a partial word under the new root:
agreement is counted on the rows `defined2` marks. -/
noncomputable def mList2 (code2 rs2 : List K) (defined2 : K → Bool) (recv2 : K → Fin 16 → K) :
    List (Fin 6384 → K) :=
  Fold15List2.maskedList2 D2 6384 A2 code2 defined2 recv2 msgs3 rs2

/-- The adversary wins from a false claim against a commitment that fixes
only some rows. Its memo holds the binding points; a claim that is false
of the message the partial word binds; a run through the first batch and
the four folds with every work word passing; and the switch, with the
second level's list that of a partial word under the new root, every
queried row opening, both words passing and the second level not doomed
at its start. -/
def MSWin (code2 rs2 : List K) (memo : List (SPt K × SSym U K)) : Prop :=
  ∃ (Bn : SSym U K) (W0 : Fin (2*(2*(2*(2*6384)))) → K) (target : K) (vals : List K),
    (SPt.bind (theCommit rs code bind msgs16 rows),Bn) ∈ memo ∧ vals.length = 2 ∧
    mClaimFalse rs defined code bind msgs16 rows W0 target Bn.2 vals ∧
    ∃ (r : Fold15Opening.Run U K) (defined2 : K → Bool) (recv2 : K → Fin 16 → K)
      (P Q B : Fold15Opening.OSym U K) (cl : Fin 2 → K) (nq nb : Nat),
      Fold15Opening.InMemo rs pass1 pass2 code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows (claimEqs bind W0 target Bn.2 vals) (projO memo) r ∧
      Fold15Opening.SwIn passQ passS (projO memo)
        (Fold15MaskedOpening.mTheSw defined opened code deep0 deep1 deep2 deep3 rows
          (claimEqs bind W0 target Bn.2 vals) (mList2 msgs3 code2 rs2 defined2 recv2) r)
        P Q B cl nq nb ∧
      Fold15Opening.swPass
        (Fold15MaskedOpening.mTheSw defined opened code deep0 deep1 deep2 deep3 rows
          (claimEqs bind W0 target Bn.2 vals) (mList2 msgs3 code2 rs2 defined2 recv2) r)
        P Q B cl = true

set_option linter.unusedSectionVars false in
/-- A false claim against a partial commitment is won only through an
error at some point. -/
theorem mswinBad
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
    (extracts : Fold15.Extracts defined rows (fun _ _ => 0) opened)
    (code2 rs2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (nr2 : rs2.length = 131072) (dr2 : rs2.Nodup)
    (memo : List (SPt K × SSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ sanswers dom rs work)
    (win : MSWin rs defined opened pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3
      msgs16 msgs0 msgs1 msgs2 msgs3 rows code2 rs2 memo) :
    OracleRounds.hasBad (msbad dom rs defined pass1 pass2 passQ passS) memo = true := by
  classical
  obtain ⟨Bn,W0,target,vals,mB,lv,wrong,r,defined2,recv2,P,Q,B,cl,nq,nbb,inMemo,swIn,pass⟩ := win
  cases clean : OracleRounds.hasBad (msbad dom rs defined pass1 pass2 passQ passS) memo with
  | true => rfl
  | false =>
    have valid : (theCommit rs code bind msgs16 rows).valid :=
      ⟨by decide,by decide,by decide,nc,depth,nb,depthb,uniq16,nr,dr⟩
    have ls : Bn.2.length = 2 :=
      tupleLen dom 2 _ (Fold15Oracle.pairsMem _ _ Bn.1 Bn.2 (from_tape _ mB)).2
    have bB := Fold15Opening.cleanAt _ memo clean _ mB
    have bB' : Fold15Init.bindErr (theCommit rs code bind msgs16 rows) Bn.2 = false := bB
    have good : Fold15Init.bindBad (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind
        (theCommit rs code bind msgs16 rows).list Bn.2 = false := by
      unfold Fold15Init.bindErr at bB'
      simpa [valid] using bB'
    have doomed := mInitOfFalse rs defined code bind msgs16 rows full16 W0 target Bn.2 vals
      (by rw [ls,lv]) good wrong
    have cap : (mList2 msgs3 code2 rs2 defined2 recv2).length ≤ 2^9 :=
      Nat.le_trans (Fold15List2.maskedList2Cap cert2.1 6384 cert2.2.2 code2 nz2 fits dom nd sz
        msgs3 uniq3 rs2 nr2 dr2 defined2 recv2) cert2.2.1
    have bad := Fold15MaskedOpening.mWinBad dom rs defined opened work pass1 pass2 passQ passS
      code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows
      (claimEqs bind W0 target Bn.2 vals) nd sz nc depth len0 len1 len2 len3 np0 np1 np2 np3
      uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
      (Fold15Init.bindEqsLen (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) bind W0 target Bn.2 vals ls lv)
      extracts doomed (projO memo) (projTape dom rs work memo from_tape)
      ⟨r,mList2 msgs3 code2 rs2 defined2 recv2,P,Q,B,cl,nq,nbb,inMemo,cap,swIn,pass⟩
    rw [mProjClean dom rs defined pass1 pass2 passQ passS memo clean] at bad
    cases bad

set_option linter.unusedSectionVars false in
open Classical in
/-- The finer form for a partial commitment: each first-asked point is
charged its own fraction `se p`. -/
theorem soundMaskedCost [DecidableEq (SPt K)]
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
    (s : OracleRounds.Strat (SPt K) (SSym U K)) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (MSWin rs defined opened pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
        msgs0 msgs1 msgs2 msgs3 rows code2 rs2 (OracleRounds.run s [] t)))).length ≤
      OracleRounds.sumN (OracleRounds.seqs (sanswers dom rs work) m)
        (fun t => OracleRounds.cost se s [] t) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (OracleRounds.oracleCost (sanswers dom rs work)
      (msbad dom rs defined pass1 pass2 passQ passS) (2^250 * q) se
      (msbound dom rs defined work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS
        nr dr) s m)
  intro t ht win
  apply mswinBad dom rs defined opened work pass1 pass2 passQ passS code bind deep0 deep1 deep2
    deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0
    np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr extracts
    code2 rs2 nz2 fits nr2 dr2
  · exact OracleRounds.runAns (fun x => x ∈ sanswers dom rs work) s [] t
      (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
  · simpa using win

set_option linter.unusedSectionVars false in
open Classical in
/-- The summary for a commitment that fixes only some rows. Under
`Extracts` for the first tree's rows, and with the second level's list
that of a partial word under the new root: `2^128` times the tapes on
which a strategy of at most `T` asks wins from a false claim is at most
`T` times all tapes. -/
theorem soundMasked [DecidableEq (SPt K)]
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
    (s : OracleRounds.Strat (SPt K) (SSym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    2^128 * ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (MSWin rs defined opened pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
        msgs0 msgs1 msgs2 msgs3 rows code2 rs2 (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (sanswers dom rs work) m).length := by
  have b := OracleRounds.oracleMax (sanswers dom rs work)
    (msbad dom rs defined pass1 pass2 passQ passS) (2^250 * q) (2^250) (fun p =>
      Nat.le_trans
        (msbound dom rs defined work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ
          gateS nr dr p)
        (Nat.mul_le_mul_right _ (seMax p)))
    s T within m
  have sub : ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t => decide
      (MSWin rs defined opened pass1 pass2 passQ passS code bind deep0 deep1 deep2 deep3 msgs16
        msgs0 msgs1 msgs2 msgs3 rows code2 rs2 (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (sanswers dom rs work) m).filter (fun t =>
        OracleRounds.hasBad (msbad dom rs defined pass1 pass2 passQ passS)
          (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply mswinBad dom rs defined opened work pass1 pass2 passQ passS code bind deep0 deep1 deep2
      deep3 msgs16 msgs0 msgs1 msgs2 msgs3 rows nd sz nc depth nb depthb len0 len1 len2 len3 np0
      np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr extracts
      code2 rs2 nz2 fits nr2 dr2
    · exact OracleRounds.runAns (fun x => x ∈ sanswers dom rs work) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  have e : 2^250 * (T * (OracleRounds.seqs (sanswers dom rs work) m).length) =
      T * 2^250 * (OracleRounds.seqs (sanswers dom rs work) m).length := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2^250) T]
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ sub) b

end Masked

#print axioms cert2
#print axioms sbound
#print axioms swinBad
#print axioms soundCost
#print axioms sound128
#print axioms swin2
#print axioms sound
#print axioms numbers

#print axioms msbound
#print axioms mInitOfFalse
#print axioms mswinBad
#print axioms soundMaskedCost
#print axioms soundMasked

end Fold15Sound
