/-
Fold15Oracle • Lean 4.24.0 • Std only • imports Fold15Rounds, OracleRounds
Check with Fold15.olean, Fold15Rounds.olean and OracleRounds.olean on
LEAN_PATH:
  lean -DwarningAsError=true Fold15Oracle.lean

One first-level fold of the 5x5 fixture against an adaptive adversary
with a random oracle, from the three per-message bounds of Fold15Rounds
and the first-error bound of OracleRounds. No tape is assumed fresh: the
adversary's points, its prover messages and its nonces are any functions
of the answers it has seen.

Oracle points of fold j, for a fixed pre-DEEP history (received rows,
weights, inherited target), and where they are in `prove_or_verify` of
crates/hinoki/src/pcs/beep/mod.rs:

  deep                         `transcript.points(security.fold_samples(log))`
                               six field elements, no nonce. The point is
                               the transcript before them.
  fold s responses diff        `transcript.work(security.fold_work, ..)` and
       constant square nonce   `transcript.challenger.field()`. The point
                               is the transcript after the DEEP points `s`,
                               the DEEP responses and the round polynomial,
                               with the nonce. Its answer is a work word
                               and the fold challenge x.
  batch s .. x nonce nonce'    `transcript.work(security.batch_work, ..)`
                               and `transcript.points(points.len() + 1)`.
                               The point is the transcript after x, with
                               the second nonce. Its answer is a work word
                               and the seven batch weights.

A point carries the earlier answers it follows (`s`, then `x`) as the
transcript does: sampled bytes are absorbed into the hash state
(`fill_sampling_bytes`), and so is each nonce (`grind`, `check_work`). An
answer is an error at a point by a test on the point and the answer alone:

  deep     the six points fail to separate the lists           2^-250
  fold     `s` separates, the work word passes 15 bits and
           the challenge is lucky                              1/q
  batch    `x` is not lucky, the work word passes 13 bits and
           some message passes the batched equation            1/q

Proved, for a doomed state before the fold
* `pointBound`   those three fractions, at every point.
* `foldOracle`   a strategy that first asks at most t1 deep points, t2
                 fold attempts and t3 batch attempts on any tape ends
                 with an error on at most t1 2^-250 + t2 / q + t3 / q of
                 the tapes.
* `foldOracleMax` at most T asks in all: at most T / q of the tapes.
* `winBad`       if the memo holds a chain deep, fold, batch that follows
                 its own answers, with both work words passing, and some
                 message passes the batched equation with the raised
                 agreement, then the memo holds an error.
* `foldOracleSound` so the tapes on which the adversary gets such a chain
                 are at most T / q of the tapes.
* `Hist`, `levelOracle`, `levelWin`, `twoFolds`
                 the same with the history as part of the point, for any
                 histories of any of the four folds and one T for all of
                 them. `twoFolds`: through `nextDoomed`, a chain at one
                 fold and a chain at the fold it leads to, with no error
                 in the memo, leave the second fold doomed after its
                 weights. An error at a point of a history counts only if
                 the history is doomed before its fold.

The model against the code
* One answer of the tape is a block of six field elements, a work word
  with a field element, and a work word with seven field elements. A
  point reads its own part. The parts are uniform and independent, so
  this is the uniform answer of each kind of point.
* A work word and the challenge of the same attempt are one answer of an
  attempt. In the code they are two hashes: the work word is BLAKE2s of
  a seed (work domain tag, transcript digest, bit count) and the nonce,
  and the challenge is expanded from the transcript state after the nonce
  is absorbed. They are modelled as independent oracles; the domain tag
  is what separates them. `OracleRounds.Sided` is the form in which the
  two are asked apart; a strategy there is a strategy here.
* The work test of the code is `leading_zeros >= bits` on a 64-bit word:
  exactly 2^(64 - bits) of the 2^64 words pass. Here `pass1` and `pass2`
  are any tests that pass at most 2^49 and 2^51 words.
* The six DEEP points are six calls of `field()` with nothing of the
  prover between them. They are one point here. The code samples
  `fold_samples(log)` points, which is six at the fixture's size.
* Two transcripts with the same 32-byte digest have the same work seed.
  Such a collision is outside the model, as is any collision of the hash.
* The verifier's own hashes count as asks: a chain the adversary did not
  ask in full is asked when it is verified.
* Constants are the base file's fixture. The first fold challenge is
  rejected when it is zero; that only removes challenges.

Outside this file: the tree switch and the queries, the fold whose output
has one lane (`nextDoomed` links outputs of 8, 4 and 2 lanes), the Rust
maps, and a commitment that fixes only some rows (Fold15Erasures).
-/
import Fold15Rounds
import OracleRounds

namespace Fold15Oracle
open Fold15 Adaptive AgreementLoss Fold15Rounds

/-- One answer of the tape: six DEEP points, a work word with a fold
challenge, and a work word with seven batch weights. -/
abbrev Sym (U K : Type) := List K × ((U × K) × (U × List K))

/-- The oracle points of one fold. -/
inductive Pt (K : Type) where
  | deep : Pt K
  | fold (s : List K) (responses diff : Fin 6 → K) (constant square : K) (nonce : Nat) : Pt K
  | batch (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
      (nonce nonce' : Nat) : Pt K

/-- 0 for the DEEP points, 1 for a fold attempt, 2 for a batch attempt. -/
def kind {K : Type} : Pt K → Nat
  | .deep => 0
  | .fold .. => 1
  | .batch .. => 2

theorem pairsMem {A B : Type} (xs : List A) (ys : List B) (x : A) (y : B)
    (h : (x,y) ∈ pairs xs ys) : x ∈ xs ∧ y ∈ ys := by
  obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,e⟩ := List.mem_map.mp m
  cases e
  exact ⟨hu,hv⟩

theorem filterZero {A : Type} (xs : List A) (p : A → Bool) (h : ∀ x ∈ xs, p x = false) :
    (xs.filter p).length = 0 := by
  have t := filterLe xs p (fun _ => false) (fun x hx px => by rw [h x hx] at px; exact px)
  rw [OracleRounds.filterNone] at t
  omega

section Fold
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2]
variable (N W lanes : Nat) (code deep dom : List K) (messages : List (Fin N → K))
  (rs : List K) (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K) (j : Nat)
  (work : List U) (pass1 pass2 : U → Bool)

/-- The answers, uniform: every block, word and tuple. -/
def answers : List (Sym U K) :=
  pairs (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))

open Classical in
/-- An answer that is an error at a point. -/
noncomputable def badAt (pt : Pt K) (a : Sym U K) : Bool :=
  match pt with
  | .deep => deepBad N W lanes code deep dom messages rs recv delta a.1
  | .fold s r df c sq _ =>
    decide (s ∈ tuples dom 6) &&
      (!deepBad N W lanes code deep dom messages rs recv delta s &&
        (pass1 a.2.1.1 &&
          luckyB N W lanes code deep rs recv delta w d target j s r df c sq a.2.1.2))
  | .batch s r df c sq x _ _ =>
    !luckyB N W lanes code deep rs recv delta w d target j s r df c sq x &&
      (pass2 a.2.2.1 &&
        pass3B N W lanes code deep rs recv delta w d target j s r df c sq x a.2.2.2)

/-- What the base theorems ask of a history. -/
structure Valid : Prop where
  geometry : geometry5 N W lanes deep.length
  nc : ∀ c ∈ code, c ≠ 0
  depth : code.length = 13
  np : ∀ c ∈ deep, c ≠ 0
  uniq : messages.Nodup
  full : ∀ u, u ∈ messages
  nr : rs.length = n
  dr : rs.Nodup
  hj : j < 4

/-- The errors at every point: `2^-250` of the answers at the DEEP point,
`1/q` at a fold attempt and `1/q` at a batch attempt. -/
theorem pointBound (v : Valid N W lanes code deep messages rs j)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (doomed : Doomed0 N W code rs recv delta w d target j) (pt : Pt K) :
    2^250 * q * ((answers dom work).filter
      (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2 pt)).length ≤
      (if kind pt = 0 then q else if kind pt = 1 then 2^250 else 2^250) *
        (answers dom work).length := by
  cases pt with
  | deep =>
    have e : badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2
        (U := U) .deep = fun a => deepBad N W lanes code deep dom messages rs recv delta a.1 := rfl
    rw [e]
    have b := pairCapLeft (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
      (deepBad N W lanes code deep dom messages rs recv delta) (2^250)
      (deepStep N W lanes code deep dom messages rs recv delta v.geometry v.nc v.depth v.np
        nd sz all v.uniq v.nr v.dr).2
    have m := Nat.mul_le_mul_left q b
    simp only [kind,if_true]
    unfold answers
    rw [Nat.mul_comm (2^250) q,Nat.mul_assoc]
    exact m
  | fold s r df c sq nonce =>
    simp only [kind,Nat.succ_ne_zero,if_false,if_true]
    suffices h : q * ((answers dom work).filter
        (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2
          (.fold s r df c sq nonce))).length ≤ (answers dom work).length by
      have m := Nat.mul_le_mul_left (2^250) h
      rw [Nat.mul_assoc]
      exact m
    by_cases hs : s ∈ tuples dom 6
    · cases good : deepBad N W lanes code deep dom messages rs recv delta s
      · have state : Doomed1 N W lanes code deep dom messages rs recv delta w d target j s :=
          ⟨doomed,good⟩
        have gate := foldGate N W lanes code deep dom messages rs recv delta w d target j work
          pass1 word gate1 v.geometry nd sz all v.full v.nr v.hj s hs state r df c sq
        have inner := pairCapLeft (pairs work dom) (pairs work (tuples dom 7))
          (fun p => pass1 p.1 &&
            luckyB N W lanes code deep rs recv delta w d target j s r df c sq p.2) q gate
        have outer := pairCap (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
          (fun a : Sym U K => pass1 a.2.1.1 &&
            luckyB N W lanes code deep rs recv delta w d target j s r df c sq a.2.1.2) q
          (fun _ _ => inner)
        refine Nat.le_trans (Nat.mul_le_mul_left q (filterLe _ _ _ ?_)) outer
        intro a _ ha
        unfold badAt at ha
        simp only [Bool.and_eq_true] at ha
        simp only [Bool.and_eq_true]
        exact ha.2.2
      · rw [filterZero]
        · exact Nat.zero_le _
        · intro a _
          unfold badAt
          simp [good]
    · rw [filterZero]
      · exact Nat.zero_le _
      · intro a _
        unfold badAt
        simp [hs]
  | batch s r df c sq x nonce nonce' =>
    simp only [kind,Nat.succ_ne_zero,if_false]
    suffices h : q * ((answers dom work).filter
        (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2
          (.batch s r df c sq x nonce nonce'))).length ≤ (answers dom work).length by
      have m := Nat.mul_le_mul_left (2^250) h
      rw [Nat.mul_assoc]
      simpa using m
    cases lucky : luckyB N W lanes code deep rs recv delta w d target j s r df c sq x
    · have unlucky : ¬ Lucky N W lanes code deep rs recv delta w d target j s r df c sq x := by
        unfold luckyB at lucky
        simpa using lucky
      have gate := batchGate N W lanes code deep dom messages rs recv delta w d target j work
        pass2 word gate2 v.geometry v.nc v.depth v.np nd sz all v.uniq v.full v.nr v.dr
        s r df c sq x unlucky
      have inner := pairCap (pairs work dom) (pairs work (tuples dom 7))
        (fun a : (U × K) × (U × List K) => pass2 a.2.1 &&
          pass3B N W lanes code deep rs recv delta w d target j s r df c sq x a.2.2) q
        (fun _ _ => gate)
      have outer := pairCap (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
        (fun a : Sym U K => pass2 a.2.2.1 &&
          pass3B N W lanes code deep rs recv delta w d target j s r df c sq x a.2.2.2) q
        (fun _ _ => inner)
      refine Nat.le_trans (Nat.mul_le_mul_left q (filterLe _ _ _ ?_)) outer
      intro a _ ha
      unfold badAt at ha
      simp only [Bool.and_eq_true] at ha
      simp only [Bool.and_eq_true]
      exact ha.2
    · rw [filterZero]
      · exact Nat.zero_le _
      · intro a _
        unfold badAt
        simp [lucky]

/-- An adaptive strategy against the oracle of one fold. If on every tape
it first asks at most `t1` DEEP points, `t2` fold attempts and `t3`
batch attempts, the tapes on which its memo ends with an error are at
most `t1 2^-250 + t2 / q + t3 / q` of the tapes: `2^250 q` times their
number is at most `t1 q + t2 2^250 + t3 2^250` times all tapes. -/
theorem foldOracle [DecidableEq (Pt K)] (v : Valid N W lanes code deep messages rs j)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (doomed : Doomed0 N W code rs recv delta w d target j)
    (s : OracleRounds.Strat (Pt K) (Sym U K)) (m t1 t2 t3 : Nat)
    (asks1 : ∀ t ∈ OracleRounds.seqs (answers dom work) m,
      OracleRounds.cost (fun p => if kind p = 0 then 1 else 0) s [] t ≤ t1)
    (asks2 : ∀ t ∈ OracleRounds.seqs (answers dom work) m,
      OracleRounds.cost (fun p => if kind p = 1 then 1 else 0) s [] t ≤ t2)
    (asks3 : ∀ t ∈ OracleRounds.seqs (answers dom work) m,
      OracleRounds.cost (fun p => if kind p = 0 then 0 else if kind p = 1 then 0 else 1)
        s [] t ≤ t3) :
    2^250 * q * ((OracleRounds.seqs (answers dom work) m).filter (fun t =>
      OracleRounds.hasBad
        (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2)
        (OracleRounds.run s [] t))).length ≤
      (t1 * q + t2 * 2^250 + t3 * 2^250) * (OracleRounds.seqs (answers dom work) m).length :=
  OracleRounds.oracleRounds3 (answers dom work) _ (2^250 * q) kind q (2^250) (2^250)
    (pointBound N W lanes code deep dom messages rs recv delta w d target j work pass1 pass2
      v nd sz all word gate1 gate2 doomed) s m t1 t2 t3 asks1 asks2 asks3

/-- At most `T` asks in all, of any points in any order: the tapes on
which the memo ends with an error are at most `T / q` of the tapes. -/
theorem foldOracleMax [DecidableEq (Pt K)] (v : Valid N W lanes code deep messages rs j)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (doomed : Doomed0 N W code rs recv delta w d target j)
    (s : OracleRounds.Strat (Pt K) (Sym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    q * ((OracleRounds.seqs (answers dom work) m).filter (fun t =>
      OracleRounds.hasBad
        (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2)
        (OracleRounds.run s [] t))).length ≤
      T * (OracleRounds.seqs (answers dom work) m).length := by
  have b := OracleRounds.oracleMax (answers dom work)
    (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2)
    (2^250 * q) (2^250) (fun pt => by
      have t := pointBound N W lanes code deep dom messages rs recv delta w d target j work
        pass1 pass2 v nd sz all word gate1 gate2 doomed pt
      refine Nat.le_trans t (Nat.mul_le_mul_right _ ?_)
      have small : q ≤ 2^250 := by decide
      by_cases h0 : kind pt = 0
      · simp [h0,small]
      · by_cases h1 : kind pt = 1 <;> simp [h0,h1])
    s T within m
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  have e : 2^250 * (T * (OracleRounds.seqs (answers dom work) m).length) =
      T * 2^250 * (OracleRounds.seqs (answers dom work) m).length := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2^250) T]
  rw [e]
  exact b

/-- The adversary has what a verifier would accept of this fold and the
state after its weights is not doomed: the memo holds the DEEP point, a
fold attempt that carries the DEEP answer, and a batch attempt that
carries the fold challenge, both work words pass, and some message passes
the batched equation with the raised agreement. -/
def Win (memo : List (Pt K × Sym U K)) : Prop :=
  ∃ (a0 a1 a2 : Sym U K) (r df : Fin 6 → K) (c sq : K) (nonce nonce' : Nat),
    (Pt.deep, a0) ∈ memo ∧ (Pt.fold a0.1 r df c sq nonce, a1) ∈ memo ∧
    (Pt.batch a0.1 r df c sq a1.2.1.2 nonce nonce', a2) ∈ memo ∧
    pass1 a1.2.1.1 = true ∧ pass2 a2.2.2.1 = true ∧
    ¬ Doomed3 N W lanes code deep rs recv delta w d target j a0.1 r df c sq a1.2.1.2 a2.2.2.2

omit [IsCharP K 2] in
/-- A fold is won only through an error: at the DEEP point, at the fold
attempt or at the batch attempt of the chain. This does not ask that the
fold was doomed; the bounds on the errors do. -/
theorem winBad
    (memo : List (Pt K × Sym U K)) (from_tape : ∀ pa ∈ memo, pa.2 ∈ answers dom work)
    (win : Win N W lanes code deep rs recv delta w d target j pass1 pass2 memo) :
    OracleRounds.hasBad
      (badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2) memo =
      true := by
  classical
  obtain ⟨a0,a1,a2,r,df,c,sq,nonce,nonce',m0,m1,m2,p1,p2,not3⟩ := win
  unfold OracleRounds.hasBad
  apply Decidable.byContradiction
  intro clean
  have none : ∀ pa ∈ memo,
      badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2 pa.1 pa.2 =
        false := by
    intro pa hpa
    cases hb : badAt N W lanes code deep dom messages rs recv delta w d target j pass1 pass2
      pa.1 pa.2
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨pa,hpa,hb⟩) clean
  have hs : a0.1 ∈ tuples dom 6 := by
    have h := from_tape _ m0
    unfold answers at h
    obtain ⟨b,rest⟩ := a0
    exact (pairsMem _ _ b rest h).1
  have b0 := none _ m0
  have b1 := none _ m1
  have b2 := none _ m2
  have good : deepBad N W lanes code deep dom messages rs recv delta a0.1 = false := b0
  have unlucky : luckyB N W lanes code deep rs recv delta w d target j a0.1 r df c sq a1.2.1.2 =
      false := by
    unfold badAt at b1
    simpa [hs,good,p1] using b1
  have no3 : pass3B N W lanes code deep rs recv delta w d target j a0.1 r df c sq a1.2.1.2
      a2.2.2.2 = false := by
    unfold badAt at b2
    simpa [unlucky,p2] using b2
  apply not3
  unfold pass3B at no3
  unfold Doomed3
  simpa using no3

open Classical in
/-- The tapes on which a strategy of at most `T` asks wins a doomed fold
are at most `T / q` of the tapes. -/
theorem foldOracleSound [DecidableEq (Pt K)] (v : Valid N W lanes code deep messages rs j)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (doomed : Doomed0 N W code rs recv delta w d target j)
    (s : OracleRounds.Strat (Pt K) (Sym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    q * ((OracleRounds.seqs (answers dom work) m).filter (fun t => decide
      (Win N W lanes code deep rs recv delta w d target j pass1 pass2
        (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (answers dom work) m).length := by
  refine Nat.le_trans (Nat.mul_le_mul_left q (filterLe _ _ _ ?_))
    (foldOracleMax N W lanes code deep dom messages rs recv delta w d target j work pass1 pass2
      v nd sz all word gate1 gate2 doomed s T within m)
  intro t ht win
  apply winBad N W lanes code deep dom messages rs recv delta w d target j work pass1 pass2
  · exact OracleRounds.runAns (fun a => a ∈ answers dom work) s [] t
      (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
  · simpa using win

end Fold

/-! ### Every history of the level at once -/

section Level
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2]

/-- The history before the DEEP points of one first-level fold: its
geometry, the code and DEEP normalizers, the message universe, the rows
and the word received on them, the weights, the inherited target and the
fold's number. -/
structure Hist (K : Type) where
  N : Nat
  W : Nat
  lanes : Nat
  code : List K
  deep : List K
  messages : List (Fin N → K)
  rs : List K
  recv : K → Fin W → K
  delta : K → Fin W → K
  w : Fin N → K
  d : Fin N → K
  target : K
  j : Nat

/-- A history the base theorems apply to. -/
def Hist.valid (h : Hist K) : Prop := Valid h.N h.W h.lanes h.code h.deep h.messages h.rs h.j

/-- The state before the fold of a history is doomed. -/
def Hist.doomed (h : Hist K) : Prop :=
  Doomed0 h.N h.W h.code h.rs h.recv h.delta h.w h.d h.target h.j

variable (dom : List K) (work : List U) (pass1 pass2 : U → Bool)

open Classical in
/-- An error at a point of a history. It counts only if the history is
one the theorems apply to and its state before the fold is doomed. -/
noncomputable def badL (hp : Hist K × Pt K) (a : Sym U K) : Bool :=
  decide (hp.1.valid ∧ hp.1.doomed) &&
    badAt hp.1.N hp.1.W hp.1.lanes hp.1.code hp.1.deep dom hp.1.messages hp.1.rs hp.1.recv
      hp.1.delta hp.1.w hp.1.d hp.1.target hp.1.j pass1 pass2 hp.2 a

theorem levelBound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (hp : Hist K × Pt K) :
    2^250 * q * ((answers dom work).filter (badL dom pass1 pass2 hp)).length ≤
      (if kind hp.2 = 0 then q else if kind hp.2 = 1 then 2^250 else 2^250) *
        (answers dom work).length := by
  classical
  by_cases ok : hp.1.valid ∧ hp.1.doomed
  · have e : badL dom pass1 pass2 (U := U) hp =
        badAt hp.1.N hp.1.W hp.1.lanes hp.1.code hp.1.deep dom hp.1.messages hp.1.rs hp.1.recv
          hp.1.delta hp.1.w hp.1.d hp.1.target hp.1.j pass1 pass2 hp.2 := by
      funext a
      unfold badL
      simp [ok]
    rw [e]
    exact pointBound hp.1.N hp.1.W hp.1.lanes hp.1.code hp.1.deep dom hp.1.messages hp.1.rs
      hp.1.recv hp.1.delta hp.1.w hp.1.d hp.1.target hp.1.j work pass1 pass2 ok.1 nd sz all
      word gate1 gate2 ok.2 hp.2
  · rw [filterZero]
    · exact Nat.zero_le _
    · intro a _
      unfold badL
      simp [ok]

/-- The whole level against one adversary. Its points are DEEP points,
fold attempts and batch attempts of any histories, of any of the folds,
in any order. If on every tape it first asks at most `t1`, `t2`, `t3`
of each kind, its memo ends with an error on at most
`t1 2^-250 + t2 / q + t3 / q` of the tapes. -/
theorem levelOracle [DecidableEq (Hist K × Pt K)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (s : OracleRounds.Strat (Hist K × Pt K) (Sym U K)) (m t1 t2 t3 : Nat)
    (asks1 : ∀ t ∈ OracleRounds.seqs (answers dom work) m,
      OracleRounds.cost (fun p : Hist K × Pt K => if kind p.2 = 0 then 1 else 0) s [] t ≤ t1)
    (asks2 : ∀ t ∈ OracleRounds.seqs (answers dom work) m,
      OracleRounds.cost (fun p : Hist K × Pt K => if kind p.2 = 1 then 1 else 0) s [] t ≤ t2)
    (asks3 : ∀ t ∈ OracleRounds.seqs (answers dom work) m,
      OracleRounds.cost (fun p : Hist K × Pt K =>
        if kind p.2 = 0 then 0 else if kind p.2 = 1 then 0 else 1) s [] t ≤ t3) :
    2^250 * q * ((OracleRounds.seqs (answers dom work) m).filter (fun t =>
      OracleRounds.hasBad (badL dom pass1 pass2) (OracleRounds.run s [] t))).length ≤
      (t1 * q + t2 * 2^250 + t3 * 2^250) * (OracleRounds.seqs (answers dom work) m).length :=
  OracleRounds.oracleRounds3 (answers dom work) _ (2^250 * q) (fun p => kind p.2) q (2^250)
    (2^250) (levelBound dom work pass1 pass2 nd sz all word gate1 gate2) s m t1 t2 t3
    asks1 asks2 asks3

/-- At most `T` asks in all, over the whole level: at most `T / q` of the
tapes end with an error. -/
theorem levelOracleMax [DecidableEq (Hist K × Pt K)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (s : OracleRounds.Strat (Hist K × Pt K) (Sym U K)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ((OracleRounds.seqs (answers dom work) m).filter (fun t =>
      OracleRounds.hasBad (badL dom pass1 pass2) (OracleRounds.run s [] t))).length ≤
      T * (OracleRounds.seqs (answers dom work) m).length := by
  have b := OracleRounds.oracleMax (answers dom work) (badL dom pass1 pass2)
    (2^250 * q) (2^250) (fun hp => by
      have t := levelBound dom work pass1 pass2 nd sz all word gate1 gate2 hp
      refine Nat.le_trans t (Nat.mul_le_mul_right _ ?_)
      have small : q ≤ 2^250 := by decide
      by_cases h0 : kind hp.2 = 0
      · simp [h0,small]
      · by_cases h1 : kind hp.2 = 1 <;> simp [h0,h1])
    s T within m
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  have e : 2^250 * (T * (OracleRounds.seqs (answers dom work) m).length) =
      T * 2^250 * (OracleRounds.seqs (answers dom work) m).length := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2^250) T]
  rw [e]
  exact b

/-- The memo holds a chain of the history `h` that follows its own
answers, with both work words passing. -/
def Chain (h : Hist K) (memo : List ((Hist K × Pt K) × Sym U K))
    (a0 a1 a2 : Sym U K) (r df : Fin 6 → K) (c sq : K) (nonce nonce' : Nat) : Prop :=
  ((h,Pt.deep), a0) ∈ memo ∧ ((h,Pt.fold a0.1 r df c sq nonce), a1) ∈ memo ∧
    ((h,Pt.batch a0.1 r df c sq a1.2.1.2 nonce nonce'), a2) ∈ memo ∧
    pass1 a1.2.1.1 = true ∧ pass2 a2.2.2.1 = true

omit [IsCharP K 2] in
/-- A memo with no error keeps a doomed history doomed along a chain:
after the chain's weights no message passes the batched equation with
the raised agreement. -/
theorem levelWin (h : Hist K) (ok : h.valid) (doomed : h.doomed)
    (memo : List ((Hist K × Pt K) × Sym U K)) (from_tape : ∀ pa ∈ memo, pa.2 ∈ answers dom work)
    (clean : OracleRounds.hasBad (badL dom pass1 pass2) memo = false)
    (a0 a1 a2 : Sym U K) (r df : Fin 6 → K) (c sq : K) (nonce nonce' : Nat)
    (chain : Chain pass1 pass2 h memo a0 a1 a2 r df c sq nonce nonce') :
    Doomed3 h.N h.W h.lanes h.code h.deep h.rs h.recv h.delta h.w h.d h.target h.j
      a0.1 r df c sq a1.2.1.2 a2.2.2.2 := by
  classical
  obtain ⟨m0,m1,m2,p1,p2⟩ := chain
  have none : ∀ pa ∈ memo,
      badAt pa.1.1.N pa.1.1.W pa.1.1.lanes pa.1.1.code pa.1.1.deep dom pa.1.1.messages
        pa.1.1.rs pa.1.1.recv pa.1.1.delta pa.1.1.w pa.1.1.d pa.1.1.target pa.1.1.j
        pass1 pass2 pa.1.2 pa.2 = false ∨ ¬ (pa.1.1.valid ∧ pa.1.1.doomed) := by
    intro pa hpa
    have nb : badL dom pass1 pass2 pa.1 pa.2 = false := by
      cases hb : badL dom pass1 pass2 pa.1 pa.2
      · rfl
      · unfold OracleRounds.hasBad at clean
        rw [List.any_eq_true.mpr ⟨pa,hpa,hb⟩] at clean
        cases clean
    unfold badL at nb
    by_cases g : pa.1.1.valid ∧ pa.1.1.doomed
    · left
      simpa [g] using nb
    · right
      exact g
  have here : ∀ pt a, ((h,pt),a) ∈ memo →
      badAt h.N h.W h.lanes h.code h.deep dom h.messages h.rs h.recv h.delta h.w h.d h.target
        h.j pass1 pass2 pt a = false := by
    intro pt a hm
    cases none _ hm with
    | inl e => exact e
    | inr g => exact absurd ⟨ok,doomed⟩ g
  have hs : a0.1 ∈ tuples dom 6 := by
    have t := from_tape _ m0
    unfold answers at t
    obtain ⟨b,rest⟩ := a0
    exact (pairsMem _ _ b rest t).1
  have good : deepBad h.N h.W h.lanes h.code h.deep dom h.messages h.rs h.recv h.delta a0.1 =
      false := here _ _ m0
  have b1 := here _ _ m1
  have b2 := here _ _ m2
  have unlucky : luckyB h.N h.W h.lanes h.code h.deep h.rs h.recv h.delta h.w h.d h.target h.j
      a0.1 r df c sq a1.2.1.2 = false := by
    unfold badAt at b1
    simpa [hs,good,p1] using b1
  have no3 : pass3B h.N h.W h.lanes h.code h.deep h.rs h.recv h.delta h.w h.d h.target h.j
      a0.1 r df c sq a1.2.1.2 a2.2.2.2 = false := by
    unfold badAt at b2
    simpa [unlucky,p2] using b2
  unfold pass3B at no3
  unfold Doomed3
  simpa using no3

/-- Two folds with one memo. The first history has `2 M` coefficients in
`2 V` lanes and is doomed. The second is the one its chain leads to: `M`
coefficients in `V` lanes, the word folded at the chain's challenge, the
weights and target of its batched equation, the next fold number. If the
memo has no error, the second history is doomed after its own chain's
weights too. Used again from the second fold, this carries the doomed
state through the folds that `nextDoomed` links. -/
theorem twoFolds (M V : Nat) (size : M = 6384*V) (lanes lanes' : Nat)
    (code deep deep' rs : List K) (messages : List (Fin (2*M) → K))
    (messages' : List (Fin M → K))
    (recv delta : K → Fin (2*V) → K) (w d : Fin (2*M) → K) (target : K) (j : Nat)
    (memo : List ((Hist K × Pt K) × Sym U K)) (from_tape : ∀ pa ∈ memo, pa.2 ∈ answers dom work)
    (clean : OracleRounds.hasBad (badL dom pass1 pass2) memo = false)
    (a0 a1 a2 : Sym U K) (r df : Fin 6 → K) (c sq : K) (nonce nonce' : Nat)
    (b0 b1 b2 : Sym U K) (r' df' : Fin 6 → K) (c' sq' : K) (nonce2 nonce2' : Nat) :
    let h0 : Hist K := ⟨2*M,2*V,lanes,code,deep,messages,rs,recv,delta,w,d,target,j⟩
    let batched := combine (eqsAt (2*M) lanes deep w d target a0.1 r df c sq a1.2.1.2) a2.2.2.2
    let h1 : Hist K := ⟨M,V,lanes',code,deep',messages',rs,
      nextRecv recv delta a1.2.1.2,nextDelta recv delta a1.2.1.2,
      evens M batched.1,fun p => odds M batched.1 p - evens M batched.1 p,batched.2,j+1⟩
    h0.valid → h1.valid → h0.doomed →
    Chain pass1 pass2 h0 memo a0 a1 a2 r df c sq nonce nonce' →
    Chain pass1 pass2 h1 memo b0 b1 b2 r' df' c' sq' nonce2 nonce2' →
    Doomed3 M V lanes' code deep' rs (nextRecv recv delta a1.2.1.2)
      (nextDelta recv delta a1.2.1.2) (evens M batched.1)
      (fun p => odds M batched.1 p - evens M batched.1 p) batched.2 (j+1)
      b0.1 r' df' c' sq' b1.2.1.2 b2.2.2.2 := by
  intro h0 batched h1 ok0 ok1 doomed chain0 chain1
  have first := levelWin dom work pass1 pass2 h0 ok0 doomed memo from_tape clean
    a0 a1 a2 r df c sq nonce nonce' chain0
  have next : h1.doomed :=
    nextDoomed M V size lanes code deep rs recv delta w d target j a0.1 r df c sq a1.2.1.2
      a2.2.2.2 first
  exact levelWin dom work pass1 pass2 h1 ok1 next memo from_tape clean
    b0 b1 b2 r' df' c' sq' nonce2 nonce2' chain1

end Level

#print axioms pointBound
#print axioms foldOracle
#print axioms foldOracleMax
#print axioms winBad
#print axioms foldOracleSound
#print axioms levelBound
#print axioms levelOracle
#print axioms levelOracleMax
#print axioms levelWin
#print axioms twoFolds
end Fold15Oracle
