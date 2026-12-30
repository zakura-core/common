/-
Fold15Masked • Lean 4.24.0 • Std only
imports Fold15Rounds, Fold15Erasures, Fold15Chain, Fold15Switch
Check with the compiled modules on LEAN_PATH:
  lean -DwarningAsError=true Fold15Masked.lean

What this file is for
---------------------
Fold15Rounds, Fold15Chain and Fold15Switch state the first level and the
switch for a received word that has a value at every row. Under
Fiat-Shamir the commitment is a Merkle root, and the word behind it is
partial: `defined r` says whether row `r` was fixed when the root was.
Here every agreement count is taken on defined rows only
(`Fold15.erasedHit`), the lists are `Fold15.erasedList` and the DEEP
exception is `Fold15.erasedBad`, all three functions of the partial word
alone. With `defined` true everywhere the masked agreement is the total
one (`mHitAll`).

What is proved
--------------
1. States. `MDoomed0 .. MDoomed3`: the states of Fold15Rounds with
   agreement counted on defined rows.
2. One fold as three messages. `mDeepStep`, `mLuckyBound`, `mLuckyCount`,
   `mFoldGate`, `mBatchCount3`, `mCleanWeights`, `mLuckyPasses`,
   `mBatchGate`, `mFoldRounds`, `mFoldRoundsSum`: the statements of
   Fold15Rounds, with the same bounds (2^-250, 1/q, 1/q).
3. Fold to fold. `mMergeHit`, `mFoldLink`, `mNextDoomed`: the masked
   state after a fold's weights is the masked state before the next
   fold, FOR THE SAME `defined`. The rows are those of the first tree at
   every fold of the level; a fold combines the lanes of a row and does
   not change whether the root fixed that row. So `defined` is one
   parameter of the whole level and is not part of a fold's history.
4. The level. `mFoldStep`, `mLinkStep`, `mLevelRounds`: the four folds
   against an adaptive prover, at most four times 2^-250 + 1/q + 1/q.
   `mInitCap`, `mInitGate`, `mInitLink`, `mOpeningLevel`: with the batch
   of the statement and its binding claims before the first fold, at most
   1/q + 4 (2^-250 + 2/q). Same bounds as Fold15Chain.
5. The switch. `mSwitchAfterLastFold`: from `MDoomed3` of the last fold
   the second level starts doomed except on 2^-206 + 2^-129 + 1/q of the
   tapes, the three terms of Fold15Switch. The event requires all 35
   queried rows to open.

How it is proved
----------------
* Steps 1, 2 and 4 are the proofs of Fold15Rounds and Fold15Chain with
  the agreement predicate replaced. Fold15Rounds fixes `nearRow` in its
  definitions, so its theorems could not be instantiated; the statements
  are restated here and proved again along the same lines. Two steps
  differ. `mLuckyBound` calls `Fold15.linearFold` with the padded
  encoding of Fold15Erasures (`padEnc`, `padRecv`, `padDelta`,
  `padLinear`, `padSame`), as `erasedScalarFold15` does: no completion of
  the partial word is used for the prior statement. `mDeepStep` and
  `mInitCap` bound the lists through the total reading of `recv delta`
  (`erasedLeTotal`, `mHitNear`), which is sound because it only bounds
  list sizes.
* Step 3 reuses `Fold15Rounds.mergeHit` and `mergeDot`: a defined row on
  which both halves agree is a defined row on which the merged message
  agrees.
* Step 5 instantiates `Fold15Switch.switchSum`, which takes any agreement
  predicate, with the masked agreement, `opens := openedB opened` and
  `Fold15Switch.erasedLink`.
* Reused unchanged: the counting lemmas of Fold15Rounds and Fold15Chain,
  `eqsAt`, `pts`, `Reply`, `Hist`, `Tape`, `nextHist`, `hist1 .. hist3`,
  `initHist`, `levelTapes`, `batchBudget3`, and all of Fold15Switch.

Where `Extracts` is used
------------------------
`Fold15.Extracts defined recv delta opened`: every opening the verifier
accepts is of a row that was defined when the root was fixed, and carries
its values. It is a hypothesis about the hash, never an axiom.
* Steps 1 to 4 do not use it. The folds open no row; they only count
  defined agreeing rows.
* `extractsNext`: if it holds of a fold's rows it holds of the next
  fold's rows, for the same `defined`. So it is assumed once, of the
  first tree's sixteen-lane rows, and reaches the last fold.
* Step 5 uses it twice. `openedDefined`: a queried row that opens is
  defined, so a draw that touches an undefined row is not accepted.
  `openedValue`: the value the verifier folds out of an opened row is
  the partial word's, so the row's equation can be written with
  `lin (recv r) (delta r) x 0`. Together (`mLink`): an opened row whose
  folded value a message has is one of that message's defined agreeing
  rows, of which `MDoomed3` leaves fewer than a + 256. The 35 rows are a
  draw of distinct rows of the whole tree; the bound
  C(agreement, 35) / C(n, 35) is on the defined agreeing rows.

The second tree
---------------
The second tree's word is partial too. `mSwitchAfterLastFold` does not
build the second level's list from it: `cs` is any list of at most 2^9
messages fixed before the pins, as in Fold15Switch. That the messages
within the second level's agreement of the second tree's partial word
number at most 2^9 is the second level's list bound (by
`erasedLeTotal`-style monotonicity it follows from the bound for any
completion) and is not proved here.

Not here
--------
* The masked level and the masked switch are two theorems. They are not
  joined into one statement over the tapes of both, and neither is put
  under the adaptive oracle of Fold15Oracle.
* The hash itself: `Extracts` and collisions.
* The constants are those of the imported Fold15 (7175 and 6384 appear
  as literals here, as in Fold15Rounds and Fold15Chain).
-/
import Fold15Rounds
import Fold15Erasures
import Fold15Chain
import Fold15Switch
namespace Fold15Masked
open Fold15 Adaptive AgreementLoss Fold15Rounds Fold15Chain

section Fold
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N W lanes : Nat) (code deep dom : List K) (messages : List (Fin N → K))
  (rs : List K) (defined : K → Bool) (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K) (j : Nat)

/-- Row `r` is defined, and the row of the encoding of `u` there is the
received row folded at `x`. -/
noncomputable def mHit (x : K) (u : Fin N → K) (r : K) : Bool :=
  erasedHit N W code defined recv delta x u r

/-- The defined rows on which `u` agrees with the received word folded at
`x`. -/
noncomputable def mAgree (x : K) (u : Fin N → K) : Nat :=
  sumN rs (fun r => bit (mHit N W code defined recv delta x u r))

/-- State before fold `j`: no pair of endpoint messages has the inherited
dot product and agrees with both received endpoints on `a + 64 j` defined
rows. -/
def MDoomed0 : Prop :=
  ¬ ∃ f : K → Fin N → K,
    (dot (f 0) (lin w d 0) (List.finRange N) + dot (f 1) (lin w d 1) (List.finRange N) = target) ∧
    a+j*64 ≤ sumN rs (fun r => bit
      (mHit N W code defined recv delta 0 (f 0) r && mHit N W code defined recv delta 1 (f 1) r))

/-- State after the DEEP points: doomed before, and the points separate. -/
def MDoomed1 (s : List K) : Prop :=
  MDoomed0 N W code rs defined recv delta w d target j ∧
    erasedBad N W lanes code deep defined recv delta messages rs dom s = false

/-- Some message passes all seven unbatched equations at `x` and agrees
with the word folded at `x` on `a + 64 (j + 1)` rows. -/
def MLucky (s : List K) (responses diff : Fin 6 → K) (constant square x : K) : Prop :=
  ∃ u : Fin N → K,
    (∀ e ∈ eqsAt N lanes deep w d target s responses diff constant square x,
      dot u e.1 (List.finRange N) = e.2) ∧
    a+(j+1)*64 ≤ mAgree N W code rs defined recv delta x u

/-- State after the fold challenge `x`: doomed after the points, and no
message passes the unbatched equations with the raised agreement. -/
def MDoomed2 (s : List K) (responses diff : Fin 6 → K) (constant square x : K) : Prop :=
  MDoomed1 N W lanes code deep dom messages rs defined recv delta w d target j s ∧
    ¬ MLucky N W lanes code deep rs defined recv delta w d target j s responses diff constant square x

/-- Some message passes the one batched equation at the weights `gs` and
agrees with the word folded at `x` on `a + 64 (j + 1)` rows. -/
def MPass3 (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (gs : List K) : Prop :=
  ∃ u : Fin N → K,
    dot u (combine (eqsAt N lanes deep w d target s responses diff constant square x) gs).1
      (List.finRange N) =
      (combine (eqsAt N lanes deep w d target s responses diff constant square x) gs).2 ∧
    a+(j+1)*64 ≤ mAgree N W code rs defined recv delta x u

/-- State after the batch weights: no message passes the batched
equation with the raised agreement. -/
def MDoomed3 (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (gs : List K) : Prop :=
  ¬ MPass3 N W lanes code deep rs defined recv delta w d target j s responses diff constant square x gs

/-- The weights `gs` cancel the residuals of a message of the list at `x`
that fails an unbatched equation. -/
noncomputable def mBatchErr (s : List K) (responses diff : Fin 6 → K)
    (constant square x : K) (gs : List K) : Bool :=
  batchBad (List.finRange N)
    (eqsAt N lanes deep w d target s responses diff constant square x)
    (erasedList N W code defined recv delta messages rs x) gs

/-- First message. The lists are short and few blocks of six points fail
to separate them. No premise on the state: the bound holds for every
received word. -/
theorem mDeepStep
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (nr : rs.length = n) (dr : rs.Nodup) :
    (∀ x, (erasedList N W code defined recv delta messages rs x).length ≤ L) ∧
    2^250 * ((tuples dom 6).filter
      (erasedBad N W lanes code deep defined recv delta messages rs dom)).length ≤
      (tuples dom 6).length := by
  have near : ∀ x, ∀ u ∈ erasedList N W code defined recv delta messages rs x,
      a ≤ sumN rs (fun r => bit (nearRow N W code (fun x r => lin (recv r) (delta r) x) x u r)) :=
    fun x u hu => Nat.le_trans (of_decide_eq_true (List.mem_filter.mp hu).2)
      (erasedLeTotal N W code defined recv delta x u rs)
  have sep := scalarSeparation N W lanes code deep geometry nc depth np dom nd sz all
    (erasedList N W code defined recv delta messages rs)
    rs nr dr (fun x r => lin (recv r) (delta r) x) (fun x => uniq.filter _) near
  refine ⟨sep.1,?_⟩
  have m := sep.2
  rw [countFilter] at m
  rw [tupleSize,sz,Nat.mul_comm]
  exact m

/-- Second message, in the form the base file has it: every duplicate-free
list of lucky challenges is short. The prover's responses and round
polynomial are arbitrary, and so is the message that is lucky at each
challenge. -/
theorem mLuckyBound
    (geometry : geometry5 N W lanes deep.length)
    (all : ∀ x, x ∈ dom) (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : MDoomed1 N W lanes code deep dom messages rs defined recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K)
    (xs : List K) (nodup : xs.Nodup)
    (lucky : ∀ z ∈ xs,
      MLucky N W lanes code deep rs defined recv delta w d target j s responses diff constant square z) :
    xs.length ≤ 7175 := by
  classical
  have _ := geometry
  obtain ⟨doomed,good⟩ := state
  have len := tupleLen _ _ _ hs
  let is := List.finRange N
  let cs := erasedList N W code defined recv delta messages rs
  let cand : K → Fin N → K := fun z =>
    if h : MLucky N W lanes code deep rs defined recv delta w d target j s responses diff constant square z
    then Classical.choose h else fun _ => 0
  have spec (z : K) (hz : z ∈ xs) :
      (∀ e ∈ eqsAt N lanes deep w d target s responses diff constant square z,
        dot (cand z) e.1 is = e.2) ∧
      a+(j+1)*64 ≤ mAgree N W code rs defined recv delta z (cand z) := by
    have h := lucky z hz
    simp only [cand,dif_pos h]
    exact Classical.choose_spec h
  have ok (z : K) (hz : z ∈ xs) : cand z ∈ cs z := by
    apply List.mem_filter.mpr
    exact ⟨full _,decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) (spec z hz).2)⟩
  have r := linearFold is rs nr (fun r u => padEnc N W code r u)
    (fun r => padLinear N W code r) (padRecv defined recv) (padDelta delta)
    (samples (scalar N deep lanes) s len) responses diff w d constant target
    square j hj xs nodup cand (fun x u => u ∈ cs x)
    (separate is _ dom all cs s len good)
    (fun z hz => ⟨ok z hz,by
      funext i
      have hi : i ∈ List.finRange 6 := by
        apply List.mem_iff_get.mpr
        refine ⟨⟨i.val,by simp⟩,?_⟩
        apply Fin.ext
        simp
      have e := (spec z hz).1 ((samples (scalar N deep lanes) s len i),lin responses diff z i)
        (by
          unfold eqsAt equations
          rw [ptsEq N lanes deep s len]
          exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
      exact e⟩)
    (fun z hz => (spec z hz).1 (lin w d z,roundClaim constant target square z)
      (by simp [eqsAt,equations]))
    (by
      intro z hz
      simp only [padSame]
      exact (spec z hz).2)
  simp only [padSame] at r
  exact r.resolve_right doomed

open Classical in
/-- `MLucky` as a test on challenges. -/
noncomputable def mLuckyB (s : List K) (responses diff : Fin 6 → K) (constant square x : K) :
    Bool :=
  decide (MLucky N W lanes code deep rs defined recv delta w d target j s responses diff constant square x)

/-- Second message, as a count over the whole field: at most 7175
challenges are lucky. -/
theorem mLuckyCount
    (geometry : geometry5 N W lanes deep.length)
    (nd : dom.Nodup) (all : ∀ x, x ∈ dom) (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : MDoomed1 N W lanes code deep dom messages rs defined recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K) :
    (dom.filter (mLuckyB N W lanes code deep rs defined recv delta w d target j s
      responses diff constant square)).length ≤ 7175 := by
  apply mLuckyBound N W lanes code deep dom messages rs defined recv delta w d target j geometry all
    full nr hj s hs state responses diff constant square _ (nd.filter _)
  intro z hz
  have h := (List.mem_filter.mp hz).2
  unfold mLuckyB at h
  simpa using h

/-- Second message with its work check. A tape is a work word and a
challenge. `pass` accepts at most `2^49` of the `2^64` words, which is 15
bits of work. The pairs whose word passes and whose challenge is lucky
are at most a `1/q` part of the tapes.

`fresh15` allows `7175 + 2 L` exceptional challenges. Only the 7175 are
used here. The `2 L` is the allowance the policy's formula adds for the
list, which this argument does not need and the base file keeps. -/
theorem mFoldGate {U : Type} (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^49)
    (geometry : geometry5 N W lanes deep.length)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : MDoomed1 N W lanes code deep dom messages rs defined recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K) :
    q * ((pairs work dom).filter (fun p => pass p.1 &&
      mLuckyB N W lanes code deep rs defined recv delta w d target j s
        responses diff constant square p.2)).length ≤ (pairs work dom).length := by
  apply fresh15 work dom pass _ word gate sz
  exact Nat.le_trans (mLuckyCount N W lanes code deep dom messages rs defined recv delta w d target j
    geometry nd all full nr hj s hs state responses diff constant square) (Nat.le_add_right _ _)

/-- Third message: the weights that are in error at `x` are few. The
bound needs no premise on the state. -/
theorem mBatchCount3
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (nr : rs.length = n) (dr : rs.Nodup)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) :
    q * ((tuples dom 7).filter (mBatchErr N W lanes code deep messages rs defined recv delta w d target
      s responses diff constant square x)).length ≤ 2^13*q^7 := by
  have cap := (mDeepStep N W lanes code deep dom messages rs defined recv delta geometry nc depth np
    nd sz all uniq nr dr).1 x
  have b := batchBudget (List.finRange N)
    (eqsAt N lanes deep w d target s responses diff constant square x)
    (by simp [eqsAt,equations]) (erasedList N W code defined recv delta messages rs x) cap dom nd sz
  rw [countFilter] at b
  exact b

/-- How the state after the weights relates to the unbatched one. If no
message is lucky at `x` and the weights are not in error at `x`, then no
message passes the batched equation with the raised agreement: a message
that did would be in the list at `x`, and `unbatch` would give it all
seven equations. -/
theorem mCleanWeights (full : ∀ u, u ∈ messages)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs : List K)
    (unlucky : ¬ MLucky N W lanes code deep rs defined recv delta w d target j s
      responses diff constant square x)
    (clean : mBatchErr N W lanes code deep messages rs defined recv delta w d target
      s responses diff constant square x gs = false) :
    MDoomed3 N W lanes code deep rs defined recv delta w d target j s responses diff constant square x gs := by
  intro ⟨u,ok,ag⟩
  apply unlucky
  refine ⟨u,?_,ag⟩
  exact unbatch (List.finRange N) _ (erasedList N W code defined recv delta messages rs x) gs clean u
    (List.mem_filter.mpr ⟨full _,decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) ag)⟩) ok

/-- The other direction, for every weight tuple: a message that passes the
seven equations passes their combination. So the state after the weights
is never better for the prover than the state after `x` allows, and a
lucky `x` stays lucky. -/
theorem mLuckyPasses
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs : List K)
    (lucky : MLucky N W lanes code deep rs defined recv delta w d target j s
      responses diff constant square x) :
    MPass3 N W lanes code deep rs defined recv delta w d target j s responses diff constant square x gs := by
  obtain ⟨u,ok,ag⟩ := lucky
  refine ⟨u,?_,ag⟩
  have e := combineEq (List.finRange N) u
    (eqsAt N lanes deep w d target s responses diff constant square x) gs
  rw [innerZero] at e
  · unfold discrepancy at e
    grind
  · intro y hy
    obtain ⟨e',he,rfl⟩ := List.mem_map.mp hy
    have := ok e' he
    unfold discrepancy
    grind

open Classical in
/-- `MPass3` as a test on weight tuples. -/
noncomputable def mPass3B (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (gs : List K) : Bool :=
  decide (MPass3 N W lanes code deep rs defined recv delta w d target j s responses diff constant square x gs)

/-- Third message with its work check. A tape is a work word and seven
weights. `pass` accepts at most `2^51` of the `2^64` words, which is 13
bits of work. If no message is lucky at `x`, the pairs whose word passes
and whose weights let a message through are at most a `1/q` part. -/
theorem mBatchGate {U : Type} (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (unlucky : ¬ MLucky N W lanes code deep rs defined recv delta w d target j s
      responses diff constant square x) :
    q * ((pairs work (tuples dom 7)).filter (fun p => pass p.1 &&
      mPass3B N W lanes code deep rs defined recv delta w d target j s
        responses diff constant square x p.2)).length ≤ (pairs work (tuples dom 7)).length := by
  apply freshBatch work (tuples dom 7) pass _ word gate (by rw [tupleSize,sz])
  have c := mBatchCount3 N W lanes code deep dom messages rs defined recv delta w d target geometry
    nc depth np nd sz all uniq nr dr s responses diff constant square x
  refine Nat.le_trans (Nat.mul_le_mul_left q (filterLe _ _ _ ?_)) c
  intro gs _ hp
  unfold mPass3B at hp
  have p : MPass3 N W lanes code deep rs defined recv delta w d target j s
      responses diff constant square x gs := by simpa using hp
  cases hb : mBatchErr N W lanes code deep messages rs defined recv delta w d target
      s responses diff constant square x gs
  · exact absurd p (mCleanWeights N W lanes code deep messages rs defined recv delta w d target j full
      s responses diff constant square x gs unlucky hb)
  · rfl

/-- The three messages of fold `j` together. A tape is a block of six
DEEP points, a work word with a fold challenge, and a work word with
seven batch weights. The prover's responses and round polynomial are any
functions of the points. If the state before the fold is doomed, the
tapes on which both work checks pass and some message passes the batched
equation with the raised agreement number at most `e1 + e2 + e3`:
`e1` tapes with a bad block of points, at most a `2^-250` part;
`e2` tapes with a good block, a passing word and a lucky challenge, at
most a `1/q` part; `e3` tapes with an unlucky challenge, a passing word
and weights in error, at most a `1/q` part. -/
theorem mFoldRounds {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (hj : j < 4)
    (doomed : MDoomed0 N W code rs defined recv delta w d target j)
    (responses diff : List K → Fin 6 → K) (constant square : List K → K) :
    let tapes := pairs (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
    let event := fun t : List K × (U × K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        mPass3B N W lanes code deep rs defined recv delta w d target j t.1
          (responses t.1) (diff t.1) (constant t.1) (square t.1) t.2.1.2 t.2.2.2
    ∃ e1 e2 e3 : Nat, (tapes.filter event).length ≤ e1 + e2 + e3 ∧
      2^250 * e1 ≤ tapes.length ∧ q * e2 ≤ tapes.length ∧ q * e3 ≤ tapes.length := by
  intro tapes event
  let bad1 := erasedBad N W lanes code deep defined recv delta messages rs dom
  let lk := fun (s : List K) (x : K) => mLuckyB N W lanes code deep rs defined recv delta w d target j s
    (responses s) (diff s) (constant s) (square s) x
  let bad2 := fun (s : List K) (p : U × K) => !bad1 s && (pass1 p.1 && lk s p.2)
  let bad3 := fun (s : List K) (p1 : U × K) (p2 : U × List K) => !lk s p1.2 &&
    (pass2 p2.1 && mPass3B N W lanes code deep rs defined recv delta w d target j s
      (responses s) (diff s) (constant s) (square s) p1.2 p2.2)
  apply threeRounds (tuples dom 6) (pairs work dom) (pairs work (tuples dom 7))
    (2^250) q q bad1 bad2 bad3 event
  · intro s p1 p2 he
    simp only [event,Bool.and_eq_true] at he
    obtain ⟨⟨h1,h2⟩,h3⟩ := he
    cases hb : bad1 s
    · cases hl : lk s p1.2
      · exact .inr (.inr (by simp [bad3,hl,h2,h3]))
      · exact .inr (.inl (by simp [bad2,hb,hl,h1]))
    · exact .inl rfl
  · exact (mDeepStep N W lanes code deep dom messages rs defined recv delta geometry nc depth np
      nd sz all uniq nr dr).2
  · intro s hs
    cases hb : bad1 s
    · have g := mFoldGate N W lanes code deep dom messages rs defined recv delta w d target j
        work pass1 word gate1 geometry nd sz all full nr hj s hs ⟨doomed,hb⟩
        (responses s) (diff s) (constant s) (square s)
      have e : (pairs work dom).filter (bad2 s) = (pairs work dom).filter (fun p => pass1 p.1 &&
          mLuckyB N W lanes code deep rs defined recv delta w d target j s
            (responses s) (diff s) (constant s) (square s) p.2) := by
        apply List.filter_congr
        intro p _
        simp [bad2,hb,lk]
      rw [e]
      exact g
    · have z : (pairs work dom).filter (bad2 s) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p _
        simp [bad2,hb]
      rw [z]
      simp
  · intro s _ p1 _
    cases hl : lk s p1.2
    · have unlucky : ¬ MLucky N W lanes code deep rs defined recv delta w d target j s
          (responses s) (diff s) (constant s) (square s) p1.2 := by
        intro h
        have t : lk s p1.2 = true := by simp [lk,mLuckyB,h]
        rw [hl] at t
        exact Bool.noConfusion t
      have g := mBatchGate N W lanes code deep dom messages rs defined recv delta w d target j
        work pass2 word gate2 geometry nc depth np nd sz all uniq full nr dr s
        (responses s) (diff s) (constant s) (square s) p1.2 unlucky
      have e : (pairs work (tuples dom 7)).filter (bad3 s p1) =
          (pairs work (tuples dom 7)).filter (fun p => pass2 p.1 &&
            mPass3B N W lanes code deep rs defined recv delta w d target j s
              (responses s) (diff s) (constant s) (square s) p1.2 p.2) := by
        apply List.filter_congr
        intro p _
        simp [bad3,hl]
      rw [e]
      exact g
    · have z : (pairs work (tuples dom 7)).filter (bad3 s p1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p _
        simp [bad3,hl]
      rw [z]
      simp

/-- `mFoldRounds` as one inequality. Dividing by `2^250 q^2` times the
number of tapes, the part of the tapes on which a doomed state before
fold `j` is not doomed after its weights is at most
`2^-250 + 1/q + 1/q`, the three terms in the order of the messages. -/
theorem mFoldRoundsSum {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (hj : j < 4)
    (doomed : MDoomed0 N W code rs defined recv delta w d target j)
    (responses diff : List K → Fin 6 → K) (constant square : List K → K) :
    let tapes := pairs (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
    let event := fun t : List K × (U × K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        mPass3B N W lanes code deep rs defined recv delta w d target j t.1
          (responses t.1) (diff t.1) (constant t.1) (square t.1) t.2.1.2 t.2.2.2
    2^250 * q * q * (tapes.filter event).length ≤
      (q * q + 2^250 * q + 2^250 * q) * tapes.length := by
  intro tapes event
  obtain ⟨e1,e2,e3,le,h1,h2,h3⟩ := mFoldRounds N W lanes code deep dom messages rs defined recv delta
    w d target j work pass1 pass2 word gate1 gate2 geometry nc depth np nd sz all uniq full
    nr dr hj doomed responses diff constant square
  exact threeSum (2^250) q q e1 e2 e3 _ _ le h1 h2 h3
end Fold

section Near
variable {K : Type} [Lean.Grind.Field K]
/-- A defined agreeing row agrees with the values written for it. -/
theorem mHitNear (N W : Nat) (code : List K) (defined : K → Bool) (recv delta : K → Fin W → K)
    (x : K) (u : Fin N → K) (r : K)
    (h : mHit N W code defined recv delta x u r = true) :
    nearRow N W code (fun x r => lin (recv r) (delta r) x) x u r = true := by
  unfold mHit erasedHit at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-- A defined agreeing row is defined. -/
theorem mHitDefined (N W : Nat) (code : List K) (defined : K → Bool) (recv delta : K → Fin W → K)
    (x : K) (u : Fin N → K) (r : K)
    (h : mHit N W code defined recv delta x u r = true) : defined r = true := by
  unfold mHit erasedHit at h
  rw [Bool.and_eq_true] at h
  exact h.1
end Near

section Link
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (M V : Nat)

/-- A defined row on which both halves agree with the next fold's two
endpoints is a defined row on which the merged message agrees with the
word folded at `x`. The set of defined rows is the same before and after
the fold: the rows are those of the first tree, and folding a row's lanes
does not change whether the root fixed it. -/
theorem mMergeHit (size : M = 6384*V) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin (2*V) → K) (x r : K) (f0 f1 : Fin M → K)
    (h0 : mHit M V code defined (nextRecv recv delta x) (nextDelta recv delta x) 0 f0 r = true)
    (h1 : mHit M V code defined (nextRecv recv delta x) (nextDelta recv delta x) 1 f1 r = true) :
    mHit (2*M) (2*V) code defined recv delta x (merge M f0 f1) r = true := by
  unfold mHit erasedHit at *
  rw [Bool.and_eq_true] at *
  exact ⟨h0.1,mergeHit M V size code recv delta x r f0 f1 h0.2 h1.2⟩

/-- `Fold15Rounds.foldLink` for a partial word. If no message of `2 M`
coefficients has the dot product `t` with `weights` and `thr` defined
agreeing rows with the word folded at `x`, the next fold starts doomed at
`thr` in the masked sense, with the same set of defined rows. -/
theorem mFoldLink (size : M = 6384*V) (code rs : List K) (defined : K → Bool)
    (recv delta : K → Fin (2*V) → K)
    (x : K) (weights : Fin (2*M) → K) (t : K) (thr : Nat)
    (none : ¬ ∃ u : Fin (2*M) → K, dot u weights (List.finRange (2*M)) = t ∧
      thr ≤ mAgree (2*M) (2*V) code rs defined recv delta x u) :
    ¬ ∃ f : K → Fin M → K,
      (dot (f 0) (lin (evens M weights) (fun p => odds M weights p - evens M weights p) 0)
          (List.finRange M) +
        dot (f 1) (lin (evens M weights) (fun p => odds M weights p - evens M weights p) 1)
          (List.finRange M) = t) ∧
      thr ≤ sumN rs (fun r => bit
        (mHit M V code defined (nextRecv recv delta x) (nextDelta recv delta x) 0 (f 0) r &&
         mHit M V code defined (nextRecv recv delta x) (nextDelta recv delta x) 1 (f 1) r)) := by
  intro ⟨f,claim,ag⟩
  apply none
  refine ⟨merge M (f 0) (f 1),?_,?_⟩
  · have l0 : lin (evens M weights) (fun p => odds M weights p - evens M weights p) 0 =
        evens M weights := by
      funext p
      unfold lin
      grind
    have l1 : lin (evens M weights) (fun p => odds M weights p - evens M weights p) 1 =
        odds M weights := by
      funext p
      unfold lin
      grind
    rw [l0,l1] at claim
    rw [mergeDot]
    exact claim
  · apply Nat.le_trans ag
    unfold mAgree
    apply leN
    intro r _
    cases h0 : mHit M V code defined (nextRecv recv delta x) (nextDelta recv delta x) 0 (f 0) r
    · simp [bit]
    · cases h1 : mHit M V code defined (nextRecv recv delta x) (nextDelta recv delta x) 1 (f 1) r
      · simp [bit]
      · rw [mMergeHit M V size code defined recv delta x r (f 0) (f 1) h0 h1]
        exact Nat.le_refl _

/-- The masked state after the weights of fold `j` is the masked state
before fold `j + 1`, for the same defined rows. -/
theorem mNextDoomed (size : M = 6384*V) (lanes : Nat) (code deep rs : List K)
    (defined : K → Bool)
    (recv delta : K → Fin (2*V) → K) (w d : Fin (2*M) → K) (target : K) (j : Nat)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs : List K)
    (state : MDoomed3 (2*M) (2*V) lanes code deep rs defined recv delta w d target j
      s responses diff constant square x gs) :
    let batched := combine (eqsAt (2*M) lanes deep w d target s responses diff constant square x) gs
    MDoomed0 M V code rs defined (nextRecv recv delta x) (nextDelta recv delta x)
      (evens M batched.1) (fun p => odds M batched.1 p - evens M batched.1 p) batched.2 (j+1) := by
  intro batched
  exact mFoldLink M V size code rs defined recv delta x batched.1 batched.2 (a+(j+1)*64) state
end Link

section Model
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}

/-- The state before a fold is doomed. -/
def MHDoomed (N W : Nat) (code rs : List K) (defined : K → Bool) (h : Hist K N W) (j : Nat) : Prop :=
  MDoomed0 N W code rs defined h.recv h.delta h.w h.d h.target j

/-- The state after a fold's weights is not doomed: some message Fold15Chain.passes
the batched equation with the raised agreement. -/
noncomputable def mWins (N W lanes : Nat) (code deep rs : List K) (defined : K → Bool) (h : Hist K N W) (j : Nat)
    (m : Reply K) (t : Tape U K) : Bool :=
  mPass3B N W lanes code deep rs defined h.recv h.delta h.w h.d h.target j t.1
    m.responses m.diff m.constant m.square t.2.1.2 t.2.2.2

/-- One fold from a doomed state, for a prover whose reply is any function
of the fold's DEEP points. -/
theorem mFoldStep (N W lanes : Nat) (code deep dom rs : List K) (defined : K → Bool) (messages : List (Fin N → K))
    (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (h : Hist K N W) (j : Nat) (hj : j < 4) (doomed : MHDoomed N W code rs defined h j)
    (P : List K → Reply K) :
    2^250 * q * q * ((foldTapes work dom).filter (fun t =>
      Fold15Chain.passes pass1 pass2 t && mWins N W lanes code deep rs defined h j (P t.1) t)).length ≤
      (q * q + 2^250 * q + 2^250 * q) * (foldTapes work dom).length :=
  mFoldRoundsSum N W lanes code deep dom messages rs defined h.recv h.delta h.w h.d h.target j
    work pass1 pass2 word gate1 gate2 geometry nc depth np nd sz all uniq full nr dr hj doomed
    (fun s => (P s).responses) (fun s => (P s).diff) (fun s => (P s).constant)
    (fun s => (P s).square)

/-- A fold that the prover does not win leaves the next fold doomed. -/
theorem mLinkStep (M V lanes : Nat) (size : M = 6384*V) (code deep rs : List K) (defined : K → Bool)
    (h : Hist K (2*M) (2*V)) (j : Nat) (m : Reply K) (t : Tape U K)
    (lose : mWins (2*M) (2*V) lanes code deep rs defined h j m t = false) :
    MHDoomed M V code rs defined (nextHist M V lanes deep h m t) (j+1) := by
  classical
  apply mNextDoomed M V size lanes code deep rs defined h.recv h.delta h.w h.d h.target j t.1
    m.responses m.diff m.constant m.square t.2.1.2 t.2.2.2
  unfold mWins mPass3B at lose
  exact of_decide_eq_false lose
end Model

section Level
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (code dom rs deep0 deep1 deep2 deep3 : List K) (defined : K → Bool)
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (h0 : Hist K (2*(2*(2*6384))) (2*(2*(2*1))))
  (P0 : List K → Reply K) (P1 : Tape U K → List K → Reply K)
  (P2 : Tape U K → Tape U K → List K → Reply K)
  (P3 : Tape U K → Tape U K → Tape U K → List K → Reply K)

noncomputable def mWin0 (t0 : Tape U K) : Bool :=
  mWins (2*(2*(2*6384))) (2*(2*(2*1))) 8 code deep0 rs defined h0 0 (P0 t0.1) t0

noncomputable def mWin1 (t0 t1 : Tape U K) : Bool :=
  mWins (2*(2*6384)) (2*(2*1)) 1 code deep1 rs defined (hist1 deep0 h0 P0 t0) 1 (P1 t0 t1.1) t1

noncomputable def mWin2 (t0 t1 t2 : Tape U K) : Bool :=
  mWins (2*6384) (2*1) 1 code deep2 rs defined (hist2 deep0 deep1 h0 P0 P1 t0 t1) 2 (P2 t0 t1 t2.1) t2

/-- After the last fold's weights some message of one lane Fold15Chain.passes the last
batched equation and agrees with the word folded four times on
`a + 4 * 64` rows. -/
noncomputable def mWin3 (t0 t1 t2 t3 : Tape U K) : Bool :=
  mWins 6384 1 1 code deep3 rs defined (hist3 deep0 deep1 deep2 h0 P0 P1 P2 t0 t1 t2) 3
    (P3 t0 t1 t2 t3.1) t3

/-- All eight work checks of the level pass and the last state is not
doomed. -/
noncomputable def mLevelWin (t : Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  Fold15Chain.passes pass1 pass2 t.1 && Fold15Chain.passes pass1 pass2 t.2.1 && Fold15Chain.passes pass1 pass2 t.2.2.1 &&
    Fold15Chain.passes pass1 pass2 t.2.2.2 &&
    mWin3 code rs deep0 deep1 deep2 deep3 defined h0 P0 P1 P2 P3 t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The four folds of the first level against an adaptive prover.

A tape is the verifier's twelve messages: for each fold six DEEP points,
a work word with the fold challenge, and a work word with seven batch
weights. The prover's reply in a fold is any function of that fold's DEEP
points and of the whole tapes of the folds before it (`P0` to `P3`). The
history of each later fold is the one `mNextDoomed` derives from the fold
before it (`hist1` to `hist3`).

If the state before the first fold is doomed at agreement `a`, the tapes
on which all eight work checks pass and the state after the last fold's
weights is not doomed are at most four times `2^-250 + 1/q + 1/q` of all
tapes, one term for each fold. -/
theorem mLevelRounds
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (doomed : MHDoomed (2*(2*(2*6384))) (2*(2*(2*1))) code rs defined h0 0) :
    2^250 * q * q * ((levelTapes dom work).filter
      (mLevelWin code rs deep0 deep1 deep2 deep3 defined pass1 pass2 h0 P0 P1 P2 P3)).length ≤
      ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
       (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q)) *
        (levelTapes dom work).length := by
  have g0 : geometry5 (2*(2*(2*6384))) (2*(2*(2*1))) 8 deep0.length :=
    .inl ⟨by decide,by decide,rfl,len0⟩
  have g1 : geometry5 (2*(2*6384)) (2*(2*1)) 1 deep1.length :=
    .inr (.inl ⟨by decide,by decide,rfl,len1⟩)
  have g2 : geometry5 (2*6384) (2*1) 1 deep2.length :=
    .inr (.inr (.inl ⟨by decide,by decide,rfl,len2⟩))
  have g3 : geometry5 6384 1 1 deep3.length :=
    .inr (.inr (.inr ⟨rfl,rfl,rfl,len3⟩))
  let T : List (Tape U K) := foldTapes work dom
  let D := 2^250 * q * q
  let Nn := q * q + 2^250 * q + 2^250 * q
  let w0 : Tape U K → Bool := mWin0 code rs deep0 defined h0 P0
  let w1 : Tape U K → Tape U K → Bool := mWin1 code rs deep0 deep1 defined h0 P0 P1
  let w2 : Tape U K → Tape U K → Tape U K → Bool := mWin2 code rs deep0 deep1 deep2 defined h0 P0 P1 P2
  let w3 : Tape U K → Tape U K → Tape U K → Tape U K → Bool := mWin3 code rs deep0 deep1 deep2 deep3 defined h0 P0 P1 P2 P3
  let ps : Tape U K → Bool := Fold15Chain.passes pass1 pass2
  let B0 : Tape U K × Tape U K × Tape U K × Tape U K → Bool := fun t => ps t.1 && w0 t.1
  let B1 : Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !w0 t.1 && (ps t.2.1 && w1 t.1 t.2.1)
  let B2 : Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !w1 t.1 t.2.1 && (ps t.2.2.1 && w2 t.1 t.2.1 t.2.2.1)
  let B3 : Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !w2 t.1 t.2.1 t.2.2.1 && (ps t.2.2.2 && w3 t.1 t.2.1 t.2.2.1 t.2.2.2)
  have cover := filterOr4 (levelTapes dom work)
    (mLevelWin code rs deep0 deep1 deep2 deep3 defined pass1 pass2 h0 P0 P1 P2 P3) B0 B1 B2 B3 (by
      intro t _ ht
      simp only [mLevelWin,Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨p0,p1⟩,p2⟩,p3⟩,won⟩ := ht
      cases e0 : w0 t.1
      · cases e1 : w1 t.1 t.2.1
        · cases e2 : w2 t.1 t.2.1 t.2.2.1
          · exact .inr (.inr (.inr (by simp [B3,e2,ps,p3,w3,won])))
          · exact .inr (.inr (.inl (by simp [B2,e1,e2,ps,p2])))
        · exact .inr (.inl (by simp [B1,e0,e1,ps,p1]))
      · exact .inl (by simp [B0,e0,ps,p0]))
  -- fold 0
  have c0 : D * ((levelTapes dom work).filter B0).length ≤ Nn * (levelTapes dom work).length :=
    capLeft T _ (fun t0 => ps t0 && w0 t0) D Nn
      (mFoldStep _ _ 8 code deep0 dom rs defined msgs0 work pass1 pass2 word gate1 gate2 g0 nc depth np0
        nd sz all uniq0 full0 nr dr h0 0 (by decide) doomed P0)
  -- fold 1
  have c1 : D * ((levelTapes dom work).filter B1).length ≤ Nn * (levelTapes dom work).length := by
    apply capFibre T _ B1 D Nn
    intro t0 _
    apply gatedLeft T _ (w0 t0) (fun t1 => ps t1 && w1 t0 t1) D Nn
    intro lose
    exact mFoldStep _ _ 1 code deep1 dom rs defined msgs1 work pass1 pass2 word gate1 gate2 g1 nc depth
      np1 nd sz all uniq1 full1 nr dr _ 1 (by decide)
      (mLinkStep (2*(2*6384)) (2*(2*1)) 8 (by decide) code deep0 rs defined h0 0 (P0 t0.1) t0 lose)
      (P1 t0)
  -- fold 2
  have c2 : D * ((levelTapes dom work).filter B2).length ≤ Nn * (levelTapes dom work).length := by
    apply capFibre T _ B2 D Nn
    intro t0 _
    apply capFibre T _ (fun y => B2 (t0,y)) D Nn
    intro t1 _
    apply gatedLeft T _ (w1 t0 t1) (fun t2 => ps t2 && w2 t0 t1 t2) D Nn
    intro lose
    exact mFoldStep _ _ 1 code deep2 dom rs defined msgs2 work pass1 pass2 word gate1 gate2 g2 nc depth
      np2 nd sz all uniq2 full2 nr dr _ 2 (by decide)
      (mLinkStep (2*6384) (2*1) 1 (by decide) code deep1 rs defined _ 1 (P1 t0 t1.1) t1 lose)
      (P2 t0 t1)
  -- fold 3
  have c3 : D * ((levelTapes dom work).filter B3).length ≤ Nn * (levelTapes dom work).length := by
    apply capFibre T _ B3 D Nn
    intro t0 _
    apply capFibre T _ (fun y => B3 (t0,y)) D Nn
    intro t1 _
    apply capFibre T _ (fun y => B3 (t0,(t1,y))) D Nn
    intro t2 _
    apply gated T (w2 t0 t1 t2) (fun t3 => ps t3 && w3 t0 t1 t2 t3) D Nn
    intro lose
    exact mFoldStep _ _ 1 code deep3 dom rs defined msgs3 work pass1 pass2 word gate1 gate2 g3 nc depth
      np3 nd sz all uniq3 full3 nr dr _ 3 (by decide)
      (mLinkStep 6384 1 1 (by decide) code deep2 rs defined _ 2 (P2 t0 t1 t2.1) t2 lose)
      (P3 t0 t1 t2)
  have m := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at m
  change D * _ ≤ (Nn + Nn + Nn + Nn) * _
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega
end Level

section Initial
open Lean.Grind
variable {K I : Type} [Field K] [IsCharP K 2] {U : Type}

variable (N W : Nat) (code dom rs : List K) (defined : K → Bool) (rows : K → Fin W → K)
  (messages : List (Fin N → K)) (es : List (Equation (Fin N) K))

/-- The rows on which a message agrees with the committed rows as they
stand, before any fold. -/
noncomputable def mAgree0 (u : Fin N → K) : Nat :=
  mAgree N W code rs defined rows (fun _ _ => 0) 0 u

/-- The messages within the level's agreement of the committed rows. Fixed
by the rows alone. -/
noncomputable def mInitList : List (Fin N → K) :=
  messages.filter (fun u => decide (a ≤ mAgree0 N W code rs defined rows u))

/-- State before the opening's first batch: no message within the
agreement satisfies every one of the equations `es` (the statement's
weights with its target, and each binding row with its claimed value). -/
def MInitDoomed : Prop :=
  ¬ ∃ u : Fin N → K, (∀ e ∈ es, dot u e.1 (List.finRange N) = e.2) ∧
    a ≤ mAgree0 N W code rs defined rows u

/-- Some message within the agreement satisfies the one batched equation. -/
def MInitPass (gs : List K) : Prop :=
  ∃ u : Fin N → K, dot u (combine es gs).1 (List.finRange N) = (combine es gs).2 ∧
    a ≤ mAgree0 N W code rs defined rows u

open Classical in
noncomputable def mInitPassB (gs : List K) : Bool := decide (MInitPass N W code rs defined rows es gs)

/-- The list of the committed rows is short, for any number of lanes. -/
theorem mInitCap (size : N = 6384*W) (pos : 0 < W)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nd : dom.Nodup) (sz : dom.length = q)
    (uniq : messages.Nodup) (nr : rs.length = n) (dr : rs.Nodup) :
    (mInitList N W code rs defined rows messages).length ≤ L := by
  apply laneList _ rs nr dr (fun u r => mHit N W code defined rows (fun _ _ => 0) 0 u r)
    (uniq.filter _)
  · intro c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2
  · intro c _ d _ ne
    obtain ⟨p,dg,nz,zero⟩ := laneWitness N W size pos code nc depth dom nd sz
      (fun r => lin (rows r) (fun _ => 0) 0) c d ne
    exact ⟨p,dg,nz,fun r _ hc hd => zero r ((eqSame _ _).mp (mHitNear _ _ _ _ _ _ _ _ _ hc))
      ((eqSame _ _).mp (mHitNear _ _ _ _ _ _ _ _ _ hd))⟩

/-- The opening's first batch with its work check. A tape is a work word
and three weights. `pass` accepts at most `2^51` of the `2^64` words,
which is 13 bits of work. From a doomed state, the pairs whose word Fold15Chain.passes
and whose weights let a message through the batched equation are at most
a `1/q` part. -/
theorem mInitGate (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^51)
    (size : N = 6384*W) (pos : 0 < W)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nd : dom.Nodup) (sz : dom.length = q)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (len : es.length = 3) (doomed : MInitDoomed N W code rs defined rows es) :
    q * ((pairs work (tuples dom 3)).filter (fun p => pass p.1 &&
      mInitPassB N W code rs defined rows es p.2)).length ≤ (pairs work (tuples dom 3)).length := by
  classical
  have cap := mInitCap N W code dom rs defined rows messages size pos nc depth nd sz uniq nr dr
  have budget := batchBudget3 (List.finRange N) es len
    (mInitList N W code rs defined rows messages) cap dom nd sz
  rw [countFilter] at budget
  have sub : ((tuples dom 3).filter (mInitPassB N W code rs defined rows es)).length ≤
      ((tuples dom 3).filter (batchBad (List.finRange N) es
        (mInitList N W code rs defined rows messages))).length := by
    apply filterLe
    intro gs _ hp
    apply Classical.byContradiction
    intro nb
    have good : batchBad (List.finRange N) es (mInitList N W code rs defined rows messages) gs = false := by
      cases h : batchBad (List.finRange N) es (mInitList N W code rs defined rows messages) gs
      · rfl
      · exact absurd h nb
    have pass : MInitPass N W code rs defined rows es gs := by
      unfold mInitPassB at hp
      exact of_decide_eq_true hp
    obtain ⟨u,eq,ag⟩ := pass
    apply doomed
    refine ⟨u,?_,ag⟩
    exact unbatch (List.finRange N) es (mInitList N W code rs defined rows messages) gs good u
      (List.mem_filter.mpr ⟨full u,_root_.decide_eq_true ag⟩) eq
  have exceptions : q * ((tuples dom 3).filter (mInitPassB N W code rs defined rows es)).length ≤
      2^13*q^3 := Nat.le_trans (Nat.mul_le_mul_left q sub) budget
  rw [gateCount,pairSize,word,tupleSize,sz,Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul gate exceptions) (by decide)
end Initial

section InitialLink
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (M V : Nat) (code rs : List K) (defined : K → Bool) (rows : K → Fin (2*V) → K)
  (es : List (Equation (Fin (2*M)) K))

/-- Weights that let no message through the batched equation leave the
first fold doomed at agreement `a`. -/
theorem mInitLink (size : M = 6384*V) (gs : List K)
    (lose : mInitPassB (2*M) (2*V) code rs defined rows es gs = false) :
    MHDoomed M V code rs defined (initHist M V rows es gs) 0 := by
  classical
  have none : ¬ MInitPass (2*M) (2*V) code rs defined rows es gs := by
    unfold mInitPassB at lose
    exact of_decide_eq_false lose
  have link := mFoldLink M V size code rs defined rows (fun _ _ => 0) 0
    (combine es gs).1 (combine es gs).2 a none
  unfold MHDoomed MDoomed0
  rw [Nat.zero_mul,Nat.add_zero]
  exact link
end InitialLink

section Opening
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (code dom rs deep0 deep1 deep2 deep3 : List K) (defined : K → Bool)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)
  (es : List (Equation (Fin (2*(2*(2*(2*6384))))) K))
  (P0 : U × List K → List K → Reply K) (P1 : U × List K → Tape U K → List K → Reply K)
  (P2 : U × List K → Tape U K → Tape U K → List K → Reply K)
  (P3 : U × List K → Tape U K → Tape U K → Tape U K → List K → Reply K)

/-- The first batch's work check Fold15Chain.passes, and so does the level that
follows it. -/
noncomputable def mOpeningWin
    (t : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  pass2 t.1.1 && mLevelWin code rs deep0 deep1 deep2 deep3 defined pass1 pass2
    (initHist (2*(2*(2*6384))) (2*(2*(2*1))) rows es t.1.2)
    (P0 t.1) (P1 t.1) (P2 t.1) (P3 t.1) t.2

/-- The first level of the opening from the committed rows: the batch of
the statement with its binding rows, then the four folds.

A tape is a work word with three batch weights, then the twelve messages
of `mLevelRounds`. The prover's replies are any functions of everything
before them. If no message within agreement `a` of the committed sixteen
lanes satisfies the statement's equation and both binding equations, the
tapes on which all nine work checks pass and the state after the last
fold's weights is not doomed are at most `1/q` for the batch plus four
times `2^-250 + 1/q + 1/q` for the folds. -/
theorem mOpeningLevel
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (len : es.length = 3)
    (doomed : MInitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs defined rows es) :
    let tapes := pairs (pairs work (tuples dom 3)) (levelTapes dom work)
    2^250 * q * q * (tapes.filter
      (mOpeningWin code rs deep0 deep1 deep2 deep3 defined pass1 pass2 rows es P0 P1 P2 P3)).length ≤
      (2^250 * q +
       ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
        (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q))) * tapes.length := by
  intro tapes
  let G : List (U × List K) := pairs work (tuples dom 3)
  let D := 2^250 * q * q
  let N4 := (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
    (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q)
  let ip : List K → Bool := mInitPassB (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs defined rows es
  let lw : U × List K → Tape U K × Tape U K × Tape U K × Tape U K → Bool := fun g =>
    mLevelWin code rs deep0 deep1 deep2 deep3 defined pass1 pass2
      (initHist (2*(2*(2*6384))) (2*(2*(2*1))) rows es g.2) (P0 g) (P1 g) (P2 g) (P3 g)
  let I0 : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => pass2 t.1.1 && ip t.1.2
  let I1 : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !ip t.1.2 && lw t.1 t.2
  have cover := filterOr2 tapes
    (mOpeningWin code rs deep0 deep1 deep2 deep3 defined pass1 pass2 rows es P0 P1 P2 P3) I0 I1 (by
      intro t _ ht
      simp only [mOpeningWin,Bool.and_eq_true] at ht
      obtain ⟨p,won⟩ := ht
      cases e : ip t.1.2
      · exact .inr (by simp [I1,e,lw,won])
      · exact .inl (by simp [I0,e,p]))
  have first : q * (G.filter (fun g => pass2 g.1 && ip g.2)).length ≤ G.length :=
    mInitGate _ _ code dom rs defined rows msgs16 es work pass2 word gate2 (by decide) (by decide)
      nc depth nd sz uniq16 full16 nr dr len doomed
  have c0 : D * (tapes.filter I0).length ≤ (2^250 * q) * tapes.length := by
    apply capLeft G _ (fun g => pass2 g.1 && ip g.2) D (2^250 * q)
    change 2^250 * q * q * _ ≤ _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ first
  have c1 : D * (tapes.filter I1).length ≤ N4 * tapes.length := by
    apply capFibre G _ I1 D N4
    intro g _
    apply gated _ (ip g.2) (lw g) D N4
    intro lose
    exact mLevelRounds code dom rs deep0 deep1 deep2 deep3 defined msgs0 msgs1 msgs2 msgs3 work pass1 pass2
      _ (P0 g) (P1 g) (P2 g) (P3 g) word gate1 gate2 nc depth len0 len1 len2 len3 np0 np1 np2
      np3 nd sz all uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
      (mInitLink (2*(2*(2*6384))) (2*(2*(2*1))) code rs defined rows es (by decide) g.2 lose)
  have m := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add] at m
  change D * _ ≤ (2^250 * q + N4) * _
  rw [Nat.add_mul]
  omega
end Opening

section Carry
variable {K : Type} [Lean.Grind.Field K]

/-- The openings of a fold's rows, read as openings of the next fold's
rows: the opened lanes folded at `x` and split into even lanes and what
the odd lanes add, as `nextRecv` and `nextDelta` split the word. -/
def nextOpened {V : Nat} (opened : K → (Fin (2*V) → K) → (Fin (2*V) → K) → Prop) (x : K)
    (r : K) (v dv : Fin V → K) : Prop :=
  ∃ v' dv', opened r v' dv' ∧ v = evens V (lin v' dv' x) ∧
    dv = fun l => odds V (lin v' dv' x) l - evens V (lin v' dv' x) l

/-- Extraction is carried through a fold with the same set of defined
rows. If every accepted opening of a row is of a defined row with its
values, then the same holds of the row folded at `x`. So `Extracts` is
assumed once, of the first tree's rows, and holds at every fold. -/
theorem extractsNext {V : Nat} (defined : K → Bool) (recv delta : K → Fin (2*V) → K)
    (opened : K → (Fin (2*V) → K) → (Fin (2*V) → K) → Prop) (x : K)
    (h : Extracts defined recv delta opened) :
    Extracts defined (nextRecv recv delta x) (nextDelta recv delta x) (nextOpened opened x) := by
  intro r v dv ⟨v',dv',o,ev,ed⟩
  obtain ⟨hd,e,f⟩ := h r v' dv' o
  refine ⟨hd,?_,?_⟩
  · rw [ev,← e,← f]
    rfl
  · rw [ed,← e,← f]
    rfl

open Classical in
/-- The verifier accepted some opening of row `r`. -/
noncomputable def openedB {W : Nat} (opened : K → (Fin W → K) → (Fin W → K) → Prop) (r : K) :
    Bool :=
  decide (∃ v dv, opened r v dv)

/-- Under extraction the value the verifier folds out of an opened row is
the one the partial word has there. So the switch's equation for a
queried row can be written with the word's values. -/
theorem openedValue (defined : K → Bool) (recv delta : K → Fin 1 → K)
    (opened : K → (Fin 1 → K) → (Fin 1 → K) → Prop)
    (extracts : Extracts defined recv delta opened) (x r : K) (v dv : Fin 1 → K)
    (o : opened r v dv) : lin v dv x 0 = lin (recv r) (delta r) x 0 := by
  obtain ⟨_,e,f⟩ := extracts r v dv o
  rw [e,f]

omit [Lean.Grind.Field K] in
/-- A row that opens is defined. A draw of rows that touches an undefined
row is therefore not accepted, whatever the prover sends. -/
theorem openedDefined {W : Nat} (defined : K → Bool) (recv delta : K → Fin W → K)
    (opened : K → (Fin W → K) → (Fin W → K) → Prop)
    (extracts : Extracts defined recv delta opened) (r : K)
    (h : openedB opened r = true) : defined r = true := by
  classical
  unfold openedB at h
  obtain ⟨v,dv,o⟩ := of_decide_eq_true h
  exact (extracts r v dv o).1
end Carry

section MaskedSwitch
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N : Nat) (code : List K)

omit [IsCharP K 2] in
/-- The masked state after the weights of the last fold, as the switch
reads it: a message that passes the last batched equation has fewer than
`a + 256` defined agreeing rows. -/
theorem mFarOfDoomed3 (lanes : Nat) (deep rs : List K) (defined : K → Bool)
    (recv delta : K → Fin 1 → K)
    (w d : Fin N → K) (target : K) (s : List K) (responses diff : Fin 6 → K)
    (constant square x : K) (gs : List K)
    (doomed : MDoomed3 N 1 lanes code deep rs defined recv delta w d target 3
      s responses diff constant square x gs) (u : Fin N → K)
    (eq : dot u (combine (eqsAt N lanes deep w d target s responses diff
        constant square x) gs).1 (List.finRange N) =
      (combine (eqsAt N lanes deep w d target s responses diff
        constant square x) gs).2) :
    sumN rs (fun r => bit (mHit N 1 code defined recv delta x u r)) < a+4*64 := by
  apply Nat.lt_of_not_le
  intro h
  exact doomed ⟨u,eq,h⟩

omit [IsCharP K 2] in
/-- A queried row that opens, and whose folded value a message has, is a
defined agreeing row of that message. This is where `Extracts` is used:
the opening is of a defined row and carries the word's values. -/
theorem mLink (lanes dl : Nat) (geometry : geometry5 N 1 lanes dl)
    (defined : K → Bool) (recv delta : K → Fin 1 → K)
    (opened : K → (Fin 1 → K) → (Fin 1 → K) → Prop)
    (extracts : Extracts defined recv delta opened)
    (x : K) (u : Fin N → K) (r : K) (op : openedB opened r = true)
    (h : Fold15Switch.ev N code u r = lin (recv r) (delta r) x 0) :
    mHit N 1 code defined recv delta x u r = true := by
  classical
  unfold openedB at op
  obtain ⟨v,dv,o⟩ := _root_.of_decide_eq_true op
  obtain ⟨_,e,f⟩ := extracts r v dv o
  apply Fold15Switch.erasedLink N code lanes dl geometry defined recv delta opened extracts
    x u r v dv o
  rw [← e,← f]
  exact h

/-- The switch after the fourth fold, for a partial first-tree word.

`MDoomed3` of fold 3 with one lane: no message passes the last batched
equation with `a + 256` DEFINED agreeing rows. The verifier draws two
pins, 35 distinct first-tree rows under 18 bits of work, and 38 weights
under 9 bits. The event requires every one of the 35 rows to open
(`openedB`); by `Extracts` a row that opens is defined and its folded
value is `lin (recv r) (delta r) x 0`, which is what the row's equation
carries. A lucky draw therefore lies inside the defined agreeing rows of
the one list member the pins name, and those are fewer than `a + 256`.

The second level starts doomed (no member of its list `cs` passes the
claim batched from the last fold's equation, the pins and the queried
rows) except on `2^-206 + 2^-129 + 1/q` of the tapes, the same three
terms as for the total word. `cs` is any list of at most `2^9` messages
fixed before the pins; that the second tree's own partial word has such
a list is the second level's list bound and is not proved here. -/
theorem mSwitchAfterLastFold [DecidableEq K] {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^46) (gate2 : (work.filter pass2).length ≤ 2^55)
    (lanes : Nat) (deep : List K) (geometry : geometry5 N 1 lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (cs : List (Fin N → K)) (cap : cs.length ≤ 2^9)
    (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (defined : K → Bool) (recv delta : K → Fin 1 → K) (w d : Fin N → K) (target : K)
    (opened : K → (Fin 1 → K) → (Fin 1 → K) → Prop)
    (extracts : Extracts defined recv delta opened)
    (s6 : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs6 : List K)
    (doomed : MDoomed3 N 1 lanes code deep rs defined recv delta w d target 3
      s6 responses diff constant square x gs6)
    (cl : List K → Fin 2 → K) :
    let last := combine (eqsAt N lanes deep w d target s6 responses diff
      constant square x) gs6
    let tapes := pairs (tuples dom 2)
      (pairs (pairs work (Fold15Switch.arr rs 35)) (pairs work (tuples dom (1+2+35))))
    let event := fun t : List K × (U × List K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        Fold15Switch.passB N code cs last.1 last.2 2 (fun r => lin (recv r) (delta r) x 0)
          (openedB opened) t.1 (cl t.1) t.2.1.2 t.2.2.2
    2^206 * 2^129 * q * (tapes.filter event).length ≤
      (2^129 * q + 2^206 * q + 2^206 * 2^129) * tapes.length := by
  intro last
  exact Fold15Switch.switchSum N code cs last.1 last.2 (fun r => lin (recv r) (delta r) x 0)
    (openedB opened) work pass1 pass2 word gate1 gate2 dom nd sz
    (Fold15Switch.separates N code lanes deep.length geometry nc depth dom nd sz) cap rs dr nr
    (mHit N 1 code defined recv delta x)
    (fun u eq => mFarOfDoomed3 N code lanes deep rs defined recv delta w d target s6
      responses diff constant square x gs6 doomed u eq)
    (fun u r op h => mLink N code lanes deep.length geometry defined recv delta opened
      extracts x u r op h) cl
end MaskedSwitch

section Total
variable {K : Type} [Lean.Grind.Field K]
/-- With every row defined the masked agreement is the total one of
Fold15Rounds, so the masked statements contain the total ones. -/
theorem mHitAll (N W : Nat) (code : List K) (recv delta : K → Fin W → K)
    (x : K) (u : Fin N → K) (r : K) :
    mHit N W code (fun _ => true) recv delta x u r = hitRow N W code recv delta x u r := by
  unfold mHit erasedHit hitRow
  simp
end Total

#print axioms mDeepStep
#print axioms mLuckyBound
#print axioms mLuckyCount
#print axioms mFoldGate
#print axioms mBatchCount3
#print axioms mCleanWeights
#print axioms mLuckyPasses
#print axioms mBatchGate
#print axioms mFoldRounds
#print axioms mFoldRoundsSum
#print axioms mFoldLink
#print axioms mNextDoomed
#print axioms mFoldStep
#print axioms mLinkStep
#print axioms mLevelRounds
#print axioms mInitCap
#print axioms mInitGate
#print axioms mInitLink
#print axioms mOpeningLevel
#print axioms extractsNext
#print axioms openedValue
#print axioms openedDefined
#print axioms mLink
#print axioms mSwitchAfterLastFold
#print axioms mHitAll
end Fold15Masked
