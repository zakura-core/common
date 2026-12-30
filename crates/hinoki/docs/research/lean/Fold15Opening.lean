/-
Fold15Opening • Lean 4.24.0 • Std only • imports Fold15Chain, Fold15Switch,
Fold15Oracle (and through them Fold15, Fold15Rounds, Fold15Erasures,
OracleRounds)

  LEAN_PATH=<dir of the compiled modules> \
    lean -DwarningAsError=true Fold15Opening.lean

The first level of the BEEP opening and the switch to the second tree
against one adversary that asks a lazily sampled oracle adaptively, with
one budget of asks for the whole stretch.

Every verifier message of the stretch is an oracle point (`OPt`):

  point                where in `prove_or_verify`              answer read
  -------------------  --------------------------------------  ---------------------
  `init i nonce`       `work(initial.batch_work)`, `gamma`     work word, 3 weights
  `lvl (h, deep)`      `points(fold_samples)`, no nonce        six field elements
  `lvl (h, fold ..)`   `work(fold_work)`, `challenger.field()` work word, challenge
  `lvl (h, batch ..)`  `work(batch_work)`, `points(len + 1)`   work word, 7 weights
  `pins sw`            `points(binding_samples)`, no nonce     two field elements
  `query sw s cl n`    `work(query_work)`, `positions`         work word, 35 rows
  `sbatch sw s cl t ..` `work(new.batch_work)`, `points`       work word, 38 weights

A point carries what it follows: the fold points carry their history (the
`Hist` of `Fold15Oracle`) and the earlier answers and prover messages of
the fold, the query point carries the pins and the values the prover sent
at them, the switch's batch point carries the queried rows as well. The
first three kinds of fold point are those of `Fold15Oracle`, unchanged.

One answer of the tape (`OSym`) has a part for each kind of point, and a
point reads its own part. The answers are uniform on `oanswers`.

Errors (`obad`) and their fractions (`obound`), with `C = 2^250 q`:

  point     error                                              fraction   `oe`
  --------  -------------------------------------------------  ---------  ----------
  init      state before is `InitDoomed`, the word passes 13   1/q        2^250
            bits, and a message within the agreement passes
            the batched equation                (`initGate`)
  deep      the points fail to separate the lists              2^-250     q
  fold      word passes 15 bits and the challenge is lucky     1/q        2^250
  batch     word passes 13 bits and a message passes           1/q        2^250
  pins      two list members agree at both pins (`pinMass2`)   2^-206     2^44 q
  query     state before is far (`Sw.far`), pins are good,     2^-129     2^121 q
            word passes 18 bits and the draw is lucky
                                                (`queryStep`)
  sbatch    the draw was not lucky, word passes 9 bits and a   1/q        2^250
            list member passes the batched claim (`batchStep`)

An error counts only at a point whose own data is valid and whose state
before it is doomed, in the sense each base file gives that state. The
largest fraction is `1/q = 2^-128`.

Theorems

* `obound`: the table above, as `C * |errors at p| ≤ oe p * |answers|`.
* `chainDoomed`: a memo with no error that holds a chain following its own
  answers from the initial batch through the four folds keeps the state
  doomed after the last fold's weights (`wins .. = false`, which is
  `Doomed3` of fold 3).
* `switchDoomed`: and through the pins, the queried rows and the weights of
  the switch the second level starts doomed (`passB .. = false`).
* `winBad`: so a memo that holds a complete accepting chain (`Win`) holds
  an error.
* `openingCost`: for any strategy, `C` times the tapes on which it wins is
  at most the sum over the tapes of `oe p` over the points first asked.
  This is the finer form: each kind of point is charged its own fraction.
* `openingSound`: at most `T` asks give at most `T / q` of the tapes.
* `openingSound128`: the same with `q` written out: `2^128 * |wins| ≤
  T * |tapes|`.

Accounting

* `T` in `openingSound` counts every ask, of any kind of point, repeats
  included (`OracleRounds.Within`). `openingCost` charges first asks only.
* The verifier's own asks count: a chain that the adversary did not ask
  in full is asked when the proof is verified, so add the 4*3 + 1 + 3 = 16
  points of one verification to the adversary's asks.
* A win stops at the second level's start state: all nine work checks of
  the level and both of the switch pass, and some member of the second
  level's list passes the claim batched from the last fold's equation, the
  pins and the queried rows. The second level's own folds, queries and
  final check are outside.
* Tapes have any length `m`. A run stops when its tape runs out, so read
  the bounds with `m ≥ T`.

What became a fact about oracle points, and what is still a hypothesis

* Facts now: the prover's replies in a fold, its values at the pins, the
  nonces, the second level's list and the order of all asks are arbitrary
  and adaptive (they are data of the points or choices of the strategy).
  The interactive theorems' "the prover's messages are functions of the
  earlier tape" is no longer assumed.
* Still hypotheses of `openingSound`:
  - `InitDoomed` for the committed sixteen-lane rows and the three
    equations of the statement (what a false claim implies about it is
    another file's).
  - the code, row points and message universes are valid (`nc`, `depth`,
    `np*`, `len*`, `uniq*`, `full*`, `nr`, `dr`), as in `Fold15Chain`.
* Still hypotheses inside `Win` (the adversary must meet them to win):
  - the second level's list has at most 2^9 members (`cap`). It is data
    of the switch's points, so it is fixed before the pins are asked. Its
    Johnson bound is not proved here.
  - every queried row opens to the committed row: the switch is the one
    of `Fold15Switch.switchAfterLastFold`, for the total word, with
    `opens = fun _ => true` and the opened value the committed row folded
    at the four challenges. `Fold15Erasures.Extracts` is what a Merkle
    root gives instead; the masked switch is not assembled here.
* Not modeled: hash collisions (two transcripts with one digest share a
  point), that the transcript determines a point's data, and the
  equivalence of asking a work word and its challenge separately with
  drawing them together (`OracleRounds.Sided` treats that; here a work
  word and what follows it are one answer of one point).

The constants are the base file's fixture. At the key's size replace
7175 and 6384 in the imported files and 6384 here.
-/
import Fold15Chain
import Fold15Switch
import Fold15Oracle

namespace Fold15Opening
open Fold15 Adaptive AgreementLoss

section Counting
variable {A B : Type}

/-- A bound on the first coordinate alone holds for the product. -/
theorem leftCap (xs : List A) (ys : List B) (b : A → Bool) (c e : Nat)
    (h : c * (xs.filter b).length ≤ e * xs.length) :
    c * ((pairs xs ys).filter (fun t => b t.1)).length ≤ e * (pairs xs ys).length := by
  have k : ((pairs xs ys).filter (fun t => b t.1)).length =
      (xs.filter b).length * ys.length := by
    have g := gateCount xs ys b (fun _ => true)
    have t : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [Bool.and_true] at g
    rw [g,t]
  rw [k,pairSize,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

/-- A bound on the second coordinate alone holds for the product. -/
theorem rightCap (xs : List A) (ys : List B) (b : B → Bool) (c e : Nat)
    (h : c * (ys.filter b).length ≤ e * ys.length) :
    c * ((pairs xs ys).filter (fun t => b t.2)).length ≤ e * (pairs xs ys).length := by
  have k : ((pairs xs ys).filter (fun t => b t.2)).length =
      xs.length * (ys.filter b).length := by
    have g := gateCount xs ys (fun _ => true) b
    have t : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [Bool.true_and] at g
    rw [g,t]
  rw [k,pairSize,Nat.mul_left_comm,Nat.mul_left_comm e]
  exact Nat.mul_le_mul_left _ h

/-- A fraction `1/c0` written over the common denominator `C = c0 e`. -/
theorem scaleCap (xs : List A) (p : A → Bool) (c0 e C : Nat) (hC : C = c0 * e)
    (h : c0 * (xs.filter p).length ≤ xs.length) :
    C * (xs.filter p).length ≤ e * xs.length := by
  subst hC
  rw [Nat.mul_comm c0 e,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h
end Counting

/-- What the opening's first batch follows: the committed rows of `2 V`
lanes, the code, the universe of messages of `2 M` coefficients and the
equations of the statement. -/
structure Init (K : Type) where
  M : Nat
  V : Nat
  code : List K
  rows : K → Fin (2*V) → K
  messages : List (Fin (2*M) → K)
  es : List (Equation (Fin (2*M)) K)

/-- What the switch follows: the one-lane code, the second level's list,
the last fold's batched equation, the folded value of each first-tree
row, which rows open, and the agreement of a message with the folded
word. -/
structure Sw (K : Type) where
  N : Nat
  code : List K
  cs : List (Fin N → K)
  W0 : Fin N → K
  c0 : K
  fv : K → K
  opens : K → Bool
  ag : (Fin N → K) → K → Bool

/-- The oracle points of the first level and the switch. -/
inductive OPt (K : Type) where
  | lvl (hp : Fold15Oracle.Hist K × Fold15Oracle.Pt K) : OPt K
  | init (i : Init K) (nonce : Nat) : OPt K
  | pins (sw : Sw K) : OPt K
  | query (sw : Sw K) (s : List K) (cl : Fin 2 → K) (nonce : Nat) : OPt K
  | sbatch (sw : Sw K) (s : List K) (cl : Fin 2 → K) (t : List K) (nonce nonce' : Nat) : OPt K

/-- One answer of the tape: the fold points' part, a work word with three
weights, two pins, a work word with 35 rows, a work word with 38 weights. -/
abbrev OSym (U K : Type) :=
  Fold15Oracle.Sym U K × ((U × List K) × (List K × ((U × List K) × (U × List K))))

section Points
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)

/-- The first batch's data is what `Fold15Chain.initGate` asks. -/
def Init.valid (i : Init K) : Prop :=
  i.M = 6384*i.V ∧ 0 < i.V ∧ (∀ c ∈ i.code, c ≠ 0) ∧ i.code.length = 13 ∧
    i.messages.Nodup ∧ (∀ u, u ∈ i.messages) ∧ i.es.length = 3

/-- The state before the first batch is doomed. -/
def Init.doomed (i : Init K) : Prop :=
  Fold15Chain.InitDoomed (2*i.M) (2*i.V) i.code rs i.rows i.es

/-- The switch's data is what `Fold15Switch.switchRounds` asks. -/
def Sw.valid (sw : Sw K) : Prop :=
  Fold15Switch.Separates sw.N sw.code ∧ sw.cs.length ≤ 2^9 ∧
    ∀ u r, sw.opens r = true → Fold15Switch.ev sw.N sw.code u r = sw.fv r → sw.ag u r = true

/-- The first level's state after its last fold, as the switch reads it. -/
def Sw.far (sw : Sw K) : Prop :=
  ∀ u, dot u sw.W0 (List.finRange sw.N) = sw.c0 →
    sumN rs (fun r => bit (sw.ag u r)) < a+4*64

/-- The answers, uniform. -/
def oanswers : List (OSym U K) :=
  pairs (Fold15Oracle.answers dom work)
    (pairs (pairs work (tuples dom 3))
      (pairs (tuples dom 2)
        (pairs (pairs work (Fold15Switch.arr rs 35)) (pairs work (tuples dom (1+2+35))))))

/-- The first batch's word passes and its weights let a message through. -/
noncomputable def initErr (i : Init K) (p : U × List K) : Bool :=
  pass2 p.1 && Fold15Chain.initPassB (2*i.M) (2*i.V) i.code rs i.rows i.es p.2

/-- The query word passes and the draw of rows is lucky. -/
noncomputable def queryErr (sw : Sw K) (s : List K) (cl : Fin 2 → K) (p : U × List K) : Bool :=
  passQ p.1 && Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl p.2

/-- The switch's batch word passes and a list member passes the claim. -/
noncomputable def sbatchErr (sw : Sw K) (s : List K) (cl : Fin 2 → K) (t : List K)
    (p : U × List K) : Bool :=
  passS p.1 && Fold15Switch.passB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t p.2

open Classical in
/-- An answer that is an error at a point. -/
noncomputable def obad (p : OPt K) (x : OSym U K) : Bool :=
  match p with
  | .lvl hp => Fold15Oracle.badL dom pass1 pass2 hp x.1
  | .init i _ => decide (i.valid ∧ i.doomed rs) && initErr rs pass2 i x.2.1
  | .pins sw => decide sw.valid && Fold15Switch.pinBad sw.N sw.code sw.cs x.2.2.1
  | .query sw s cl _ =>
    decide (sw.valid ∧ sw.far rs) && (decide (s.length = 2) &&
      (!Fold15Switch.pinBad sw.N sw.code sw.cs s && queryErr passQ sw s cl x.2.2.2.1))
  | .sbatch sw s cl t _ _ =>
    decide sw.valid && (decide (t.length = 35) &&
      (!Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t &&
        sbatchErr passS sw s cl t x.2.2.2.2))

/-- The fraction of a point's errors, over the denominator `2^250 q`. -/
def oe (p : OPt K) : Nat :=
  match p with
  | .lvl hp => if Fold15Oracle.kind hp.2 = 0 then q else 2^250
  | .init .. => 2^250
  | .pins _ => 2^44 * q
  | .query .. => 2^121 * q
  | .sbatch .. => 2^250

omit [DecidableEq K] in
/-- The first batch's errors are a `1/q` part of its answers. -/
theorem initCount (nd : dom.Nodup) (sz : dom.length = q)
    (word : work.length = 2^64) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nr : rs.length = n) (dr : rs.Nodup)
    (i : Init K) (ok : i.valid) (doomed : i.doomed rs) :
    q * ((pairs work (tuples dom 3)).filter (initErr rs pass2 i)).length ≤
      (pairs work (tuples dom 3)).length := by
  obtain ⟨size,pos,nc,depth,uniq,full,len⟩ := ok
  exact Fold15Chain.initGate (2*i.M) (2*i.V) i.code dom rs i.rows i.messages i.es work pass2
    word gate2 (by omega) (by omega) nc depth nd sz uniq full nr dr len doomed

/-- The query's errors are a `2^-129` part of its answers. -/
theorem queryCount (word : work.length = 2^64) (gateQ : (work.filter passQ).length ≤ 2^46)
    (nr : rs.length = n) (dr : rs.Nodup)
    (sw : Sw K) (ok : sw.valid) (far : sw.far rs) (s : List K) (len : s.length = 2)
    (good : Fold15Switch.pinBad sw.N sw.code sw.cs s = false) (cl : Fin 2 → K) :
    2^129 * ((pairs work (Fold15Switch.arr rs 35)).filter (queryErr passQ sw s cl)).length ≤
      (pairs work (Fold15Switch.arr rs 35)).length := by
  have qs := Fold15Switch.queryStep sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens rs dr nr
    sw.ag far ok.2.2 s len good cl
  unfold queryErr
  rw [gateCount,pairSize,word]
  have k : (2:Nat)^129 * 2^46 = 2^64 * 2^111 := by decide
  calc 2^129 * ((work.filter passQ).length * ((Fold15Switch.arr rs 35).filter
          (Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl)).length)
      ≤ 2^129 * (2^46 * ((Fold15Switch.arr rs 35).filter
          (Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl)).length) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gateQ)
    _ = 2^64 * (2^111 * ((Fold15Switch.arr rs 35).filter
          (Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl)).length) := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc,k]
    _ ≤ 2^64 * (Fold15Switch.arr rs 35).length := Nat.mul_le_mul_left _ qs

omit [DecidableEq K] in
/-- The switch's batch errors are a `1/q` part of its answers. -/
theorem sbatchCount (nd : dom.Nodup) (sz : dom.length = q)
    (word : work.length = 2^64) (gateS : (work.filter passS).length ≤ 2^55)
    (sw : Sw K) (ok : sw.valid) (s : List K) (cl : Fin 2 → K) (t : List K)
    (tl : t.length = 35)
    (unlucky : Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t =
      false) :
    q * ((pairs work (tuples dom (1+2+35))).filter (sbatchErr passS sw s cl t)).length ≤
      (pairs work (tuples dom (1+2+35))).length := by
  have hm : (Fold15Switch.switchEqs sw.N sw.code sw.W0 sw.c0 2 sw.fv s cl t).length = 1+2+35 := by
    rw [Fold15Switch.switchLen,tl]
  have bs := Fold15Switch.batchStep sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens dom nd sz
    s cl t (1+2+35) hm unlucky
  unfold sbatchErr
  rw [gateCount,pairSize,word,tupleSize,sz]
  have k : q * (2^55 * (2^9 * q^37)) = 2^64 * q^(1+2+35) := by
    rw [show (1+2+35 : Nat) = 37+1 from rfl,Nat.pow_succ,
      show (2:Nat)^64 = 2^55 * 2^9 by decide]
    ac_rfl
  have c : ((tuples dom (1+2+35)).filter
      (Fold15Switch.passB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t)).length ≤
      2^9 * q^37 := Nat.le_trans bs (Nat.mul_le_mul_right _ ok.2.1)
  calc q * ((work.filter passS).length * ((tuples dom (1+2+35)).filter
          (Fold15Switch.passB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t)).length)
      ≤ q * (2^55 * (2^9 * q^37)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul gateS c)
    _ = 2^64 * q^(1+2+35) := k

/-- The errors at every point, over the denominator `2^250 q`: `2^-250`
at the DEEP points of a fold, `1/q` at a fold or batch attempt and at the
first batch, `2^-206` at the pins, `2^-129` at the queried rows and `1/q`
at the switch's batch. -/
theorem obound (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nr : rs.length = n) (dr : rs.Nodup) (p : OPt K) :
    2^250 * q * ((oanswers dom rs work).filter
      (obad dom rs pass1 pass2 passQ passS p)).length ≤ oe p * (oanswers dom rs work).length := by
  classical
  cases p with
  | lvl hp =>
    have b := Fold15Oracle.levelBound dom work pass1 pass2 nd sz all word gate1 gate2 hp
    have e2 : (if Fold15Oracle.kind hp.2 = 0 then q
        else if Fold15Oracle.kind hp.2 = 1 then 2^250 else 2^250) =
        (if Fold15Oracle.kind hp.2 = 0 then q else 2^250) := by
      by_cases h0 : Fold15Oracle.kind hp.2 = 0
      · simp [h0]
      · by_cases h1 : Fold15Oracle.kind hp.2 = 1 <;> simp [h0,h1]
    rw [e2] at b
    exact leftCap _ _ (Fold15Oracle.badL dom pass1 pass2 hp) _ _ b
  | init i nonce =>
    change 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
      decide (i.valid ∧ i.doomed rs) && initErr rs pass2 i x.2.1)).length ≤
        2^250 * (oanswers dom rs work).length
    by_cases ok : i.valid ∧ i.doomed rs
    · have g := initCount dom rs work pass2 nd sz word gate2 nr dr i ok.1 ok.2
      have sc := scaleCap _ _ q (2^250) (2^250 * q) (Nat.mul_comm _ _) g
      have lift : 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
          initErr rs pass2 i x.2.1)).length ≤ 2^250 * (oanswers dom rs work).length :=
        rightCap (Fold15Oracle.answers dom work) _
          (fun y : (U × List K) × (List K × ((U × List K) × (U × List K))) =>
            initErr rs pass2 i y.1) _ _
          (leftCap _ _ (initErr rs pass2 i) _ _ sc)
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_)) lift
      intro x _ hx
      rw [Bool.and_eq_true] at hx
      exact hx.2
    · rw [Fold15Oracle.filterZero]
      · exact Nat.zero_le _
      · intro x _
        simp [ok]
  | pins sw =>
    change 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
      decide sw.valid && Fold15Switch.pinBad sw.N sw.code sw.cs x.2.2.1)).length ≤
        2^44 * q * (oanswers dom rs work).length
    by_cases ok : sw.valid
    · have pm := Fold15Switch.pinMass2 sw.N sw.code dom nd sz ok.1 sw.cs ok.2.1
      have sc := scaleCap _ _ (2^206) (2^44 * q) (2^250 * q) (by decide) pm
      have lift : 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
          Fold15Switch.pinBad sw.N sw.code sw.cs x.2.2.1)).length ≤
          2^44 * q * (oanswers dom rs work).length :=
        rightCap (Fold15Oracle.answers dom work) _
        (fun y : (U × List K) × (List K × ((U × List K) × (U × List K))) =>
          Fold15Switch.pinBad sw.N sw.code sw.cs y.2.1) _ _
        (rightCap (pairs work (tuples dom 3)) _
          (fun y : List K × ((U × List K) × (U × List K)) =>
            Fold15Switch.pinBad sw.N sw.code sw.cs y.1) _ _
          (leftCap _ _ (Fold15Switch.pinBad sw.N sw.code sw.cs) _ _ sc))
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_)) lift
      intro x _ hx
      rw [Bool.and_eq_true] at hx
      exact hx.2
    · rw [Fold15Oracle.filterZero]
      · exact Nat.zero_le _
      · intro x _
        simp [ok]
  | query sw s cl nonce =>
    change 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
      decide (sw.valid ∧ sw.far rs) && (decide (s.length = 2) &&
        (!Fold15Switch.pinBad sw.N sw.code sw.cs s &&
          queryErr passQ sw s cl x.2.2.2.1)))).length ≤
        2^121 * q * (oanswers dom rs work).length
    by_cases ok : sw.valid ∧ sw.far rs
    · by_cases len : s.length = 2
      · cases good : Fold15Switch.pinBad sw.N sw.code sw.cs s
        · have g := queryCount rs work passQ word gateQ nr dr sw ok.1 ok.2 s len good cl
          have sc := scaleCap _ _ (2^129) (2^121 * q) (2^250 * q) (by decide) g
          have lift : 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
              queryErr passQ sw s cl x.2.2.2.1)).length ≤
              2^121 * q * (oanswers dom rs work).length :=
            rightCap (Fold15Oracle.answers dom work) _
            (fun y : (U × List K) × (List K × ((U × List K) × (U × List K))) =>
              queryErr passQ sw s cl y.2.2.1) _ _
            (rightCap (pairs work (tuples dom 3)) _
              (fun y : List K × ((U × List K) × (U × List K)) =>
                queryErr passQ sw s cl y.2.1) _ _
              (rightCap (tuples dom 2) _
                (fun y : (U × List K) × (U × List K) => queryErr passQ sw s cl y.1) _ _
                (leftCap _ (pairs work (tuples dom (1+2+35))) (queryErr passQ sw s cl) _ _ sc)))
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_)) lift
          intro x _ hx
          simp only [Bool.and_eq_true] at hx
          exact hx.2.2.2
        · rw [Fold15Oracle.filterZero]
          · exact Nat.zero_le _
          · intro x _
            simp
      · rw [Fold15Oracle.filterZero]
        · exact Nat.zero_le _
        · intro x _
          simp [len]
    · rw [Fold15Oracle.filterZero]
      · exact Nat.zero_le _
      · intro x _
        simp [ok]
  | sbatch sw s cl t nonce nonce' =>
    change 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
      decide sw.valid && (decide (t.length = 35) &&
        (!Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t &&
          sbatchErr passS sw s cl t x.2.2.2.2)))).length ≤
        2^250 * (oanswers dom rs work).length
    by_cases ok : sw.valid
    · by_cases tl : t.length = 35
      · cases lucky : Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens s cl t
        · have g := sbatchCount dom work passS nd sz word gateS sw ok s cl t tl lucky
          have sc := scaleCap _ _ q (2^250) (2^250 * q) (Nat.mul_comm _ _) g
          have lift : 2^250 * q * ((oanswers dom rs work).filter (fun x : OSym U K =>
              sbatchErr passS sw s cl t x.2.2.2.2)).length ≤
              2^250 * (oanswers dom rs work).length :=
            rightCap (Fold15Oracle.answers dom work) _
            (fun y : (U × List K) × (List K × ((U × List K) × (U × List K))) =>
              sbatchErr passS sw s cl t y.2.2.2) _ _
            (rightCap (pairs work (tuples dom 3)) _
              (fun y : List K × ((U × List K) × (U × List K)) =>
                sbatchErr passS sw s cl t y.2.2) _ _
              (rightCap (tuples dom 2) _
                (fun y : (U × List K) × (U × List K) => sbatchErr passS sw s cl t y.2) _ _
                (rightCap (pairs work (Fold15Switch.arr rs 35)) _
                  (sbatchErr passS sw s cl t) _ _ sc)))
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_)) lift
          intro x _ hx
          simp only [Bool.and_eq_true] at hx
          exact hx.2.2.2
        · rw [Fold15Oracle.filterZero]
          · exact Nat.zero_le _
          · intro x _
            simp
      · rw [Fold15Oracle.filterZero]
        · exact Nat.zero_le _
        · intro x _
          simp [tl]
    · rw [Fold15Oracle.filterZero]
      · exact Nat.zero_le _
      · intro x _
        simp [ok]

/-! ### The memo of the fold points inside the memo of all points -/

/-- The fold points of a memo, each with the part of its answer it reads. -/
def projL (memo : List (OPt K × OSym U K)) :
    List ((Fold15Oracle.Hist K × Fold15Oracle.Pt K) × Fold15Oracle.Sym U K) :=
  memo.filterMap (fun pa => match pa.1 with
    | .lvl hp => some (hp,pa.2.1)
    | _ => none)

omit [Field K] [IsCharP K 2] [DecidableEq K] in
theorem projMem (memo : List (OPt K × OSym U K))
    (hp : Fold15Oracle.Hist K × Fold15Oracle.Pt K) (x : OSym U K)
    (h : (OPt.lvl hp,x) ∈ memo) : (hp,x.1) ∈ projL memo :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

omit [Field K] [IsCharP K 2] [DecidableEq K] in
theorem projOf (memo : List (OPt K × OSym U K))
    (pa : (Fold15Oracle.Hist K × Fold15Oracle.Pt K) × Fold15Oracle.Sym U K)
    (h : pa ∈ projL memo) : ∃ x : OSym U K, (OPt.lvl pa.1,x) ∈ memo ∧ pa.2 = x.1 := by
  obtain ⟨⟨pt,x⟩,hm,e⟩ := List.mem_filterMap.mp h
  cases pt with
  | lvl hp =>
    have e' : some (hp,x.1) = some pa := e
    cases e'
    exact ⟨x,hm,rfl⟩
  | init i nonce => cases e
  | pins sw => cases e
  | query sw s cl nonce => cases e
  | sbatch sw s cl t nonce nonce' => cases e

omit [Field K] [IsCharP K 2] [DecidableEq K] in
/-- A memo with no error has none at any of its points. -/
theorem cleanAt {P A : Type} (bad : P → A → Bool) (memo : List (P × A))
    (clean : OracleRounds.hasBad bad memo = false) (pa : P × A) (h : pa ∈ memo) :
    bad pa.1 pa.2 = false := by
  cases hb : bad pa.1 pa.2 with
  | false => rfl
  | true =>
    unfold OracleRounds.hasBad at clean
    rw [List.any_eq_true.mpr ⟨pa,h,hb⟩] at clean
    cases clean

omit [Field K] [IsCharP K 2] in
/-- The parts of an answer are in their own lists. -/
theorem oansMem (x : OSym U K) (h : x ∈ oanswers dom rs work) :
    x.1 ∈ Fold15Oracle.answers dom work ∧ x.2.1 ∈ pairs work (tuples dom 3) ∧
      x.2.2.1 ∈ tuples dom 2 ∧ x.2.2.2.1 ∈ pairs work (Fold15Switch.arr rs 35) ∧
      x.2.2.2.2 ∈ pairs work (tuples dom (1+2+35)) := by
  obtain ⟨x1,x2,x3,x4,x5⟩ := x
  unfold oanswers at h
  have h1 := Fold15Oracle.pairsMem _ _ _ _ h
  have h2 := Fold15Oracle.pairsMem _ _ _ _ h1.2
  have h3 := Fold15Oracle.pairsMem _ _ _ _ h2.2
  have h4 := Fold15Oracle.pairsMem _ _ _ _ h3.2
  exact ⟨h1.1,h2.1,h3.1,h4.1,h4.2⟩

omit [IsCharP K 2] [DecidableEq K] in
theorem projClean (memo : List (OPt K × OSym U K))
    (clean : OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS) memo = false) :
    OracleRounds.hasBad (Fold15Oracle.badL dom pass1 pass2) (projL memo) = false := by
  cases hb : OracleRounds.hasBad (Fold15Oracle.badL dom pass1 pass2) (projL memo) with
  | false => rfl
  | true =>
    unfold OracleRounds.hasBad at hb
    obtain ⟨pa,hpa,bpa⟩ := List.any_eq_true.mp hb
    obtain ⟨x,hx,e⟩ := projOf memo pa hpa
    have c := cleanAt _ memo clean _ hx
    have c' : Fold15Oracle.badL dom pass1 pass2 pa.1 x.1 = false := c
    rw [e,c'] at bpa
    cases bpa

omit [Field K] [IsCharP K 2] in
theorem projTape (memo : List (OPt K × OSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ oanswers dom rs work) :
    ∀ pa ∈ projL memo, pa.2 ∈ Fold15Oracle.answers dom work := by
  intro pa hpa
  obtain ⟨x,hx,e⟩ := projOf memo pa hpa
  rw [e]
  exact (oansMem dom rs work x (from_tape _ hx)).1

/-! ### One fold inside the memo -/

/-- A history of `Fold15Chain` as a history of `Fold15Oracle`. -/
def oh (N W lanes : Nat) (code deep : List K) (messages : List (Fin N → K))
    (h : Fold15Chain.Hist K N W) (j : Nat) : Fold15Oracle.Hist K :=
  ⟨N,W,lanes,code,deep,messages,rs,h.recv,h.delta,h.w,h.d,h.target,j⟩

/-- The three answers of a fold as one tape of `Fold15Chain`: the DEEP
points of the first, the word and challenge of the second, the word and
weights of the third. -/
def tp (b0 b1 b2 : OSym U K) : Fold15Chain.Tape U K := (b0.1.1,b1.1.2.1,b2.1.2.2)

/-- The memo holds the three points of a fold of the history `H` with the
reply `m`, each following the answers before it, and both words pass. -/
def FoldIn (memo : List (OPt K × OSym U K)) (H : Fold15Oracle.Hist K)
    (b0 b1 b2 : OSym U K) (m : Fold15Chain.Reply K) (nonce nonce' : Nat) : Prop :=
  (OPt.lvl (H,.deep),b0) ∈ memo ∧
    (OPt.lvl (H,.fold b0.1.1 m.responses m.diff m.constant m.square nonce),b1) ∈ memo ∧
    (OPt.lvl (H,.batch b0.1.1 m.responses m.diff m.constant m.square b1.1.2.1.2 nonce nonce'),
      b2) ∈ memo ∧
    pass1 b1.1.2.1.1 = true ∧ pass2 b2.1.2.2.1 = true

omit [IsCharP K 2] in
/-- A memo with no error keeps a doomed fold doomed after its weights. -/
theorem foldKeeps (N W lanes : Nat) (code deep : List K) (messages : List (Fin N → K))
    (h : Fold15Chain.Hist K N W) (j : Nat)
    (valid : Fold15Oracle.Valid N W lanes code deep messages rs j)
    (doomed : Fold15Chain.HDoomed N W code rs h j)
    (memo : List (OPt K × OSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ oanswers dom rs work)
    (clean : OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS) memo = false)
    (b0 b1 b2 : OSym U K) (m : Fold15Chain.Reply K) (nonce nonce' : Nat)
    (inMemo : FoldIn pass1 pass2 memo (oh rs N W lanes code deep messages h j)
      b0 b1 b2 m nonce nonce') :
    Fold15Chain.wins N W lanes code deep rs h j m (tp b0 b1 b2) = false := by
  classical
  obtain ⟨m0,m1,m2,p1,p2⟩ := inMemo
  have chain : Fold15Oracle.Chain pass1 pass2 (oh rs N W lanes code deep messages h j)
      (projL memo) b0.1 b1.1 b2.1 m.responses m.diff m.constant m.square nonce nonce' :=
    ⟨projMem memo _ _ m0,projMem memo _ _ m1,projMem memo _ _ m2,p1,p2⟩
  have d3 := Fold15Oracle.levelWin dom work pass1 pass2
    (oh rs N W lanes code deep messages h j) valid doomed (projL memo)
    (projTape dom rs work memo from_tape) (projClean dom rs pass1 pass2 passQ passS memo clean)
    b0.1 b1.1 b2.1 m.responses m.diff m.constant m.square nonce nonce' chain
  unfold Fold15Chain.wins Fold15Rounds.pass3B
  exact decide_eq_false d3

end Points

/-! ### The chain: first batch, four folds, switch -/

/-- The answers and prover messages of one run through the first level:
the first batch's answer, and for each fold its three answers, the
prover's reply and the two nonces. -/
structure Run (U K : Type) where
  A : OSym U K
  n0 : Nat
  b00 : OSym U K
  b01 : OSym U K
  b02 : OSym U K
  m0 : Fold15Chain.Reply K
  n01 : Nat
  n02 : Nat
  b10 : OSym U K
  b11 : OSym U K
  b12 : OSym U K
  m1 : Fold15Chain.Reply K
  n11 : Nat
  n12 : Nat
  b20 : OSym U K
  b21 : OSym U K
  b22 : OSym U K
  m2 : Fold15Chain.Reply K
  n21 : Nat
  n22 : Nat
  b30 : OSym U K
  b31 : OSym U K
  b32 : OSym U K
  m3 : Fold15Chain.Reply K
  n31 : Nat
  n32 : Nat

section Chain
open Lean.Grind
variable {K U : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (dom rs : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
variable (code deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)
  (es : List (Equation (Fin (2*(2*(2*(2*6384))))) K))

/-- The first batch's point data: the committed sixteen-lane rows and
the three equations of the statement. -/
def theInit : Init K := ⟨2*(2*(2*6384)),2*(2*(2*1)),code,rows,msgs16,es⟩

def Run.t0 (r : Run U K) : Fold15Chain.Tape U K := tp r.b00 r.b01 r.b02
def Run.t1 (r : Run U K) : Fold15Chain.Tape U K := tp r.b10 r.b11 r.b12
def Run.t2 (r : Run U K) : Fold15Chain.Tape U K := tp r.b20 r.b21 r.b22
def Run.t3 (r : Run U K) : Fold15Chain.Tape U K := tp r.b30 r.b31 r.b32

/-- The history of the first fold, from the first batch's weights. -/
def h0 (r : Run U K) : Fold15Chain.Hist K (2*(2*(2*6384))) (2*(2*(2*1))) :=
  Fold15Chain.initHist (2*(2*(2*6384))) (2*(2*(2*1))) rows es r.A.2.1.2

/-- The histories of the later folds, each from the fold before it. -/
def h1 (r : Run U K) : Fold15Chain.Hist K (2*(2*6384)) (2*(2*1)) :=
  Fold15Chain.nextHist (2*(2*6384)) (2*(2*1)) 8 deep0 (h0 rows es r) r.m0 r.t0

def h2 (r : Run U K) : Fold15Chain.Hist K (2*6384) (2*1) :=
  Fold15Chain.nextHist (2*6384) (2*1) 1 deep1 (h1 deep0 rows es r) r.m1 r.t1

def h3 (r : Run U K) : Fold15Chain.Hist K 6384 1 :=
  Fold15Chain.nextHist 6384 1 1 deep2 (h2 deep0 deep1 rows es r) r.m2 r.t2

/-- The memo holds the run: the first batch's point with a passing word,
and the three points of each of the four folds, each at the history the
run's earlier answers give it. -/
def InMemo (memo : List (OPt K × OSym U K)) (r : Run U K) : Prop :=
  (OPt.init (theInit code msgs16 rows es) r.n0,r.A) ∈ memo ∧ pass2 r.A.2.1.1 = true ∧
  FoldIn pass1 pass2 memo
    (oh rs (2*(2*(2*6384))) (2*(2*(2*1))) 8 code deep0 msgs0 (h0 rows es r) 0)
    r.b00 r.b01 r.b02 r.m0 r.n01 r.n02 ∧
  FoldIn pass1 pass2 memo
    (oh rs (2*(2*6384)) (2*(2*1)) 1 code deep1 msgs1 (h1 deep0 rows es r) 1)
    r.b10 r.b11 r.b12 r.m1 r.n11 r.n12 ∧
  FoldIn pass1 pass2 memo
    (oh rs (2*6384) (2*1) 1 code deep2 msgs2 (h2 deep0 deep1 rows es r) 2)
    r.b20 r.b21 r.b22 r.m2 r.n21 r.n22 ∧
  FoldIn pass1 pass2 memo
    (oh rs 6384 1 1 code deep3 msgs3 (h3 deep0 deep1 deep2 rows es r) 3)
    r.b30 r.b31 r.b32 r.m3 r.n31 r.n32

set_option linter.unusedSectionVars false in
/-- The four folds as one statement under the oracle. A memo with no
error that holds a run from the first batch through the four folds,
starting from a doomed opening, is doomed after the last fold's weights:
no one-lane message passes the last batched equation with agreement
`a + 4 * 64`. -/
theorem chainDoomed
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup) (len : es.length = 3)
    (doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es)
    (memo : List (OPt K × OSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ oanswers dom rs work)
    (clean : OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS) memo = false)
    (r : Run U K)
    (inMemo : InMemo rs pass1 pass2 code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
      rows es memo r) :
    Fold15Chain.wins 6384 1 1 code deep3 rs (h3 deep0 deep1 deep2 rows es r) 3 r.m3 r.t3 =
      false := by
  classical
  obtain ⟨hA,pA,f0,f1,f2,f3⟩ := inMemo
  have g0 : geometry5 (2*(2*(2*6384))) (2*(2*(2*1))) 8 deep0.length :=
    .inl ⟨by decide,by decide,rfl,len0⟩
  have g1 : geometry5 (2*(2*6384)) (2*(2*1)) 1 deep1.length :=
    .inr (.inl ⟨by decide,by decide,rfl,len1⟩)
  have g2 : geometry5 (2*6384) (2*1) 1 deep2.length :=
    .inr (.inr (.inl ⟨by decide,by decide,rfl,len2⟩))
  have g3 : geometry5 6384 1 1 deep3.length :=
    .inr (.inr (.inr ⟨rfl,rfl,rfl,len3⟩))
  -- The first batch.
  have vd : (theInit code msgs16 rows es).valid ∧ (theInit code msgs16 rows es).doomed rs :=
    ⟨⟨show 2*(2*(2*6384)) = 6384*(2*(2*(2*1))) by decide,
      show 0 < 2*(2*(2*1)) by decide,nc,depth,uniq16,full16,len⟩,doomed⟩
  have bA := cleanAt _ memo clean _ hA
  have bA' : (decide ((theInit code msgs16 rows es).valid ∧
      (theInit code msgs16 rows es).doomed rs) &&
      initErr rs pass2 (theInit code msgs16 rows es) r.A.2.1) = false := bA
  have lose : Fold15Chain.initPassB (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es
      r.A.2.1.2 = false := by
    unfold initErr at bA'
    simpa [vd,pA] using bA'
  have d0 : Fold15Chain.HDoomed (2*(2*(2*6384))) (2*(2*(2*1))) code rs (h0 rows es r) 0 :=
    Fold15Chain.initLink (2*(2*(2*6384))) (2*(2*(2*1))) code rs rows es (by decide)
      r.A.2.1.2 lose
  -- The folds.
  have w0 := foldKeeps dom rs work pass1 pass2 passQ passS _ _ 8 code deep0 msgs0
    (h0 rows es r) 0 ⟨g0,nc,depth,np0,uniq0,full0,nr,dr,by decide⟩ d0 memo from_tape clean
    r.b00 r.b01 r.b02 r.m0 r.n01 r.n02 f0
  have d1 : Fold15Chain.HDoomed (2*(2*6384)) (2*(2*1)) code rs (h1 deep0 rows es r) 1 :=
    Fold15Chain.linkStep (2*(2*6384)) (2*(2*1)) 8 (by decide) code deep0 rs (h0 rows es r) 0
      r.m0 r.t0 w0
  have w1 := foldKeeps dom rs work pass1 pass2 passQ passS _ _ 1 code deep1 msgs1
    (h1 deep0 rows es r) 1 ⟨g1,nc,depth,np1,uniq1,full1,nr,dr,by decide⟩ d1 memo from_tape clean
    r.b10 r.b11 r.b12 r.m1 r.n11 r.n12 f1
  have d2 : Fold15Chain.HDoomed (2*6384) (2*1) code rs (h2 deep0 deep1 rows es r) 2 :=
    Fold15Chain.linkStep (2*6384) (2*1) 1 (by decide) code deep1 rs (h1 deep0 rows es r) 1
      r.m1 r.t1 w1
  have w2 := foldKeeps dom rs work pass1 pass2 passQ passS _ _ 1 code deep2 msgs2
    (h2 deep0 deep1 rows es r) 2 ⟨g2,nc,depth,np2,uniq2,full2,nr,dr,by decide⟩ d2 memo
    from_tape clean r.b20 r.b21 r.b22 r.m2 r.n21 r.n22 f2
  have d3 : Fold15Chain.HDoomed 6384 1 code rs (h3 deep0 deep1 deep2 rows es r) 3 :=
    Fold15Chain.linkStep 6384 1 1 (by decide) code deep2 rs (h2 deep0 deep1 rows es r) 2
      r.m2 r.t2 w2
  exact foldKeeps dom rs work pass1 pass2 passQ passS _ _ 1 code deep3 msgs3
    (h3 deep0 deep1 deep2 rows es r) 3 ⟨g3,nc,depth,np3,uniq3,full3,nr,dr,by decide⟩ d3 memo
    from_tape clean r.b30 r.b31 r.b32 r.m3 r.n31 r.n32 f3

/-! ### The switch at the end of the chain -/

/-- The switch's point data after the run: the one-lane code, a list `cs`
for the second level, the last fold's batched equation, the committed row
folded at the last challenge as the opened value, every row opening, and
agreement with the word folded at the last challenge. This is the switch
of `Fold15Switch.switchAfterLastFold`, for the total word. -/
noncomputable def theSw (cs : List (Fin 6384 → K)) (r : Run U K) : Sw K :=
  let h := h3 deep0 deep1 deep2 rows es r
  let last := combine (Fold15Rounds.eqsAt 6384 1 deep3 h.w h.d h.target r.t3.1
    r.m3.responses r.m3.diff r.m3.constant r.m3.square r.t3.2.1.2) r.t3.2.2.2
  ⟨6384,code,cs,last.1,last.2,fun row => lin (h.recv row) (h.delta row) r.t3.2.1.2 0,
    fun _ => true,Fold15Rounds.hitRow 6384 1 code h.recv h.delta r.t3.2.1.2⟩

/-- The memo holds the three points of the switch `sw`, each following
the answers before it: the pins, the queried rows after the prover's
values `cl` at the pins, and the weights. Both words pass. -/
def SwIn (memo : List (OPt K × OSym U K)) (sw : Sw K) (P Q B : OSym U K)
    (cl : Fin 2 → K) (nq nb : Nat) : Prop :=
  (OPt.pins sw,P) ∈ memo ∧ (OPt.query sw P.2.2.1 cl nq,Q) ∈ memo ∧
    (OPt.sbatch sw P.2.2.1 cl Q.2.2.2.1.2 nq nb,B) ∈ memo ∧
    passQ Q.2.2.2.1.1 = true ∧ passS B.2.2.2.2.1 = true

/-- The second level does not start doomed: some member of its list
passes the claim batched with the switch's weights. -/
noncomputable def swPass (sw : Sw K) (P Q B : OSym U K) (cl : Fin 2 → K) : Bool :=
  Fold15Switch.passB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens P.2.2.1 cl
    Q.2.2.2.1.2 B.2.2.2.2.2

set_option linter.unusedSectionVars false in
/-- Through the switch. A memo with no error that holds the run and then
the pins, the queried rows and the weights of the switch, for a second
level's list of at most 2^9 messages, leaves the second level doomed: no
member of the list passes its batched claim. -/
theorem switchDoomed
    (nd : dom.Nodup) (sz : dom.length = q)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup) (len : es.length = 3)
    (doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es)
    (memo : List (OPt K × OSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ oanswers dom rs work)
    (clean : OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS) memo = false)
    (r : Run U K)
    (inMemo : InMemo rs pass1 pass2 code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
      rows es memo r)
    (cs : List (Fin 6384 → K)) (cap : cs.length ≤ 2^9)
    (P Q B : OSym U K) (cl : Fin 2 → K) (nq nb : Nat)
    (swIn : SwIn passQ passS memo (theSw code deep0 deep1 deep2 deep3 rows es cs r)
      P Q B cl nq nb) :
    swPass (theSw code deep0 deep1 deep2 deep3 rows es cs r) P Q B cl = false := by
  classical
  have w3 := chainDoomed dom rs work pass1 pass2 passQ passS code deep0 deep1 deep2 deep3
    msgs16 msgs0 msgs1 msgs2 msgs3 rows es nc depth len0 len1 len2 len3 np0 np1 np2 np3
    uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr len doomed memo
    from_tape clean r inMemo
  have g3 : geometry5 6384 1 1 deep3.length := .inr (.inr (.inr ⟨rfl,rfl,rfl,len3⟩))
  obtain ⟨mP,mQ,mB,pQ,pB⟩ := swIn
  let sw := theSw code deep0 deep1 deep2 deep3 rows es cs r
  let h := h3 deep0 deep1 deep2 rows es r
  have d3 : Fold15Rounds.Doomed3 6384 1 1 code deep3 rs h.recv h.delta h.w h.d h.target 3
      r.t3.1 r.m3.responses r.m3.diff r.m3.constant r.m3.square r.t3.2.1.2 r.t3.2.2.2 := by
    unfold Fold15Chain.wins Fold15Rounds.pass3B at w3
    exact of_decide_eq_false w3
  have valid : sw.valid :=
    ⟨Fold15Switch.separates 6384 code 1 deep3.length g3 nc depth dom nd sz,cap,
      fun u row _ e => Fold15Switch.totalLink 6384 code 1 deep3.length g3 h.recv h.delta
        r.t3.2.1.2 u row e⟩
  have far : sw.far rs := fun u eq =>
    Fold15Switch.farOfDoomed3 6384 code 1 deep3 rs h.recv h.delta h.w h.d h.target r.t3.1
      r.m3.responses r.m3.diff r.m3.constant r.m3.square r.t3.2.1.2 r.t3.2.2.2 d3 u eq
  -- The pins.
  have bP := cleanAt _ memo clean _ mP
  have bP' : (decide sw.valid && Fold15Switch.pinBad sw.N sw.code sw.cs P.2.2.1) = false := bP
  have good : Fold15Switch.pinBad sw.N sw.code sw.cs P.2.2.1 = false := by
    simpa [valid] using bP'
  have lenP : P.2.2.1.length = 2 :=
    tupleLen dom 2 _ (oansMem dom rs work P (from_tape _ mP)).2.2.1
  -- The queried rows.
  have bQ := cleanAt _ memo clean _ mQ
  have bQ' : (decide (sw.valid ∧ sw.far rs) && (decide (P.2.2.1.length = 2) &&
      (!Fold15Switch.pinBad sw.N sw.code sw.cs P.2.2.1 &&
        queryErr passQ sw P.2.2.1 cl Q.2.2.2.1))) = false := bQ
  have unlucky : Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens P.2.2.1 cl
      Q.2.2.2.1.2 = false := by
    unfold queryErr at bQ'
    have vf : sw.valid ∧ sw.far rs := ⟨valid,far⟩
    simpa [vf,lenP,good,pQ] using bQ'
  have lenQ : Q.2.2.2.1.2.length = 35 := by
    have m := (oansMem dom rs work Q (from_tape _ mQ)).2.2.2.1
    exact (Fold15Switch.arrMem rs 35 _
      (Fold15Oracle.pairsMem _ _ Q.2.2.2.1.1 Q.2.2.2.1.2 m).2).1
  -- The weights.
  have bB := cleanAt _ memo clean _ mB
  have bB' : (decide sw.valid && (decide (Q.2.2.2.1.2.length = 35) &&
      (!Fold15Switch.luckyB sw.N sw.code sw.cs sw.W0 sw.c0 2 sw.fv sw.opens P.2.2.1 cl
          Q.2.2.2.1.2 &&
        sbatchErr passS sw P.2.2.1 cl Q.2.2.2.1.2 B.2.2.2.2))) = false := bB
  unfold swPass
  unfold sbatchErr at bB'
  simpa [valid,lenQ,unlucky,pB] using bB'

/-- The adversary's memo holds a complete accepting chain: a run through
the first batch and the four folds with every work word passing, then the
switch for some second-level list of at most 2^9 messages with both its
words passing, and the second level does not start doomed. -/
def Win (memo : List (OPt K × OSym U K)) : Prop :=
  ∃ (r : Run U K) (cs : List (Fin 6384 → K)) (P Q B : OSym U K) (cl : Fin 2 → K) (nq nb : Nat),
    InMemo rs pass1 pass2 code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
      rows es memo r ∧
    cs.length ≤ 2^9 ∧
    SwIn passQ passS memo (theSw code deep0 deep1 deep2 deep3 rows es cs r) P Q B cl nq nb ∧
    swPass (theSw code deep0 deep1 deep2 deep3 rows es cs r) P Q B cl = true

set_option linter.unusedSectionVars false in
/-- A doomed opening is won only through an error at some point of the
chain. -/
theorem winBad
    (nd : dom.Nodup) (sz : dom.length = q)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup) (len : es.length = 3)
    (doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es)
    (memo : List (OPt K × OSym U K))
    (from_tape : ∀ pa ∈ memo, pa.2 ∈ oanswers dom rs work)
    (win : Win rs pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
      msgs3 rows es memo) :
    OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS) memo = true := by
  obtain ⟨r,cs,P,Q,B,cl,nq,nb,inMemo,cap,swIn,pass⟩ := win
  cases clean : OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS) memo with
  | true => rfl
  | false =>
    have lose := switchDoomed dom rs work pass1 pass2 passQ passS code deep0 deep1 deep2 deep3
      msgs16 msgs0 msgs1 msgs2 msgs3 rows es nd sz nc depth len0 len1 len2 len3 np0 np1 np2 np3
      uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr len doomed memo
      from_tape clean r inMemo cs cap P Q B cl nq nb swIn
    rw [lose] at pass
    cases pass

/-! ### The headline -/

omit [Field K] [IsCharP K 2] [DecidableEq K] in
/-- No point's fraction is above `1/q`. -/
theorem oeMax (p : OPt K) : oe p ≤ 2^250 := by
  cases p with
  | lvl hp =>
    by_cases h0 : Fold15Oracle.kind hp.2 = 0
    · simp only [oe,h0,if_true]
      decide
    · simp only [oe,h0,if_false]
      exact Nat.le_refl _
  | init i nonce => exact Nat.le_refl _
  | pins sw => show 2^44 * q ≤ 2^250; decide
  | query sw s cl nonce => show 2^121 * q ≤ 2^250; decide
  | sbatch sw s cl t nonce nonce' => exact Nat.le_refl _

set_option linter.unusedSectionVars false in
open Classical in
/-- The finer form. For any strategy against the oracle of the first
level and the switch, starting from a doomed opening: `2^250 q` times
the tapes on which its memo holds a complete accepting chain is at most
the sum over the tapes of `oe p` over the points the run first asks.
Each DEEP point costs `q` (a `2^-250` part), each pin point `2^44 q`
(`2^-206`), each query point `2^121 q` (`2^-129`), and each first batch,
fold attempt, batch attempt and switch batch `2^250` (`1/q`). -/
theorem openingCost [DecidableEq (OPt K)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup) (len : es.length = 3)
    (doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es)
    (s : OracleRounds.Strat (OPt K) (OSym U K)) (m : Nat) :
    2^250 * q * ((OracleRounds.seqs (oanswers dom rs work) m).filter (fun t => decide
      (Win rs pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows es (OracleRounds.run s [] t)))).length ≤
      OracleRounds.sumN (OracleRounds.seqs (oanswers dom rs work) m)
        (fun t => OracleRounds.cost oe s [] t) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Fold15Rounds.filterLe _ _ _ ?_))
    (OracleRounds.oracleCost (oanswers dom rs work) (obad dom rs pass1 pass2 passQ passS)
      (2^250 * q) oe
      (obound dom rs work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS nr dr)
      s m)
  intro t ht win
  apply winBad dom rs work pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0
    msgs1 msgs2 msgs3 rows es nd sz nc depth len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16
    uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr len doomed
  · exact OracleRounds.runAns (fun x => x ∈ oanswers dom rs work) s [] t
      (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
  · simpa using win

set_option linter.unusedSectionVars false in
open Classical in
/-- The headline. A strategy of at most `T` asks, of any points in any
order and repeats included, against the oracle of the first level and
the switch, starting from a doomed opening: the tapes on which its memo
holds a complete accepting chain, with the second level not doomed at
its start, are at most `T / q` of all tapes. -/
theorem openingSound [DecidableEq (OPt K)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup) (len : es.length = 3)
    (doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es)
    (s : OracleRounds.Strat (OPt K) (OSym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    q * ((OracleRounds.seqs (oanswers dom rs work) m).filter (fun t => decide
      (Win rs pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows es (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (oanswers dom rs work) m).length := by
  have b := OracleRounds.oracleMax (oanswers dom rs work) (obad dom rs pass1 pass2 passQ passS)
    (2^250 * q) (2^250) (fun p =>
      Nat.le_trans
        (obound dom rs work pass1 pass2 passQ passS nd sz all word gate1 gate2 gateQ gateS
          nr dr p)
        (Nat.mul_le_mul_right _ (oeMax p)))
    s T within m
  have sub : ((OracleRounds.seqs (oanswers dom rs work) m).filter (fun t => decide
      (Win rs pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows es (OracleRounds.run s [] t)))).length ≤
      ((OracleRounds.seqs (oanswers dom rs work) m).filter (fun t =>
        OracleRounds.hasBad (obad dom rs pass1 pass2 passQ passS)
          (OracleRounds.run s [] t))).length := by
    apply Fold15Rounds.filterLe
    intro t ht win
    apply winBad dom rs work pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0
      msgs1 msgs2 msgs3 rows es nd sz nc depth len0 len1 len2 len3 np0 np1 np2 np3 uniq16
      full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr len doomed
    · exact OracleRounds.runAns (fun x => x ∈ oanswers dom rs work) s [] t
        (fun _ h => absurd h (by simp)) (OracleRounds.seqsMem _ _ t ht)
    · simpa using win
  have pos : 0 < 2^250 := by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  have e : 2^250 * (T * (OracleRounds.seqs (oanswers dom rs work) m).length) =
      T * 2^250 * (OracleRounds.seqs (oanswers dom rs work) m).length := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2^250) T]
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ sub) b

set_option linter.unusedSectionVars false in
open Classical in
/-- `openingSound` with the field's size written out: at most `T / 2^128`
of the tapes. -/
theorem openingSound128 [DecidableEq (OPt K)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup) (len : es.length = 3)
    (doomed : Fold15Chain.InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es)
    (s : OracleRounds.Strat (OPt K) (OSym U K)) (T : Nat) (within : OracleRounds.Within s T)
    (m : Nat) :
    2^128 * ((OracleRounds.seqs (oanswers dom rs work) m).filter (fun t => decide
      (Win rs pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
        msgs3 rows es (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (oanswers dom rs work) m).length :=
  openingSound dom rs work pass1 pass2 passQ passS code deep0 deep1 deep2 deep3 msgs16 msgs0
    msgs1 msgs2 msgs3 rows es nd sz all word gate1 gate2 gateQ gateS nc depth len0 len1 len2
    len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
    len doomed s T within m

/-- The fractions of the seven kinds of point over `2^250 q`, and the
largest: `1/q`, which is `2^-128`. -/
theorem fractions :
    q = 2^128 ∧ 2^250 * q = 2^206 * (2^44 * q) ∧ 2^250 * q = 2^129 * (2^121 * q) ∧
    q ≤ 2^250 ∧ 2^44 * q ≤ 2^250 ∧ 2^121 * q ≤ 2^250 ∧ 4*3 + 1 + 3 = 16 := by decide

#print axioms obound
#print axioms foldKeeps
#print axioms chainDoomed
#print axioms switchDoomed
#print axioms winBad
#print axioms oeMax
#print axioms openingCost
#print axioms openingSound
#print axioms openingSound128
#print axioms fractions

end Chain
end Fold15Opening
