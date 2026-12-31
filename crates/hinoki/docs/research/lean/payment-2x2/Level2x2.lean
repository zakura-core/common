/-
Level2x2 • Lean 4.24.0 • Std only • imports Fold15Chain, Fold15LRounds
Run from the directory gen_level2.py fills: LEAN_PATH=. lean -DwarningAsError=true Level2x2.lean

The first BEEP level of the 2x2 payment key as one statement: 2^18 rows,
sixteen lanes of 3,984 coefficients, agreement 32,333, list 5,702, a raise
of 64 rows a fold, 14 bits of fold work, 13 bits of batch work.

Its folds draw 6, 6, 6 and 5 DEEP points. The first three folds are the
modules `Fold15`, `Fold15Rounds`, `Fold15Chain` at this size; the last
fold is `Fold15L`, `Fold15LRounds`: the same development with five
samples and six batched equations, in namespaces of its own.

* Same: the last part's copies of `dot`, `lin`, `novel`, `encoded`,
  `same`, `pairs`, `tuples` and the constants are the first part's.
  `doomedEq`: the state before a fold is the same statement in both.
* Level: `level2x2`. The prover is adaptive as in `Fold15Chain`. From a
  doomed state before fold 0, the tapes on which all eight work checks
  pass and the state after the last fold's weights is not doomed are at
  most `3 (2^-250 + 2/q) + (2^-138 + 2/q)` of all tapes.
* Opening: `opening2x2`, with the batch of the statement and its two
  binding claims in front: `1/q` more.

The last state is `Fold15LRounds.Pass3` at fold 3: some one-lane message
passes the last batched equation (six equations) and agrees with the word
folded four times on `a + 4 * 64 = 32,589` rows.

Not here: the switch at 37 queries, the second level, the oracle forms,
partial rows. The numbers for the switch are in `Switch2x2.lean`.
-/
import Fold15Chain
import Fold15LRounds

namespace Level2x2
open Lean.Grind

section Same
variable {K : Type} [Field K]

theorem dotEq {I : Type} (v w : I → K) (l : List I) :
    Fold15L.dot v w l = Fold15.dot v w l := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    show v i * w i + Fold15L.dot v w is = v i * w i + Fold15.dot v w is
    rw [ih]

theorem powersEq (n : Nat) (z : K) : Fold15L.powers n z = Fold15.powers n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show z * Fold15L.powers n z = z * Fold15.powers n z
    rw [ih]

theorem novelEq (cs : List K) (j : Nat) (z : K) :
    Fold15L.novel cs j z = Fold15.novel cs j z := by
  induction cs generalizing j z with
  | nil => rfl
  | cons c cs ih =>
    simp only [Fold15L.novel,Fold15.novel,ih]

theorem scalarEq (N : Nat) (cs : List K) (lanes : Nat) (z : K) :
    Fold15L.scalar N cs lanes z = Fold15.scalar N cs lanes z := by
  funext i
  unfold Fold15L.scalar Fold15.scalar Fold15L.rowBasis Fold15.rowBasis
  rw [powersEq,powersEq,novelEq]

theorem encEq (N W : Nat) (cs : List K) (v : Fin N → K) (r : K) :
    Fold15L.encoded N W cs v r = Fold15.encoded N W cs v r := by
  funext l
  unfold Fold15L.encoded Fold15.encoded
  rw [dotEq,scalarEq]
  rfl

omit [Field K] in
theorem sameEq {J : Type} (u v : J → K) : Fold15L.same u v = Fold15.same u v := by
  cases h : Fold15.same u v with
  | true => exact (Fold15L.eqSame u v).mpr ((Fold15.eqSame u v).mp h)
  | false =>
    cases h2 : Fold15L.same u v with
    | false => rfl
    | true =>
      rw [(Fold15.eqSame u v).mpr ((Fold15L.eqSame u v).mp h2)] at h
      cases h

theorem hitEq (N W : Nat) (code : List K) (recv delta : K → Fin W → K) (x : K)
    (u : Fin N → K) (r : K) :
    Fold15LRounds.hitRow N W code recv delta x u r =
      Fold15Rounds.hitRow N W code recv delta x u r := by
  unfold Fold15LRounds.hitRow Fold15Rounds.hitRow Fold15L.nearRow Fold15.nearRow
  rw [encEq,sameEq]
  rfl

omit [Field K] in
theorem pairsEq {A B : Type} (xs : List A) (ys : List B) :
    Fold15L.pairs xs ys = Fold15.pairs xs ys := rfl

omit [Field K] in
theorem tuplesEq (xs : List K) (m : Nat) : Fold15L.tuples xs m = Fold15.tuples xs m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show xs.flatMap (fun x => (Fold15L.tuples xs m).map (fun t => x::t)) =
      xs.flatMap (fun x => (Fold15.tuples xs m).map (fun t => x::t))
    rw [ih]

/-- The state before a fold is the same statement in both parts. -/
theorem doomedEq (N W : Nat) (code rs : List K) (recv delta : K → Fin W → K)
    (w d : Fin N → K) (target : K) (j : Nat)
    (h : Fold15Rounds.Doomed0 N W code rs recv delta w d target j) :
    Fold15LRounds.Doomed0 N W code rs recv delta w d target j := by
  intro ⟨f,hdot,hag⟩
  apply h
  refine ⟨f,?_,?_⟩
  · rw [← dotEq, ← dotEq]
    exact hdot
  · have e : (fun r => Adaptive.bit (Fold15Rounds.hitRow N W code recv delta 0 (f 0) r &&
        Fold15Rounds.hitRow N W code recv delta 1 (f 1) r)) =
        (fun r => AdaptiveL.bit (Fold15LRounds.hitRow N W code recv delta 0 (f 0) r &&
          Fold15LRounds.hitRow N W code recv delta 1 (f 1) r)) := by
      funext r
      rw [hitEq,hitEq]
      rfl
    rw [e]
    exact hag
#print axioms doomedEq
end Same

section Level
open Fold15 Adaptive AgreementLoss Fold15Rounds Fold15Chain
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}

/-- What the prover sends in the last fold: five pairs of DEEP
evaluations and the round polynomial's two coefficients. -/
structure Reply5 (K : Type) where
  responses : Fin 5 → K
  diff : Fin 5 → K
  constant : K
  square : K

/-- The verifier's three messages of the last fold: five DEEP points, a
work word with the fold challenge, a work word with six batch weights. -/
def foldTapes5 (work : List U) (dom : List K) : List (Tape U K) :=
  pairs (tuples dom 5) (pairs (pairs work dom) (pairs work (tuples dom 6)))

/-- The state after the last fold's weights is not doomed. -/
noncomputable def wins5 (N W lanes : Nat) (code deep rs : List K) (h : Hist K N W) (j : Nat)
    (m : Reply5 K) (t : Tape U K) : Bool :=
  Fold15LRounds.pass3B N W lanes code deep rs h.recv h.delta h.w h.d h.target j t.1
    m.responses m.diff m.constant m.square t.2.1.2 t.2.2.2

/-- The last fold from a doomed state. -/
theorem foldStep5 (code deep dom rs : List K) (messages : List (Fin 3984 → K))
    (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^50) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 12) (len : deep.length = 12)
    (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (h : Hist K 3984 1) (doomed : HDoomed 3984 1 code rs h 3)
    (P : List K → Reply5 K) :
    2^138 * q * q * ((foldTapes5 work dom).filter (fun t =>
      passes pass1 pass2 t && wins5 3984 1 1 code deep rs h 3 (P t.1) t)).length ≤
      (q * q + 2^138 * q + 2^138 * q) * (foldTapes5 work dom).length := by
  have g : Fold15L.geometry5 3984 1 1 deep.length := ⟨rfl,rfl,rfl,len⟩
  have s := Fold15LRounds.foldRoundsSum 3984 1 1 code deep dom messages rs h.recv h.delta
    h.w h.d h.target 3 work pass1 pass2 word gate1 gate2 g nc depth np nd sz all uniq full nr dr
    (by decide) (doomedEq 3984 1 code rs h.recv h.delta h.w h.d h.target 3 doomed)
    (fun s => (P s).responses) (fun s => (P s).diff) (fun s => (P s).constant)
    (fun s => (P s).square)
  simp only [pairsEq,tuplesEq] at s
  exact s

variable (code dom rs deep0 deep1 deep2 deep3 : List K)
  (msgs0 : List (Fin (2*(2*(2*3984))) → K)) (msgs1 : List (Fin (2*(2*3984)) → K))
  (msgs2 : List (Fin (2*3984) → K)) (msgs3 : List (Fin 3984 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (h0 : Hist K (2*(2*(2*3984))) (2*(2*(2*1))))
  (P0 : List K → Reply K) (P1 : Tape U K → List K → Reply K)
  (P2 : Tape U K → Tape U K → List K → Reply K)
  (P3 : Tape U K → Tape U K → Tape U K → List K → Reply5 K)

def hist1 (t0 : Tape U K) : Hist K (2*(2*3984)) (2*(2*1)) :=
  nextHist (2*(2*3984)) (2*(2*1)) 8 deep0 h0 (P0 t0.1) t0

def hist2 (t0 t1 : Tape U K) : Hist K (2*3984) (2*1) :=
  nextHist (2*3984) (2*1) 1 deep1 (hist1 deep0 h0 P0 t0) (P1 t0 t1.1) t1

def hist3 (t0 t1 t2 : Tape U K) : Hist K 3984 1 :=
  nextHist 3984 1 1 deep2 (hist2 deep0 deep1 h0 P0 P1 t0 t1) (P2 t0 t1 t2.1) t2

noncomputable def win0 (t0 : Tape U K) : Bool :=
  wins (2*(2*(2*3984))) (2*(2*(2*1))) 8 code deep0 rs h0 0 (P0 t0.1) t0

noncomputable def win1 (t0 t1 : Tape U K) : Bool :=
  wins (2*(2*3984)) (2*(2*1)) 1 code deep1 rs (hist1 deep0 h0 P0 t0) 1 (P1 t0 t1.1) t1

noncomputable def win2 (t0 t1 t2 : Tape U K) : Bool :=
  wins (2*3984) (2*1) 1 code deep2 rs (hist2 deep0 deep1 h0 P0 P1 t0 t1) 2 (P2 t0 t1 t2.1) t2

/-- After the last fold's weights some message of one lane passes the last
batched equation and agrees with the word folded four times on
`a + 4 * 64` rows. -/
noncomputable def win3 (t0 t1 t2 t3 : Tape U K) : Bool :=
  wins5 3984 1 1 code deep3 rs (hist3 deep0 deep1 deep2 h0 P0 P1 P2 t0 t1 t2) 3
    (P3 t0 t1 t2 t3.1) t3

/-- All eight work checks of the level pass and the last state is not
doomed. -/
noncomputable def levelWin (t : Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  passes pass1 pass2 t.1 && passes pass1 pass2 t.2.1 && passes pass1 pass2 t.2.2.1 &&
    passes pass1 pass2 t.2.2.2 &&
    win3 code rs deep0 deep1 deep2 deep3 h0 P0 P1 P2 P3 t.1 t.2.1 t.2.2.1 t.2.2.2

def levelTapes : List (Tape U K × Tape U K × Tape U K × Tape U K) :=
  pairs (foldTapes work dom) (pairs (foldTapes work dom)
    (pairs (foldTapes work dom) (foldTapes5 work dom)))

/-- The four folds of the 2x2 payment key's first level against an
adaptive prover: three folds of six DEEP points and seven batch weights,
then one of five and six. If the state before the first fold is doomed at
agreement `a`, the tapes on which all eight work checks pass and the state
after the last fold's weights is not doomed are at most
`3 (2^-250 + 1/q + 1/q) + (2^-138 + 1/q + 1/q)` of all tapes. -/
theorem level2x2
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^50) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 12)
    (len0 : deep0.length = 12) (len1 : deep1.length = 14) (len2 : deep2.length = 13)
    (len3 : deep3.length = 12)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (doomed : HDoomed (2*(2*(2*3984))) (2*(2*(2*1))) code rs h0 0) :
    2^250 * q * q * ((levelTapes dom work).filter
      (levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2 h0 P0 P1 P2 P3)).length ≤
      ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
       (q * q + 2^250 * q + 2^250 * q) + 2^112 * (q * q + 2^138 * q + 2^138 * q)) *
        (levelTapes dom work).length := by
  have g0 : geometry5 (2*(2*(2*3984))) (2*(2*(2*1))) 8 deep0.length :=
    .inl ⟨by decide,by decide,rfl,len0⟩
  have g1 : geometry5 (2*(2*3984)) (2*(2*1)) 1 deep1.length :=
    .inr (.inl ⟨by decide,by decide,rfl,len1⟩)
  have g2 : geometry5 (2*3984) (2*1) 1 deep2.length :=
    .inr (.inr ⟨by decide,by decide,rfl,len2⟩)
  let T : List (Tape U K) := foldTapes work dom
  let T5 : List (Tape U K) := foldTapes5 work dom
  let D := 2^250 * q * q
  let Nn := q * q + 2^250 * q + 2^250 * q
  let N5 := 2^112 * (q * q + 2^138 * q + 2^138 * q)
  let w0 : Tape U K → Bool := win0 code rs deep0 h0 P0
  let w1 : Tape U K → Tape U K → Bool := win1 code rs deep0 deep1 h0 P0 P1
  let w2 : Tape U K → Tape U K → Tape U K → Bool := win2 code rs deep0 deep1 deep2 h0 P0 P1 P2
  let w3 : Tape U K → Tape U K → Tape U K → Tape U K → Bool :=
    win3 code rs deep0 deep1 deep2 deep3 h0 P0 P1 P2 P3
  let ps : Tape U K → Bool := passes pass1 pass2
  let B0 : Tape U K × Tape U K × Tape U K × Tape U K → Bool := fun t => ps t.1 && w0 t.1
  let B1 : Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !w0 t.1 && (ps t.2.1 && w1 t.1 t.2.1)
  let B2 : Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !w1 t.1 t.2.1 && (ps t.2.2.1 && w2 t.1 t.2.1 t.2.2.1)
  let B3 : Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !w2 t.1 t.2.1 t.2.2.1 && (ps t.2.2.2 && w3 t.1 t.2.1 t.2.2.1 t.2.2.2)
  have cover := filterOr4 (levelTapes dom work)
    (levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2 h0 P0 P1 P2 P3) B0 B1 B2 B3 (by
      intro t _ ht
      simp only [levelWin,Bool.and_eq_true] at ht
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
      (foldStep _ _ 8 code deep0 dom rs msgs0 work pass1 pass2 word gate1 gate2 g0 nc depth np0
        nd sz all uniq0 full0 nr dr h0 0 (by decide) doomed P0)
  -- fold 1
  have c1 : D * ((levelTapes dom work).filter B1).length ≤ Nn * (levelTapes dom work).length := by
    apply capFibre T _ B1 D Nn
    intro t0 _
    apply gatedLeft T _ (w0 t0) (fun t1 => ps t1 && w1 t0 t1) D Nn
    intro lose
    exact foldStep _ _ 1 code deep1 dom rs msgs1 work pass1 pass2 word gate1 gate2 g1 nc depth
      np1 nd sz all uniq1 full1 nr dr _ 1 (by decide)
      (linkStep (2*(2*3984)) (2*(2*1)) 8 (by decide) code deep0 rs h0 0 (P0 t0.1) t0 lose)
      (P1 t0)
  -- fold 2
  have c2 : D * ((levelTapes dom work).filter B2).length ≤ Nn * (levelTapes dom work).length := by
    apply capFibre T _ B2 D Nn
    intro t0 _
    apply capFibre T _ (fun y => B2 (t0,y)) D Nn
    intro t1 _
    apply gatedLeft T _ (w1 t0 t1) (fun t2 => ps t2 && w2 t0 t1 t2) D Nn
    intro lose
    exact foldStep _ _ 1 code deep2 dom rs msgs2 work pass1 pass2 word gate1 gate2 g2 nc depth
      np2 nd sz all uniq2 full2 nr dr _ 2 (by decide)
      (linkStep (2*3984) (2*1) 1 (by decide) code deep1 rs _ 1 (P1 t0 t1.1) t1 lose)
      (P2 t0 t1)
  -- fold 3: five DEEP points, in the last part's terms
  have c3 : D * ((levelTapes dom work).filter B3).length ≤ N5 * (levelTapes dom work).length := by
    apply capFibre T _ B3 D N5
    intro t0 _
    apply capFibre T _ (fun y => B3 (t0,y)) D N5
    intro t1 _
    apply capFibre T _ (fun y => B3 (t0,(t1,y))) D N5
    intro t2 _
    apply gated T5 (w2 t0 t1 t2) (fun t3 => ps t3 && w3 t0 t1 t2 t3) D N5
    intro lose
    have s := foldStep5 code deep3 dom rs msgs3 work pass1 pass2 word gate1 gate2 nc depth len3
      np3 nd sz all uniq3 full3 nr dr _
      (linkStep 3984 1 1 (by decide) code deep2 rs _ 2 (P2 t0 t1 t2.1) t2 lose)
      (P3 t0 t1 t2)
    have m := Nat.mul_le_mul_left (2^112) s
    have e250 : (2:Nat)^250 = 2^112 * 2^138 := by rw [← Nat.pow_add]
    calc D * (T5.filter (fun t3 => ps t3 && w3 t0 t1 t2 t3)).length
        = 2^112 * (2^138 * q * q * (T5.filter (fun t3 => ps t3 && w3 t0 t1 t2 t3)).length) := by
          show 2^250 * q * q * _ = _
          rw [e250]
          ac_rfl
      _ ≤ 2^112 * ((q * q + 2^138 * q + 2^138 * q) * T5.length) := m
      _ = N5 * T5.length := (Nat.mul_assoc _ _ _).symm
  have m := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at m
  change D * _ ≤ (Nn + Nn + Nn + N5) * _
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega
#print axioms level2x2
end Level

section Opening
open Fold15 Adaptive AgreementLoss Fold15Rounds Fold15Chain
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (code dom rs deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*3984)))) → K))
  (msgs0 : List (Fin (2*(2*(2*3984))) → K)) (msgs1 : List (Fin (2*(2*3984)) → K))
  (msgs2 : List (Fin (2*3984) → K)) (msgs3 : List (Fin 3984 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)
  (es : List (Equation (Fin (2*(2*(2*(2*3984))))) K))
  (P0 : U × List K → List K → Reply K) (P1 : U × List K → Tape U K → List K → Reply K)
  (P2 : U × List K → Tape U K → Tape U K → List K → Reply K)
  (P3 : U × List K → Tape U K → Tape U K → Tape U K → List K → Reply5 K)

/-- The first batch's work check passes, and so does the level that
follows it. -/
noncomputable def openingWin
    (t : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  pass2 t.1.1 && levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2
    (initHist (2*(2*(2*3984))) (2*(2*(2*1))) rows es t.1.2)
    (P0 t.1) (P1 t.1) (P2 t.1) (P3 t.1) t.2

/-- The first level of the 2x2 payment key's opening from the committed
rows: the batch of the statement with its two binding rows, then the four
folds. If no message within agreement `a` of the committed sixteen lanes
satisfies the statement's equation and both binding equations, the tapes
on which all nine work checks pass and the state after the last fold's
weights is not doomed are at most
`1/q + 3 (2^-250 + 1/q + 1/q) + (2^-138 + 1/q + 1/q)` of all tapes. -/
theorem opening2x2
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^50) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 12)
    (len0 : deep0.length = 12) (len1 : deep1.length = 14) (len2 : deep2.length = 13)
    (len3 : deep3.length = 12)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (len : es.length = 3)
    (doomed : InitDoomed (2*(2*(2*(2*3984)))) (2*(2*(2*(2*1)))) code rs rows es) :
    let tapes := pairs (pairs work (tuples dom 3)) (levelTapes dom work)
    2^250 * q * q * (tapes.filter
      (openingWin code rs deep0 deep1 deep2 deep3 pass1 pass2 rows es P0 P1 P2 P3)).length ≤
      (2^250 * q +
       ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
        (q * q + 2^250 * q + 2^250 * q) + 2^112 * (q * q + 2^138 * q + 2^138 * q))) *
        tapes.length := by
  intro tapes
  let G : List (U × List K) := pairs work (tuples dom 3)
  let D := 2^250 * q * q
  let N4 := (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
    (q * q + 2^250 * q + 2^250 * q) + 2^112 * (q * q + 2^138 * q + 2^138 * q)
  let ip : List K → Bool := initPassB (2*(2*(2*(2*3984)))) (2*(2*(2*(2*1)))) code rs rows es
  let lw : U × List K → Tape U K × Tape U K × Tape U K × Tape U K → Bool := fun g =>
    levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2
      (initHist (2*(2*(2*3984))) (2*(2*(2*1))) rows es g.2) (P0 g) (P1 g) (P2 g) (P3 g)
  let I0 : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => pass2 t.1.1 && ip t.1.2
  let I1 : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !ip t.1.2 && lw t.1 t.2
  have cover := filterOr2 tapes
    (openingWin code rs deep0 deep1 deep2 deep3 pass1 pass2 rows es P0 P1 P2 P3) I0 I1 (by
      intro t _ ht
      simp only [openingWin,Bool.and_eq_true] at ht
      obtain ⟨p,won⟩ := ht
      cases e : ip t.1.2
      · exact .inr (by simp [I1,e,lw,won])
      · exact .inl (by simp [I0,e,p]))
  have first : q * (G.filter (fun g => pass2 g.1 && ip g.2)).length ≤ G.length :=
    initGate _ _ code dom rs rows msgs16 es work pass2 word gate2 (by decide) (by decide)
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
    exact level2x2 code dom rs deep0 deep1 deep2 deep3 msgs0 msgs1 msgs2 msgs3 work pass1 pass2
      _ (P0 g) (P1 g) (P2 g) (P3 g) word gate1 gate2 nc depth len0 len1 len2 len3 np0 np1 np2
      np3 nd sz all uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
      (initLink (2*(2*(2*3984))) (2*(2*(2*1))) code rs rows es (by decide) g.2 lose)
  have m := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add] at m
  change D * _ ≤ (2^250 * q + N4) * _
  rw [Nat.add_mul]
  omega
#print axioms opening2x2
end Opening
end Level2x2
