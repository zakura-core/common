/-
Fold15Chain • Lean 4.24.0 • Std only • imports Fold15Rounds
Check with Fold15.olean and Fold15Rounds.olean on LEAN_PATH:
  lean -DwarningAsError=true Fold15Chain.lean

The first BEEP level of the 5x5 fixture as one statement, in the
interactive public-coin model: the batch of the statement with its
binding rows, then the four folds, against a prover whose every message
is any function of everything the verifier sent before it.

Proved here
* levelRounds   the four folds. A tape is twelve verifier messages (for
                each fold six DEEP points, a work word with the fold
                challenge, a work word with seven weights). From a state
                doomed before the first fold, the tapes on which all
                eight work checks pass and the state after the last
                fold's weights is not doomed are at most
                4 (2^-250 + 1/q + 1/q) of the tapes.
* initGate, initLink
                the batch before the first fold: three weights behind a
                13-bit work check. From a doomed state the weights that
                let a message through are at most 1/q of the tapes, and
                the others leave the first fold doomed.
* openingLevel  both together, from the committed sixteen-lane rows:
                1/q + 4 (2^-250 + 1/q + 1/q).
* foldGate13, workBits
                the fold challenge needs 13 bits of work in this model.
* zeroRejected  rejecting the challenge zero only lowers a count.

How the folds chain
  Fold j has output size N_j = 6384 * 2^(3-j) coefficients in 2^(3-j)
  lanes, geometry5's four rows. `foldStep` is `Fold15Rounds.foldRoundsSum`
  for one fold and needs only that fold's state. `linkStep` is
  `Fold15Rounds.nextDoomed`: a fold the prover does not win leaves the
  next one doomed, whatever the state before it was. So a winning tape
  has a first fold that is won, and that fold started doomed. The count
  of such tapes is bounded fold by fold in the fibres of the tapes before
  it. The last fold needs nothing more than its own three messages; no
  link follows it. What follows it is the switch to the second tree.

The first fold, against the Rust (prove_or_verify in pcs/beep/mod.rs)
  The committed message has 16 lanes of 6384 active coefficients; word
  i * 16 + l is coefficient i of lane l (laneVec). A row r of the first
  tree is the sixteen lane evaluations at r, `rows r`.
  Before any fold the transcript holds the statement's weights and
  target and the two binding points with their claimed evaluations
  (BINDING_SAMPLES = 2). After a work check of `initial.batch_work` bits
  it draws three weights gamma and sets
      claim   = gamma_0 target + gamma_1 pin_1 + gamma_2 pin_2
      weights = gamma_0 weights + gamma_1 row(pin_1) + gamma_2 row(pin_2)
  (batch_interleaved). Here that is `combine es gs` for the three
  equations `es`, and `initHist` is the first fold's history:
      recv r   = the even lanes of `rows r`         (lanes 0, 2, .., 14)
      delta r  = the odd lanes minus the even ones   (lane 2l+1 - lane 2l)
      w        = the even places of the batched weights
      d        = the odd places minus the even ones
      target   = the batched claim
  so that the row folded at x is recv + x delta, eight lanes, and a
  message of the fold has N_0 = 51072 coefficients in W = 8 lanes: the
  first row of geometry5, whose DEEP map has `lanes = 8`
  (interleaved_evaluation_weights with lanes_log - 1 = 3). `Doomed0` at
  j = 0 for this history is `initLink`'s conclusion, and it is a
  statement about pairs of endpoint messages, that is, about the halves
  of a sixteen-lane message.
  Each fold then runs in the order the model has: DEEP points, the two
  DEEP evaluations a point (responses + x diff), the round polynomial's
  two coefficients (roundClaim), the fold nonce, x, the binding of both
  tables at x, the batch nonce, seven weights, the batched claim and
  weights. bind_low pairs word 2p with 2p + 1, which is coefficient i of
  lanes 2l and 2l + 1 while a row has more than one lane.
  This correspondence is read from the code. It is not proved.

The 2 L of the fold's work
  The policy's rule for one threshold is ceil(log2(bad + 1 + 2 L)): one
  challenge for each row outside the agreement, plus one, plus two for
  each codeword of the list. The two are the roots of a quadratic: a
  list member whose dot product is not the claimed one can still match
  the sent round polynomial, of degree two, at two challenges. A union
  bound over the list charges 2 L for that. The base file keeps it as
  "a separate conservative allowance for the quadratic" (fold15, work,
  noExtraTerm).
  In this model no event of the fold needs it. After the DEEP points
  separate the lists, the messages that succeed at distinct challenges
  lie on one line (Adaptive.line), the claim along the line is one
  quadratic, and three successes force it to be the sent polynomial
  (three, endpoints), which hands the claim back to the state before the
  fold. Fewer than three successes are fewer than 7175. So the list
  members that fail the claim are inside the count of lucky challenges
  and not beside it, and the count alone, 7175 < 2^13, is what the work
  has to cover: `foldGate13`. The list still costs what it costs
  elsewhere: the DEEP exception (2^-250) and the batch (L / q, 13 bits).
  The rejected zero challenge takes tapes away (zeroRejected).
  `foldGate13` is a statement about the model. The four-fold theorems
  here keep the policy's 15 bits (gate1 at 2^49).

Outside this file
* What `InitDoomed` means for the opening's statement: that a false
  claim, with the binding evaluations the proof carries, leaves no
  message within the agreement satisfying all three equations. The
  binding points are drawn from the root before the opening.
* The switch to the second tree and the first-tree query check at
  a + 256, which is where the last state of `levelRounds` is used.
* Fiat-Shamir: that the transcript hash gives the fresh tapes counted
  here, for a prover that may retry.
* That a root fixes the rows (Fold15Erasures), and the Rust-to-model
  correspondence above.
* The key's size: the constants are the base file's fixture.
-/
import Fold15Rounds
namespace Fold15Chain
open Fold15 Adaptive AgreementLoss Fold15Rounds

section Counting
variable {A B : Type}

theorem sumCap (xs : List A) (f : A → Nat) (D Nn m : Nat)
    (h : ∀ x ∈ xs, D * f x ≤ Nn * m) : D * sumN xs f ≤ Nn * (xs.length * m) := by
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [sumN,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      Nat.mul_add] at *
    omega

/-- A bound that holds in every fibre holds for the product, for a bound
that is any fraction `Nn / D`. -/
theorem capFibre (xs : List A) (ys : List B) (p : A × B → Bool) (D Nn : Nat)
    (h : ∀ x ∈ xs, D * (ys.filter (fun y => p (x,y))).length ≤ Nn * ys.length) :
    D * ((pairs xs ys).filter p).length ≤ Nn * (pairs xs ys).length := by
  rw [pairFilter,pairSize]
  exact sumCap xs _ D Nn _ h

/-- A bound on the first coordinate alone holds for the product. -/
theorem capLeft (xs : List A) (ys : List B) (b : A → Bool) (D Nn : Nat)
    (h : D * (xs.filter b).length ≤ Nn * xs.length) :
    D * ((pairs xs ys).filter (fun t => b t.1)).length ≤ Nn * (pairs xs ys).length := by
  have e : ((pairs xs ys).filter (fun t => b t.1)).length =
      (xs.filter b).length * ys.length := by
    have g := gateCount xs ys b (fun _ => true)
    have t : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [Bool.and_true] at g
    rw [g,t]
  rw [e,pairSize,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

/-- A test that is off unless `c` is false. -/
theorem gated (ys : List B) (c : Bool) (b : B → Bool) (D Nn : Nat)
    (h : c = false → D * (ys.filter b).length ≤ Nn * ys.length) :
    D * (ys.filter (fun y => !c && b y)).length ≤ Nn * ys.length := by
  cases c with
  | false => simpa using h rfl
  | true =>
    have z : ys.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [z]

theorem gatedLeft (xs : List A) (ys : List B) (c : Bool) (b : A → Bool) (D Nn : Nat)
    (h : c = false → D * (xs.filter b).length ≤ Nn * xs.length) :
    D * ((pairs xs ys).filter (fun t => !c && b t.1)).length ≤ Nn * (pairs xs ys).length := by
  cases c with
  | false => simpa using capLeft xs ys b D Nn (h rfl)
  | true =>
    have z : (pairs xs ys).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [z]

theorem filterOr4 (xs : List A) (p p0 p1 p2 p3 : A → Bool)
    (h : ∀ x ∈ xs, p x = true → p0 x = true ∨ p1 x = true ∨ p2 x = true ∨ p3 x = true) :
    (xs.filter p).length ≤ (xs.filter p0).length + (xs.filter p1).length +
      (xs.filter p2).length + (xs.filter p3).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases h0 : p0 x <;> cases h1 : p1 x <;> cases h2 : p2 x <;>
      cases h3 : p3 x <;> simp [hp,h0,h1,h2,h3] at hx ⊢ <;> omega

theorem filterOr2 (xs : List A) (p p0 p1 : A → Bool)
    (h : ∀ x ∈ xs, p x = true → p0 x = true ∨ p1 x = true) :
    (xs.filter p).length ≤ (xs.filter p0).length + (xs.filter p1).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases h0 : p0 x <;> cases h1 : p1 x <;>
      simp [hp,h0,h1] at hx ⊢ <;> omega
end Counting

section Model
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}

/-- What the prover sends in a fold after its DEEP points: the six pairs of
DEEP evaluations as `responses + x diff`, and the round polynomial's
constant and quadratic coefficients. -/
structure Reply (K : Type) where
  responses : Fin 6 → K
  diff : Fin 6 → K
  constant : K
  square : K

/-- The history a fold starts from: the received rows as even lanes and
what the odd lanes add, the weights likewise, and the inherited claim. -/
structure Hist (K : Type) (N W : Nat) where
  recv : K → Fin W → K
  delta : K → Fin W → K
  w : Fin N → K
  d : Fin N → K
  target : K

/-- The verifier's three messages of one fold: six DEEP points, a work
word with the fold challenge, a work word with seven batch weights. -/
abbrev Tape (U K : Type) := List K × (U × K) × (U × List K)

def foldTapes (work : List U) (dom : List K) : List (Tape U K) :=
  pairs (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))

/-- Both work checks of a fold pass. -/
def passes (pass1 pass2 : U → Bool) (t : Tape U K) : Bool := pass1 t.2.1.1 && pass2 t.2.2.1

/-- The state before a fold is doomed. -/
def HDoomed (N W : Nat) (code rs : List K) (h : Hist K N W) (j : Nat) : Prop :=
  Doomed0 N W code rs h.recv h.delta h.w h.d h.target j

/-- The state after a fold's weights is not doomed: some message passes
the batched equation with the raised agreement. -/
noncomputable def wins (N W lanes : Nat) (code deep rs : List K) (h : Hist K N W) (j : Nat)
    (m : Reply K) (t : Tape U K) : Bool :=
  pass3B N W lanes code deep rs h.recv h.delta h.w h.d h.target j t.1
    m.responses m.diff m.constant m.square t.2.1.2 t.2.2.2

/-- The history of the next fold, as `nextDoomed` derives it: the rows
folded at the challenge and the batched equation, each split into even
and odd places. -/
def nextHist (M V lanes : Nat) (deep : List K) (h : Hist K (2*M) (2*V)) (m : Reply K)
    (t : Tape U K) : Hist K M V :=
  let batched := combine (eqsAt (2*M) lanes deep h.w h.d h.target t.1
    m.responses m.diff m.constant m.square t.2.1.2) t.2.2.2
  { recv := nextRecv h.recv h.delta t.2.1.2
    delta := nextDelta h.recv h.delta t.2.1.2
    w := evens M batched.1
    d := fun p => odds M batched.1 p - evens M batched.1 p
    target := batched.2 }

/-- One fold from a doomed state, for a prover whose reply is any function
of the fold's DEEP points. -/
theorem foldStep (N W lanes : Nat) (code deep dom rs : List K) (messages : List (Fin N → K))
    (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (h : Hist K N W) (j : Nat) (hj : j < 4) (doomed : HDoomed N W code rs h j)
    (P : List K → Reply K) :
    2^250 * q * q * ((foldTapes work dom).filter (fun t =>
      passes pass1 pass2 t && wins N W lanes code deep rs h j (P t.1) t)).length ≤
      (q * q + 2^250 * q + 2^250 * q) * (foldTapes work dom).length :=
  foldRoundsSum N W lanes code deep dom messages rs h.recv h.delta h.w h.d h.target j
    work pass1 pass2 word gate1 gate2 geometry nc depth np nd sz all uniq full nr dr hj doomed
    (fun s => (P s).responses) (fun s => (P s).diff) (fun s => (P s).constant)
    (fun s => (P s).square)

/-- A fold that the prover does not win leaves the next fold doomed. -/
theorem linkStep (M V lanes : Nat) (size : M = 6384*V) (code deep rs : List K)
    (h : Hist K (2*M) (2*V)) (j : Nat) (m : Reply K) (t : Tape U K)
    (lose : wins (2*M) (2*V) lanes code deep rs h j m t = false) :
    HDoomed M V code rs (nextHist M V lanes deep h m t) (j+1) := by
  classical
  apply nextDoomed M V size lanes code deep rs h.recv h.delta h.w h.d h.target j t.1
    m.responses m.diff m.constant m.square t.2.1.2 t.2.2.2
  unfold wins pass3B at lose
  exact of_decide_eq_false lose
end Model

section Level
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (code dom rs deep0 deep1 deep2 deep3 : List K)
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (h0 : Hist K (2*(2*(2*6384))) (2*(2*(2*1))))
  (P0 : List K → Reply K) (P1 : Tape U K → List K → Reply K)
  (P2 : Tape U K → Tape U K → List K → Reply K)
  (P3 : Tape U K → Tape U K → Tape U K → List K → Reply K)

/-- The history of the second fold, from the first fold's tape. -/
def hist1 (t0 : Tape U K) : Hist K (2*(2*6384)) (2*(2*1)) :=
  nextHist (2*(2*6384)) (2*(2*1)) 8 deep0 h0 (P0 t0.1) t0

def hist2 (t0 t1 : Tape U K) : Hist K (2*6384) (2*1) :=
  nextHist (2*6384) (2*1) 1 deep1 (hist1 deep0 h0 P0 t0) (P1 t0 t1.1) t1

def hist3 (t0 t1 t2 : Tape U K) : Hist K 6384 1 :=
  nextHist 6384 1 1 deep2 (hist2 deep0 deep1 h0 P0 P1 t0 t1) (P2 t0 t1 t2.1) t2

noncomputable def win0 (t0 : Tape U K) : Bool :=
  wins (2*(2*(2*6384))) (2*(2*(2*1))) 8 code deep0 rs h0 0 (P0 t0.1) t0

noncomputable def win1 (t0 t1 : Tape U K) : Bool :=
  wins (2*(2*6384)) (2*(2*1)) 1 code deep1 rs (hist1 deep0 h0 P0 t0) 1 (P1 t0 t1.1) t1

noncomputable def win2 (t0 t1 t2 : Tape U K) : Bool :=
  wins (2*6384) (2*1) 1 code deep2 rs (hist2 deep0 deep1 h0 P0 P1 t0 t1) 2 (P2 t0 t1 t2.1) t2

/-- After the last fold's weights some message of one lane passes the last
batched equation and agrees with the word folded four times on
`a + 4 * 64` rows. -/
noncomputable def win3 (t0 t1 t2 t3 : Tape U K) : Bool :=
  wins 6384 1 1 code deep3 rs (hist3 deep0 deep1 deep2 h0 P0 P1 P2 t0 t1 t2) 3
    (P3 t0 t1 t2 t3.1) t3

/-- All eight work checks of the level pass and the last state is not
doomed. -/
noncomputable def levelWin (t : Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  passes pass1 pass2 t.1 && passes pass1 pass2 t.2.1 && passes pass1 pass2 t.2.2.1 &&
    passes pass1 pass2 t.2.2.2 &&
    win3 code rs deep0 deep1 deep2 deep3 h0 P0 P1 P2 P3 t.1 t.2.1 t.2.2.1 t.2.2.2

def levelTapes : List (Tape U K × Tape U K × Tape U K × Tape U K) :=
  pairs (foldTapes work dom) (pairs (foldTapes work dom)
    (pairs (foldTapes work dom) (foldTapes work dom)))

/-- The four folds of the first level against an adaptive prover.

A tape is the verifier's twelve messages: for each fold six DEEP points,
a work word with the fold challenge, and a work word with seven batch
weights. The prover's reply in a fold is any function of that fold's DEEP
points and of the whole tapes of the folds before it (`P0` to `P3`). The
history of each later fold is the one `nextDoomed` derives from the fold
before it (`hist1` to `hist3`).

If the state before the first fold is doomed at agreement `a`, the tapes
on which all eight work checks pass and the state after the last fold's
weights is not doomed are at most four times `2^-250 + 1/q + 1/q` of all
tapes, one term for each fold. -/
theorem levelRounds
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
    (doomed : HDoomed (2*(2*(2*6384))) (2*(2*(2*1))) code rs h0 0) :
    2^250 * q * q * ((levelTapes dom work).filter
      (levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2 h0 P0 P1 P2 P3)).length ≤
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
  let w0 : Tape U K → Bool := win0 code rs deep0 h0 P0
  let w1 : Tape U K → Tape U K → Bool := win1 code rs deep0 deep1 h0 P0 P1
  let w2 : Tape U K → Tape U K → Tape U K → Bool := win2 code rs deep0 deep1 deep2 h0 P0 P1 P2
  let w3 : Tape U K → Tape U K → Tape U K → Tape U K → Bool := win3 code rs deep0 deep1 deep2 deep3 h0 P0 P1 P2 P3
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
      (linkStep (2*(2*6384)) (2*(2*1)) 8 (by decide) code deep0 rs h0 0 (P0 t0.1) t0 lose)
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
      (linkStep (2*6384) (2*1) 1 (by decide) code deep1 rs _ 1 (P1 t0 t1.1) t1 lose)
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
    exact foldStep _ _ 1 code deep3 dom rs msgs3 work pass1 pass2 word gate1 gate2 g3 nc depth
      np3 nd sz all uniq3 full3 nr dr _ 3 (by decide)
      (linkStep 6384 1 1 (by decide) code deep2 rs _ 2 (P2 t0 t1 t2.1) t2 lose)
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

omit [Field K] [IsCharP K 2] in
theorem anyUnion (ds gs : List (List K)) (c : List K → List K → Bool) :
    sumN gs (fun g => bit (ds.any (fun d => c d g))) ≤
      sumN ds (fun d => sumN gs (fun g => bit (c d g))) := by
  rw [swapN]
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    apply Nat.add_le_add _ ih
    change bit (ds.any (fun d => c d g)) ≤ sumN ds _
    clear ih
    induction ds with
    | nil => exact Nat.le_refl _
    | cons d ds ih =>
      change _ ≤ bit (c d g) + sumN ds _
      cases e : c d g <;> simp [bit,e] at * <;> omega

/-- `batchAll` for the three weights of the opening's first batch. -/
theorem batchAll3 (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (ds : List (List K)) (cap : ds.length ≤ L)
    (bad : ∀ d ∈ ds, d.length = 3 ∧ ∃ x ∈ d, x ≠ 0) :
    q * sumN (tuples dom 3) (fun g => bit (ds.any (fun d => cancels d g))) ≤ 2^13*q^3 := by
  have each : ∀ d ∈ ds, sumN (tuples dom 3) (fun g => bit (cancels d g)) ≤ q^2 := by
    intro d hd
    obtain ⟨len,nz⟩ := bad d hd
    have b := batchCount dom nd sz d nz
    rw [len] at b
    exact b
  have tot := Nat.le_trans (anyUnion ds (tuples dom 3) cancels) (capN ds _ _ each)
  exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_trans tot
    (Nat.mul_le_mul_right _ cap))) (by decide)

/-- `batchBudget` for three equations. -/
theorem batchBudget3 (is : List I) (es : List (Equation I K)) (len : es.length = 3)
    (cs : List (I → K)) (cap : cs.length ≤ L)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) :
    q * sumN (tuples dom 3) (fun gs => bit (batchBad is es cs gs)) ≤ 2^13*q^3 := by
  classical
  unfold batchBad
  apply batchAll3 dom nd sz
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) cap
  intro d hd
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  have h := (List.mem_filter.mp hu).2
  unfold faulty at h
  obtain ⟨e,he,nz⟩ := _root_.of_decide_eq_true h
  exact ⟨by rw [List.length_map,len],_,List.mem_map.mpr ⟨e,he,rfl⟩,nz⟩

variable (N W : Nat) (code dom rs : List K) (rows : K → Fin W → K)
  (messages : List (Fin N → K)) (es : List (Equation (Fin N) K))

/-- The rows on which a message agrees with the committed rows as they
stand, before any fold. -/
noncomputable def agree0 (u : Fin N → K) : Nat :=
  agree N W code rs rows (fun _ _ => 0) 0 u

/-- The messages within the level's agreement of the committed rows. Fixed
by the rows alone. -/
noncomputable def initList : List (Fin N → K) :=
  messages.filter (fun u => decide (a ≤ agree0 N W code rs rows u))

/-- State before the opening's first batch: no message within the
agreement satisfies every one of the equations `es` (the statement's
weights with its target, and each binding row with its claimed value). -/
def InitDoomed : Prop :=
  ¬ ∃ u : Fin N → K, (∀ e ∈ es, dot u e.1 (List.finRange N) = e.2) ∧
    a ≤ agree0 N W code rs rows u

/-- Some message within the agreement satisfies the one batched equation. -/
def InitPass (gs : List K) : Prop :=
  ∃ u : Fin N → K, dot u (combine es gs).1 (List.finRange N) = (combine es gs).2 ∧
    a ≤ agree0 N W code rs rows u

open Classical in
noncomputable def initPassB (gs : List K) : Bool := decide (InitPass N W code rs rows es gs)

/-- The list of the committed rows is short, for any number of lanes. -/
theorem initCap (size : N = 6384*W) (pos : 0 < W)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nd : dom.Nodup) (sz : dom.length = q)
    (uniq : messages.Nodup) (nr : rs.length = n) (dr : rs.Nodup) :
    (initList N W code rs rows messages).length ≤ L := by
  apply laneList _ rs nr dr (fun u r => hitRow N W code rows (fun _ _ => 0) 0 u r)
    (uniq.filter _)
  · intro c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2
  · intro c _ d _ ne
    obtain ⟨p,dg,nz,zero⟩ := laneWitness N W size pos code nc depth dom nd sz
      (fun r => lin (rows r) (fun _ => 0) 0) c d ne
    exact ⟨p,dg,nz,fun r _ hc hd => zero r ((eqSame _ _).mp hc) ((eqSame _ _).mp hd)⟩

/-- The opening's first batch with its work check. A tape is a work word
and three weights. `pass` accepts at most `2^51` of the `2^64` words,
which is 13 bits of work. From a doomed state, the pairs whose word passes
and whose weights let a message through the batched equation are at most
a `1/q` part. -/
theorem initGate (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^51)
    (size : N = 6384*W) (pos : 0 < W)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nd : dom.Nodup) (sz : dom.length = q)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (len : es.length = 3) (doomed : InitDoomed N W code rs rows es) :
    q * ((pairs work (tuples dom 3)).filter (fun p => pass p.1 &&
      initPassB N W code rs rows es p.2)).length ≤ (pairs work (tuples dom 3)).length := by
  classical
  have cap := initCap N W code dom rs rows messages size pos nc depth nd sz uniq nr dr
  have budget := batchBudget3 (List.finRange N) es len
    (initList N W code rs rows messages) cap dom nd sz
  rw [countFilter] at budget
  have sub : ((tuples dom 3).filter (initPassB N W code rs rows es)).length ≤
      ((tuples dom 3).filter (batchBad (List.finRange N) es
        (initList N W code rs rows messages))).length := by
    apply filterLe
    intro gs _ hp
    apply Classical.byContradiction
    intro nb
    have good : batchBad (List.finRange N) es (initList N W code rs rows messages) gs = false := by
      cases h : batchBad (List.finRange N) es (initList N W code rs rows messages) gs
      · rfl
      · exact absurd h nb
    have pass : InitPass N W code rs rows es gs := by
      unfold initPassB at hp
      exact of_decide_eq_true hp
    obtain ⟨u,eq,ag⟩ := pass
    apply doomed
    refine ⟨u,?_,ag⟩
    exact unbatch (List.finRange N) es (initList N W code rs rows messages) gs good u
      (List.mem_filter.mpr ⟨full u,_root_.decide_eq_true ag⟩) eq
  have exceptions : q * ((tuples dom 3).filter (initPassB N W code rs rows es)).length ≤
      2^13*q^3 := Nat.le_trans (Nat.mul_le_mul_left q sub) budget
  rw [gateCount,pairSize,word,tupleSize,sz,Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul gate exceptions) (by decide)
end Initial

section InitialLink
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (M V : Nat) (code rs : List K) (rows : K → Fin (2*V) → K)
  (es : List (Equation (Fin (2*M)) K))

/-- The history of the first fold: the committed rows split into even
lanes and what the odd lanes add, and the batched weights and claim. -/
def initHist (gs : List K) : Hist K M V :=
  { recv := nextRecv rows (fun _ _ => 0) 0
    delta := nextDelta rows (fun _ _ => 0) 0
    w := evens M (combine es gs).1
    d := fun p => odds M (combine es gs).1 p - evens M (combine es gs).1 p
    target := (combine es gs).2 }

/-- Weights that let no message through the batched equation leave the
first fold doomed at agreement `a`. -/
theorem initLink (size : M = 6384*V) (gs : List K)
    (lose : initPassB (2*M) (2*V) code rs rows es gs = false) :
    HDoomed M V code rs (initHist M V rows es gs) 0 := by
  classical
  have none : ¬ InitPass (2*M) (2*V) code rs rows es gs := by
    unfold initPassB at lose
    exact of_decide_eq_false lose
  have link := foldLink M V size code rs rows (fun _ _ => 0) 0
    (combine es gs).1 (combine es gs).2 a none
  unfold HDoomed Doomed0
  rw [Nat.zero_mul,Nat.add_zero]
  exact link
end InitialLink

section Opening
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (code dom rs deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)
  (es : List (Equation (Fin (2*(2*(2*(2*6384))))) K))
  (P0 : U × List K → List K → Reply K) (P1 : U × List K → Tape U K → List K → Reply K)
  (P2 : U × List K → Tape U K → Tape U K → List K → Reply K)
  (P3 : U × List K → Tape U K → Tape U K → Tape U K → List K → Reply K)

/-- The first batch's work check passes, and so does the level that
follows it. -/
noncomputable def openingWin
    (t : (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  pass2 t.1.1 && levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2
    (initHist (2*(2*(2*6384))) (2*(2*(2*1))) rows es t.1.2)
    (P0 t.1) (P1 t.1) (P2 t.1) (P3 t.1) t.2

/-- The first level of the opening from the committed rows: the batch of
the statement with its binding rows, then the four folds.

A tape is a work word with three batch weights, then the twelve messages
of `levelRounds`. The prover's replies are any functions of everything
before them. If no message within agreement `a` of the committed sixteen
lanes satisfies the statement's equation and both binding equations, the
tapes on which all nine work checks pass and the state after the last
fold's weights is not doomed are at most `1/q` for the batch plus four
times `2^-250 + 1/q + 1/q` for the folds. -/
theorem openingLevel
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
    (doomed : InitDoomed (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es) :
    let tapes := pairs (pairs work (tuples dom 3)) (levelTapes dom work)
    2^250 * q * q * (tapes.filter
      (openingWin code rs deep0 deep1 deep2 deep3 pass1 pass2 rows es P0 P1 P2 P3)).length ≤
      (2^250 * q +
       ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
        (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q))) * tapes.length := by
  intro tapes
  let G : List (U × List K) := pairs work (tuples dom 3)
  let D := 2^250 * q * q
  let N4 := (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
    (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q)
  let ip : List K → Bool := initPassB (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows es
  let lw : U × List K → Tape U K × Tape U K × Tape U K × Tape U K → Bool := fun g =>
    levelWin code rs deep0 deep1 deep2 deep3 pass1 pass2
      (initHist (2*(2*(2*6384))) (2*(2*(2*1))) rows es g.2) (P0 g) (P1 g) (P2 g) (P3 g)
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
    exact levelRounds code dom rs deep0 deep1 deep2 deep3 msgs0 msgs1 msgs2 msgs3 work pass1 pass2
      _ (P0 g) (P1 g) (P2 g) (P3 g) word gate1 gate2 nc depth len0 len1 len2 len3 np0 np1 np2
      np3 nd sz all uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr
      (initLink (2*(2*(2*6384))) (2*(2*(2*1))) code rs rows es (by decide) g.2 lose)
  have m := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add] at m
  change D * _ ≤ (2^250 * q + N4) * _
  rw [Nat.add_mul]
  omega
end Opening

section Work
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (N W lanes : Nat) (code deep dom : List K) (messages : List (Fin N → K))
  (rs : List K) (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K) (j : Nat)

/-- A statement about this model, not a recommendation for the protocol.

The fold challenge with 13 bits of work: `pass` accepts at most `2^51` of
the `2^64` words. From a state that is doomed after the DEEP points, the
pairs whose word passes and whose challenge is lucky are at most a `1/q`
part of the tapes. Only the count of lucky challenges, at most 7175, is
used; the `2 L` that the policy's work bits also cover is not. -/
theorem foldGate13 (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : Doomed1 N W lanes code deep dom messages rs recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K) :
    q * ((pairs work dom).filter (fun p => pass p.1 &&
      luckyB N W lanes code deep rs recv delta w d target j s
        responses diff constant square p.2)).length ≤ (pairs work dom).length := by
  have count := luckyCount N W lanes code deep dom messages rs recv delta w d target j
    geometry nd all full nr hj s hs state responses diff constant square
  rw [gateCount,pairSize,word,sz]
  exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.mul_le_mul gate count)) (by decide)

/-- The numbers behind `foldGate13` and the policy's 15 bits. The lucky
challenges fit 13 bits and not 12. With the `2 L` allowance they fit 15
bits and not 14. -/
theorem workBits :
    7175 ≤ 2^13 ∧ ¬ (7175 ≤ 2^12) ∧ 7175 + 2*L ≤ 2^15 ∧ ¬ (7175 + 2*L ≤ 2^14) ∧
    2^51 * 7175 ≤ 2^64 := by decide

end Work

section Zero
variable {K T : Type}
/-- The first fold rejects the challenge zero. Tapes with that challenge
are lost to the prover, so dropping them from an event only lowers its
count: every bound here holds with the rejection. -/
theorem zeroRejected {T : Type} (tapes : List T) (event : T → Bool) (x : T → K)
    (isZero : K → Bool) :
    (tapes.filter (fun t => event t && !isZero (x t))).length ≤ (tapes.filter event).length := by
  apply filterLe
  intro t _ h
  rw [Bool.and_eq_true] at h
  exact h.1
end Zero

#print axioms foldStep
#print axioms linkStep
#print axioms levelRounds
#print axioms batchBudget3
#print axioms initCap
#print axioms initGate
#print axioms initLink
#print axioms openingLevel
#print axioms foldGate13
#print axioms workBits
#print axioms zeroRejected
end Fold15Chain
