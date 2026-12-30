/-
Fold15Rounds • Lean 4.24.0 • Std only • imports Fold15
Check with Fold15.olean on LEAN_PATH:
  lean -DwarningAsError=true Fold15Rounds.lean

One first-level fold of the 5x5 fixture as three verifier messages, each
with its own state and its own tape space. Fix a pre-DEEP history: the
received rows `recv delta`, the weights `w d`, the inherited `target`.

State before fold j    Doomed0   no endpoint pair has the inherited dot
                                 product and agreement a + 64 j
Message 1: six DEEP points s
State                  Doomed1   Doomed0, and s separates the lists
Prover: responses, round polynomial (any functions of s)
Message 2: work word, challenge x
State                  Doomed2   Doomed1, and no message passes the seven
                                 unbatched equations at x with agreement
                                 a + 64 (j + 1)
Message 3: work word, seven weights gs
State                  Doomed3   no message passes the batched equation
                                 at gs with agreement a + 64 (j + 1)

Proved here
* deepStep      message 1: bad blocks are at most 2^-250 of the blocks.
* luckyCount    message 2: from Doomed1, at most 7175 challenges of the
                whole field are lucky, for any responses and polynomial.
* foldGate      message 2 with 15 bits of work: at most 1/q of the tapes.
* batchCount3, cleanWeights, luckyPasses
                message 3: weights in error at x are at most 2^13/q of
                the tuples; unlucky x and clean weights give Doomed3; a
                lucky x passes at every weight tuple.
* batchGate     message 3 with 13 bits of work: at most 1/q of the tapes.
* foldRounds, foldRoundsSum
                all three: from Doomed0, the tapes with both work checks
                passed and Doomed3 false are at most
                2^-250 + 1/q + 1/q of the tapes.
* foldLink, nextDoomed
                Doomed3 of a fold with 2 M coefficients in 2 V lanes is
                Doomed0 of the next fold with M coefficients in V lanes,
                at the same threshold a + 64 (j + 1).

Modelling choices, to check against the Rust
* A work word and its challenge are two coordinates of one uniform tape,
  as in the base file's fresh15. The prover's messages of a fold depend
  on the DEEP block only; everything before the block is fixed.
* nextDoomed pairs coefficient 2 p with 2 p + 1 and lane 2 l with
  2 l + 1, which is what the base file's laneVec (coefficient i W + l of
  lane l) makes of halving. The next fold's weights are the even places
  of the batched weights and what the odd places add. Whether the Rust
  fold pairs lanes and coefficients this way is part of the Rust-to-model
  correspondence and is not shown here.
* nextDoomed covers the folds whose output still has an even number of
  lanes (8, 4 and 2 in geometry5). After the fold with one lane comes the
  tree switch.

Outside this file
* Chaining the four folds over adaptive histories. The base file's
  `trials` and `chain` are the tools; they are not instantiated here.
* The tree switch and the first-tree query check at a + 256.
* That a Merkle root fixes the received rows, and that the transcript
  hash gives fresh uniform tapes (the random-oracle modelling).
* The key's size: the constants are the base file's (the issue's fixture).
-/
import Fold15
namespace Fold15Rounds
open Fold15 Adaptive AgreementLoss

section Counting
variable {A B : Type}

theorem filterLe (xs : List A) (p r : A → Bool)
    (h : ∀ x ∈ xs, p x = true → r x = true) :
    (xs.filter p).length ≤ (xs.filter r).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hr : r x <;> simp [hp,hr] at hx ⊢ <;> omega

theorem filterOr3 (xs : List A) (p p1 p2 p3 : A → Bool)
    (h : ∀ x ∈ xs, p x = true → p1 x = true ∨ p2 x = true ∨ p3 x = true) :
    (xs.filter p).length ≤
      (xs.filter p1).length + (xs.filter p2).length + (xs.filter p3).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases h1 : p1 x <;> cases h2 : p2 x <;> cases h3 : p3 x <;>
      simp [hp,h1,h2,h3] at hx ⊢ <;> omega

theorem pairFilter (xs : List A) (ys : List B) (p : A × B → Bool) :
    ((pairs xs ys).filter p).length =
      sumN xs (fun x => (ys.filter (fun y => p (x,y))).length) := by
  induction xs with
  | nil => simp [pairs,sumN]
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_map,
      List.length_map]
    simp [sumN,Function.comp_def]

/-- A bound that holds in every fibre holds for the product. -/
theorem pairCap (xs : List A) (ys : List B) (p : A × B → Bool) (c : Nat)
    (h : ∀ x ∈ xs, c * (ys.filter (fun y => p (x,y))).length ≤ ys.length) :
    c * ((pairs xs ys).filter p).length ≤ (pairs xs ys).length := by
  rw [pairFilter,pairSize]
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    have t := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [sumN,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      Nat.mul_add] at *
    omega

/-- A bound on the first coordinate alone holds for the product. -/
theorem pairCapLeft (xs : List A) (ys : List B) (b : A → Bool) (c : Nat)
    (h : c * (xs.filter b).length ≤ xs.length) :
    c * ((pairs xs ys).filter (fun t => b t.1)).length ≤ (pairs xs ys).length := by
  have e : ((pairs xs ys).filter (fun t => b t.1)).length =
      (xs.filter b).length * ys.length := by
    have g := gateCount xs ys b (fun _ => true)
    have t : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [Bool.and_true] at g
    rw [g,t]
  rw [e,pairSize,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

/-- Three verifier messages in a row. `bad1` is an error at the first,
`bad2` at the second given the first, `bad3` at the third given both.
Each has its own tape space and its own bound, which holds whatever the
earlier tapes were. An event that needs one of the three errors has at
most the three counts, each a fraction of the whole tape space. -/
theorem threeRounds {S P1 P2 : Type} (ss : List S) (p1s : List P1) (p2s : List P2)
    (c1 c2 c3 : Nat) (bad1 : S → Bool) (bad2 : S → P1 → Bool) (bad3 : S → P1 → P2 → Bool)
    (e : S × P1 × P2 → Bool)
    (cover : ∀ s p1 p2, e (s,p1,p2) = true →
      bad1 s = true ∨ bad2 s p1 = true ∨ bad3 s p1 p2 = true)
    (h1 : c1 * (ss.filter bad1).length ≤ ss.length)
    (h2 : ∀ s ∈ ss, c2 * (p1s.filter (bad2 s)).length ≤ p1s.length)
    (h3 : ∀ s ∈ ss, ∀ p1 ∈ p1s, c3 * (p2s.filter (bad3 s p1)).length ≤ p2s.length) :
    let tapes := pairs ss (pairs p1s p2s)
    ∃ e1 e2 e3 : Nat, (tapes.filter e).length ≤ e1 + e2 + e3 ∧
      c1 * e1 ≤ tapes.length ∧ c2 * e2 ≤ tapes.length ∧ c3 * e3 ≤ tapes.length := by
  intro tapes
  refine ⟨(tapes.filter (fun t => bad1 t.1)).length,
    (tapes.filter (fun t => bad2 t.1 t.2.1)).length,
    (tapes.filter (fun t => bad3 t.1 t.2.1 t.2.2)).length,?_,?_,?_,?_⟩
  · exact filterOr3 tapes e _ _ _ (fun t _ ht => cover t.1 t.2.1 t.2.2 ht)
  · exact pairCapLeft ss _ bad1 c1 h1
  · apply pairCap ss _ _ c2
    intro s hs
    exact pairCapLeft p1s p2s (bad2 s) c2 (h2 s hs)
  · apply pairCap ss _ _ c3
    intro s hs
    apply pairCap p1s p2s _ c3
    intro p1 hp
    exact h3 s hs p1 hp

/-- The three counts of `threeRounds` as one inequality. -/
theorem threeSum (c1 c2 c3 e1 e2 e3 t bad : Nat) (le : bad ≤ e1 + e2 + e3)
    (h1 : c1 * e1 ≤ t) (h2 : c2 * e2 ≤ t) (h3 : c3 * e3 ≤ t) :
    c1 * c2 * c3 * bad ≤ (c2 * c3 + c1 * c3 + c1 * c2) * t := by
  have a1 : c1 * c2 * c3 * e1 ≤ c2 * c3 * t := by
    have := Nat.mul_le_mul_left (c2 * c3) h1
    have r : c1 * c2 * c3 * e1 = c2 * c3 * (c1 * e1) := by ac_rfl
    omega
  have a2 : c1 * c2 * c3 * e2 ≤ c1 * c3 * t := by
    have := Nat.mul_le_mul_left (c1 * c3) h2
    have r : c1 * c2 * c3 * e2 = c1 * c3 * (c2 * e2) := by ac_rfl
    omega
  have a3 : c1 * c2 * c3 * e3 ≤ c1 * c2 * t := by
    have := Nat.mul_le_mul_left (c1 * c2) h3
    have r : c1 * c2 * c3 * e3 = c1 * c2 * (c3 * e3) := by ac_rfl
    omega
  have m := Nat.mul_le_mul_left (c1 * c2 * c3) le
  rw [Nat.mul_add,Nat.mul_add] at m
  rw [Nat.add_mul,Nat.add_mul]
  omega
end Counting

section Fold
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N W lanes : Nat) (code deep dom : List K) (messages : List (Fin N → K))
  (rs : List K) (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K) (j : Nat)

/-- Row `r` of the encoding of `u` is the received row folded at `x`. -/
noncomputable def hitRow (x : K) (u : Fin N → K) (r : K) : Bool :=
  nearRow N W code (fun x r => lin (recv r) (delta r) x) x u r

/-- The rows on which `u` agrees with the received word folded at `x`. -/
noncomputable def agree (x : K) (u : Fin N → K) : Nat :=
  sumN rs (fun r => bit (hitRow N W code recv delta x u r))

/-- The messages within the level's first agreement of the word folded at
`x`. Fixed by the received word alone, before any sample of the fold. -/
noncomputable def nearList (x : K) : List (Fin N → K) :=
  messages.filter (fun u => decide (a ≤ agree N W code rs recv delta x u))

/-- State before fold `j`: no pair of endpoint messages has the inherited
dot product and agrees with both received endpoints on `a + 64 j` rows. -/
def Doomed0 : Prop :=
  ¬ ∃ f : K → Fin N → K,
    (dot (f 0) (lin w d 0) (List.finRange N) + dot (f 1) (lin w d 1) (List.finRange N) = target) ∧
    a+j*64 ≤ sumN rs (fun r => bit
      (hitRow N W code recv delta 0 (f 0) r && hitRow N W code recv delta 1 (f 1) r))

/-- The six DEEP points fail to separate some triple of the lists. -/
noncomputable def deepBad (s : List K) : Bool :=
  badDraw (List.finRange N) (scalar N deep lanes) dom
    (nearList N W code messages rs recv delta) s

/-- State after the DEEP points: doomed before, and the points separate. -/
def Doomed1 (s : List K) : Prop :=
  Doomed0 N W code rs recv delta w d target j ∧
    deepBad N W lanes code deep dom messages rs recv delta s = false

/-- The DEEP row of point `i` of a block, for a block of any length. -/
def pts (s : List K) (i : Fin 6) : Fin N → K := scalar N deep lanes (s.getD i.val 0)

omit [IsCharP K 2] in
theorem ptsEq (s : List K) (len : s.length = 6) :
    pts N lanes deep s = samples (scalar N deep lanes) s len := by
  funext i
  unfold pts samples
  congr 1
  have h : i.val < s.length := by omega
  simp [List.getD, List.getElem?_eq_getElem h]

/-- The seven equations of the fold at `x`: the round polynomial's claim
and the six DEEP responses. The prover fixes `responses diff constant
square` after the points `s` and before `x`. -/
def eqsAt (s : List K) (responses diff : Fin 6 → K) (constant square x : K) :
    List (Equation (Fin N) K) :=
  equations w d target constant square x (pts N lanes deep s) responses diff

/-- Some message passes all seven unbatched equations at `x` and agrees
with the word folded at `x` on `a + 64 (j + 1)` rows. -/
def Lucky (s : List K) (responses diff : Fin 6 → K) (constant square x : K) : Prop :=
  ∃ u : Fin N → K,
    (∀ e ∈ eqsAt N lanes deep w d target s responses diff constant square x,
      dot u e.1 (List.finRange N) = e.2) ∧
    a+(j+1)*64 ≤ agree N W code rs recv delta x u

/-- State after the fold challenge `x`: doomed after the points, and no
message passes the unbatched equations with the raised agreement. -/
def Doomed2 (s : List K) (responses diff : Fin 6 → K) (constant square x : K) : Prop :=
  Doomed1 N W lanes code deep dom messages rs recv delta w d target j s ∧
    ¬ Lucky N W lanes code deep rs recv delta w d target j s responses diff constant square x

/-- Some message passes the one batched equation at the weights `gs` and
agrees with the word folded at `x` on `a + 64 (j + 1)` rows. -/
def Pass3 (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (gs : List K) : Prop :=
  ∃ u : Fin N → K,
    dot u (combine (eqsAt N lanes deep w d target s responses diff constant square x) gs).1
      (List.finRange N) =
      (combine (eqsAt N lanes deep w d target s responses diff constant square x) gs).2 ∧
    a+(j+1)*64 ≤ agree N W code rs recv delta x u

/-- State after the batch weights: no message passes the batched
equation with the raised agreement. -/
def Doomed3 (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (gs : List K) : Prop :=
  ¬ Pass3 N W lanes code deep rs recv delta w d target j s responses diff constant square x gs

/-- The weights `gs` cancel the residuals of a message of the list at `x`
that fails an unbatched equation. -/
noncomputable def batchErr (s : List K) (responses diff : Fin 6 → K)
    (constant square x : K) (gs : List K) : Bool :=
  batchBad (List.finRange N)
    (eqsAt N lanes deep w d target s responses diff constant square x)
    (nearList N W code messages rs recv delta x) gs

/-- First message. The lists are short and few blocks of six points fail
to separate them. No premise on the state: the bound holds for every
received word. -/
theorem deepStep
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (nr : rs.length = n) (dr : rs.Nodup) :
    (∀ x, (nearList N W code messages rs recv delta x).length ≤ L) ∧
    2^250 * ((tuples dom 6).filter
      (deepBad N W lanes code deep dom messages rs recv delta)).length ≤
      (tuples dom 6).length := by
  have near : ∀ x, ∀ u ∈ nearList N W code messages rs recv delta x,
      a ≤ sumN rs (fun r => bit (nearRow N W code (fun x r => lin (recv r) (delta r) x) x u r)) :=
    fun _ _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
  have sep := scalarSeparation N W lanes code deep geometry nc depth np dom nd sz all
    (nearList N W code messages rs recv delta)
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
theorem luckyBound
    (geometry : geometry5 N W lanes deep.length)
    (all : ∀ x, x ∈ dom) (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : Doomed1 N W lanes code deep dom messages rs recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K)
    (xs : List K) (nodup : xs.Nodup)
    (lucky : ∀ z ∈ xs,
      Lucky N W lanes code deep rs recv delta w d target j s responses diff constant square z) :
    xs.length ≤ 7175 := by
  classical
  have _ := geometry
  obtain ⟨doomed,good⟩ := state
  have len := tupleLen _ _ _ hs
  let is := List.finRange N
  let cs := nearList N W code messages rs recv delta
  let cand : K → Fin N → K := fun z =>
    if h : Lucky N W lanes code deep rs recv delta w d target j s responses diff constant square z
    then Classical.choose h else fun _ => 0
  have spec (z : K) (hz : z ∈ xs) :
      (∀ e ∈ eqsAt N lanes deep w d target s responses diff constant square z,
        dot (cand z) e.1 is = e.2) ∧
      a+(j+1)*64 ≤ agree N W code rs recv delta z (cand z) := by
    have h := lucky z hz
    simp only [cand,dif_pos h]
    exact Classical.choose_spec h
  have ok (z : K) (hz : z ∈ xs) : cand z ∈ cs z := by
    apply List.mem_filter.mpr
    exact ⟨full _,decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) (spec z hz).2)⟩
  have r := linearFold is rs nr (fun r u => encoded N W code u r) (encodedLinear N W code)
    recv delta (samples (scalar N deep lanes) s len) responses diff w d constant target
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
    (fun z hz => (spec z hz).2)
  exact r.resolve_right doomed

open Classical in
/-- `Lucky` as a test on challenges. -/
noncomputable def luckyB (s : List K) (responses diff : Fin 6 → K) (constant square x : K) :
    Bool :=
  decide (Lucky N W lanes code deep rs recv delta w d target j s responses diff constant square x)

/-- Second message, as a count over the whole field: at most 7175
challenges are lucky. -/
theorem luckyCount
    (geometry : geometry5 N W lanes deep.length)
    (nd : dom.Nodup) (all : ∀ x, x ∈ dom) (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : Doomed1 N W lanes code deep dom messages rs recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K) :
    (dom.filter (luckyB N W lanes code deep rs recv delta w d target j s
      responses diff constant square)).length ≤ 7175 := by
  apply luckyBound N W lanes code deep dom messages rs recv delta w d target j geometry all
    full nr hj s hs state responses diff constant square _ (nd.filter _)
  intro z hz
  have h := (List.mem_filter.mp hz).2
  unfold luckyB at h
  simpa using h

/-- Second message with its work check. A tape is a work word and a
challenge. `pass` accepts at most `2^49` of the `2^64` words, which is 15
bits of work. The pairs whose word passes and whose challenge is lucky
are at most a `1/q` part of the tapes.

`fresh15` allows `7175 + 2 L` exceptional challenges. Only the 7175 are
used here. The `2 L` is the allowance the policy's formula adds for the
list, which this argument does not need and the base file keeps. -/
theorem foldGate {U : Type} (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^49)
    (geometry : geometry5 N W lanes deep.length)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (full : ∀ u, u ∈ messages) (nr : rs.length = n)
    (hj : j < 4) (s : List K) (hs : s ∈ tuples dom 6)
    (state : Doomed1 N W lanes code deep dom messages rs recv delta w d target j s)
    (responses diff : Fin 6 → K) (constant square : K) :
    q * ((pairs work dom).filter (fun p => pass p.1 &&
      luckyB N W lanes code deep rs recv delta w d target j s
        responses diff constant square p.2)).length ≤ (pairs work dom).length := by
  apply fresh15 work dom pass _ word gate sz
  exact Nat.le_trans (luckyCount N W lanes code deep dom messages rs recv delta w d target j
    geometry nd all full nr hj s hs state responses diff constant square) (Nat.le_add_right _ _)

/-- Third message: the weights that are in error at `x` are few. The
bound needs no premise on the state. -/
theorem batchCount3
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (nr : rs.length = n) (dr : rs.Nodup)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) :
    q * ((tuples dom 7).filter (batchErr N W lanes code deep messages rs recv delta w d target
      s responses diff constant square x)).length ≤ 2^13*q^7 := by
  have cap := (deepStep N W lanes code deep dom messages rs recv delta geometry nc depth np
    nd sz all uniq nr dr).1 x
  have b := batchBudget (List.finRange N)
    (eqsAt N lanes deep w d target s responses diff constant square x)
    (by simp [eqsAt,equations]) (nearList N W code messages rs recv delta x) cap dom nd sz
  rw [countFilter] at b
  exact b

/-- How the state after the weights relates to the unbatched one. If no
message is lucky at `x` and the weights are not in error at `x`, then no
message passes the batched equation with the raised agreement: a message
that did would be in the list at `x`, and `unbatch` would give it all
seven equations. -/
theorem cleanWeights (full : ∀ u, u ∈ messages)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs : List K)
    (unlucky : ¬ Lucky N W lanes code deep rs recv delta w d target j s
      responses diff constant square x)
    (clean : batchErr N W lanes code deep messages rs recv delta w d target
      s responses diff constant square x gs = false) :
    Doomed3 N W lanes code deep rs recv delta w d target j s responses diff constant square x gs := by
  intro ⟨u,ok,ag⟩
  apply unlucky
  refine ⟨u,?_,ag⟩
  exact unbatch (List.finRange N) _ (nearList N W code messages rs recv delta x) gs clean u
    (List.mem_filter.mpr ⟨full _,decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) ag)⟩) ok

omit [IsCharP K 2] in
theorem innerZero (ds gs : List K) (zero : ∀ x ∈ ds, x = 0) : inner ds gs = 0 := by
  induction ds generalizing gs with
  | nil => cases gs <;> rfl
  | cons x ds ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      have hx := zero x (by simp)
      have t := ih gs (fun y hy => zero y (by simp [hy]))
      simp only [inner,hx,t]
      grind

/-- The other direction, for every weight tuple: a message that passes the
seven equations passes their combination. So the state after the weights
is never better for the prover than the state after `x` allows, and a
lucky `x` stays lucky. -/
theorem luckyPasses
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs : List K)
    (lucky : Lucky N W lanes code deep rs recv delta w d target j s
      responses diff constant square x) :
    Pass3 N W lanes code deep rs recv delta w d target j s responses diff constant square x gs := by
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
/-- `Pass3` as a test on weight tuples. -/
noncomputable def pass3B (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (gs : List K) : Bool :=
  decide (Pass3 N W lanes code deep rs recv delta w d target j s responses diff constant square x gs)

/-- Third message with its work check. A tape is a work word and seven
weights. `pass` accepts at most `2^51` of the `2^64` words, which is 13
bits of work. If no message is lucky at `x`, the pairs whose word passes
and whose weights let a message through are at most a `1/q` part. -/
theorem batchGate {U : Type} (work : List U) (pass : U → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K)
    (unlucky : ¬ Lucky N W lanes code deep rs recv delta w d target j s
      responses diff constant square x) :
    q * ((pairs work (tuples dom 7)).filter (fun p => pass p.1 &&
      pass3B N W lanes code deep rs recv delta w d target j s
        responses diff constant square x p.2)).length ≤ (pairs work (tuples dom 7)).length := by
  apply freshBatch work (tuples dom 7) pass _ word gate (by rw [tupleSize,sz])
  have c := batchCount3 N W lanes code deep dom messages rs recv delta w d target geometry
    nc depth np nd sz all uniq nr dr s responses diff constant square x
  refine Nat.le_trans (Nat.mul_le_mul_left q (filterLe _ _ _ ?_)) c
  intro gs _ hp
  unfold pass3B at hp
  have p : Pass3 N W lanes code deep rs recv delta w d target j s
      responses diff constant square x gs := by simpa using hp
  cases hb : batchErr N W lanes code deep messages rs recv delta w d target
      s responses diff constant square x gs
  · exact absurd p (cleanWeights N W lanes code deep messages rs recv delta w d target j full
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
theorem foldRounds {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (hj : j < 4)
    (doomed : Doomed0 N W code rs recv delta w d target j)
    (responses diff : List K → Fin 6 → K) (constant square : List K → K) :
    let tapes := pairs (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
    let event := fun t : List K × (U × K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        pass3B N W lanes code deep rs recv delta w d target j t.1
          (responses t.1) (diff t.1) (constant t.1) (square t.1) t.2.1.2 t.2.2.2
    ∃ e1 e2 e3 : Nat, (tapes.filter event).length ≤ e1 + e2 + e3 ∧
      2^250 * e1 ≤ tapes.length ∧ q * e2 ≤ tapes.length ∧ q * e3 ≤ tapes.length := by
  intro tapes event
  let bad1 := deepBad N W lanes code deep dom messages rs recv delta
  let lk := fun (s : List K) (x : K) => luckyB N W lanes code deep rs recv delta w d target j s
    (responses s) (diff s) (constant s) (square s) x
  let bad2 := fun (s : List K) (p : U × K) => !bad1 s && (pass1 p.1 && lk s p.2)
  let bad3 := fun (s : List K) (p1 : U × K) (p2 : U × List K) => !lk s p1.2 &&
    (pass2 p2.1 && pass3B N W lanes code deep rs recv delta w d target j s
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
  · exact (deepStep N W lanes code deep dom messages rs recv delta geometry nc depth np
      nd sz all uniq nr dr).2
  · intro s hs
    cases hb : bad1 s
    · have g := foldGate N W lanes code deep dom messages rs recv delta w d target j
        work pass1 word gate1 geometry nd sz all full nr hj s hs ⟨doomed,hb⟩
        (responses s) (diff s) (constant s) (square s)
      have e : (pairs work dom).filter (bad2 s) = (pairs work dom).filter (fun p => pass1 p.1 &&
          luckyB N W lanes code deep rs recv delta w d target j s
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
    · have unlucky : ¬ Lucky N W lanes code deep rs recv delta w d target j s
          (responses s) (diff s) (constant s) (square s) p1.2 := by
        intro h
        have t : lk s p1.2 = true := by simp [lk,luckyB,h]
        rw [hl] at t
        exact Bool.noConfusion t
      have g := batchGate N W lanes code deep dom messages rs recv delta w d target j
        work pass2 word gate2 geometry nc depth np nd sz all uniq full nr dr s
        (responses s) (diff s) (constant s) (square s) p1.2 unlucky
      have e : (pairs work (tuples dom 7)).filter (bad3 s p1) =
          (pairs work (tuples dom 7)).filter (fun p => pass2 p.1 &&
            pass3B N W lanes code deep rs recv delta w d target j s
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

/-- `foldRounds` as one inequality. Dividing by `2^250 q^2` times the
number of tapes, the part of the tapes on which a doomed state before
fold `j` is not doomed after its weights is at most
`2^-250 + 1/q + 1/q`, the three terms in the order of the messages. -/
theorem foldRoundsSum {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq : messages.Nodup) (full : ∀ u, u ∈ messages) (nr : rs.length = n) (dr : rs.Nodup)
    (hj : j < 4)
    (doomed : Doomed0 N W code rs recv delta w d target j)
    (responses diff : List K → Fin 6 → K) (constant square : List K → K) :
    let tapes := pairs (tuples dom 6) (pairs (pairs work dom) (pairs work (tuples dom 7)))
    let event := fun t : List K × (U × K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        pass3B N W lanes code deep rs recv delta w d target j t.1
          (responses t.1) (diff t.1) (constant t.1) (square t.1) t.2.1.2 t.2.2.2
    2^250 * q * q * (tapes.filter event).length ≤
      (q * q + 2^250 * q + 2^250 * q) * tapes.length := by
  intro tapes event
  obtain ⟨e1,e2,e3,le,h1,h2,h3⟩ := foldRounds N W lanes code deep dom messages rs recv delta
    w d target j work pass1 pass2 word gate1 gate2 geometry nc depth np nd sz all uniq full
    nr dr hj doomed responses diff constant square
  exact threeSum (2^250) q q e1 e2 e3 _ _ le h1 h2 h3
end Fold

section Link
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

def natSum (g : Nat → K) : Nat → K
  | 0 => 0
  | m+1 => natSum g m + g m

omit [IsCharP K 2] in
theorem natSumCongr (g h : Nat → K) (m : Nat) (e : ∀ p, p < m → g p = h p) :
    natSum g m = natSum h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [natSum,natSum,ih (fun p hp => e p (by omega)),e m (by omega)]

omit [IsCharP K 2] in
theorem dotMap {A B : Type} (f : A → B) (u v : B → K) (l : List A) :
    dot u v (l.map f) = dot (fun a => u (f a)) (fun a => v (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,dot,ih]

omit [IsCharP K 2] in
theorem dotSnoc {A : Type} (u v : A → K) (l : List A) (x : A) :
    dot u v (l ++ [x]) = dot u v l + u x * v x := by
  induction l with
  | nil => simp only [List.nil_append,dot]; grind
  | cons a l ih => simp only [List.cons_append,dot,ih]; grind

omit [IsCharP K 2] in
theorem dotRange (N : Nat) (u v : Fin N → K) :
    dot u v (List.finRange N) =
      natSum (fun p => if h : p < N then u ⟨p,h⟩ * v ⟨p,h⟩ else 0) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.finRange_succ_last,dotSnoc,dotMap,ih,natSum]
    congr 1
    · apply natSumCongr
      intro p hp
      have h1 : p < N + 1 := by omega
      simp [hp,h1]
    · simp [Fin.last]

omit [IsCharP K 2] in
theorem natSumPairs (g : Nat → K) (m : Nat) :
    natSum g (2*m) = natSum (fun p => g (2*p) + g (2*p+1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 2*(m+1) = (2*m+1)+1 := by omega
    rw [e,natSum,natSum,ih,natSum]
    grind

variable (M V : Nat)

/-- The message of `2 M` coefficients whose even places are `f0` and whose
odd places are `f1`. -/
def merge (f0 f1 : Fin M → K) (p : Fin (2*M)) : K :=
  if p.val % 2 = 0 then f0 ⟨p.val/2, by omega⟩ else f1 ⟨p.val/2, by omega⟩

def evens {A : Type} (v : Fin (2*M) → A) (p : Fin M) : A := v ⟨2*p.val, by omega⟩
def odds {A : Type} (v : Fin (2*M) → A) (p : Fin M) : A := v ⟨2*p.val+1, by omega⟩

omit [IsCharP K 2] in
theorem mergeDot (f0 f1 : Fin M → K) (v : Fin (2*M) → K) :
    dot (merge M f0 f1) v (List.finRange (2*M)) =
      dot f0 (evens M v) (List.finRange M) + dot f1 (odds M v) (List.finRange M) := by
  rw [dotRange,dotRange,dotRange,natSumPairs]
  have add : ∀ (g h : Nat → K) (m : Nat),
      natSum (fun p => g p + h p) m = natSum g m + natSum h m := by
    intro g h m
    induction m with
    | zero => simp only [natSum]; grind
    | succ m ih => simp only [natSum,ih]; grind
  rw [← add]
  apply natSumCongr
  intro p hp
  have h0 : 2*p < 2*M := by omega
  have h1 : 2*p+1 < 2*M := by omega
  have e0 : (2*p) % 2 = 0 := by omega
  have d0 : (2*p)/2 = p := by omega
  have d1 : (2*p+1)/2 = p := by omega
  simp [hp,h0,h1,merge,evens,odds,e0,d0,d1]

omit [IsCharP K 2] in
/-- A lane of the merged message is a lane of one of its halves: lane
`2 l` is lane `l` of the even half, lane `2 l + 1` lane `l` of the odd. -/
theorem mergeLane (size : M = 6384*V) (f0 f1 : Fin M → K) (l : Fin (2*V)) :
    laneVec (2*M) (2*V) (merge M f0 f1) l =
      if l.val % 2 = 0 then laneVec M V f0 ⟨l.val/2, by omega⟩
      else laneVec M V f1 ⟨l.val/2, by omega⟩ := by
  funext i
  have hi := i.isLt
  have hl := l.isLt
  have b1 : i.val*(2*V) + l.val < 2*M := by
    subst size
    have : i.val*(2*V) + 2*V ≤ 6384*(2*V) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have b2 : i.val*V + l.val/2 < M := by
    subst size
    have : i.val*V + V ≤ 6384*V := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have half : (i.val*(2*V) + l.val)/2 = i.val*V + l.val/2 := by
    have : i.val*(2*V) = 2*(i.val*V) := by ac_rfl
    omega
  have par : (i.val*(2*V) + l.val) % 2 = l.val % 2 := by
    have : i.val*(2*V) = 2*(i.val*V) := by ac_rfl
    omega
  by_cases e : l.val % 2 = 0
  · simp only [e,if_true]
    unfold laneVec merge
    simp [b1,b2,par,e,half]
  · simp only [e,if_false]
    unfold laneVec merge
    simp [b1,b2,par,e,half]

/-- The received rows of the next fold: the even lanes of the word folded
at `x`, and what its odd lanes add to them. -/
def nextRecv {V : Nat} (recv delta : K → Fin (2*V) → K) (x : K) (r : K) : Fin V → K :=
  evens V (lin (recv r) (delta r) x)
def nextDelta {V : Nat} (recv delta : K → Fin (2*V) → K) (x : K) (r : K) (l : Fin V) : K :=
  odds V (lin (recv r) (delta r) x) l - evens V (lin (recv r) (delta r) x) l

/-- A row on which both halves agree with the next fold's two endpoints
is a row on which the merged message agrees with the word folded at `x`. -/
theorem mergeHit (size : M = 6384*V) (code : List K) (recv delta : K → Fin (2*V) → K)
    (x r : K) (f0 f1 : Fin M → K)
    (h0 : hitRow M V code (nextRecv recv delta x) (nextDelta recv delta x) 0 f0 r = true)
    (h1 : hitRow M V code (nextRecv recv delta x) (nextDelta recv delta x) 1 f1 r = true) :
    hitRow (2*M) (2*V) code recv delta x (merge M f0 f1) r = true := by
  unfold hitRow nearRow at *
  have a0 := (eqSame _ _).mp h0
  have a1 := (eqSame _ _).mp h1
  apply (eqSame _ _).mpr
  funext l
  have hl := l.isLt
  have back : (⟨2*(l.val/2) + l.val % 2, by omega⟩ : Fin (2*V)) = l := Fin.ext (by simp; omega)
  change dot (laneVec (2*M) (2*V) (merge M f0 f1) l) _ _ = _
  rw [mergeLane M V size]
  by_cases e : l.val % 2 = 0
  · simp only [e,if_true]
    have c := congrFun a0 ⟨l.val/2, by omega⟩
    change dot (laneVec M V f0 ⟨l.val/2, _⟩) _ _ = _ at c
    rw [c]
    have t : (⟨2*(l.val/2), by omega⟩ : Fin (2*V)) = l := Fin.ext (by simp; omega)
    unfold nextRecv nextDelta evens odds lin
    simp only [t]
    grind
  · simp only [e,if_false]
    have c := congrFun a1 ⟨l.val/2, by omega⟩
    change dot (laneVec M V f1 ⟨l.val/2, _⟩) _ _ = _ at c
    rw [c]
    have t : (⟨2*(l.val/2)+1, by omega⟩ : Fin (2*V)) = l := Fin.ext (by simp; omega)
    unfold nextRecv nextDelta evens odds lin
    simp only [t]
    grind

/-- The link between two folds, for any weights, target and threshold. If
no message of `2 M` coefficients has the dot product `t` with `weights`
and the agreement `thr` with the word folded at `x`, then the next fold
starts doomed at `thr`: no pair of endpoint messages of `M` coefficients
has the inherited dot product and agrees with both of the next fold's
received endpoints on `thr` rows. The next fold's weights are the even
places of `weights` and what the odd places add, its received rows the
even lanes of the folded word and what its odd lanes add. -/
theorem foldLink (size : M = 6384*V) (code rs : List K) (recv delta : K → Fin (2*V) → K)
    (x : K) (weights : Fin (2*M) → K) (t : K) (thr : Nat)
    (none : ¬ ∃ u : Fin (2*M) → K, dot u weights (List.finRange (2*M)) = t ∧
      thr ≤ agree (2*M) (2*V) code rs recv delta x u) :
    ¬ ∃ f : K → Fin M → K,
      (dot (f 0) (lin (evens M weights) (fun p => odds M weights p - evens M weights p) 0)
          (List.finRange M) +
        dot (f 1) (lin (evens M weights) (fun p => odds M weights p - evens M weights p) 1)
          (List.finRange M) = t) ∧
      thr ≤ sumN rs (fun r => bit
        (hitRow M V code (nextRecv recv delta x) (nextDelta recv delta x) 0 (f 0) r &&
         hitRow M V code (nextRecv recv delta x) (nextDelta recv delta x) 1 (f 1) r)) := by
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
    unfold agree
    apply leN
    intro r _
    cases h0 : hitRow M V code (nextRecv recv delta x) (nextDelta recv delta x) 0 (f 0) r
    · simp [bit]
    · cases h1 : hitRow M V code (nextRecv recv delta x) (nextDelta recv delta x) 1 (f 1) r
      · simp [bit]
      · rw [mergeHit M V size code recv delta x r (f 0) (f 1) h0 h1]
        exact Nat.le_refl _

/-- The state after the weights of fold `j` is the state before fold
`j + 1`. The next fold's weights and target are those of the batched
equation, split into even and odd places, and its received rows are the
word folded at `x`, split into even and odd lanes. -/
theorem nextDoomed (size : M = 6384*V) (lanes : Nat) (code deep rs : List K)
    (recv delta : K → Fin (2*V) → K) (w d : Fin (2*M) → K) (target : K) (j : Nat)
    (s : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs : List K)
    (state : Doomed3 (2*M) (2*V) lanes code deep rs recv delta w d target j
      s responses diff constant square x gs) :
    let batched := combine (eqsAt (2*M) lanes deep w d target s responses diff constant square x) gs
    Doomed0 M V code rs (nextRecv recv delta x) (nextDelta recv delta x)
      (evens M batched.1) (fun p => odds M batched.1 p - evens M batched.1 p) batched.2 (j+1) := by
  intro batched
  exact foldLink M V size code rs recv delta x batched.1 batched.2 (a+(j+1)*64) state
end Link

#print axioms threeRounds
#print axioms deepStep
#print axioms luckyBound
#print axioms luckyCount
#print axioms foldGate
#print axioms batchCount3
#print axioms cleanWeights
#print axioms luckyPasses
#print axioms batchGate
#print axioms foldRounds
#print axioms foldRoundsSum
#print axioms foldLink
#print axioms nextDoomed
end Fold15Rounds
