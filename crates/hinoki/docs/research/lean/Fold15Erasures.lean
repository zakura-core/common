/-
Fold15Erasures • Lean 4.24.0 • imports Fold15 (Std only)
Check with
  LEAN_PATH=<dir of Fold15.olean> lean -DwarningAsError=true Fold15Erasures.lean

What this file is for
---------------------
Fold15 takes the received word as a total function: `recv delta` give a
value at every row point. Under Fiat-Shamir the commitment is a Merkle
root. In the random-oracle model the word behind a root is what can be
read off the adversary's hash queries at the moment the root is fixed:
some rows have a value, the others have none. A row without a value can
never be opened, so a query that lands on it fails and it can never
count as agreeing with a candidate.

Here the received word is partial. `defined r` says whether row `r` has
a value, `recv r` and `delta r` are read only where it does, and the
agreement of a candidate is counted on defined rows only (`erasedHit`).

What is proved
--------------
* `erasedScalarFold15` and `erasedBatchedFold15`: the statements of
  `Fold15.scalarFold15` and `Fold15.batchedFold15` with every agreement
  count taken on defined rows. Same exceptional mass of six-sample
  blocks (at most q^6 / 2^250), same batch budget (2^13 q^7 / q), same
  conclusion: if the preceding statement has no witness at a + 64 j
  defined agreeing rows, at most 7175 distinct challenges succeed at
  a + 64 (j+1) defined agreeing rows, and with the 2L allowance they fit
  one 15-bit work check.
* The candidate lists are `erasedList`, the exceptional set of sample
  blocks is `erasedBad`, and the batch exception is `batchBad` on that
  list. All three are named functions of `defined`, `recv`, `delta`, the
  code and the message universe. None takes the DEEP points, the
  responses, the round polynomial, a nonce, the fold challenge's
  candidate or the batch weights. The list for EVERY challenge x is
  therefore fixed with the partial word, before the samples. The two
  theorems state the bounds for these explicit sets, where the base
  file only says that some such sets exist.
* Monotonicity. `erasedLeCompletion`: the defined agreement is at most
  the agreement with any total word that extends the partial one.
  `erasedMono`, `erasedListMono`: a partial word with more defined rows
  (and the same values on the old ones) has at least the agreement and
  at least the lists. `erasedWitnessMono`, `erasedNoPriorMono`: a prior
  witness for fewer rows is one for more, so "no prior witness" passes
  from more rows to fewer. `erasedSuccessMono`: a successful challenge
  for fewer rows is one for more.
* `openedHit`: under the extraction hypothesis `Extracts`, a row whose
  opening the verifier accepted and whose opened values match a
  candidate is a defined agreeing row.

How it is proved
----------------
No completion of the partial word is used. Completing it and calling the
base theorem would be wrong: a completion can have a prior witness where
the partial word has none, so the hypothesis would not transfer.
Instead each row gets one more coordinate. A candidate's encoding is 0
there, and the received value there is 0 on a defined row and 1 on an
undefined one. The padded encoding is still linear in the candidate, and
it equals the padded received row exactly when the row is defined and
the candidate agrees with it (`padSame`). `Fold15.linearFold` is abstract
in the encoding and its coordinates, so it applies to the padded one as
it stands. The list bound and the DEEP separation come from
`Fold15.scalarSeparation` applied to the lists of the partial word: a
candidate with a defined agreeing rows has at least that many agreeing
rows against `recv delta` read as a total word, which is all that
theorem asks of a list. This use of a completion is sound because it
only bounds list sizes, and never the prior statement.

Reused unchanged from Fold15: linearFold (and through it line, adaptive,
endpoints, comm, affine), scalarSeparation (laneWitness, laneList,
johnson, uniformSeparation, deep250), separate, encodedLinear, fold15,
batchBudget, unbatch, tupleLen, leN. Nothing of the base file is proved
again. New here: the padded maps and `padSame`, and the two theorems'
statements for the partial word.

What is assumed and not proved
------------------------------
* `Extracts` is a hypothesis about the hash, stated as a `def` of a
  `Prop` and never as an axiom: every opening the verifier accepts is of
  a defined row and carries that row's values. It is the usual extraction
  property of a Merkle tree in the random-oracle model. It fails only if
  the adversary opens a row it had not hashed when the root was fixed,
  or opens a hashed row to another value, each of which is a collision
  or a preimage found. That event has its own term, of the order of the
  squared number of oracle queries over 2^256 for a 32-byte digest,
  which this file does not bound.
* Which rows are defined is decided when the root is fixed. A row hashed
  later is not linked to the root except through such a collision, so it
  does not become defined. The monotonicity lemmas show the bounds do
  not depend on getting that set exactly: counting more rows as defined
  only adds agreement and successes.
* Everything the base file leaves open stays open: the Rust-to-model
  correspondence, the tree switch, composition over the rounds, and the
  fixture's size (a, n, L and lane degree 6384 are the base file's).
-/
import Fold15

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {K : Type} [Field K]

/-- Agreement of candidate `c` with the folded received row at `r`, for
a partial received word: the row has to be defined. -/
noncomputable def erasedHit (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (x : K) (c : Fin N → K) (r : K) : Bool :=
  defined r && nearRow N W code (fun x r => lin (recv r) (delta r) x) x c r

/-- The candidates of challenge `x`: the messages with at least `a`
defined agreeing rows. A function of the partial word, the code and the
message universe alone. -/
noncomputable def erasedList (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (messages : List (Fin N → K)) (rs : List K)
    (x : K) : List (Fin N → K) :=
  messages.filter (fun u =>
    decide (a ≤ sumN rs (fun r => bit (erasedHit N W code defined recv delta x u r))))

/-- The exceptional blocks of six DEEP samples. They are those of the
lists of the partial word, for all challenges at once. -/
noncomputable def erasedBad (N W lanes : Nat) (code deep : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (messages : List (Fin N → K)) (rs dom : List K)
    (s : List K) : Bool :=
  badDraw (List.finRange N) (scalar N deep lanes) dom
    (erasedList N W code defined recv delta messages rs) s

/-- The encoding of a row with one more coordinate, where it is 0. -/
def padEnc (N W : Nat) (code : List K) (r : K) (u : Fin N → K) : Option (Fin W) → K
  | some l => encoded N W code u r l
  | none => 0

/-- The received row with one more coordinate: 0 on a defined row and 1
on an undefined one. -/
def padRecv {W : Nat} (defined : K → Bool) (recv : K → Fin W → K) (r : K) :
    Option (Fin W) → K
  | some l => recv r l
  | none => if defined r then 0 else 1

def padDelta {W : Nat} (delta : K → Fin W → K) (r : K) : Option (Fin W) → K
  | some l => delta r l
  | none => 0

theorem padLinear [IsCharP K 2] (N W : Nat) (code : List K) (r : K) :
    LinearMapOn (fun u => padEnc N W code r u) := by
  intro u v s
  funext o
  cases o with
  | none =>
    change (0 : K) = 0 + s * 0
    grind
  | some l => exact congrFun (encodedLinear N W code r u v s) l

/-- The padded encoding meets the padded received row exactly on a
defined row that the candidate agrees with. -/
theorem padSame (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (z : K) (u : Fin N → K) (r : K) :
    same (padEnc N W code r u) (lin (padRecv defined recv r) (padDelta delta r) z) =
      erasedHit N W code defined recv delta z u r := by
  apply Bool.eq_iff_iff.mpr
  unfold erasedHit nearRow
  rw [Bool.and_eq_true,eqSame,eqSame]
  constructor
  · intro h
    have h0 : (0 : K) = (if defined r then 0 else 1) + z * 0 := congrFun h none
    refine ⟨?_,?_⟩
    · cases hd : defined r with
      | true => rfl
      | false =>
        rw [hd] at h0
        have one : (0 : K) = 1 := by
          have e : (if false = true then (0 : K) else 1) = 1 := by simp
          rw [e] at h0
          grind
        exact absurd one (by grind)
    · funext l
      exact congrFun h (some l)
  · intro ⟨hd,he⟩
    funext o
    cases o with
    | none =>
      change (0 : K) = (if defined r then 0 else 1) + z * 0
      rw [hd]
      simp
      grind
    | some l => exact congrFun he l

/-- A defined agreeing row agrees with `recv delta` read as a total word. -/
theorem erasedLeTotal (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (x : K) (c : Fin N → K) (rs : List K) :
    sumN rs (fun r => bit (erasedHit N W code defined recv delta x c r)) ≤
      sumN rs (fun r => bit (nearRow N W code (fun x r => lin (recv r) (delta r) x) x c r)) := by
  apply leN
  intro r _
  unfold erasedHit
  cases defined r <;> cases nearRow N W code (fun x r => lin (recv r) (delta r) x) x c r <;>
    decide

/-- The defined agreement is at most the agreement with any total word
that has the partial word's values on the defined rows. -/
theorem erasedLeCompletion (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta total totalDelta : K → Fin W → K)
    (extends_ : ∀ r, defined r = true → total r = recv r ∧ totalDelta r = delta r)
    (x : K) (c : Fin N → K) (rs : List K) :
    sumN rs (fun r => bit (erasedHit N W code defined recv delta x c r)) ≤
      sumN rs (fun r =>
        bit (nearRow N W code (fun x r => lin (total r) (totalDelta r) x) x c r)) := by
  apply leN
  intro r _
  unfold erasedHit nearRow
  cases hd : defined r with
  | false => simp [bit]
  | true =>
    obtain ⟨e,f⟩ := extends_ r hd
    dsimp only
    rw [e,f]
    simp

/-- More defined rows with the same values on the old ones: every old
defined agreeing row is still one. -/
theorem erasedHitMono (N W : Nat) (code : List K) (defined more : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (grows : ∀ r, defined r = true →
      more r = true ∧ recv' r = recv r ∧ delta' r = delta r)
    (x : K) (c : Fin N → K) (r : K)
    (h : erasedHit N W code defined recv delta x c r = true) :
    erasedHit N W code more recv' delta' x c r = true := by
  unfold erasedHit nearRow at *
  rw [Bool.and_eq_true] at *
  obtain ⟨hd,hs⟩ := h
  obtain ⟨m,e,f⟩ := grows r hd
  dsimp only at hs ⊢
  rw [e,f]
  exact ⟨m,hs⟩

theorem erasedMono (N W : Nat) (code : List K) (defined more : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (grows : ∀ r, defined r = true →
      more r = true ∧ recv' r = recv r ∧ delta' r = delta r)
    (x : K) (c : Fin N → K) (rs : List K) :
    sumN rs (fun r => bit (erasedHit N W code defined recv delta x c r)) ≤
      sumN rs (fun r => bit (erasedHit N W code more recv' delta' x c r)) := by
  apply leN
  intro r _
  cases h : erasedHit N W code defined recv delta x c r with
  | false => simp [bit]
  | true =>
    rw [erasedHitMono N W code defined more recv delta recv' delta' grows x c r h]
    exact Nat.le_refl _

/-- The lists only grow with the defined rows. -/
theorem erasedListMono (N W : Nat) (code : List K) (defined more : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (grows : ∀ r, defined r = true →
      more r = true ∧ recv' r = recv r ∧ delta' r = delta r)
    (messages : List (Fin N → K)) (rs : List K) (x : K) (u : Fin N → K)
    (h : u ∈ erasedList N W code defined recv delta messages rs x) :
    u ∈ erasedList N W code more recv' delta' messages rs x := by
  unfold erasedList at *
  obtain ⟨m,near⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨m,decide_eq_true (Nat.le_trans (of_decide_eq_true near)
    (erasedMono N W code defined more recv delta recv' delta' grows x u rs))⟩

/-- A prior witness for fewer defined rows is one for more. -/
theorem erasedWitnessMono (N W : Nat) (code : List K) (defined more : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (grows : ∀ r, defined r = true →
      more r = true ∧ recv' r = recv r ∧ delta' r = delta r)
    (rs : List K) (f : K → Fin N → K) (t : Nat)
    (h : t ≤ sumN rs (fun r => bit (erasedHit N W code defined recv delta 0 (f 0) r &&
      erasedHit N W code defined recv delta 1 (f 1) r))) :
    t ≤ sumN rs (fun r => bit (erasedHit N W code more recv' delta' 0 (f 0) r &&
      erasedHit N W code more recv' delta' 1 (f 1) r)) := by
  apply Nat.le_trans h
  apply leN
  intro r _
  cases h0 : erasedHit N W code defined recv delta 0 (f 0) r with
  | false => simp [bit]
  | true =>
    cases h1 : erasedHit N W code defined recv delta 1 (f 1) r with
    | false => simp [bit]
    | true =>
      rw [erasedHitMono N W code defined more recv delta recv' delta' grows 0 (f 0) r h0,
        erasedHitMono N W code defined more recv delta recv' delta' grows 1 (f 1) r h1]
      exact Nat.le_refl _

/-- So the absence of a prior witness passes from more defined rows to
fewer. The converse is false, which is why no completion is used. -/
theorem erasedNoPriorMono (N W : Nat) (code : List K) (defined more : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (grows : ∀ r, defined r = true →
      more r = true ∧ recv' r = recv r ∧ delta' r = delta r)
    (rs : List K) (old : (K → Fin N → K) → Prop) (t : Nat)
    (none : ¬ ∃ f : K → Fin N → K, old f ∧
      t ≤ sumN rs (fun r => bit (erasedHit N W code more recv' delta' 0 (f 0) r &&
        erasedHit N W code more recv' delta' 1 (f 1) r))) :
    ¬ ∃ f : K → Fin N → K, old f ∧
      t ≤ sumN rs (fun r => bit (erasedHit N W code defined recv delta 0 (f 0) r &&
        erasedHit N W code defined recv delta 1 (f 1) r)) := by
  intro ⟨f,o,h⟩
  exact none ⟨f,o,erasedWitnessMono N W code defined more recv delta recv' delta' grows rs f t h⟩

/-- A challenge that succeeds for fewer defined rows succeeds for more. -/
theorem erasedSuccessMono (N W : Nat) (code : List K) (defined more : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (grows : ∀ r, defined r = true →
      more r = true ∧ recv' r = recv r ∧ delta' r = delta r)
    (rs : List K) (x : K) (c : Fin N → K) (t : Nat)
    (h : t ≤ sumN rs (fun r => bit (erasedHit N W code defined recv delta x c r))) :
    t ≤ sumN rs (fun r => bit (erasedHit N W code more recv' delta' x c r)) :=
  Nat.le_trans h (erasedMono N W code defined more recv delta recv' delta' grows x c rs)

/-- The extraction hypothesis on the hash. `opened r v dv` says the
verifier accepted an opening of row `r` to the values `v` and `dv`.
Every accepted opening is of a row that was defined when the root was
fixed, and carries its values. Not proved here: it is the usual property
of a Merkle tree in the random-oracle model, and fails only on a
collision or a preimage found. -/
def Extracts {W : Nat} (defined : K → Bool) (recv delta : K → Fin W → K)
    (opened : K → (Fin W → K) → (Fin W → K) → Prop) : Prop :=
  ∀ r v dv, opened r v dv → defined r = true ∧ recv r = v ∧ delta r = dv

/-- Under extraction, an opened row whose values a candidate matches at
challenge `x` is a defined agreeing row. So the rows a verifier's
queries accept lie in the set whose size the theorems above count. -/
theorem openedHit (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K)
    (opened : K → (Fin W → K) → (Fin W → K) → Prop)
    (extracts : Extracts defined recv delta opened)
    (x : K) (c : Fin N → K) (r : K) (v dv : Fin W → K) (open_ : opened r v dv)
    (matches_ : encoded N W code c r = lin v dv x) :
    erasedHit N W code defined recv delta x c r = true := by
  obtain ⟨hd,e,f⟩ := extracts r v dv open_
  unfold erasedHit nearRow
  rw [Bool.and_eq_true,eqSame]
  dsimp only
  rw [e,f]
  exact ⟨hd,matches_⟩

/-- An undefined row is never a defined agreeing row, whatever values
are written for it. -/
theorem undefinedMiss (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (x : K) (c : Fin N → K) (r : K)
    (h : defined r = false) : erasedHit N W code defined recv delta x c r = false := by
  unfold erasedHit
  rw [h]
  rfl

/-- The lists read `recv` and `delta` on defined rows only: two partial
words with the same defined rows and the same values there have the same
lists, and so the same exceptional sample blocks. -/
theorem erasedListExt (N W : Nat) (code : List K) (defined : K → Bool)
    (recv delta recv' delta' : K → Fin W → K)
    (agree : ∀ r, defined r = true → recv' r = recv r ∧ delta' r = delta r)
    (messages : List (Fin N → K)) (rs : List K) :
    erasedList N W code defined recv delta messages rs =
      erasedList N W code defined recv' delta' messages rs := by
  have e : erasedHit N W code defined recv delta = erasedHit N W code defined recv' delta' := by
    funext x c r
    unfold erasedHit nearRow
    cases hd : defined r with
    | false => rfl
    | true =>
      obtain ⟨a1,a2⟩ := agree r hd
      dsimp only
      rw [a1,a2]
  funext x
  unfold erasedList
  rw [e]

variable [IsCharP K 2]

/-- `Fold15.scalarFold15` for a partial received word. The lists and the
exceptional sample blocks are the named ones above, fixed with the
partial word. The agreement is counted on defined rows throughout,
including in the prior statement. -/
theorem erasedScalarFold15 (N W lanes : Nat) (code deep : List K)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (messages : List (Fin N → K)) (uniq : messages.Nodup) (full : ∀ u, u ∈ messages)
    (rs : List K) (nr : rs.length = n) (dr : rs.Nodup)
    (defined : K → Bool) (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K)
    (j : Nat) (hj : j < 4) :
    let is := List.finRange N
    let hit := erasedHit N W code defined recv delta
    let cs := erasedList N W code defined recv delta messages rs
    let bad := erasedBad N W lanes code deep defined recv delta messages rs dom
    (∀ x, (cs x).length ≤ L) ∧
    sumN (tuples dom 6) (fun s => bit (bad s)) * 2^250 ≤ q^6 ∧
    ∀ s ∈ tuples dom 6, bad s = false → ∃ len : s.length = 6,
    ∀ (responses diff : Fin 6 → K) (constant square : K)
      (xs : List K) (_ : xs.Nodup) (cand : K → Fin N → K),
    (∀ z ∈ xs, (fun i => dot (cand z) (samples (scalar N deep lanes) s len i) is) =
      lin responses diff z) →
    (∀ z ∈ xs, dot (cand z) (lin w d z) is = roundClaim constant target square z) →
    (∀ z ∈ xs, a+(j+1)*64 ≤ sumN rs (fun r => bit (hit z (cand z) r))) →
    (¬ ∃ f : K → Fin N → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rs (fun r => bit (hit 0 (f 0) r && hit 1 (f 1) r))) →
    xs.length ≤ 7175 ∧ (xs.length+2*L)*q ≤ 2^15*q := by
  intro is hit cs bad
  have near : ∀ x, ∀ u ∈ cs x, a ≤ sumN rs (fun r =>
      bit (nearRow N W code (fun x r => lin (recv r) (delta r) x) x u r)) := by
    intro x u hu
    exact Nat.le_trans (of_decide_eq_true (List.mem_filter.mp hu).2)
      (erasedLeTotal N W code defined recv delta x u rs)
  have sep := scalarSeparation N W lanes code deep geometry nc depth np dom nd sz all cs
    rs nr dr (fun x r => lin (recv r) (delta r) x) (fun x => uniq.filter _) near
  refine ⟨sep.1,sep.2,?_⟩
  intro s hs good
  have len := tupleLen _ _ _ hs
  refine ⟨len,?_⟩
  intro responses diff constant square xs nodup cand eval sc cross noPrior
  have ok (z : K) (hz : z ∈ xs) : cand z ∈ cs z := by
    apply List.mem_filter.mpr
    exact ⟨full _,decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) (cross z hz))⟩
  have r := linearFold is rs nr (fun r u => padEnc N W code r u)
    (fun r => padLinear N W code r) (padRecv defined recv) (padDelta delta)
    (samples (scalar N deep lanes) s len) responses diff w d constant target
    square j hj xs nodup cand (fun x u => u ∈ cs x)
    (separate is _ dom all cs s len good) (fun z hz => ⟨ok z hz,eval z hz⟩) sc
    (by
      intro z hz
      simp only [padSame]
      exact cross z hz)
  simp only [padSame] at r
  have k := r.resolve_right noPrior
  exact ⟨k,fold15 _ k⟩
#print axioms erasedScalarFold15

/-- `Fold15.batchedFold15` for a partial received word, with the batch
exception named: it is `batchBad` on the list of the partial word. -/
theorem erasedBatchedFold15 (N W lanes : Nat) (code deep : List K)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (messages : List (Fin N → K)) (uniq : messages.Nodup) (full : ∀ u, u ∈ messages)
    (rs : List K) (nr : rs.length = n) (dr : rs.Nodup)
    (defined : K → Bool) (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K)
    (j : Nat) (hj : j < 4) :
    let is := List.finRange N
    let hit := erasedHit N W code defined recv delta
    let cs := erasedList N W code defined recv delta messages rs
    let bad := erasedBad N W lanes code deep defined recv delta messages rs dom
    sumN (tuples dom 6) (fun s => bit (bad s)) * 2^250 ≤ q^6 ∧
    ∀ s ∈ tuples dom 6, bad s = false → ∃ len : s.length = 6,
    ∀ (responses diff : Fin 6 → K) (constant square : K),
    let eqs := fun x => equations w d target constant square x
      (samples (scalar N deep lanes) s len) responses diff
    (∀ x, q * sumN (tuples dom 7) (fun gs => bit (batchBad is (eqs x) (cs x) gs)) ≤
      2^13*q^7) ∧
    ∀ (xs : List K) (_ : xs.Nodup) (cand : K → Fin N → K) (weights : K → List K),
    (∀ z ∈ xs, batchBad is (eqs z) (cs z) (weights z) = false) →
    (∀ z ∈ xs, dot (cand z) (combine (eqs z) (weights z)).1 is =
      (combine (eqs z) (weights z)).2) →
    (∀ z ∈ xs, a+(j+1)*64 ≤ sumN rs (fun r => bit (hit z (cand z) r))) →
    (¬ ∃ f : K → Fin N → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rs (fun r => bit (hit 0 (f 0) r && hit 1 (f 1) r))) →
    xs.length ≤ 7175 ∧ (xs.length+2*L)*q ≤ 2^15*q := by
  intro is hit cs bad
  obtain ⟨cap,mass,step⟩ := erasedScalarFold15 N W lanes code deep geometry nc depth np
    dom nd sz all messages uniq full rs nr dr defined recv delta w d target j hj
  refine ⟨mass,?_⟩
  intro s hs good
  obtain ⟨len,bound⟩ := step s hs good
  refine ⟨len,?_⟩
  intro responses diff constant square eqs
  refine ⟨?_,?_⟩
  · intro z
    exact batchBudget is (eqs z) (by simp [eqs,equations]) (cs z) (cap z) dom nd sz
  intro xs nodup cand weights clean ok cross noPrior
  have valid (z : K) (hz : z ∈ xs) :=
    unbatch is (eqs z) (cs z) (weights z) (clean z hz) (cand z)
      (List.mem_filter.mpr ⟨full _,_root_.decide_eq_true
        (Nat.le_trans (Nat.le_add_right _ _) (cross z hz))⟩) (ok z hz)
  apply bound responses diff constant square xs nodup cand _ _ cross noPrior
  · intro z hz
    funext i
    have hi : i ∈ List.finRange 6 := by
      apply List.mem_iff_get.mpr
      refine ⟨⟨i.val,by simp⟩,?_⟩
      apply Fin.ext
      simp
    exact valid z hz ((samples (scalar N deep lanes) s len i),lin responses diff z i)
      (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  · intro z hz
    exact valid z hz (lin w d z,roundClaim constant target square z) (by simp [eqs,equations])
#print axioms erasedBatchedFold15

#print axioms padSame
#print axioms erasedLeCompletion
#print axioms erasedMono
#print axioms erasedListMono
#print axioms erasedNoPriorMono
#print axioms erasedSuccessMono
#print axioms openedHit
#print axioms undefinedMiss
#print axioms erasedListExt
end Fold15
