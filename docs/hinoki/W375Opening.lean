/-
  Public linear disclosures in a completed compact BEEP opening.
  Check after W375Coverage with the same LEAN_PATH and Lean 4.36.

  Freeze the public challenges on one path. Each query pairs a linear row
  with the offset used by the simulator. A single correction must work for
  the two binding evaluations and all later disclosures. Dependent rows
  need no new pad if the same dependence holds for their public offsets.

  checkExact proves a finite criterion for all payloads with a given
  opening. It is a specification. The row lists can grow exponentially
  without normalization. No efficiency or transcript coverage is claimed.
-/
import W375Coverage
open Lean.Grind
namespace Layer.Opening
open Joint Coverage
set_option maxHeartbeats 1200000
variable {F : Type} [Field F] [IsCharP F 2]

abbrev R (F : Type) := Row Data F
abbrev Z (F : Type) := Addr Data → F

def combine (k : F) (a b : Q F) : Q F :=
  ⟨mulRow k a.row ++ b.row, k*a.offset + b.offset⟩

def zero : Q F := ⟨[],0⟩

def anchor (p : Public Data F) (g : Claim Data F) : Q F :=
  ⟨extend p.mixer g.weights,g.target⟩

-- The public derivation uses only row arithmetic, never the witness or its
-- values. Row equality allows reordering and combining repeated addresses.
inductive Derived (base : Q F) (free : List (Q F)) : Q F → Prop where
| initial : Derived base free base
| given {q} : q ∈ free → Derived base free q
| nil : Derived base free zero
| add {a b} (k : F) : Derived base free a → Derived base free b →
    Derived base free (combine k a b)
| reorder {a} (r : R F) : Derived base free a →
    (∀ z : Z F, dot z r = dot z a.row) → Derived base free ⟨r,a.offset⟩

def Holds (z : Z F) (q : Q F) := dot z q.row = q.offset

omit [IsCharP F 2] in
theorem follows {base q : Q F} {free : List (Q F)} (d : Derived base free q)
    (z : Z F) (h : Holds z base) (given : ∀ i ∈ free, Holds z i) : Holds z q := by
  induction d with
  | initial => exact h
  | given mem => exact given _ mem
  | nil => rfl
  | add k _ _ a b =>
    unfold Holds at *
    simp only [combine,linRow,a,b]
  | reorder r _ eq ih => exact (eq z).trans ih

-- A row can be recovered from a dot product and the other rows. Apply this
-- also to a lane omitted from the final query, with its fold weight as k.
theorem recoverRow {base total rest : Q F} {free : List (Q F)}
    (t : Derived base free total) (s : Derived base free rest)
    (r : R F) (k : F) (nz : k ≠ 0)
    (decomp : ∀ z : Z F, dot z total.row = k * dot z r + dot z rest.row) :
    Derived base free ⟨r,k⁻¹ * (total.offset + rest.offset)⟩ := by
  have h := Derived.add k⁻¹ (Derived.add 1 t s) Derived.nil
  have e : (combine k⁻¹ (combine 1 total rest) zero).offset =
      k⁻¹ * (total.offset + rest.offset) := by simp only [combine,zero]; grind
  rw [← e]
  apply Derived.reorder _ h
  intro z
  simp only [combine,zero,linRow,dot,decomp]
  have := Field.inv_mul_cancel nz
  grind

-- Each adjacent message pair carries the two pre-fold weights. The forms
-- include anchor corrections and any earlier batches.
structure Pair (F : Type) where
  lo : R F
  hi : R F
  u : F
  v : F

def rows (f : Pair F → R F) (ps : List (Pair F)) := ps.flatMap f
def before (p : Pair F) := mulRow p.u p.lo ++ mulRow p.v p.hi
def constant (p : Pair F) := mulRow p.u p.lo
def quadratic (p : Pair F) := mulRow (p.u+p.v) (p.lo ++ p.hi)
def folded (x : F) (p : Pair F) :=
  mulRow (p.u+x*(p.u+p.v)) (mulRow x (p.lo ++ p.hi) ++ p.lo)

omit [IsCharP F 2] in
theorem appendDot (z : Z F) (a b : R F) :
    dot z (a ++ b) = dot z a + dot z b := by
  induction a with
  | nil => simp only [List.nil_append,dot]; grind
  | cons t a ih => cases t; simp only [List.cons_append,dot,ih]; grind

omit [IsCharP F 2] in
theorem scaleDot (z : Z F) (k : F) (a : R F) :
    dot z (mulRow k a) = k * dot z a := by
  have h := linRow z a [] k
  simp only [List.append_nil,dot] at h
  grind

theorem foldIdentity (ps : List (Pair F)) (z : Z F) (x : F) :
    dot z (rows (folded x) ps) =
      step (dot z (rows before ps)) (dot z (rows constant ps))
        (dot z (rows quadratic ps)) x := by
  induction ps with
  | nil => simp only [rows,List.flatMap_nil,dot,step]; grind
  | cons p ps ih =>
    have one : dot z (folded x p) =
        step (dot z (before p)) (dot z (constant p)) (dot z (quadratic p)) x := by
      simp only [before,constant,quadratic,folded,appendDot,scaleDot]
      have h := pairFold (dot z p.lo) (dot z p.hi) p.u p.v x
      unfold step at *
      grind
    simp only [rows,List.flatMap_cons,appendDot,one] at *
    rw [ih]
    unfold step; grind

-- Derive the next offset from the previous claim and two disclosures, just
-- as in pcs/beep/mod.rs. The following DEEP batch is a linear combination.
theorem foldClaim {base : Q F} {free : List (Q F)} (ps : List (Pair F)) (s c d x : F)
    (h : Derived base free ⟨rows before ps,s⟩)
    (hc : Derived base free ⟨rows constant ps,c⟩)
    (hd : Derived base free ⟨rows quadratic ps,d⟩) :
    Derived base free ⟨rows (folded x) ps,step s c d x⟩ := by
  have t := Derived.add (x*(1+x)) hd (Derived.add x h hc)
  have aux {a : Q F} (r : R F) (v : F) (ha : Derived base free a)
      (e : a.offset = v) (eq : ∀ z, dot z r = dot z a.row) : Derived base free ⟨r,v⟩ := by
    rw [← e]; exact Derived.reorder _ ha eq
  apply aux _ _ t
  · simp only [combine,step]; grind
  · intro z; simp only [combine,linRow,foldIdentity,step]; grind

-- Rows for the initial pins, DEEP evaluations and switch queries may be
-- batched at arbitrary frozen coefficients. A zero coefficient is allowed.
def batch (start : Q F) : List (F × Q F) → Q F
| [] => start
| (k,q)::qs => combine k q (batch start qs)

omit [IsCharP F 2] in
theorem batchClaim {base start : Q F} {free : List (Q F)} (rows : List (F × Q F))
    (h : Derived base free start)
    (given : ∀ a ∈ rows, Derived base free a.2) :
    Derived base free (batch start rows) := by
  induction rows with
  | nil => exact h
  | cons a rows ih =>
    exact Derived.add a.1 (given a (by simp)) (ih (fun b hb => given b (by simp [hb])))

-- A complete finite test for simultaneous correction on a frozen path.
-- First eliminate the pad columns. In each remaining row check whether the
-- payload coefficients AND the public offset are implied by the opening.
-- Work over lists as a specification, without constructing dense matrices.
def unitVec {I : Type} [DecidableEq I] (i : I) : I → F :=
  fun j => if i = j then 1 else 0

-- A linear functional is determined by its values on coordinate vectors.
theorem zeroOnBasis {I : Type} [DecidableEq I] (is : List I)
    (f : (I → F) → F) (lin : ∀ k x y, f (axpy k x y) = k*f x + f y)
    (basis : ∀ i, f (unitVec i) = 0) (x : I → F)
    (supp : ∀ i, i ∉ is → x i = 0) : f x = 0 := by
  induction is generalizing x with
  | nil =>
    have ex : axpy 1 x x = x := by
      funext i; simp only [axpy,supp i (by simp)]; grind
    have e := lin 1 x x
    rw [ex] at e; grind
  | cons i is ih =>
    let y := axpy (x i) (unitVec i) x
    have hy : f y = 0 := by
      apply ih
      intro j hj
      by_cases h : i = j
      · subst j; simp only [y,axpy,unitVec,ite_true]; grind
      · have e := supp j (by simp [Ne.symm h,hj])
        simp only [y,axpy,unitVec,ite_eq_right h,e]; grind
    unfold y at hy
    rw [lin,basis] at hy; grind

def dataSlots : List Data :=
  (List.finRange 248).flatMap fun i => (List.finRange 256).map fun j => (i,j)

theorem dataMem (i : Data) : i ∈ dataSlots := by
  exact List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,List.mem_map.mpr
    ⟨i.2,List.mem_finRange _,rfl⟩⟩

omit [IsCharP F 2] in
theorem plainLin (g : Claim Data F) (k : F) (x y : Data → F) :
    plain (axpy k x y) g.weights = k * plain x g.weights + plain y g.weights := by
  induction g.weights with
  | nil => simp only [plain]; grind
  | cons a l ih => cases a; simp only [plain,axpy] at *; rw [ih]; grind

omit [IsCharP F 2] in
theorem signalLin (m : Mixer Data F) (q : Q F) (k : F) (x y : Data → F) :
    signal m (axpy k x y) q.row = k * signal m x q.row + signal m y q.row := by
  have e (i : Addr Data) :
      mix m (axpy k x y) (fun _ => 0) i =
        k * mix m x (fun _ => 0) i + mix m y (fun _ => 0) i := by
    cases i <;> simp only [mix,axpy] <;> grind
  unfold signal
  induction q.row with
  | nil => simp only [dot]; grind
  | cons a l ih => cases a; simp only [dot,e,ih]; grind

variable [DecidableEq F]

def ratio (m : Mixer Data F) (g : Claim Data F) (q : Q F) : F :=
  match dataSlots.find? (fun i => decide (plain (unitVec i) g.weights ≠ 0)) with
  | none => 0
  | some i => signal m (unitVec i) q.row * (plain (unitVec i) g.weights)⁻¹

def implied (m : Mixer Data F) (g : Claim Data F) (q : Q F) : Bool :=
  let a := ratio m g q
  decide (q.offset = a * g.target) &&
    dataSlots.all fun i => decide (signal m (unitVec i) q.row = a * plain (unitVec i) g.weights)

theorem impliedSound (m : Mixer Data F) (g : Claim Data F) (q : Q F)
    (ok : implied m g q = true) (x : Data → F) (opens : plain x g.weights = g.target) :
    signal m x q.row = q.offset := by
  let a := ratio m g q
  simp only [implied,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  let f := fun y => signal m y q.row + a * plain y g.weights
  have h : f x = 0 := by
    apply zeroOnBasis dataSlots f _ _ x (fun i hi => (hi (dataMem i)).elim)
    · intro k y z; unfold f; rw [signalLin,plainLin]; grind
    · intro i
      have e : signal m (unitVec i) q.row = a * plain (unitVec i) g.weights := ok.2 i (dataMem i)
      unfold f; rw [e]; grind
  unfold f at h
  rw [opens] at h
  have e : q.offset = a * g.target := ok.1
  grind

-- Completeness uses one opening payload to rule out a vacuous claim.
theorem impliedComplete (m : Mixer Data F) (g : Claim Data F) (q : Q F)
    (x : Data → F) (opens : plain x g.weights = g.target)
    (h : ∀ y, plain y g.weights = g.target → signal m y q.row = q.offset) :
    implied m g q = true := by
  have kernel (y : Data → F) (e : plain y g.weights = 0) : signal m y q.row = 0 := by
    have t := h (axpy 1 y x) (by rw [plainLin,e,opens]; grind)
    rw [signalLin,h x opens] at t; grind
  have eq (y : Data → F) : signal m y q.row = ratio m g q * plain y g.weights := by
    unfold ratio
    split
    next miss =>
      have z := zeroOnBasis dataSlots (fun y => plain y g.weights) (plainLin g)
        (fun i => by
          have no := List.find?_eq_none.mp miss i (dataMem i)
          simpa using no) y (fun i hi => (hi (dataMem i)).elim)
      rw [kernel y z]; grind
    next i hit =>
      have nz : plain (unitVec i) g.weights ≠ 0 := by
        have yes := List.find?_some hit
        exact of_decide_eq_true yes
      have inv := Field.inv_mul_cancel nz
      have t := kernel (axpy (plain y g.weights * (plain (unitVec i) g.weights)⁻¹)
        (unitVec i) y) (by rw [plainLin]; grind)
      rw [signalLin] at t; grind
  simp only [implied,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨by rw [← opens,← eq,h x opens],fun i _ => eq _⟩

def pivot (m : Mixer Data F) (q : Q F) : Option Pad :=
  (List.finRange 2048).find? fun i => decide (noise m (unitVec i) q.row ≠ 0)

def cancel (m : Mixer Data F) (q : Q F) (i : Pad) (t : Q F) : Q F :=
  combine (noise m (unitVec i) t.row * (noise m (unitVec i) q.row)⁻¹) q t

set_option maxRecDepth 4096 in
def checkRows (m : Mixer Data F) (g : Claim Data F) : List (Q F) → Bool
| [] => true
| q::qs =>
  match pivot m q with
  | none => implied m g q && checkRows m g qs
  | some i => checkRows m g (qs.map (cancel m q i))
termination_by qs => qs.length
decreasing_by all_goals simp

def Fits (m : Mixer Data F) (x : Data → F) (qs : List (Q F)) :=
  ∃ r : Pads F, ∀ q ∈ qs, Holds (mix m x r) q

omit [DecidableEq F] in
theorem mixed (m : Mixer Data F) (x : Data → F) (r : Pads F) (q : Q F) :
    dot (mix m x r) q.row = signal m x q.row + noise m r q.row := by
  have z : noise m (fun _ => 0) q.row = 0 := by
    -- Evaluate the zero vector directly.
    have a : mix m (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
      funext i; cases i <;> simp only [mix] <;> grind
    unfold noise; rw [a]
    induction q.row with
    | nil => rfl
    | cons b l ih => cases b; simp only [dot,ih]; grind
  have t := split m x r (fun _ => 0) q.row
  have a : add r (fun _ => 0) = r := by funext i; unfold add; grind
  rw [a,z] at t; grind

theorem noPivot (p : Public Data F) (q : Q F) (miss : pivot p.mixer q = none)
    (x : Data → F) (r : Pads F) :
    dot (mix p.mixer x r) q.row = signal p.mixer x q.row := by
  have h := zeroOnBasis (List.finRange 2048) (fun r => matrix p r q)
    (fun k u v => congrFun (matrixLinear p k u v) q)
    (fun i => by
      have n := List.find?_eq_none.mp miss i (List.mem_finRange i)
      simpa [matrix] using n) r (fun i hi => (hi (List.mem_finRange i)).elim)
  change noise p.mixer r q.row = 0 at h
  rw [mixed,h]; grind

omit [DecidableEq F] in
theorem addPad (p : Public Data F) (x : Data → F) (r : Pads F) (i : Pad) (a : F)
    (q : Q F) : dot (mix p.mixer x (axpy a (unitVec i) r)) q.row =
    a * noise p.mixer (unitVec i) q.row + dot (mix p.mixer x r) q.row := by
  have e := congrFun (matrixLinear p a (unitVec i) r) q
  simp only [matrix,axpy] at e
  rw [mixed,mixed]
  rw [e]; grind

theorem pivotStep (p : Public Data F) (x : Data → F) (q : Q F) (qs : List (Q F))
    (i : Pad) (hit : pivot p.mixer q = some i) :
    Fits p.mixer x (q::qs) ↔ Fits p.mixer x (qs.map (cancel p.mixer q i)) := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r,?_⟩
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    unfold Holds at *
    simp only [cancel,combine,linRow,h q (by simp),h u (by simp [hu])]
  · rintro ⟨r,h⟩
    have nz : noise p.mixer (unitVec i) q.row ≠ 0 := by
      have yes := List.find?_some hit
      exact of_decide_eq_true yes
    let a := (q.offset + dot (mix p.mixer x r) q.row) * (noise p.mixer (unitVec i) q.row)⁻¹
    refine ⟨axpy a (unitVec i) r,?_⟩
    intro u hu
    unfold Holds
    rw [addPad]
    rcases List.mem_cons.mp hu with e|e
    · subst u; have := Field.inv_mul_cancel nz; unfold a; grind
    · have eq := h _ (List.mem_map_of_mem (f := cancel p.mixer q i) e)
      simp only [Holds,cancel,combine,linRow] at eq
      unfold a; grind

-- Exact for all payloads with this opening, including dependent rows.
-- This is a stronger requirement than coverage for valid witnesses alone.
theorem checkExact (p : Public Data F) (g : Claim Data F) (qs : List (Q F))
    (existsOpening : ∃ x, plain x g.weights = g.target) :
    checkRows p.mixer g qs = true ↔ ∀ x, plain x g.weights = g.target → Fits p.mixer x qs := by
  suffices aux : ∀ n (ys : List (Q F)), ys.length < n →
      (checkRows p.mixer g ys = true ↔ ∀ x, plain x g.weights = g.target → Fits p.mixer x ys)
      from aux _ qs (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro ys h; omega
  | succ n ih =>
    intro qs len
    cases qs with
    | nil =>
      rw [checkRows]
      exact iff_of_true rfl (fun _ _ => ⟨fun _ => 0,by simp⟩)
    | cons q qs =>
      rw [checkRows]
      split
      next miss =>
        rw [Bool.and_eq_true,ih qs (by simp at len; omega)]
        constructor
        · rintro ⟨ok,rest⟩ x hx
          obtain ⟨r,h⟩ := rest x hx
          refine ⟨r,?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with e|e
          · subst u; exact (noPivot p q miss x r).trans (impliedSound _ _ _ ok x hx)
          · exact h _ e
        · intro all
          obtain ⟨x,hx⟩ := existsOpening
          constructor
          · apply impliedComplete _ _ _ x hx
            intro y hy
            obtain ⟨r,h⟩ := all y hy
            exact (noPivot p q miss y r).symm.trans (h q (by simp))
          · intro y hy
            obtain ⟨r,h⟩ := all y hy
            exact ⟨r,fun i hi => h i (by simp [hi])⟩
      next i hit =>
        rw [ih (qs.map (cancel p.mixer q i)) (by simp at len ⊢; omega)]
        exact forall_congr' fun x => forall_congr' fun _ => (pivotStep p x q qs i hit).symm

-- After checking a basis, any disclosed linear consequence is free. No
-- assumption that repeated addresses, folded rows or pinned values are
-- independent. The offset travels through the same public calculation.
theorem derivedCheck (p : Public Data F) (g : Claim Data F) (free qs : List (Q F))
    (existsOpening : ∃ x, plain x g.weights = g.target)
    (ok : checkRows p.mixer g free = true)
    (derivation : ∀ q ∈ qs, Derived (anchor p g) free q) :
    checkRows p.mixer g qs = true := by
  apply (checkExact p g qs existsOpening).2
  intro x hx
  obtain ⟨r,h⟩ := (checkExact p g free existsOpening).1 ok x hx
  exact ⟨r,fun q hq => follows (derivation q hq) (mix p.mixer x r)
    ((corrected p.mixer x r g.weights).trans hx) h⟩

theorem checkedGood (p : Public Data F) (w : Secret Data F) (v : View Data F)
    (g : Claim Data F) (o : Opens p w v g)
    (checked : checkRows p.mixer g (responses p v) = true) : Good p w v := by
  let x := w.payload (words (preimage p w v))
  obtain ⟨r,h⟩ := (checkExact p g (responses p v) ⟨x,o⟩).1 checked x o
  apply (criterion p w v).1
  refine ⟨r,?_⟩
  intro q hq
  have e := h q hq
  unfold Holds at e
  rw [mixed] at e
  change noise p.mixer r q.row = signal p.mixer x q.row + q.offset
  grind

open Transport
variable {E T W : Type}

-- Compute eligibility solely from the simulated public path. Neither the
-- hidden payload nor the recovered layer tape is an input to this decision.
def checkedEnv (b : Basis F) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) : Surrounding E Data F T :=
  {env with
    claim := fun e v => opening b (env.setup e) v (path e v)
    good := fun e v =>
      checkRows (env.setup e).mixer (opening b (env.setup e) v (path e v))
        (responses (env.setup e) v)}

-- The public simulator itself is unchanged. A failed check is charged in
-- the proof, never used to filter, retry or condition the simulator.
theorem checkedFields (b : Basis F) (law : ∀ x, b.tr x = partialTrace x 128)
    (u : Uniform F) (es : List E) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) (w : E → Secret Data F)
    (inputs : ∀ e v, Reachable u (env.setup e) v →
      (checkedEnv b env path).good e v = true →
      ∃ h A B, Inputs b (env.setup e) (w e) v (path e v) h A B)
    (test : T → Bool) :
    Near (hybrid u es env w test) (hits (simulator u es env) test)
      (badPaths u es (checkedEnv b env path)) := by
  rw [simHits]
  apply adaptive u es (checkedEnv b env path) w
  intro e v reach ok
  obtain ⟨_,_,_,h⟩ := inputs e v reach ok
  exact checkedGood _ _ _ _ (Transport.transport law h).2.1 ok

-- No residual certificates, rank hypotheses, pivot choice or OnlyTarget
-- premise. The new loss is an exact finite count of public check failures.
-- Bounding that count for a particular setup is a separate obligation.
theorem checkedJoint (b : Basis F) (law : ∀ x, b.tr x = partialTrace x 128)
    (u : Uniform F) (es : List E) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) (w : W → E → Secret Data F)
    (actual ideal : W → List T) (authLoss restLoss : Nat)
    (inputs : ∀ a e v, Reachable u (env.setup e) v →
      (checkedEnv b env path).good e v = true →
      ∃ h A B, Inputs b (env.setup e) (w a e) v (path e v) h A B)
    (auth : ∀ a test, Near (hits (actual a) test) (hits (ideal a) test) authLoss)
    (rest : ∀ a test, Near (hits (ideal a) test) (hybrid u es env (w a) test) restLoss)
    (a : W) (test : T → Bool) :
    Near (hits (actual a) test) (hits (simulator u es env) test)
      (authLoss + restLoss + badPaths u es (checkedEnv b env path)) := by
  have h := checkedFields b law u es env path (w a) (inputs a) test
  have f := auth a test
  have g := rest a test
  unfold Near at *
  omega

-- A repeated disclosure can have exactly one offset. This includes
-- repetitions of the anchor, where no fresh pad can change its value.
theorem repeatedAnchor (p : Public Data F) (g : Claim Data F)
    (existsOpening : ∃ x, plain x g.weights = g.target) (y : F) :
    checkRows p.mixer g [anchor p g,⟨extend p.mixer g.weights,y⟩] = true ↔ y = g.target := by
  rw [checkExact p g _ existsOpening]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := existsOpening
    obtain ⟨r,hr⟩ := h x hx
    have e := hr ⟨extend p.mixer g.weights,y⟩ (by simp)
    exact e.symm.trans ((corrected p.mixer x r g.weights).trans hx)
  · intro e x hx
    subst y
    refine ⟨fun _ => 0,?_⟩
    intro q hq
    have eq : q = anchor p g := by simpa [anchor] using hq
    rw [eq]
    exact (corrected p.mixer x _ g.weights).trans hx

-- Each of the 256 folded coordinates is a real sparse row. Establish
-- acceptance for every choice of final offsets on a full path, even if
-- the public weights of the opening all vanish.
def finalRows (xs : List F) (o : Block → F) : List (Q F) :=
  (List.finRange 256).map fun j => ⟨endRow xs j,o j⟩

theorem finalCheck (p : Public Data F) (g : Claim Data F)
    (existsOpening : ∃ x, plain x g.weights = g.target)
    (xs : List F) (o : Block → F) (full : Full (stage p.mixer xs 0)) :
    checkRows p.mixer g (finalRows xs o) = true := by
  apply (checkExact p g _ existsOpening).2
  intro x _
  obtain ⟨r,h⟩ := full (fun j => o j + signal p.mixer x (endRow xs j))
  refine ⟨r,?_⟩
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  rw [Holds,mixed]
  simp only [endRowEq,h]
  grind

-- Entire batches including a recovered pivot can be checked by disclosing
-- only their free rows. Additional responses may come in any order.
theorem completeBatch (p : Public Data F) (g : Claim Data F)
    (existsOpening : ∃ x, plain x g.weights = g.target)
    (free qs : List (Q F)) (ok : checkRows p.mixer g free = true)
    (total rest : Q F) (t : Derived (anchor p g) free total)
    (s : Derived (anchor p g) free rest) (r : R F) (k : F) (nz : k ≠ 0)
    (decomp : ∀ z : Z F, dot z total.row = k * dot z r + dot z rest.row)
    (all : ∀ q ∈ qs, q ∈ free ∨ q = ⟨r,k⁻¹ * (total.offset + rest.offset)⟩) :
    checkRows p.mixer g qs = true := by
  apply derivedCheck p g free qs existsOpening ok
  intro q hq
  rcases all q hq with h|h
  · exact Derived.given h
  · rw [h]; exact recoverRow t s r k nz decomp

#print axioms foldClaim
#print axioms finalCheck
#print axioms completeBatch
#print axioms repeatedAnchor
#print axioms recoverRow
#print axioms checkExact
#print axioms derivedCheck
#print axioms checkedJoint
end Layer.Opening
