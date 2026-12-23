/- Wide BEEP disclosure schedule. Build after W375Replay with Lean 4.36.
   Freeze mixer, positions, DEEP points, folds, and all batch coefficients
   except the initial coefficient of the opening target. Subsequent weight
   folds and batches are affine in that coefficient. We represent each
   pair of weights by its value at a reference choice and its slope.

   This file models field disclosures only. Slot contents and consistency
   with the running claim are separate from the number and order of slots.
-/
import W375Replay
namespace Layer.Schedule
open Lean.Grind Joint Coverage Opening
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 1200000

structure Line (F : Type) where
  base : F
  slope : F

def Line.eval (l : Line F) (x : F) := l.base + x*l.slope

-- The scale of the previous claim is fixed after the initial batch.
def update (u v : Line F) (fold scale extra : F) : Line F :=
  ⟨scale*(u.base + fold*(u.base + v.base)) + extra,
    scale*(u.slope + fold*(u.slope + v.slope))⟩

omit [IsCharP F 2] in
theorem updateEval (u v : Line F) (fold scale extra x : F) :
    (update u v fold scale extra).eval x =
      scale*(u.eval x + fold*(u.eval x + v.eval x)) + extra := by
  unfold update Line.eval
  grind

structure Cell (F : Type) where
  lo : R F
  hi : R F
  u : Line F
  v : Line F

def atPoint (x : F) (c : Cell F) : Pair F := ⟨c.lo,c.hi,c.u.eval x,c.v.eval x⟩
def direction (c : Cell F) : Pair F := ⟨c.lo,c.hi,c.u.slope,c.v.slope⟩

omit [IsCharP F 2] in
theorem affine (z : Z F) (cs : List (Cell F)) (x : F) (f : Pair F → R F)
    (form : f = constant ∨ f = quadratic) :
    dot z (rows f (cs.map (atPoint x))) =
      x * dot z (rows f (cs.map direction)) + dot z (rows f (cs.map (atPoint 0))) := by
  induction cs with
  | nil => simp [rows,dot] <;> grind
  | cons c cs ih =>
    unfold rows at *
    rcases form with rfl|rfl <;>
      simp only [List.map_cons,List.flatMap_cons,appendDot,ih,constant,quadratic,
        atPoint,direction,Line.eval,scaleDot] <;> grind

-- DEEP values are flattened in pairs. Each final query contains only
-- the transmitted lanes. Layer.Salted.finalRow recovers the omitted lane.
structure Wide (F : Type) where
  pins : Fin 2 → Q F
  deep₁ : Fin 4 → Fin 12 → Q F
  switchPins : Fin 2 → Q F
  first : Fin 31 → Fin 16 → Q F
  deep₂ : Fin 4 → Fin 10 → Q F
  message : Block → Q F
  last : Fin 27 → Fin 15 → Q F
  cells : Fin 8 → List (Cell F)
  offsets : F → Fin 8 → Bool → F

def block {n m : Nat} (f : Fin n → Fin m → Q F) :=
  (List.finRange n).flatMap fun i => List.ofFn (f i)

def fixed (s : Wide F) :=
  List.ofFn s.pins ++ block s.deep₁ ++ List.ofFn s.switchPins ++ block s.first ++
    block s.deep₂ ++ List.ofFn s.message ++ block s.last

def poly (s : Wide F) (x : F) (i : Fin 8) (quad : Bool) : Q F :=
  ⟨rows (if quad then quadratic else constant) ((s.cells i).map (atPoint x)),
    s.offsets x i quad⟩

def rounds {n : Nat} (s : Wide F) (x : F) (deep : Fin 4 → Fin n → Q F)
    (idx : Fin 4 → Fin 8) :=
  (List.finRange 4).flatMap fun i =>
    List.ofFn (deep i) ++ [poly s x (idx i) false,poly s x (idx i) true]

def wire (s : Wide F) (x : F) :=
  List.ofFn s.pins ++ rounds s x s.deep₁ (fun i => ⟨i.val,by omega⟩) ++
    List.ofFn s.switchPins ++ block s.first ++
    rounds s x s.deep₂ (fun i => ⟨i.val+4,by omega⟩) ++ List.ofFn s.message ++ block s.last

theorem sumConst {A : Type} (l : List A) (m : Nat) :
    (l.map fun _ => m).sum = l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]; omega

omit [Field F] [IsCharP F 2] in
theorem blockSize {n m : Nat} (f : Fin n → Fin m → Q F) :
    (block f).length = n*m := by
  simp only [block,List.length_flatMap,List.length_ofFn,sumConst,List.length_finRange]

omit [IsCharP F 2] in
theorem sizes (s : Wide F) (x : F) :
    (fixed s).length = 1249 ∧ (wire s x).length = 1265 := by
  simp only [fixed,wire,rounds,List.length_append,List.length_flatMap,blockSize,
    List.length_ofFn,List.length_cons,List.length_nil,sumConst,List.length_finRange]
  exact ⟨trivial,trivial⟩

abbrev Slot := Fin 15
def roundOf (j : Slot) : Fin 8 := ⟨j.val/2,by omega⟩
def isQuad (j : Slot) : Bool := decide (j.val%2 = 1 ∨ j.val = 14)
def moving (s : Wide F) (x : F) (j : Slot) := poly s x (roundOf j) (isQuad j)

omit [IsCharP F 2] in
theorem slots (s : Wide F) (x : F) (q : Q F) (hq : q ∈ wire s x) :
    q ∈ fixed s ∨ (∃ j, q = moving s x j) ∨ q = poly s x 7 false := by
  have h (i : Fin 8) (b : Bool) :
      (∃ j, poly s x i b = moving s x j) ∨ poly s x i b = poly s x 7 false := by
    cases b
    · by_cases e : i = 7
      · exact Or.inr (by rw [e])
      let j : Slot := ⟨2*i.val,by omega⟩
      have a : roundOf j = i := Fin.ext (by simp only [roundOf,j]; omega)
      have c : isQuad j = false := by simp only [isQuad,j,decide_eq_false_iff_not]; omega
      exact Or.inl ⟨j,by rw [moving,a,c]⟩
    · by_cases e : i = 7
      · subst i; exact Or.inl ⟨14,rfl⟩
      let j : Slot := ⟨2*i.val+1,by omega⟩
      have a : roundOf j = i := Fin.ext (by simp only [roundOf,j]; omega)
      have c : isQuad j = true := by simp only [isQuad,j,decide_eq_true_eq]; omega
      exact Or.inl ⟨j,by rw [moving,a,c]⟩
  simp only [wire,rounds,block,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false] at hq
  simp only [fixed,block,List.mem_append,List.mem_flatMap]
  rcases hq with ((((((a|⟨i,hi,a|rfl|rfl⟩)|a)|a)|⟨i,hi,a|rfl|rfl⟩)|a)|a)
  · left; left; left; left; left; left; left; exact a
  · left; left; left; left; left; left; right; exact ⟨i,hi,a⟩
  · exact Or.inr (h _ _)
  · exact Or.inr (h _ _)
  · left; left; left; left; left; right; exact a
  · left; left; left; left; right; exact a
  · left; left; left; right; exact ⟨i,hi,a⟩
  · exact Or.inr (h _ _)
  · exact Or.inr (h _ _)
  · left; left; right; exact a
  · left; right; exact a

def freeRows (s : Wide F) (x : F) := fixed s ++ List.ofFn (moving s x)

-- The final constant has coefficient one, even for a zero fold point.
-- The two derivations provide the incoming claim and the final dot product.
def Closing (s : Wide F) (x : F) (base : Q F) :=
  let ps := (s.cells 7).map (atPoint x)
  ∃ t y, Derived base (freeRows s x) ⟨rows before ps,y⟩ ∧
    Derived base (freeRows s x) ⟨rows (folded t) ps,
      step y (s.offsets x 7 false) (s.offsets x 7 true) t⟩

theorem close (s : Wide F) (x : F) (base : Q F) (h : Closing s x base) :
    Derived base (freeRows s x) (poly s x 7 false) := by
  obtain ⟨t,y,hb,hf⟩ := h
  have hd : Derived base (freeRows s x) (poly s x 7 true) :=
    Derived.given (List.mem_append_right _ (List.mem_ofFn.mpr ⟨14,rfl⟩))
  have d := Derived.add t hb (Derived.add (t*(1+t)) hd hf)
  let ps := (s.cells 7).map (atPoint x)
  have aux {a : Q F} (ha : Derived base (freeRows s x) a)
      (off : a.offset = s.offsets x 7 false)
      (eq : ∀ z, dot z (rows constant ps) = dot z a.row) :
      Derived base (freeRows s x) (poly s x 7 false) := by
    have e := Derived.reorder _ ha eq
    rw [off] at e
    exact e
  apply aux d
  · simp only [combine,poly,step]; grind
  · intro z
    simp only [ps,combine,poly,ite_true,linRow,foldIdentity,step]
    grind

def Quiet (p : Public Data F) (s : Wide F) (r : Pads F) :=
  ∀ q ∈ fixed s, matrix p r q = 0

def independent (p : Public Data F) (s : Wide F) (x : F) :=
  ∀ y : Slot → F, ∃ r, Quiet p s r ∧ ∀ j, matrix p r (moving s x j) = y j

-- Project onto the kernel of all fixed rows. Dependent rows, including
-- repeated query positions, do not require separate pivots.
theorem project (p : Public Data F) (s : Wide F) :
    ∃ k : Pads F → Pads F, LinearMap k ∧ (∀ r, Quiet p s (k r)) ∧
      ∀ r, Quiet p s r → k r = r := by
  obtain ⟨solve,lin,use,hit⟩ := eliminate (matrix p) (matrixLinear p) (fixed s)
  refine ⟨fun r => axpy 1 r (solve (matrix p r)),?_,?_,?_⟩
  · intro a r t
    dsimp only; rw [matrixLinear p,lin]
    funext i; unfold axpy; grind
  · intro r q hq
    rw [matrixLinear p]
    unfold axpy
    rw [hit r q hq]; grind
  · intro r hr
    have eq : solve (matrix p r) = solve (fun _ => 0) := use _ _ hr
    have z := lin 1 (fun _ => 0) (fun _ => 0)
    have e : axpy (1:F) (fun _ : Q F => 0) (fun _ => 0) = fun _ => 0 := by
      funext i; unfold axpy; grind
    rw [e] at z
    dsimp only; rw [eq]
    funext i
    have := congrFun z i
    unfold axpy at *
    grind

def action (p : Public Data F) (s : Wide F) (k : Pads F → Pads F) (x : F) :
    MapTo Slot F := fun r j => matrix p (k r) (moving s x j)

omit [IsCharP F 2] in
theorem actionLin (p : Public Data F) (s : Wide F) (k : Pads F → Pads F)
    (lin : LinearMap k) (x : F) : LinearMap (action p s k x) := by
  intro a u v
  funext j
  unfold action
  rw [lin,matrixLinear p]
  rfl

theorem exceptionalValues (p : Public Data F) (s : Wide F)
    (ref : independent p s 0) (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬independent p s x) : xs.length ≤ 15 := by
  obtain ⟨k,lin,quiet,idk⟩ := project p s
  let a := action p s k 0
  let d (j : Slot) : Q F :=
    ⟨rows (if isQuad j then quadratic else constant)
      ((s.cells (roundOf j)).map direction),0⟩
  let b : MapTo Slot F := fun r j => matrix p (k r) (d j)
  have bl : LinearMap b := by
    intro c u v; funext j; unfold b; rw [lin,matrixLinear p]; rfl
  have base : Full a := by
    intro y
    obtain ⟨r,h,q⟩ := ref y
    exact ⟨r,by unfold a action; rw [idk r h]; exact funext q⟩
  have eq (x : F) : action p s k x = pencil a b x := by
    funext r j
    exact affine (mix p.mixer (fun _ => 0) (k r)) (s.cells (roundOf j)) x
      (if isQuad j then quadratic else constant) (by split <;> simp)
  have h := pencilBound (List.finRange 15) List.mem_finRange a b
    (actionLin p s k lin 0) bl base xs nd (by
      intro x hx h
      rw [← eq] at h
      apply bad x hx
      intro y
      obtain ⟨r,e⟩ := h y
      exact ⟨k r,quiet r,fun j => congrFun e j⟩)
  simpa only [List.length_finRange] using h

variable [DecidableEq F]

theorem jointCheck (p : Public Data F) (g : Claim Data F) (s : Wide F) (x : F)
    (sol : ∃ w, plain w g.weights = g.target)
    (ok : checkRows p.mixer g (fixed s) = true)
    (rank : independent p s x) (last : Closing s x (anchor p g)) :
    checkRows p.mixer g (wire s x) = true := by
  apply derivedCheck p g (freeRows s x) _ sol
  · apply (checkExact p g _ sol).2
    intro w hw
    obtain ⟨r,h⟩ := (checkExact p g _ sol).1 ok w hw
    obtain ⟨t,quiet,hit⟩ := rank fun j =>
      (moving s x j).offset + dot (mix p.mixer w r) (moving s x j).row
    have sum (q : Q F) : dot (mix p.mixer w (add r t)) q.row =
        dot (mix p.mixer w r) q.row + matrix p t q := by
      rw [Joint.split,mixed]; rfl
    refine ⟨add r t,?_⟩
    intro q hq
    unfold Holds
    rw [sum]
    rcases List.mem_append.mp hq with e|e
    · rw [quiet q e,h q e]; grind
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp e
      rw [hit]; grind
  · intro q hq
    rcases slots s x q hq with h|⟨j,rfl⟩|rfl
    · exact Derived.given (List.mem_append_left _ h)
    · exact Derived.given (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · exact close s x _ last

-- The reference coefficient is encoded by the intercepts of the lines.
-- It need not be the coefficient zero in the actual transcript.
theorem jointExceptions (p : Public Data F) (g : Claim Data F) (s : Wide F)
    (sol : ∃ w, plain w g.weights = g.target)
    (ok : checkRows p.mixer g (fixed s) = true)
    (ref : independent p s 0) (last : ∀ x, Closing s x (anchor p g))
    (a : Alphabet F) :
    count a.elems (fun x => checkRows p.mixer g (wire s x) ≠ true) ≤ 15 := by
  classical
  apply exceptionalValues p s ref _ (List.Nodup.sublist List.filter_sublist a.nd)
  intro x hx rank
  exact (@_root_.of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2) (jointCheck p g s x sol ok rank (last x))

-- Keep only the pad contribution to a row. Attach one distinct payload
-- coordinate per moving slot using the same anchor correction as the PCS.
-- Requiring solvability for every synthetic payload tests surjectivity.
def padRow (m : Mixer Data F) : R F → R F
| [] => []
| (.inl i,a)::qs => (.inl i,a)::padRow m qs
| (.inr i,a)::qs => (.inl (m.anchor i),a*m.scale i)::padRow m qs

omit [DecidableEq F] [IsCharP F 2] in
theorem padEval (m : Mixer Data F) (r : Pads F) (w : Data → F) (qs : R F) :
    dot (mix m w r) (padRow m qs) = noise m r qs := by
  unfold noise
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨i,a⟩
    cases i <;> simp only [padRow,dot,mix,ih] <;> grind

def marker (j : Slot) : Data := (0,⟨j.val,by omega⟩)

def probe (p : Public Data F) (s : Wide F) : List (Q F) :=
  ((fixed s).map fun q => ⟨padRow p.mixer q.row,0⟩) ++
  List.ofFn fun j => ⟨extend p.mixer [(marker j,1)] ++
    padRow p.mixer (moving s 0 j).row,0⟩

def testRank (p : Public Data F) (s : Wide F) :=
  checkRows p.mixer ⟨[],0⟩ (probe p s)

theorem testExact (p : Public Data F) (s : Wide F) :
    testRank p s = true ↔ independent p s 0 := by
  rw [testRank,checkExact p _ _ ⟨fun _ => 0,rfl⟩]
  constructor
  · intro h y
    let w : Data → F := fun i => if e : i.2.val < 15 then y ⟨i.2.val,e⟩ else 0
    have val (j : Slot) : w (marker j) = y j := by simp [w,marker,j.isLt]
    obtain ⟨r,ok⟩ := h w rfl
    refine ⟨r,?_,?_⟩
    · intro q hq
      have e := ok _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
      simp only [Holds,padEval] at e
      exact e
    · intro j
      have e := ok _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
      simp only [Holds,Opening.appendDot,corrected,plain,val,padEval] at e
      unfold matrix; grind
  · intro h w _
    obtain ⟨r,quiet,hit⟩ := h fun j => w (marker j)
    refine ⟨r,?_⟩
    intro q hq
    rcases List.mem_append.mp hq with a|a
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp a
      simp only [Holds,padEval]
      exact quiet q mem
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp a
      have e := hit j
      unfold matrix at e
      simp only [Holds,Opening.appendDot,corrected,plain,padEval,e]
      grind

open Transport
variable {E T : Type}

-- Group the simulator tapes by all randomness except one fresh batching
-- coefficient. Permutation below preserves multiplicities, including aborts.
abbrev Family (E F : Type) := F → E × View Data F

-- The two checks are finite specifications. Neither is known to pass
-- for every choice of the fixed rows. In particular, matching lengths
-- alone says nothing about row contents or the law of the batch draws.
def complete (b : Basis F) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) (f : Family E F) :=
  ∃ (p : Public Data F) (g : Claim Data F) (s : Wide F),
    (∃ w, plain w g.weights = g.target) ∧
    checkRows p.mixer g (fixed s) = true ∧ testRank p s = true ∧
    ∀ x, Closing s x (anchor p g) ∧
      (env.setup (f x).1).mixer = p.mixer ∧
      opening b (env.setup (f x).1) (f x).2 (path (f x).1 (f x).2) = g ∧
      responses (env.setup (f x).1) (f x).2 = wire s x

def residual (b : Basis F) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) (draws : E → View Data F → List F)
    (t : E × View Data F) :=
  Full (stage (env.setup t.1).mixer (draws t.1 t.2) 0) ∧
    (checkedEnv b env path).good t.1 t.2 ≠ true

open scoped Classical in
theorem familyBound (b : Basis F) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) (draws : E → View Data F → List F)
    (a : Alphabet F) (f : Family E F)
    (cert : (∃ x, Full (stage (env.setup (f x).1).mixer (draws (f x).1 (f x).2) 0)) →
      complete b env path f) :
    count (a.elems.map f) (residual b env path draws) ≤ 15 := by
  classical
  unfold count
  rw [List.filter_map,List.length_map]
  by_cases ex : ∃ x, Full (stage (env.setup (f x).1).mixer (draws (f x).1 (f x).2) 0)
  · obtain ⟨p,g,s,sol,ok,ref,matchRows⟩ := cert ex
    have rank0 := (testExact p s).mp ref
    apply exceptionalValues p s rank0 _ (List.Nodup.sublist List.filter_sublist a.nd)
    intro x hx rank
    have h : residual b env path draws (f x) := _root_.of_decide_eq_true (List.mem_filter.mp hx).2
    obtain ⟨last,m,op,qs⟩ := matchRows x
    apply h.2
    simp only [checkedEnv,m,op,qs]
    exact jointCheck p g s x sol ok rank last
  · have h : ∀ x, ¬residual b env path draws (f x) := fun x hx => ex ⟨x,hx.1⟩
    simp [Function.comp_def,h]
    have z : (a.elems.filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    rw [z]; exact Nat.zero_le _

theorem remainingBound (b : Basis F) (u : Uniform F) (es : List E)
    (env : Surrounding E Data F T) (path : E → View Data F → Path Data F)
    (draws : E → View Data F → List F) (a : Alphabet F) (size : a.elems.length = 2^128)
    (fs : List (Family E F)) (rest : List (E × View Data F))
    (dist : (views u es env).Perm (fs.flatMap (fun f => a.elems.map f) ++ rest))
    (cert : ∀ f ∈ fs, (∃ x, Full (stage (env.setup (f x).1).mixer (draws (f x).1 (f x).2) 0)) →
      complete b env path f) :
    2^128 * remaining u es (checkedEnv b env path) draws ≤
      15 * (es.length * u.coins.length - rest.length) + 2^128 * rest.length := by
  classical
  rw [← viewCount u es env,dist.length_eq]
  change 2^128 * count (views u es env) (residual b env path draws) ≤ _
  unfold count
  rw [(dist.filter _).length_eq,List.filter_append,List.length_append,List.length_append,
    Nat.add_sub_cancel,Nat.mul_add]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
  have len : (fs.flatMap (fun f => a.elems.map f)).length = fs.length * 2^128 := by
    simp only [List.length_flatMap,List.length_map,sumConst,size]
  rw [len]
  have bd : ∀ l : List (Family E F), (∀ f ∈ l, f ∈ fs) →
      count (l.flatMap (fun f => a.elems.map f)) (residual b env path draws) ≤ l.length * 15 := by
    intro l
    induction l with
    | nil => simp [count]
    | cons f l ih =>
      intro sub
      have H := familyBound b env path draws a f (cert f (sub f (by simp)))
      have K := ih (fun g hg => sub g (by simp [hg]))
      simp only [count,List.flatMap_cons,List.filter_append,List.length_append,List.length_cons,
        Nat.succ_mul] at H K ⊢
      omega
  have H := Nat.mul_le_mul_left (2^128) (bd fs (fun _ h => h))
  unfold count at H
  rw [Nat.mul_comm fs.length 15,← Nat.mul_assoc,Nat.mul_comm (2^128) 15,Nat.mul_assoc,
    Nat.mul_comm (2^128) fs.length] at H
  exact H

-- Combine the two counts on the same simulator space. The unclassified
-- tapes are charged at their full mass. The two permutations need not put
-- the tapes in the same order.
theorem totalBound (b : Basis F) (u : Uniform F) (es : List E)
    (env : Surrounding E Data F T) (path : E → View Data F → Path Data F)
    (draws : E → View Data F → List F) (a : Alphabet F) (size : a.elems.length = 2^128)
    (ms : List (Mixer Data F)) (legal : ∀ m ∈ ms, Legal m)
    (folds : ((views u es env).map (sampleOf env draws)).Perm (ms.flatMap (fresh a)))
    (fs : List (Family E F)) (rest : List (E × View Data F))
    (dist : (views u es env).Perm (fs.flatMap (fun f => a.elems.map f) ++ rest))
    (cert : ∀ f ∈ fs, (∃ x, Full (stage (env.setup (f x).1).mixer (draws (f x).1 (f x).2) 0)) →
      complete b env path f) :
    2^128 * badPaths u es (checkedEnv b env path) ≤
      2063 * (es.length * u.coins.length) + (2^128 - 15) * rest.length := by
  have first := freshLoss u es (checkedEnv b env path) draws a size ms legal folds
  have second := remainingBound b u es env path draws a size fs rest dist cert
  have le : rest.length ≤ es.length * u.coins.length := by
    rw [← viewCount u es env,dist.length_eq,List.length_append]
    omega
  rw [Nat.mul_sub] at second
  rw [Nat.sub_mul]
  omega

end Layer.Schedule

namespace Layer.Salted
open Lean.Grind Joint Coverage Opening Transport Schedule
variable {I S R H F T : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]
  [Field F] [IsCharP F 2] [DecidableEq F]

-- Counts use the same denominator as replayBound. A small end-to-end
-- error requires a separate bound on rest for the actual transcript.
theorem scheduleReplay (s : Seeds I S) (l : Universe I S R H) (u : Uniform F)
    (a : PublicReplay I S R H F T) (w : Tape I S R H → Secret Data F)
    (make : Joint.Coins F → Session I S R H T)
    (ok : ∀ e, ∀ c ∈ u.coins, Matches a w make e c)
    (qs qh : Nat) (sizes : Limits s l)
    (budget : ∀ c ∈ u.coins, Within s l qs qh (make c))
    (b : Basis F) (law : ∀ x, b.tr x = partialTrace x 128)
    (path : Tape I S R H → View Data F → Path Data F)
    (inputs : ∀ e v, Reachable u (a.setup e) v →
      (checkedEnv b a.env path).good e v = true →
      ∃ h A B, Inputs b (a.setup e) (w e) v (path e v) h A B)
    (positive : 0 < (publicTapes s l).length * u.coins.length)
    (leaves : l.ids.length = wideLeaves)
    (draws : Tape I S R H → View Data F → List F)
    (alpha : Alphabet F) (size : alpha.elems.length = 2^128)
    (ms : List (Mixer Data F)) (legal : ∀ m ∈ ms, Legal m)
    (dist : ((views u (publicTapes s l) a.env).map (sampleOf a.env draws)).Perm
      (ms.flatMap (fresh alpha)))
    (fs : List (Family (Tape I S R H) F))
    (rest : List (Tape I S R H × View Data F))
    (grouped : (views u (publicTapes s l) a.env).Perm
      (fs.flatMap (fun f => alpha.elems.map f) ++ rest))
    (cert : ∀ f ∈ fs, (∃ x, Full (stage (a.env.setup (f x).1).mixer (draws (f x).1 (f x).2) 0)) →
      complete b a.env path f) (test : T → Bool) :
    let es := publicTapes s l
    let real := (u.coins.map make).flatMap (realGame s l)
    let sim := simulator u es a.env
    0 < sim.length ∧ real.length = sim.length ∧
      Near (2^256 * hits real test) (2^256 * hits sim test)
        (sim.length * (2 * (1 + qs) + 589824 * (589823 + qh)) +
          2^128 * (2063 * sim.length + (2^128 - 15) * rest.length)) := by
  obtain ⟨pos,eq,h⟩ := replayBound s l u a w make ok qs qh sizes budget b law path inputs
    positive test
  refine ⟨pos,eq,?_⟩
  rw [leaves,wideCost] at h
  have loss := totalBound b u (publicTapes s l) a.env path draws alpha size ms legal dist
    fs rest grouped cert
  rw [← simSize u (publicTapes s l) a.env] at loss
  have bound := Nat.mul_le_mul_left (2^128) loss
  rw [← Nat.mul_assoc,← Nat.pow_add] at bound
  unfold Near at *
  omega

#print axioms exceptionalValues
#print axioms jointCheck
#print axioms remainingBound
#print axioms totalBound

#print axioms testExact
#print axioms scheduleReplay
end Layer.Salted
