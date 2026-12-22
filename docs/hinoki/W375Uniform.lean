/- Joint hiding in the independent field experiment. Check after W375Target.
   Hold the mixer fixed. The public test at multiplier zero is independent
   of the witness and the target weights. The test is a finite specification,
   not a practical enumeration algorithm for a 128-bit field. -/
import W375Target
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening Schedule
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
attribute [local irreducible] gather msg novel deepRow cellsAt weights

-- Public offsets from any representative of the opening fibre. There is
-- no need to compute a response using the following verifier challenge.
def offset (p : Public Data F) (w : Data → F) (q : Q F) : Q F :=
  ⟨q.row,signal p.mixer w q.row⟩

def schedule (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (d : Draws F)
    (w : Data → F) (x : F) :=
  (wire (wide bits d (targetVec p.mixer g)) x).map (offset p w)

theorem shift (p : Public Data F) (g : Claim Data F) (w : Data → F)
    (hw : plain w g.weights = g.target) (qs : List (Q F))
    (lift : ∀ a, plain a g.weights = 0 → ∃ r, ∀ q ∈ qs, dot (mix p.mixer a r) q.row = 0) :
    checkRows p.mixer g (qs.map (offset p w)) = true := by
  apply (checkExact p g _ ⟨w,hw⟩).2
  intro b hb
  obtain ⟨r,h⟩ := lift (axpy 1 b w) (by rw [plainLin g,hb,hw]; grind)
  refine ⟨r,?_⟩
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  have e := h q hq
  rw [mixed,signalLin] at e
  change dot (mix p.mixer b r) q.row = signal p.mixer w q.row
  rw [mixed]; grind

-- Check all fixed rows against arbitrary payloads. This stronger test
-- avoids a dependence on the target, even when the claim was chosen
-- after the binding evaluations.
def fixedOK (p : Public Data F) (s : Wide F) :=
  checkRows p.mixer ⟨[],0⟩ (fixed s)

theorem correction (p : Public Data F) (s : Wide F) (x : F)
    (h : fixedOK p s = true) (rank : independent p s x) (a : Data → F) :
    ∃ u, (∀ q ∈ fixed s, Holds (mix p.mixer a u) q) ∧
      ∀ j, Holds (mix p.mixer a u) (moving s x j) := by
  obtain ⟨r,hr⟩ := (checkExact p ⟨[],0⟩ _ ⟨a,rfl⟩).1 h a rfl
  obtain ⟨t,quiet,hit⟩ := rank fun j =>
    (moving s x j).offset + dot (mix p.mixer a r) (moving s x j).row
  have sum (q : Q F) : dot (mix p.mixer a (add r t)) q.row =
      dot (mix p.mixer a r) q.row + matrix p t q := by
    rw [Joint.split,mixed]; rfl
  refine ⟨add r t,?_,?_⟩
  · intro q hq
    unfold Holds
    rw [sum,quiet q hq,hr q hq]; grind
  · intro j; unfold Holds; rw [sum,hit]; grind

-- A direct use of the concrete recurrence replaces the abstract Closing
-- and protocol-row hypotheses of Schedule.jointCheck.
theorem checked (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (d : Draws F)
    (w : Data → F) (hw : plain w g.weights = g.target) (x : F)
    (h : fixedOK p (wide bits d (targetVec p.mixer g)) = true)
    (rank : independent p (wide bits d (targetVec p.mixer g)) x) :
    checkRows p.mixer g (schedule p g bits d w x) = true := by
  apply shift p g w hw
  intro a ha
  obtain ⟨u,f,m⟩ := correction _ _ _ h rank a
  refine ⟨u,?_⟩
  intro q hq
  have e := forced bits d _ x _ (initVan p.mixer g a u ha) f m q hq
  have off : q.offset = 0 := by
    rcases slots _ _ _ hq with hf|⟨j,rfl⟩|rfl
    · simp only [fixed,block,List.mem_append,List.mem_flatMap,List.mem_ofFn] at hf
      rcases hf with ((((((⟨i,rfl⟩|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩) <;> rfl
    · rfl
    · rfl
  exact e.trans off

omit [IsCharP F 2] [DecidableEq F] in
theorem intercept (bits : Nat → F) (d : Draws F) (v w : Vec F) (n i : Nat) :
    (weights bits d v n i).base = (weights bits d w n i).base := by
  induction n generalizing i with
  | zero => simp only [weights]
  | succ n ih =>
    simp only [weights,update,ih]
    split <;> rfl

omit [IsCharP F 2] in
theorem zeroRows (bits : Nat → F) (d : Draws F) (v w : Vec F) (j : Slot) :
    moving (wide bits d v) 0 j = moving (wide bits d w) 0 j := by
  have eq (i k : Nat) :
      (weights bits d v i k).eval 0 = (weights bits d w i k).eval 0 := by
    simp only [Line.eval,intercept bits d v w]; grind
  simp only [moving,poly,wide,cellsAt,List.map_map,Function.comp_def,atPoint,eq]

def passes (p : Public Data F) (bits : Nat → F) (d : Draws F) :=
  let s := wide bits d (fun _ => 0)
  fixedOK p s && testRank p s

theorem reference (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (ok : passes p bits d = true) (v : Vec F) :
    fixedOK p (wide bits d v) = true ∧ independent p (wide bits d v) 0 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨a,?_⟩
  intro y
  obtain ⟨r,q,h⟩ := (testExact p (wide bits d (fun _ => 0))).1 b y
  refine ⟨r,q,fun j => ?_⟩
  rw [zeroRows bits d v (fun _ => 0)]
  exact h j

theorem atMostFifteen (a : Alphabet F) (p : Public Data F) (g : Claim Data F)
    (bits : Nat → F) (d : Draws F) (ok : passes p bits d = true)
    (w : Data → F) (hw : plain w g.weights = g.target) :
    count a.elems (fun x => checkRows p.mixer g (schedule p g bits d w x) ≠ true) ≤ 15 := by
  classical
  obtain ⟨h,ref⟩ := reference p bits d ok (targetVec p.mixer g)
  apply exceptionalValues p _ ref _ (List.Nodup.sublist List.filter_sublist a.nd)
  intro x hx rank
  exact (@_root_.of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2)
    (checked p g bits d w hw x h rank)


-- Each Draws value has the same probability. The two increasing position
-- vectors therefore describe uniform subsets without replacement. The
-- initial target multiplier is the independent second component.
structure Experiment (F : Type) [Field F] where
  field : Alphabet F
  size : field.elems.length = 2^128
  draws : List (Draws F)
  distinct : draws.Nodup
  exhaustive : ∀ d, d ∈ draws
  positive : 0 < draws.length
  pads : List (Pads F)
  unique : pads.Nodup
  allPads : ∀ r, r ∈ pads

def trials (a : Alphabet F) (ds : List (Draws F)) :=
  ds.flatMap fun d => a.elems.map (fun x => (d,x))

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem trialCount (a : Alphabet F) (ds : List (Draws F)) :
    (trials a ds).length = ds.length * a.elems.length := by
  simp only [trials,List.length_flatMap,List.length_map,sumConst]

def accepts (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (w : Data → F)
    (t : Draws F × F) := checkRows p.mixer g (schedule p g bits t.1 w t.2)

-- Count every failed reference test, with its full original mass. There
-- is no promise about passing the test, including on degenerate challenges.
def rejected (p : Public Data F) (bits : Nat → F) (ds : List (Draws F)) :=
  hits ds fun d => !(passes p bits d)

def allowance (p : Public Data F) (bits : Nat → F) (ds : List (Draws F)) :=
  15 * ds.length + (2^128 - 15) * rejected p bits ds

theorem jointFailure (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w : Data → F) (hw : plain w g.weights = g.target)
    (a : Alphabet F) (size : a.elems.length = 2^128) (ds : List (Draws F)) :
    hits (trials a ds) (fun t => !(accepts p g bits w t)) ≤ allowance p bits ds := by
  classical
  induction ds with
  | nil => simp [hits,trials,allowance,rejected]
  | cons d ds ih =>
    have bd : (a.elems.filter (fun x => !(accepts p g bits w (d,x)))).length ≤
        if passes p bits d then 15 else 2^128 := by
      split
      next h =>
        have lim := atMostFifteen a p g bits d h w hw
        unfold count at lim
        refine Nat.le_trans (Nat.le_of_eq (congrArg List.length ?_)) lim
        apply List.filter_congr
        intro x _
        simp [accepts]
      next => exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq size)
    simp only [trials,List.flatMap_cons,hits,List.filter_append,List.filter_map,List.length_map,
      List.length_append,Function.comp_def,allowance,rejected,List.length_cons] at ih ⊢
    cases e : passes p bits d <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,List.length_cons] at bd ⊢ <;> omega

#print axioms jointFailure
end Layer.Concrete
