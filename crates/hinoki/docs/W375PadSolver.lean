/- After W375Pivots and W375FiberBudget. Compute one pad correction
   for all rows together. A disabled pad stays zero. Zero and dependent
   rows are allowed. This is a finite specification, not a fast solver. -/
import W375Pivots
import W375FiberBudget
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def mask (use : Pad → Bool) (r : Pads F) : Pads F :=
  fun i => if use i then r i else 0

def eval (p : Public Data F) (use : Pad → Bool) (r : Pads F) :=
  matrix p (mask use r)

omit [IsCharP F 2] [DecidableEq F] in
theorem evalLin (p : Public Data F) (use : Pad → Bool) : LinearMap (eval p use) := by
  intro k u v
  have eq : mask use (axpy k u v) = axpy k (mask use u) (mask use v) := by
    funext i; simp only [mask,axpy]; split <;> grind
  unfold eval; rw [eq,matrixLinear]

def pick (p : Public Data F) (use : Pad → Bool) (q : Q F) :=
  (List.finRange 2048).find? (fun i => eval p use (unitVec i) q != 0)

def reduce (p : Public Data F) (use : Pad → Bool) (q : Q F) (i : Pad) (t : Q F) :=
  combine (eval p use (unitVec i) t * (eval p use (unitVec i) q)⁻¹) q t

def solve (p : Public Data F) (use : Pad → Bool) : List (Q F) → Z F → Pads F
  | [], _ => fun _ => 0
  | q::qs, z =>
    match pick p use q with
    | none => solve p use qs z
    | some i =>
      let r := solve p use (qs.map (reduce p use q i)) z
      let k := (dot z q.row + eval p use r q) * (eval p use (unitVec i) q)⁻¹
      axpy k (unitVec i) r
termination_by qs _ => qs.length
decreasing_by all_goals simp

def Matches (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) (z : Z F) (r : Pads F) :=
  ∀ q ∈ qs, eval p use r q = dot z q.row

theorem recover (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) (z : Z F)
    (r : Pads F) (h : Matches p use qs z r) : Matches p use qs z (solve p use qs z) := by
  generalize hn : qs.length = n
  induction n generalizing qs with
  | zero => have : qs = [] := List.eq_nil_of_length_eq_zero hn; simp [this,Matches]
  | succ n ih =>
    cases qs with

    | nil => simp at hn
    | cons q qs =>
      rw [solve]
      split
      next miss =>
        have zero (u : Pads F) : eval p use u q = 0 :=
          zeroOnBasis (List.finRange 2048) (fun b => eval p use b q)
            (fun k a b => congrFun (evalLin p use k a b) q)
            (fun i => by
              have e := List.find?_eq_none.mp miss i (List.mem_finRange i)
              simpa using e) u (fun i hi => (hi (List.mem_finRange i)).elim)
        intro t ht
        rcases List.mem_cons.mp ht with rfl|mem
        · rw [zero,← h t (by simp),zero]
        · exact ih qs (fun a ha => h a (by simp [ha])) (by simpa using hn) t mem
      next i hit =>
        let l := qs.map (reduce p use q i)
        have nz : eval p use (unitVec i) q ≠ 0 := by
          unfold pick at hit; have e := List.find?_some hit; exact bne_iff_ne.mp e
        have sub : Matches p use l z r := by
          intro t ht
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
          have u := h q (by simp)
          have v := h a (by simp [ha])
          simp only [reduce,combine,eval,matrix,noise,linRow] at u v ⊢
          rw [u,v]
        have prev := ih l sub (by simpa [l] using hn)
        let b := solve p use l z
        let k := (dot z q.row + eval p use b q) * (eval p use (unitVec i) q)⁻¹
        change Matches p use _ z (axpy k (unitVec i) b)
        intro t ht
        rw [evalLin]; simp only [axpy]
        rcases List.mem_cons.mp ht with e|mem
        · subst t; have := Field.inv_mul_cancel nz; unfold k; grind
        · have e := prev _ (List.mem_map_of_mem (f:=reduce p use q i) mem)
          change eval p use b (reduce p use q i t) = _ at e
          simp only [reduce,combine,eval,matrix,noise,linRow] at e
          unfold k eval matrix noise; grind

omit [IsCharP F 2] in
theorem solveLin (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) :
    LinearMap (solve p use qs) := by
  generalize hn : qs.length = n
  induction n generalizing qs with
  | zero =>
    have : qs = [] := List.eq_nil_of_length_eq_zero hn
    intro k u v; funext i; simp only [this,solve,axpy]; grind
  | succ n ih =>
    cases qs with
    | nil => simp at hn
    | cons q qs =>
      intro k u v
      simp only [solve]
      split
      next => exact ih qs (by simpa using hn) k u v
      next i _ =>
        have h := ih (qs.map (reduce p use q i)) (by simpa using hn) k u v
        funext j
        simp only [h,dotAdd]; rw [evalLin p use k]; simp only [axpy]; grind

def test (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) :=
  coords.all fun i => qs.all fun q =>
    decide (eval p use (solve p use qs (unitVec i)) q = dot (unitVec i) q.row)

theorem testExact (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) :
    test p use qs = true ↔ CoversRows qs (eval p use) := by
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h z
    refine ⟨solve p use qs z,?_⟩
    intro q hq
    let f := fun w => eval p use (solve p use qs w) q + dot w q.row
    have hz : f z = 0 := by
      apply zeroOnBasis coords f _ _ z (fun i hi => (hi (memCoords i)).elim)
      · intro k u v; unfold f; rw [solveLin,evalLin,dotAdd]; unfold axpy; grind
      · intro i; unfold f; rw [h i (memCoords i) q hq]; grind
    unfold f at hz; grind
  · intro h i _
    obtain ⟨r,hr⟩ := h (unitVec i)
    exact recover p use qs _ r hr

#print axioms recover
#print axioms testExact
end Layer.Direct.Witness
