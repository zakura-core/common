/- After W375FixedWitness. Extend a common correction by one row.
   A dependent row costs nothing. For an independent row only one
   projected coordinate needs a new pad correction. -/
import W375FixedWitness
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def direction (qs : List (Q F)) (i : Addr Data) := projectRows qs (unitVec i)

def step (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) (q : Q F) :=
  match pickCoord (projectRows qs) q with
  | none => true
  | some i =>
    let z := direction qs i
    let r := solve p use (q::qs) z
    (q::qs).all fun t => decide (eval p use r t = dot z t.row)

theorem stepExact (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) (q : Q F) :
    CoversRows (q::qs) (eval p use) ↔ CoversRows qs (eval p use) ∧ step p use qs q := by
  constructor
  · intro cov
    constructor
    · intro z; obtain ⟨r,h⟩ := cov z
      exact ⟨r,fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
    · unfold step; split
      · rfl
      next i _ =>
        obtain ⟨r,h⟩ := cov (direction qs i)
        simp only [List.all_eq_true,decide_eq_true_eq]
        exact recover _ _ _ _ r h
  · rintro ⟨cov,pass⟩ z
    obtain ⟨r,hr⟩ := cov z
    unfold step at pass
    split at pass
    next miss =>
      refine ⟨r,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e | mem
      · subst t
        let w := mix p.mixer (fun _ => 0) (mask use r)
        have quiet : Silent qs (axpy 1 w z) := by
          intro a ha
          have hw : dot w a.row = dot z a.row := hr a ha
          rw [dotAdd,hw]; grind
        have h := BatchLine.redundant (projection qs) miss _ quiet
        rw [dotAdd] at h
        change dot w q.row = _
        grind
      · exact hr t mem
    next i hit =>
      let a := direction qs i
      let b := solve p use (q::qs) a
      simp only [List.all_eq_true,decide_eq_true_eq] at pass
      have hb : Matches p use (q::qs) a b := pass
      have nz : dot a q.row ≠ 0 := pivotNonzero hit
      let c := (dot z q.row + eval p use r q) * (dot a q.row)⁻¹
      refine ⟨axpy c b r,?_⟩
      intro t ht
      rw [evalLin p use c]
      simp only [axpy,hb t ht]
      rcases List.mem_cons.mp ht with e | mem
      · subst t; have := Field.inv_mul_cancel nz; unfold c; grind
      · have h : dot a t.row = 0 := (projection qs).quiet _ t mem
        rw [h,hr t mem]; grind

-- Check the fixed rows first, then insert the selected sumcheck rows
-- without changing scales or resetting the reserved pad.
def extendTests (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) :
    List (Q F) → Bool
  | [] => true
  | q::ts => extendTests p use qs ts && step p use (ts ++ qs) q

theorem extendExact (p : Public Data F) (use : Pad → Bool) (qs ts : List (Q F)) :
    CoversRows (qs ++ ts) (eval p use) ↔
      test p use qs = true ∧ extendTests p use qs ts = true := by
  have swap : CoversRows (qs ++ ts) (eval p use) ↔ CoversRows (ts ++ qs) (eval p use) := by
    simp only [CoversRows,List.mem_append,or_comm]
  rw [swap,testExact]
  clear swap
  induction ts with
  | nil => simp [extendTests]
  | cons q ts ih =>
    rw [List.cons_append,stepExact,propext ih,extendTests,Bool.and_eq_true,and_assoc]

-- The same candidate must pass both stages. The first candidate
-- covering the fixed rows need not extend to the moving rows.
theorem stagedSearch (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) (use : Pad → Bool)
    {n : Nat} (le : n ≤ 15) (J : Fin n → Slot) (t : F) :
    let s := wide bits d (key p g v)
    let ts := List.ofFn (fun i => moving s t (J i))
    succeeds (selectedRows p g (key p g v) s le J t) v use ↔
      ∃ w ∈ variants p g v (List.finRange 2048),
        key p g w = key p g v ∧ test (setScales p w) use (fixed s) = true ∧
        extendTests (setScales p w) use (fixed s) ts = true := by
  intro s ts
  change (∃ w, search p g v use (fixed s ++ ts) = some w) ↔ _
  rw [exactSearch]
  constructor
  · rintro ⟨u,e,c⟩
    obtain ⟨a,ha,b,hb,ok,agree⟩ := restrictTo p g v use _ (List.finRange 2048) u e c
    have eq : a = b := funext fun j => agree j (List.mem_finRange _)
    subst b
    exact ⟨a,ha,hb,(extendExact _ _ _ _).mp ok⟩
  · rintro ⟨w,_,e,h⟩
    exact ⟨w,e,(extendExact _ _ _ _).mpr h⟩

#print axioms extendExact
#print axioms stagedSearch

end Layer.Direct.Witness
