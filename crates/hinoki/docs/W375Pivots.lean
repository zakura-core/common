/- Build after W375BatchRank. Project the original 65,536 coordinates
   onto the common kernel of a list of rows. A redundant fixed row is
   harmless. Each of the fifteen additional rows must supply a pivot.
   This is a finite Lean specification, not a fast matrix implementation. -/
import W375BatchRank
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def coords : List (Addr Data) :=
  (List.finRange 2048).map Sum.inl ++ dataSlots.map Sum.inr

theorem memCoords (i : Addr Data) : i ∈ coords := by
  cases i with
  | inl j => exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,dataMem j,rfl⟩)
attribute [local irreducible] coords

def Silent (qs : List (Q F)) (z : Z F) := ∀ q ∈ qs, dot z q.row = 0

structure Projection (qs : List (Q F)) (k : Z F → Z F) : Prop where
  lin : LinearMap k
  quiet : ∀ z, Silent qs (k z)
  keep : ∀ z, Silent qs z → k z = z

def pickCoord (k : Z F → Z F) (q : Q F) :=
  coords.find? fun i => dot (k (unitVec i)) q.row != 0

omit [IsCharP F 2] in
theorem pivotNonzero {k : Z F → Z F} {q : Q F} {i : Addr Data}
    (h : pickCoord k q = some i) : dot (k (unitVec i)) q.row ≠ 0 :=
  by unfold pickCoord at h; have e := List.find?_some h; exact bne_iff_ne.mp e

theorem redundant {qs : List (Q F)} {k : Z F → Z F} {q : Q F}
    (p : Projection qs k) (none : pickCoord k q = Option.none)
    (z : Z F) (hz : Silent qs z) : dot z q.row = 0 := by
  have zero (i : Addr Data) : dot (k (unitVec i)) q.row = 0 := by
    unfold pickCoord at none
    have e := List.find?_eq_none.mp none i (memCoords i)
    simpa using e
  rw [← p.keep z hz]
  exact zeroOnBasis coords (fun y => dot (k y) q.row)
    (by intro c a b; rw [p.lin,dotAdd]) zero z (fun i hi => (hi (memCoords i)).elim)

def kill (k : Z F → Z F) (q : Q F) (v z : Z F) :=
  axpy (dot (k z) q.row * (dot v q.row)⁻¹) v (k z)

def projectRows : List (Q F) → Z F → Z F
  | [] => id
  | q::qs =>
    let k := projectRows qs
    match pickCoord k q with
    | none => k
    | some i => kill k q (k (unitVec i))

theorem projection (qs : List (Q F)) : Projection qs (projectRows qs) := by
  induction qs with
  | nil => exact ⟨fun _ _ _ => rfl,fun _ _ h => (by cases h),fun _ _ => rfl⟩
  | cons q qs ih =>
    rw [projectRows]
    cases h : pickCoord (projectRows qs) q with
    | none =>
      refine ⟨ih.lin,?_,fun z hz => ih.keep z (fun t ht => hz t (List.mem_cons_of_mem _ ht))⟩
      intro z t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact redundant ih h _ (ih.quiet z)
      · exact ih.quiet z t mem
    | some i =>
      let v := projectRows qs (unitVec i)
      have nz : dot v q.row ≠ 0 := pivotNonzero h
      change Projection _ (kill (projectRows qs) q v)
      refine ⟨?_,?_,?_⟩
      · intro c a b
        funext j
        unfold kill
        rw [ih.lin,dotAdd]
        simp only [axpy]
        grind
      · intro z t ht
        unfold kill
        rw [dotAdd]
        rcases List.mem_cons.mp ht with rfl|mem
        · have := Field.inv_mul_cancel nz; grind
        · rw [ih.quiet z t mem,show dot v t.row = 0 from ih.quiet _ t mem]; grind
      · intro z hz
        have ez := ih.keep z (fun t ht => hz t (List.mem_cons_of_mem _ ht))
        funext j
        simp only [kill,ez,hz q (by simp),axpy]; grind

-- At step i look only at the fixed rows and earlier coefficients.
def earlierRows (s : Wide F) (n : Nat) :=
  ((List.finRange 15).filter (fun j => j.val < n)).map (moving s 0) ++ fixed s

def pivotAt (s : Wide F) (i : Slot) :=
  pickCoord (projectRows (earlierRows s i.val)) (moving s 0 i)

def independentTest (s : Wide F) :=
  (List.finRange 15).all fun i => (pivotAt s i).isSome

omit [IsCharP F 2] [DecidableEq F] in
theorem earlierIff (s : Wide F) (n : Nat) (z : Z F) :
    Silent (earlierRows s n) z ↔ Silent (fixed s) z ∧
      ∀ j : Slot, j.val < n → dot z (moving s 0 j).row = 0 := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_right _ hq),fun j hj =>
      h _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_filter.mpr
        ⟨List.mem_finRange j,decide_eq_true hj⟩,rfl⟩))⟩
  · rintro ⟨f,m⟩ q hq
    rcases List.mem_append.mp hq with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact m j (of_decide_eq_true (List.mem_filter.mp hj).2)
    · exact f _ h

-- Construct the message itself. The fallback is unreachable when
-- independentTest passes, as shown in realizePrefix.
def realize (s : Wide F) (y : Slot → F) : Nat → Z F
  | 0 => fun _ => 0
  | n+1 =>
    let z := realize s y n
    if hn : n < 15 then
      let i : Slot := ⟨n,hn⟩
      let v := projectRows (earlierRows s n) (unitVec ((pivotAt s i).getD (.inl 0)))
      let l := (moving s 0 i).row
      axpy ((y i + dot z l) * (dot v l)⁻¹) v z
    else z

theorem realizePrefix (s : Wide F) (y : Slot → F) (h : independentTest s = true)
    (n : Nat) (hn : n ≤ 15) :
    Silent (fixed s) (realize s y n) ∧
    ∀ j : Slot, j.val < n → dot (realize s y n) (moving s 0 j).row = y j := by
  rw [independentTest,List.all_eq_true] at h
  induction n with
  | zero => exact ⟨fun _ _ => zeroDot _,fun _ hj => by omega⟩
  | succ n ih =>
    let i : Slot := ⟨n,by omega⟩
    obtain ⟨f,m⟩ := ih (by omega)
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h i (List.mem_finRange i))
    let v := projectRows (earlierRows s n) (unitVec a)
    have nz : dot v (moving s 0 i).row ≠ 0 := pivotNonzero ha
    obtain ⟨vf,vm⟩ := (earlierIff s n v).1 ((projection _).quiet _)
    let k := (y i + dot (realize s y n) (moving s 0 i).row) * (dot v (moving s 0 i).row)⁻¹
    have eq : realize s y (n+1) = axpy k v (realize s y n) := by
      rw [realize,dite_eq_left (show n < 15 by omega)]
      simp only [i] at ha
      simp only [ha,Option.getD_some]
      rfl
    rw [eq]
    constructor
    · intro q hq; rw [dotAdd,vf q hq,f q hq]; grind
    · intro j hj
      rw [dotAdd]
      by_cases lt : j.val < n
      · rw [vm j lt,m j lt]; grind
      · have same : j = i := Fin.ext (by change j.val = n; omega)
        rw [same]
        have := Field.inv_mul_cancel nz
        unfold k; grind

theorem testIff (s : Wide F) : independentTest s = true ↔ Moves s := by
  constructor
  · intro h y
    obtain ⟨f,m⟩ := realizePrefix s y h 15 (by decide)
    exact ⟨realize s y 15,f,fun j => m j j.isLt⟩
  · rw [independentTest,List.all_eq_true]
    intro rank i _
    obtain ⟨z,f,m⟩ := rank (fun j => if j=i then 1 else 0)
    have sil : Silent (earlierRows s i.val) z := by
      apply (earlierIff _ _ _).2
      exact ⟨f,fun j hj => (m j).trans (ite_eq_right (by intro e; subst j; omega))⟩
    cases h : pivotAt s i with
    | some => rfl
    | none =>
      have a := redundant (projection (earlierRows s i.val)) (q:=moving s 0 i) h z sil
      rw [m,ite_eq_left rfl] at a
      grind

theorem concreteIndependence (bits : Nat → F) (d : Draws F) :
    independentTest (scheduleAt bits d) = true ↔ independentAt bits d :=
  testIff _

#print axioms concreteIndependence
end Layer.BatchLine
