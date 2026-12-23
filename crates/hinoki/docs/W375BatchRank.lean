/- After W375BatchLine. Realize the fifteen unit vectors by changes
   to the original message. Their linear combinations leave every
   fixed disclosure unchanged, even if some fixed rows coincide. -/
import W375BatchLine
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000

def basis (s : Wide F) (v : Slot → Z F) :=
  ∀ i, (∀ q ∈ fixed s, dot (v i) q.row = 0) ∧
    ∀ j, dot (v i) (moving s 0 j).row = if j=i then 1 else 0

def address (i : Slot) : Pad := ⟨i.val,by omega⟩

def combineSlots (v : Slot → Z F) (r : Pads F) : List Slot → Z F
  | [] => fun _ => 0
  | i::l => axpy (r (address i)) (v i) (combineSlots v r l)

omit [IsCharP F 2] [DecidableEq F] in
theorem dotAdd (x : F) (a b : Z F) (l : R F) :
    dot (axpy x a b) l = x*dot a l + dot b l := by
  induction l with
  | nil => simp only [dot]; grind
  | cons t l ih => cases t; simp only [dot,ih,axpy]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem zeroDot (l : R F) : dot (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => cases t; simp only [dot,ih]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem combineLin (v : Slot → Z F) (l : List Slot) :
    LinearMap (fun r => combineSlots v r l) := by
  intro x a b
  induction l with
  | nil => funext i; simp only [combineSlots,axpy]; grind
  | cons i l ih =>
    funext k
    have h := congrFun ih k
    simp only [combineSlots,axpy] at h ⊢
    grind

def liftSlots (v : Slot → Z F) (r : Pads F) := combineSlots v r (List.finRange 15)

def act (s : Wide F) (v : Slot → Z F) : MapTo Slot F :=
  fun r j => dot (liftSlots v r) (moving s 0 j).row

omit [IsCharP F 2] [DecidableEq F] in
theorem actLin (s : Wide F) (v : Slot → Z F) : LinearMap (act s v) := by
  intro x a b
  funext j
  simp only [act,liftSlots,combineLin v (List.finRange 15) x a b,dotAdd,axpy]

omit [IsCharP F 2] [DecidableEq F] in
theorem basisFull (s : Wide F) (v : Slot → Z F) (h : basis s v) : Full (act s v) := by
  intro y
  let r := fun p : Pad => if t : p.val < 15 then y ⟨p.val,t⟩ else 0
  refine ⟨r,?_⟩
  funext j
  have eq (l : List Slot) (nd : l.Nodup) :
      dot (combineSlots v r l) (moving s 0 j).row = if j ∈ l then y j else 0 := by
    induction l with
    | nil => simp [combineSlots,zeroDot]
    | cons i l ih =>
      obtain ⟨fresh,n⟩ := List.nodup_cons.mp nd
      rw [combineSlots,dotAdd,(h i).2,ih n]
      have val : r (address i) = y i := by simp [r,address,i.isLt]
      rw [val]
      by_cases e : j=i
      · subst j; simp [fresh] <;> grind
      · simp [e] <;> grind
  exact (eq _ (List.nodup_finRange 15)).trans (ite_eq_left (List.mem_finRange j))

omit [IsCharP F 2] [DecidableEq F] in
theorem quiet (s : Wide F) (v : Slot → Z F) (h : basis s v) (r : Pads F)
    (q : Q F) (hq : q ∈ fixed s) : dot (liftSlots v r) q.row = 0 := by
  unfold liftSlots
  generalize List.finRange 15 = l
  induction l with
  | nil => exact zeroDot _
  | cons i l ih => rw [combineSlots,dotAdd,(h i).1 _ hq,ih]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem basisIff (s : Wide F) : Moves s ↔ ∃ v, basis s v := by
  constructor
  · intro h
    have unit (i : Slot) := h (fun j => if j=i then 1 else 0)
    exact ⟨fun i => Classical.choose (unit i),fun i => Classical.choose_spec (unit i)⟩
  · rintro ⟨v,h⟩ y
    obtain ⟨r,e⟩ := basisFull s v h y
    exact ⟨liftSlots v r,quiet s v h r,fun j => congrFun e j⟩
def independentAt (bits : Nat → F) (d : Draws F) := Moves (scheduleAt bits d)

theorem lineLoss (bits : Nat → F) (d u : Draws F)
    (good : independentAt bits (along d u 0)) (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬independentAt bits (along d u x)) : xs.length ≤ 15 := by
  let s := scheduleAt bits (along d u 0)
  obtain ⟨v,h⟩ := (basisIff s).1 good
  let a := act s v
  let b : MapTo Slot F := fun r => axpy 1 (a r) (act (scheduleAt bits d) v r)
  have bl : LinearMap b := by
    intro k r t; funext i
    unfold b a
    rw [actLin,actLin]; unfold axpy; grind
  have bound := pencilBound (List.finRange 15) List.mem_finRange a b (actLin _ _) bl
    (basisFull s v h) xs nd (by
      intro x hx onto
      apply bad x hx
      intro y
      obtain ⟨r,e⟩ := onto y
      refine ⟨liftSlots v r,quiet s v h r,fun j => ?_⟩
      rw [movingAlong]
      have eq := congrFun e j
      simp only [pencil,b,a,act,s,axpy] at eq
      unfold interp; grind)
  simpa only [List.length_finRange] using bound

-- The unqualified statement for all sampled challenges is false.
-- At reference multiplier zero both zero pin weights force the
-- constant of the first round to vanish on every input.
theorem zeroPins (bits : Nat → F) (d : Draws F) (h : ∀ i, d.pinBatch i = 0) :
    ¬independentAt bits d := by
  intro rank
  obtain ⟨z,_,hit⟩ := rank (fun _ => 1)
  have val (i : Nat) : (weights bits d (fun _ => 0) 0 i).base = 0 := by
    simp only [weights,h]
    generalize List.finRange 2 = l
    induction l with
    | nil => rfl
    | cons j l ih => rw [W375Projection.sum,ih]; grind
  let w := weights bits d (fun _ => 0) 0
  have vanish (n : Nat) :
      dot z (rows constant ((cellsAt (msg d 0) w n).map (atPoint 0))) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rows,cellsAt] at ih ⊢
      simp only [List.range_succ,List.map_append,List.map_singleton,List.flatMap_append,
        List.flatMap_singleton,appendDot,ih,constant,atPoint,scaleDot,Line.eval,w,val]
      grind
  have e := hit 0
  simp only [moving,poly,show roundOf 0 = 0 from rfl,show isQuad 0 = false from rfl,
    Bool.false_eq_true,ite_false,scheduleAt,wide,Fin.val_zero] at e
  rw [vanish] at e
  grind

#print axioms lineLoss
#print axioms zeroPins
end Layer.BatchLine
