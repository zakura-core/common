/- Build after W375Columns. Keep evaluation points, folds, queries
   and multipliers of previous claims fixed. Interpolate the coefficients
   of all newly added evaluations together, including both initial pins. -/
import W375Columns
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 1600000

def interp (x a b : F) := a + x*(a+b)

def along (d u : Draws F) (x : F) : Draws F :=
  { d with
    pinBatch := fun i => interp x (u.pinBatch i) (d.pinBatch i)
    batch₁ := fun i j => if j.val = 0 then d.batch₁ i j else interp x (u.batch₁ i j) (d.batch₁ i j)
    batch₂ := fun i j => if j.val = 0 then d.batch₂ i j else interp x (u.batch₂ i j) (d.batch₂ i j)
    switchBatch := fun j => if j.val = 0 then d.switchBatch j else
      interp x (u.switchBatch j) (d.switchBatch j) }

omit [IsCharP F 2] in
theorem origin (a b : F) : interp 0 a b = a := by unfold interp; grind

omit [IsCharP F 2] in
theorem stable (d u v : Draws F) (x : F) :
    along (along d u x) v 0 = along d v 0 := by
  simp only [along,origin]
  congr 1 <;> funext i <;> first | (split <;> grind) | (funext j; split <;> grind)

theorem undo (d u : Draws F) (x : F) (nz : x ≠ 0) :
    along (along d u x) u x⁻¹ = d := by
  have inv (a b : F) : interp x⁻¹ a (interp x a b) = b := by
    have := Field.inv_mul_cancel nz
    unfold interp; grind
  simp only [along,inv]
  congr 1 <;> funext i <;> first | (split <;> grind) | (funext j; split <;> grind)

omit [IsCharP F 2] in
theorem sumInterp {A : Type} (l : List A) (f a b : A → F) (x : F)
    (h : ∀ i ∈ l, f i = interp x (a i) (b i)) :
    W375Projection.sum f l = interp x (W375Projection.sum a l) (W375Projection.sum b l) := by
  induction l with
  | nil => simp only [W375Projection.sum,interp]; grind
  | cons i l ih =>
    rw [W375Projection.sum,h i (by simp),ih (fun j hj => h j (by simp [hj])),
      W375Projection.sum,W375Projection.sum]
    unfold interp; grind

omit [IsCharP F 2] in
theorem dotsAlong (bits : Nat → F) (d u : Draws F) (x : F) (r i : Nat) :
    dots bits (along d u x) r i = interp x (dots bits (along d u 0) r i) (dots bits d r i) := by
  apply sumInterp
  intro j hj
  have b := List.mem_range.mp hj
  unfold factor
  split
  next h =>
    rw [ite_eq_left h] at b
    have e : (j+1)%7 ≠ 0 := by omega
    simp only [sample,along,e,ite_false,interp]; grind
  next h =>
    rw [ite_eq_right h] at b
    have e : (j+1)%6 ≠ 0 := by omega
    simp only [sample,along,e,ite_false,interp]; grind

omit [IsCharP F 2] in
theorem switchAlong (bits : Nat → F) (d u : Draws F) (x : F) (i : Nat) :
    switchExtra bits (along d u x) i =
      interp x (switchExtra bits (along d u 0) i) (switchExtra bits d i) := by
  have add (a b c e : F) : interp x (a+b) (c+e) = interp x a c + interp x b e := by
    unfold interp; grind
  unfold switchExtra
  rw [add]
  congr 1 <;> apply sumInterp <;> intro j _ <;>
    simp only [along,Nat.succ_ne_zero,ite_false,interp] <;> grind
omit [IsCharP F 2] in
theorem weightAlong (bits : Nat → F) (d u : Draws F) (x : F) (r i : Nat) :
    (weights bits (along d u x) (fun _ => 0) r i).base =
      interp x (weights bits (along d u 0) (fun _ => 0) r i).base
        (weights bits d (fun _ => 0) r i).base := by
  induction r generalizing i with
  | zero =>
    simp only [weights]
    apply sumInterp
    intro j _; simp only [along,interp]; grind
  | succ r ih =>
    have fac (t : F) : factor (along d u t) r 0 = factor d r 0 := by
      unfold factor; split <;> rfl
    rw [weights,weights,weights]
    simp only [fac,update,ih,dotsAlong bits d u x,switchAlong bits d u x]
    have fold (t : F) : (along d u t).fold = d.fold := rfl
    have sw (t : F) : (along d u t).switchBatch 0 = d.switchBatch 0 := rfl
    simp only [fold,sw]
    split <;> unfold interp <;> grind

def scheduleAt [DecidableEq F] (bits : Nat → F) (d : Draws F) := wide bits d (fun _ => 0)

omit [IsCharP F 2] in
theorem fixedAlong [DecidableEq F] (bits : Nat → F) (d u : Draws F) (x : F) :
    fixed (scheduleAt bits (along d u x)) = fixed (scheduleAt bits d) := by
  rfl

theorem evalAlong (bits : Nat → F) (d u : Draws F) (x : F) (v : Vec F) (t : F) (r i : Nat) :
    (weights bits (along d u x) v r i).eval t =
      interp x ((weights bits (along d u 0) v r i).eval t) ((weights bits d v r i).eval t) := by
  have same (y : F) (n k : Nat) :
      (weights bits (along d u y) v n k).slope = (weights bits d v n k).slope := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      have fac : factor (along d u y) n 0 = factor d n 0 := by unfold factor; split <;> rfl
      rw [weights,weights]
      split <;> simp only [update,fac,ih] <;> rfl
  simp only [Line.eval,same,intercept bits _ v (fun _ => 0),weightAlong bits d u x,interp]
  grind

theorem movingAt [DecidableEq F] (bits : Nat → F) (d u : Draws F) (x : F)
    (v : Vec F) (t : F) (z : Z F) (j : Slot) :
    dot z (moving (wide bits (along d u x) v) t j).row =
      interp x (dot z (moving (wide bits (along d u 0) v) t j).row)
        (dot z (moving (wide bits d v) t j).row) := by
  let r := (roundOf j).val
  let term := fun (b : Draws F) (i : Nat) =>
    let w := weights bits b v r
    let m := msg d r
    (if isQuad j then quadratic else constant)
      (atPoint t ⟨m (2*i),m (2*i+1),w (2*i),w (2*i+1)⟩)
  have one (i : Nat) : dot z (term (along d u x) i) =
      interp x (dot z (term (along d u 0) i)) (dot z (term d i)) := by
    unfold term
    split <;> simp only [atPoint,constant,quadratic,scaleDot,evalAlong bits d u x v t,interp] <;> grind
  simp only [moving,poly,wide,cellsAt,rows,List.map_map,List.flatMap_map,Function.comp_def]
  change dot z ((List.range (half r)).flatMap (term (along d u x))) =
    interp x (dot z ((List.range (half r)).flatMap (term (along d u 0))))
      (dot z ((List.range (half r)).flatMap (term d)))
  generalize List.range (half r) = l
  induction l with
  | nil => simp only [List.flatMap_nil,dot,interp]; grind
  | cons i l ih => simp only [List.flatMap_cons,appendDot,one i,ih,interp]; grind

theorem movingAlong [DecidableEq F] (bits : Nat → F) (d u : Draws F) (x : F)
    (z : Z F) (j : Slot) :
    dot z (moving (scheduleAt bits (along d u x)) 0 j).row =
      interp x (dot z (moving (scheduleAt bits (along d u 0)) 0 j).row)
        (dot z (moving (scheduleAt bits d) 0 j).row) :=
  movingAt bits d u x (fun _ => 0) 0 z j

#print axioms movingAlong
end Layer.BatchLine
