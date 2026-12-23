/- After W375DirectHiding and W375BatchCount. Vary all 79 additive
   coefficients at once. The target multiplier can be any field element.
   Only a selected subset of the moving rows needs independent pivots. -/
import W375DirectHiding
import W375BatchCount
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F] {n : Nat}

def Reach (p : Public Data F) (s : Wide F) (J : Fin n → Slot) (t : F) :=
  ∀ y : Fin n → F, ∃ r, Quiet p s r ∧ ∀ i, matrix p r (moving s t (J i)) = y i

-- Reuse the same projection throughout a family of schedules.
omit [DecidableEq F] in
theorem reachLoss (p : Public Data F) (s : F → Wide F) (t : F → F) (J : Fin n → Slot)
    (same : ∀ x, fixed (s x) = fixed (s 0))
    (dir : Fin n → Q F)
    (form : ∀ x z i, dot z (moving (s x) (t x) (J i)).row =
      x * dot z (dir i).row + dot z (moving (s 0) (t 0) (J i)).row)
    (base : Reach p (s 0) J (t 0)) (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬Reach p (s x) J (t x)) : xs.length ≤ n := by
  obtain ⟨k,lin,q,idk⟩ := project p (s 0)
  let a : MapTo (Fin n) F := fun r i => matrix p (k r) (moving (s 0) (t 0) (J i))
  let b : MapTo (Fin n) F := fun r i => matrix p (k r) (dir i)
  have la : LinearMap a := by
    intro c u v; funext i; unfold a; rw [lin,matrixLinear p]; rfl
  have lb : LinearMap b := by
    intro c u v; funext i; unfold b; rw [lin,matrixLinear p]; rfl
  have full : Full a := by
    intro y
    obtain ⟨r,h,e⟩ := base y
    exact ⟨r,by funext i; unfold a; rw [idk r h,e]⟩
  have h := pencilBound (List.finRange n) List.mem_finRange a b la lb full xs nd (by
    intro x hx onto
    apply bad x hx
    intro y
    obtain ⟨r,hr⟩ := onto y
    refine ⟨k r,by unfold Quiet; rw [same]; exact q r,?_⟩
    intro i
    unfold matrix noise
    rw [form]
    exact congrFun hr i)
  simpa only [List.length_finRange] using h

omit [DecidableEq F] in
theorem targetLoss (p : Public Data F) (s : Wide F) (J : Fin n → Slot) (t : F)
    (good : Reach p s J t) (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬Reach p s J x) : xs.length ≤ n := by
  let dir : Fin n → Q F := fun i =>
    ⟨rows (if isQuad (J i) then quadratic else constant)
      ((s.cells (roundOf (J i))).map direction),0⟩
  have eq (x : F) (z : Z F) (i : Fin n) : dot z (moving s x (J i)).row =
      x * dot z (dir i).row + dot z (moving s 0 (J i)).row :=
    affine z _ x (if isQuad (J i) then quadratic else constant) (by split <;> simp)
  let f := fun x => t+x
  have h := reachLoss p (fun _ => s) f J (fun _ => rfl) dir
    (by intro x z i; rw [eq (f x),eq (f 0)]; unfold f; grind)
    (by rw [show f 0 = t by unfold f; grind]; exact good)
    (xs.map f) (List.Pairwise.map _ (by intro a b h e; unfold f at e; grind) nd)
    (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [show f (f y) = y by unfold f; grind]
      exact bad y hy)
  simpa using h

theorem additiveLoss (p : Public Data F) (bits : Nat → F) (v : Vec F)
    (d u : Draws F) (J : Fin n → Slot) (t : F)
    (good : Reach p (wide bits (along d u 0) v) J t) (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬Reach p (wide bits (along d u x) v) J t) : xs.length ≤ n := by
  let s := fun x => wide bits (along d u x) v
  let dir : Fin n → Q F := fun i =>
    ⟨(moving (s 0) t (J i)).row ++ (moving (wide bits d v) t (J i)).row,0⟩
  apply reachLoss p s (fun _ => t) J (fun _ => rfl) dir _ good xs nd bad
  intro x z i
  simp only [dir,s,appendDot,movingAt bits d u x,interp]
  grind

#print axioms additiveLoss
end Layer.Direct
