/- After W375PadSolver. Project coordinate directions onto the kernel
   of the target weight at one pad. Duplicate claim entries add. -/
import W375PadSolver
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def mass (p : Public Data F) (g : Claim Data F) (i : Pad) (v : Scales F) :=
  key p g v i.val

omit [DecidableEq F] [IsCharP F 2] in
theorem massLin (p : Public Data F) (g : Claim Data F) (i : Pad) (k : F) (u v : Scales F) :
    mass p g i (axpy k u v) = k * mass p g i u + mass p g i v := by
  unfold mass key targetVec
  induction g.weights with
  | nil => simp only [extend,dense]; grind
  | cons a l ih =>
    obtain ⟨j,c⟩ := a
    have h : position (.inr j) ≠ i.val := by simp only [position]; omega
    simp only [extend,dense,spike,ite_eq_right h,setScales,axpy] at ih ⊢
    grind

def pivot (p : Public Data F) (g : Claim Data F) (i : Pad) :=
  dataSlots.find? fun j => mass p g i (unitVec j) != 0

def balance (p : Public Data F) (g : Claim Data F) (i : Pad) (x : Scales F) :=
  match pivot p g i with
  | none => x
  | some j => axpy (mass p g i x * (mass p g i (unitVec j))⁻¹) (unitVec j) x

omit [IsCharP F 2] in
theorem balanceLin (p : Public Data F) (g : Claim Data F) (i : Pad) :
    LinearMap (balance p g i) := by
  intro k u v; unfold balance; split
  · rfl
  · rw [massLin]; funext j; simp only [axpy]; grind

theorem balanced (p : Public Data F) (g : Claim Data F) (i : Pad) (x : Scales F) :
    mass p g i (balance p g i x) = 0 := by
  unfold balance; split
  next h =>
    apply zeroOnBasis dataSlots _ (massLin p g i) _ x (fun j hj => (hj (dataMem j)).elim)
    intro j
    simpa using List.find?_eq_none.mp h j (dataMem j)
  next j h =>
    have nz : mass p g i (unitVec j) ≠ 0 := by simpa using List.find?_some h
    have := Field.inv_mul_cancel nz
    rw [massLin]; grind

def choices (p : Public Data F) (g : Claim Data F) (v : Scales F) (i : Pad) :=
  v :: dataSlots.map (fun j => axpy 1 (balance p g i (unitVec j)) v)

theorem sameMass (p : Public Data F) (g : Claim Data F) (v : Scales F) (i : Pad)
    {w : Scales F} (h : w ∈ choices p g v i) : mass p g i w = mass p g i v := by
  rcases List.mem_cons.mp h with e | mem
  · rw [e]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    rw [massLin,balanced]; grind

theorem separateChoice (p : Public Data F) (g : Claim Data F) (v u : Scales F) (i : Pad)
    (eq : mass p g i u = mass p g i v) (f : Scales F → F)
    (aff : ∀ k x y, f (axpy k x y) = k * (f x + f (fun _ => 0)) + f y)
    (hu : f u = 0) : ∃ w ∈ choices p g v i, f w ≠ 1 := by
  apply Classical.byContradiction; intro h
  have all (w) (hw : w ∈ choices p g v i) : f w = 1 := by
    exact Classical.byContradiction fun hn => h ⟨w,hw,hn⟩
  let x := axpy 1 u v
  have mx : mass p g i x = 0 := by unfold x; rw [massLin]; grind
  have bx : balance p g i x = x := by
    unfold balance; split
    · rfl
    · rw [mx]; funext j; simp only [axpy]; grind
  have hx : axpy 1 x v = u := by funext j; simp only [x,axpy]; grind
  have hv := all v (by simp [choices])
  let l := fun y => f (axpy 1 (balance p g i y) v) + f v
  have hz : l x = 0 := by
    apply zeroOnBasis dataSlots l _ _ x (fun j hj => (hj (dataMem j)).elim)
    · intro k a b; unfold l; rw [balanceLin]; simp only [aff]; grind
    · intro j; unfold l
      rw [all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (dataMem j)))]; grind
  unfold l at hz; rw [bx,hx,hu,hv] at hz; grind

end Layer.Direct.Witness
