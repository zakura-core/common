/- After W375TargetMoves. Changing one pad's scales changes only
   one column. A correction for that change gives a scalar test for
   whether we can transfer every witness to the new column. -/
import W375TargetMoves
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def delta (p : Public Data F) (use : Pad → Bool) (i : Pad) (u w : Scales F) : Z F
  | .inl _ => 0
  | .inr j => if p.mixer.anchor j = i ∧ use i then w j + u j else 0

omit [DecidableEq F] in
theorem changeColumn (p : Public Data F) (use : Pad → Bool) (i : Pad) (u w : Scales F)
    (r : Pads F) (q : Q F) :
    eval (setScales p (splice p i w u)) use r q =
      r i * dot (delta p use i u w) q.row + eval (setScales p u) use r q := by
  unfold eval matrix noise
  rw [← dotAdd]
  congr 1
  funext j
  cases j with
  | inl => simp only [mix,axpy,delta]; grind
  | inr j =>
    by_cases h : p.mixer.anchor j = i
    · simp only [mix,axpy,delta,setScales,splice,mask,h]; cases use i <;> simp <;> grind
    · simp [mix,axpy,delta,setScales,splice,h] <;> grind

theorem exchange (p : Public Data F) (g : Claim Data F) (use : Pad → Bool)
    (qs : List (Q F)) (i : Pad) (v u : Scales F) (eq : key p g u = key p g v)
    (cov : CoversRows qs (eval (setScales p u) use)) :
    ∃ w ∈ choices p g v i, key p g (splice p i w u) = key p g v ∧
      CoversRows qs (eval (setScales p (splice p i w u)) use) := by
  let D := delta p use i u
  let S := solve (setScales p u) use qs
  let f := fun w => S (D w) i
  have lin : LinearMap S := solveLin _ _ _
  have aff (k : F) (x y : Scales F) :
      f (axpy k x y) = k * (f x + f (fun _ => 0)) + f y := by
    have e : D (axpy k x y) = axpy k (axpy 1 (D x) (D (fun _ => 0))) (D y) := by
      funext j; cases j <;> simp only [D,delta,axpy] <;> (try split) <;> grind
    unfold f; rw [e,lin,lin]; simp only [axpy]; grind
  have hu : f u = 0 := by
    have e : axpy 1 (D u) (D u) = D u := by
      funext j; cases j <;> simp only [D,delta,axpy] <;> (try split) <;> grind
    have h := congrFun (lin 1 (D u) (D u)) i
    rw [e] at h; unfold f; simp only [axpy] at h; grind
  obtain ⟨w,mem,good⟩ := separateChoice p g v u i (congrFun eq _) f aff hu
  refine ⟨w,mem,(keySpliceAt p g i w u ((sameMass p g v i mem).trans
    (congrFun eq i.val).symm)).trans eq,?_⟩
  obtain ⟨b,hb⟩ := cov (D w)
  have hs : Matches (setScales p u) use qs (D w) (S (D w)) := recover _ _ _ _ b hb
  intro z
  obtain ⟨r,hr⟩ := cov z
  let c := r i * (1 + f w)⁻¹
  have nz : 1 + f w ≠ 0 := by grind
  have ei : axpy c (S (D w)) r i = c := by
    change c * f w + r i = c
    have := Field.inv_mul_cancel nz
    unfold c; grind
  refine ⟨axpy c (S (D w)) r,?_⟩
  intro q hq
  rw [changeColumn,ei,evalLin _ use c]
  simp only [axpy,hs q hq,hr q hq,D]; grind

#print axioms exchange

end Layer.Direct.Witness
