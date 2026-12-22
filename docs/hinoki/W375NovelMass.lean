/- Count preimages through the quadratic tower used by the normalized novel basis. -/
import W375QuerySupport
import W375LocalLimit
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def RegularBasis (bits : Nat → F) :=
  ∀ i < 12, subspace (norms bits i) (bits (2^i)) ≠ 0

omit [DecidableEq F] [IsCharP F 2] in
theorem productNZ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  have := Field.inv_mul_cancel ha
  grind

omit [DecidableEq F] [IsCharP F 2] in
theorem powerNZ {a : F} (ha : a ≠ 0) (n : Nat) : a^n ≠ 0 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact productNZ ih ha

omit [DecidableEq F] [IsCharP F 2] in
theorem novelFactors (bits : Nat → F) (reg : RegularBasis bits) (x : F)
    (n : Nat) (hn : n ≤ 12) (j : Nat)
    (ok : ∀ i < n, j.testBit i = true → ¬Below bits i x) :
    novel bits x n j ≠ 0 := by
  induction n with
  | zero => simp only [novel]; grind
  | succ n ih =>
    simp only [novel]
    specialize ih (by omega) (fun i hi => ok i (by omega))
    split
    next bit =>
      apply productNZ ih
      have nz := reg n (by omega)
      apply productNZ (ok n (by omega) bit)
      have := Field.inv_mul_cancel nz
      grind
    · exact ih

omit [DecidableEq F] [IsCharP F 2] in
theorem novelNZ (bits : Nat → F) (reg : RegularBasis bits) (x : F)
    (outside : ¬Below bits 11 x) (n : Nat) (hn : n ≤ 12) (j : Nat) :
    novel bits x n j ≠ 0 := by
  apply novelFactors bits reg x n hn j
  intro i hi _ low
  exact outside (highZero bits x low 11 (by omega))

omit [DecidableEq F] in
theorem towerCover (bits : Nat → F) (n : Nat) (y : F) :
    ∃ xs : List F, xs.length ≤ 2^n ∧ ∀ x, subspace (norms bits n) x = y → x ∈ xs := by
  induction n generalizing y with
  | zero => exact ⟨[y],by simp,fun x h => List.mem_singleton.mpr h⟩
  | succ n ih =>
    let c := subspace (norms bits n) (bits (2^n))
    let u := subspace (norms bits n)
    have step (x : F) : subspace (norms bits (n+1)) x = u x * (u x + c) := by
      simp only [norms,subspace,List.foldl_append,List.foldl_cons,List.foldl_nil,u,c]
    by_cases hit : ∃ a : F, a*(a+c) = y
    · obtain ⟨a,ha⟩ := hit
      obtain ⟨xs,lx,hx⟩ := ih a
      obtain ⟨ys,ly,hy⟩ := ih (a+c)
      refine ⟨xs ++ ys,by rw [List.length_append,Nat.pow_succ]; omega,?_⟩
      intro x eq
      rw [step] at eq
      by_cases e : u x = a
      · exact List.mem_append_left _ (hx _ e)
      have other : u x = a+c := by
        have ne : u x+a ≠ 0 := by grind
        have := Field.inv_mul_cancel ne
        grind
      exact List.mem_append_right _ (hy _ other)
    · exact ⟨[],by simp,fun x eq => (hit ⟨u x,(step x).symm.trans eq⟩).elim⟩

omit [DecidableEq F] in
theorem lowMass (bits : Nat → F) (e : Experiment F) (coord : Coordinate)
    (φ : F → F) (inj : ∀ x y, φ x = φ y → x = y) (n : Nat) :
    2^128 * count e.draws (fun d => Below bits n (φ (read d coord))) ≤
      2^n * e.draws.length := by
  classical
  obtain ⟨xs,len,cover⟩ := towerCover bits n 0
  let ev := fun y d => φ (read d coord) = y
  have bound := unionScaled xs e.draws ev (2^128) e.draws.length (by
    intro y _
    by_cases ex : ∃ x, φ x = y
    · obtain ⟨x,rfl⟩ := ex
      let g : Guess F := ⟨coord,fun _ => x⟩
      have a := guessCost g e
      have b := monotoneCount e.draws (ev (φ x)) (matchesGuess g)
        (fun d hd => inj _ _ hd)
      omega
    · unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro d _; simp only [decide_eq_true_eq]; exact fun eq => ex ⟨_,eq⟩)]
      simp)
  apply Nat.le_trans _ (Nat.le_trans bound (Nat.mul_le_mul_right _ len))
  apply Nat.mul_le_mul_left
  apply monotoneCount
  exact fun d h => ⟨_,cover _ h,rfl⟩

#print axioms novelNZ
#print axioms lowMass

end Layer.Direct.Witness
