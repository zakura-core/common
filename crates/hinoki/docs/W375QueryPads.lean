/- Separate the automatic zero majority of a first query from actual column cancellation. -/
import W375QueryMajority
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] novel wide

omit [IsCharP F 2] [DecidableEq F] in
theorem prefixNZ (bits : Nat → F) (reg : RegularBasis bits) (x : F)
    (high : ¬Low bits x) (n : Nat) (hn : n ≤ 12) (j : Nat) (hj : j < 128) :
    novel bits x n j ≠ 0 := by
  apply novelFactors bits reg x n hn j
  intro i _ bit low
  have le : i ≤ 7 := by
    apply Nat.le_of_not_lt
    intro gt
    have e : 2^7 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (show j < 2^i by omega)] at bit
    contradiction
  exact high (highZero bits x low 7 le)

def padLane (l : Fin 16) (k : Fin 128) : Pad := ⟨16*k.val+l.val,by omega⟩

omit [IsCharP F 2] [DecidableEq F] in
theorem padGather (l : Fin 16) (k : Fin 128) (w : Vec F) (n : Nat) (hn : n ≤ 4096) :
    dot (unitVec (.inl (padLane l k))) (gather (lane input 16 l.val) w n) =
      if k.val < n then w k.val else 0 := by
  induction n with
  | zero => simp [gather,dot]
  | succ n ih =>
    have a : dot (unitVec (.inl (padLane l k)) : Z F) (lane input 16 l.val n) =
        if k.val = n then 1 else 0 := by
      simp only [lane,input,loc,dot,unitVec]
      split <;> simp [padLane,Fin.ext_iff] <;> grind
    rw [gatherSucc,ih (by omega),a]
    grind

def firstGroup (bits : Nat → F) (d : Draws F) (i : Fin 31) :=
  List.ofFn ((wide bits d (fun _ => 0)).first i)

theorem queryPads (bits : Nat → F) (reg : RegularBasis bits) (d : Draws F)
    (i : Fin 31) (f : Z F → F) (hf : InRows (firstGroup bits d i) f)
    (data : ∃ j, coeffAt f j ≠ 0) :
    ∃ l, ∀ k, f (unitVec (.inl (padLane l k))) ≠ 0 := by
  obtain ⟨⟨b,t⟩,hj⟩ := data
  let l := residue t
  let x : Z F := unitVec (.inr (b,t))
  let q := (wide bits d (fun _ => 0)).first i
  change f x ≠ 0 at hj
  have high : ¬Low bits (bits (d.first i).val) := by
    intro low
    apply hj
    apply hf.2
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact (firstLow bits d _ i low j x (fun _ => 0) (by intro; simp [x,unitVec])).trans (zeroDot _)
  refine ⟨l,?_⟩
  intro k
  let y : Z F := unitVec (.inl (padLane l k))
  have nz : dot y (q l).row ≠ 0 := by
    unfold q wide y
    simp only [leaf]
    rw [padGather l k _ _ (by decide),ite_eq_left (by omega)]
    exact prefixNZ bits reg _ high 12 (by decide) _ k.isLt
  let a := dot x (q l).row * (dot y (q l).row)⁻¹
  have stop := hf.2 (axpy a y x) (by
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    change dot _ (q j).row = _
    rw [dotAdd]
    by_cases e : j = l
    · subst j; unfold a; have := Field.inv_mul_cancel nz; grind
    have zx : dot x (q j).row = 0 := by
      unfold q wide; simp only [leaf]
      apply vanishGather
      intro n _
      apply inputOff
      intro eq
      exact e (Fin.ext (by unfold l residue; simp only; omega))
    have zy : dot y (q j).row = 0 := by
      unfold q wide; simp only [leaf]
      apply vanishGather
      intro n hn
      have ne : j.val ≠ l.val := fun eq => e (Fin.ext eq)
      simp only [lane,input,loc,dot,y,unitVec]
      split <;> simp [padLane,Fin.ext_iff] <;> grind
    rw [zx,zy]; grind)
  rw [hf.1] at stop
  change f y ≠ 0
  grind

#print axioms queryPads

end Layer.Direct.Witness
