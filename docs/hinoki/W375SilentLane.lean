/- A silent lane kills the shared contributions on the entire parity. -/
import W375ParityMoments
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide novel

omit [IsCharP F 2] [DecidableEq F] in
theorem silentParity (f : Z F → F) (few : ¬EightLanes f) (l : Fin 16) :
    ∃ m : Fin 16, l.val%2 = m.val%2 ∧ ¬LiveLane f m := by
  apply Classical.byContradiction
  intro no
  let pick := fun j : Fin 8 => (⟨2*j.val+l.val%2,by omega⟩ : Fin 16)
  apply few
  refine ⟨(List.finRange 8).map pick,?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b ne e
    simp only [pick,Fin.ext_iff] at e
    exact ne (Fin.ext (by omega))
  intro m hm
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  exact Classical.byContradiction fun dead => no ⟨_,by simp only [pick]; omega,dead⟩

theorem silentSpike (bits : Nat → F) (reg : RegularBasis bits) (xs : List F)
    (cap : xs.length ≤ 39) (f : Z F → F) (m : Fin 16) (dead : ¬LiveLane f m)
    (T : (F → F) → F) (h : Moments xs T)
    (eq : ∀ k < 4096, valueAt f m k = T (fun x => novel bits x 12 k))
    (x : F) (high : ¬Low bits x) : T (spike x) = 0 := by
  have nz : novel bits x 12 (2^6*2) ≠ 0 := by
    apply novelFactors bits reg x 12 (by decide)
    intro i hi bit
    have : i = 7 := by
      have a : ∀ j : Fin 12, (128:Nat).testBit j.val = true → j.val = 7 := by decide
      exact a ⟨i,hi⟩ bit
    subst i; exact high
  have a := chunkUnique bits reg xs 6 (by decide) (by omega) T h 2 (by
    intro i hi
    rw [← eq _ (by omega)]
    exact Classical.byContradiction fun ne => dead ⟨_,by omega,by omega,ne⟩) (spike x)
  have e : (fun y => spike x y * novel bits y 12 (2^6*2)) =
      (fun y => novel bits x 12 (2^6*2) * spike x y) := by
    funext y; unfold spike; split <;> grind
  rw [e,h.scale] at a
  exact Classical.byContradiction fun ne => productNZ nz ne a

def CoversLow (bits : Nat → F) (d : Draws F) (ys : List F) :=
  firstPoints bits d ⊆ ys ∧ ∀ x ∈ outerPoints bits d, Low bits x → x ∈ ys

theorem reduceLanes (bits : Nat → F) (reg : RegularBasis bits) (d : Draws F)
    (ys : List F) (cover : CoversLow bits d ys) (f : Z F → F)
    (hf : InRows (selectedRows bits d (outerPoints bits d)) f)
    (few : ¬EightLanes f) : LaneMoments bits ys f := by
  obtain ⟨T,h,eq,rel⟩ := coupledSpan bits d _ (fun _ m => m) f hf
  intro l
  refine ⟨T l,restrictMoments _ _ _ (h l) ?_,eq l⟩
  intro x hx away
  have high : ¬Low bits x := fun low => away (cover.2 x hx low)
  have root : ∃ r : F, r^8 = x := by
    simp only [outerPoints,List.mem_append,List.mem_ofFn] at hx
    rcases hx with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact ⟨(d.pins i)^2,squarePow _ _⟩
    · exact ⟨_,rfl⟩
    · exact (away (cover.1 (List.mem_ofFn.mpr ⟨i,rfl⟩))).elim
  obtain ⟨r,hr⟩ := root
  have nz : r ≠ 0 := by
    intro z; apply high
    rw [← hr,show (8:Nat) = 7+1 by rfl,Semiring.pow_succ,z,show (0:F)^7 * 0 = 0 by grind]
    exact highZero bits 0 (m:=0) rfl 7 (by decide)
  obtain ⟨m,par,dead⟩ := silentParity f few l
  have a := rel x (fun h => away (cover.1 h)) r hr l m par
  rw [silentSpike bits reg _ (by simp [outerPoints]) f m dead _ (h m) (eq m) x high] at a
  exact Classical.byContradiction fun ne => productNZ ne (powerNZ nz (m.val/2)) (by grind)

#print axioms reduceLanes

end Layer.Direct.Witness
