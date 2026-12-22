/- Allow the entire first stage when eight further pad coefficients survive. -/
import W375MixedSchedule
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option exponentiation.threshold 800

attribute [local irreducible] wide novel

def LiveLane (f : Z F → F) (l : Fin 16) :=
  ∃ k : Nat, 128 ≤ k ∧ k < 4096 ∧ valueAt f l k ≠ 0

def EightLanes (f : Z F → F) :=
  ∃ ls : List (Fin 16), ls.Nodup ∧ ls.length = 8 ∧ ∀ l ∈ ls, LiveLane f l

omit [DecidableEq F] in
theorem widePads (bits : Nat → F) (reg : RegularBasis bits) (xs : List F)
    (cap : xs.length ≤ 39) (f : Z F → F) (traceF : LaneMoments bits xs f)
    (lanes : EightLanes f) : Surplus 624 7 f := by
  obtain ⟨ls,nd,len,alive⟩ := lanes
  have pickable (l : Fin 16) : ∃ i : Pad, LiveLane f l →
      1024 ≤ i.val ∧ i.val%16 = l.val ∧ f (unitVec (.inl i)) ≠ 0 := by
    by_cases hl : LiveLane f l
    · obtain ⟨k,lo,hi,nz⟩ := hl
      obtain ⟨T,h,eq⟩ := traceF l
      rw [eq k hi] at nz
      obtain ⟨j,lt,ne⟩ := chunkLive bits reg xs 6 (by decide) (by omega) T h k lo hi nz 1 (by decide)
      rw [← eq _ (by omega)] at ne
      unfold valueAt at ne
      rw [wordPad _ (by omega)] at ne
      exact ⟨_,fun _ => ⟨by simp only; omega,by simp only; omega,ne⟩⟩
    · exact ⟨0,fun h => (hl h).elim⟩
  let pick := fun l => Classical.choose (pickable l)
  have spec (l : Fin 16) (hl : l ∈ ls) :
      1024 ≤ (pick l).val ∧ (pick l).val%16 = l.val ∧ f (unitVec (.inl (pick l))) ≠ 0 :=
    Classical.choose_spec (pickable l) (alive l hl)
  refine ⟨ls.map pick,?_,by simp [len],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne e
    have x := (spec a ha).2.1
    rw [e] at x
    exact ne (Fin.ext (x.symm.trans (spec b hb).2.1))
  · intro i hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
    exact ⟨Nat.le_trans (by decide) (spec l hl).1,(spec l hl).2.2⟩

def FullCancel (p : Public Data F) (bits : Nat → F) (d : Draws F) (v : Scales F) :=
  ∃ f, InRows (selectedRows bits d (outerPoints bits d)) f ∧ Surplus 624 7 f ∧
    ∃ i, Vanishes p v f i

theorem fullCost (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (d : Draws F) (s : Accepted F) (e : Experiment F) :
    2^260 * count s.values (FullCancel p bits d) ≤ s.values.length := by
  have len : (outerPoints bits d).length = 39 := by simp [outerPoints]
  exact surplusCost p bits (regularBits bits enc) (outerPoints bits d) (by omega) 624 7
    (by change 16*(outerPoints bits d).length ≤ 624; omega) _
    (selectedMoments bits d _) 260 (by decide) (by decide) s e

#print axioms widePads
#print axioms fullCost

end Layer.Direct.Witness
