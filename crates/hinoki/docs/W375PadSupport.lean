/- An active pad needs a live data address at its own anchor unless it is the reserved column. -/
import W375ReadyBound
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def padSupport (f : Z F → F) :=
  (List.finRange 2048).filter fun i => f (unitVec (.inl i)) != 0

omit [DecidableEq F] in
theorem unloadedColumn (p : Public Data F) (v : Scales F) (f : Z F → F) (lin : Lin f)
    (i : Pad) (empty : ¬Loaded p f i) : f (column p v i) = f (unitVec (.inl i)) := by
  let restrict := fun x : Z F => fun a : Addr Data =>
    Sum.elim (fun _ => 0) (fun j => if p.mixer.anchor j = i then x (.inr j) else 0) a
  have zero : f (restrict (column p v i)) = 0 := by
    apply zeroOnBasis coords (fun x => f (restrict x)) _ _ _ (fun a ha => (ha (memCoords a)).elim)
    · intro k x y
      rw [← lin]
      congr 1
      funext a; cases a <;> simp [restrict,axpy] <;> grind
    · intro a
      have z : f (fun _ => 0) = 0 := by
        have eq : axpy (1:F) (fun _ => 0) (fun _ : Addr Data => 0) = fun _ => 0 := by
          funext; simp [axpy]; grind
        have l := lin 1 (fun _ => 0) (fun _ => 0); rw [eq] at l; grind
      cases a with
      | inl j =>
        refine Eq.trans ?_ z
        congr 1; funext k; cases k <;> simp [restrict,unitVec]
      | inr j =>
        by_cases e : p.mixer.anchor j = i
        · have hz : coeffAt f j = 0 := Classical.byContradiction fun ne => empty ⟨j,e,ne⟩
          refine Eq.trans ?_ hz
          unfold coeffAt
          congr 1; funext k; cases k <;> simp [restrict,unitVec] <;> grind
        · refine Eq.trans ?_ z
          congr 1; funext k; cases k <;> simp [restrict,unitVec] <;> grind
  have eq : column p v i = axpy 1 (restrict (column p v i)) (unitVec (.inl i)) := by
    funext a
    cases a <;> simp [restrict,column,axpy,mix,unitVec,setScales] <;> grind
  rw [eq,lin,zero]; grind

theorem padLower (p : Public Data F) (v : Scales F) (f : Z F → F) (lin : Lin f)
    (i : Pad) (miss : Vanishes p v f i) :
    (padSupport f).length ≤ (live f dataSlots).length + 1 := by
  have sub : padSupport f ⊆ i :: (live f dataSlots).map p.mixer.anchor := by
    intro j hj
    by_cases e : j = i
    · exact List.mem_cons.mpr (.inl e)
    have nz := bne_iff_ne.mp (List.mem_filter.mp hj).2
    have load : Loaded p f j := by
      apply Classical.byContradiction
      intro empty
      exact nz ((unloadedColumn p v f lin j empty).symm.trans (miss j e))
    obtain ⟨k,eq,ne⟩ := load
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr
      ⟨k,List.mem_filter.mpr ⟨dataMem k,bne_iff_ne.mpr ne⟩,eq⟩))
  have nd : (padSupport f).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  simpa only [List.length_cons,List.length_map] using nd.length_le_of_subset sub

#print axioms padLower

end Layer.Direct.Witness
