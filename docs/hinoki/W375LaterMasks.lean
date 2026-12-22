/- Keep exactly the loaded anchors and one reserved column. Include the live pads in that set. -/
import W375LaterPairs
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide fixed dataSlots

def masks := (subsets (List.finRange 2048)).filter fun bs =>
  decide (bs.Nodup ∧ 1 ≤ bs.length ∧ bs.length ≤ 1252)

attribute [local irreducible] masks

theorem maskSpec (bs : List Pad) (m : bs ∈ masks) :
    bs.Nodup ∧ 1 ≤ bs.length ∧ bs.length ≤ 1252 := by
  unfold masks at m; exact of_decide_eq_true (List.mem_filter.mp m).2

def Fits (bs : List Pad) (f : Z F → F) :=
  padSupport f ⊆ bs ∧ bs.length ≤ (live f dataSlots).length + 1 ∧
    (bs.length-1)*2 ≤ (padSupport f).length + (live f dataSlots).length

def Stops (p : Public Data F) (bs : List Pad) (f : Z F → F) (v : Scales F) :=
  ∃ i ∈ bs, (∀ j ∈ bs, j ≠ i → Loaded p f j) ∧ Vanishes p v f i

theorem maskWitness (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw)
    (v : Scales F) (a : Alphabet F) (bad : LaterResidual p bits d r v) :
    ∃ bs ∈ masks, ∃ g ∈ directions a bits d,
      Fits bs g ∧ lands bs (live g dataSlots) r ∧ Stops (base p r) bs g v := by
  classical
  obtain ⟨valid,f,later,thin,i,miss⟩ := bad
  have hf := later.1
  have data := later.2.1
  let g := normalizeData f
  have mem : g ∈ directions a bits d := (uniqueMem _ _).mpr
    (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨represented a _ f hf,
      _root_.decide_eq_true later⟩,rfl⟩)
  obtain ⟨c,nz,eq,_⟩ := normalizeSpec f data
  have same (j : Data) : coeffAt g j ≠ 0 ↔ coeffAt f j ≠ 0 := by
    unfold coeffAt g; rw [eq]
    exact ⟨fun ne h => ne (by rw [h]; grind),productNZ nz⟩
  let load := (List.finRange 2048).filter fun j => decide (Loaded (base p r) f j)
  have loaded (j : Pad) : j ∈ load ↔ Loaded (base p r) f j := by simp [load]
  have nd : load.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have lim : load.length < 1252 := Nat.lt_of_not_le fun h =>
    thin ⟨load,nd,h,fun j hj => (loaded j).mp hj⟩
  let bs := (List.finRange 2048).filter fun j => decide (j = i ∨ j ∈ load)
  have member (j : Pad) : j ∈ bs ↔ j = i ∨ j ∈ load := by simp [bs]
  have uniq : bs.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have res := (member i).mpr (.inl rfl)
  have len := uniq.length_le_of_subset (l₂ := i::load)
    (fun j h => List.mem_cons.mpr ((member j).mp h))
  rw [List.length_cons] at len
  have mb : bs ∈ masks := by
    unfold masks
    exact List.mem_filter.mpr ⟨filterMem _ _,_root_.decide_eq_true
      ⟨uniq,List.length_pos_of_mem res,by omega⟩⟩
  refine ⟨bs,mb,g,mem,⟨?_,?_,?_⟩,?_,i,res,?_,?_⟩
  · intro j hj
    rw [(normalizedSupport f data).2] at hj
    apply (member j).mpr
    by_cases e : j = i
    · exact .inl e
    · apply Or.inr; apply (loaded j).mpr
      exact Classical.byContradiction fun empty =>
        (bne_iff_ne.mp (List.mem_filter.mp hj).2)
          ((unloadedColumn _ v f hf.1 j empty).symm.trans (miss j e))
  · have sub : load ⊆ (live g dataSlots).map (base p r).mixer.anchor := by
      intro j hj
      obtain ⟨k,hit,ne⟩ := (loaded j).mp hj
      exact List.mem_map.mpr ⟨k,List.mem_filter.mpr
        ⟨dataMem k,bne_iff_ne.mpr ((same k).mpr ne)⟩,hit⟩
    have h := nd.length_le_of_subset sub
    rw [List.length_map] at h; omega
  · have cost := pairSize (base p r) f (bs.erase i) (uniq.erase i) (by
      intro j hj
      have ne : j ≠ i := by intro e; subst j; exact uniq.not_mem_erase hj
      have ld := (loaded j).mp (((member j).mp (List.mem_of_mem_erase hj)).resolve_left ne)
      exact pairedColumn _ v valid _ hf.1 j ld (miss j ne))
    rw [List.length_erase_of_mem res] at cost
    unfold g
    rw [(normalizedSupport f data).1,(normalizedSupport f data).2]
    exact cost
  · intro k hk
    exact (member _).mpr (.inr ((loaded _).mpr
      ⟨k,rfl,(same k).mp (bne_iff_ne.mp (List.mem_filter.mp hk).2)⟩))
  · intro j hj ne
    obtain ⟨k,hit,h⟩ := (loaded j).mp (((member j).mp hj).resolve_left ne)
    exact ⟨k,hit,(same k).mpr h⟩
  · intro j ne; unfold g; rw [eq,miss j ne]; grind

#print axioms maskWitness

end Layer.Direct.Witness
