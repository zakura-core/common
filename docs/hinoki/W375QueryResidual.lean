/- One complete first opening needs 127 loaded anchors after reserving a pad. -/
import W375QueryPads
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide fixed

theorem loadedQuery (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (d : Draws F) (v : Scales F) (i : Fin 31) (f : Z F → F)
    (hf : InRows (firstGroup bits d i) f) (data : ∃ j, coeffAt f j ≠ 0)
    (reserved : Pad) (miss : Vanishes p v f reserved) :
    WideSupport p f 127 := by
  obtain ⟨l,nz⟩ := queryPads bits reg d i f hf data
  let ps := (List.finRange 128).map (padLane l)
  have nd : ps.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange 128)
    intro a b ne e
    have same := congrArg Fin.val e
    simp only [padLane] at same
    exact ne (Fin.ext (by omega))
  refine ⟨ps.erase reserved,nd.erase _,?_,?_⟩
  · have len : ps.length = 128 := by simp [ps]
    by_cases mem : reserved ∈ ps
    · rw [List.length_erase_of_mem mem,len]; decide
    · rw [List.erase_of_not_mem mem,len]; decide
  · intro j hj
    have e : j ≠ reserved := by intro same; subst j; exact nd.not_mem_erase hj
    apply Classical.byContradiction
    intro empty
    have zero := (unloadedColumn p v f hf.1 j empty).symm.trans (miss j e)
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hj)
    exact nz k zero

theorem queryCharged (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (d : Draws F) (r : Raw) (v : Scales F) (i : Fin 31)
    (bad : Residual (base p r) v (firstGroup bits d i)) : Charged p bits d r v := by
  obtain ⟨f,hf,data,reserved,miss⟩ := bad
  let ts := firstGroup bits d i
  have len : ts.length = 16 := List.length_ofFn
  have sub : ts ⊆ fixed (wide bits d (fun _ => 0)) := by
    intro q hq
    simp only [fixed,List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hq⟩))))
  have loaded := loadedQuery (base p r) bits reg d v i f hf data reserved miss
  obtain ⟨ps,nd,size,all⟩ := loaded
  refine .inr ⟨ts.length,List.mem_range.mpr (by omega),ts,allLists _ _ sub,
    .inr ⟨f,hf,⟨ps,nd,?_,all⟩,reserved,miss⟩⟩
  change stepCount ts.length + 1 ≤ ps.length
  rw [len]; unfold stepCount; omega

#print axioms queryCharged

end Layer.Direct.Witness
