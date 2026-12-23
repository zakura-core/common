/- Each active lane has three disjoint blocks beyond the recorded prefix. -/
import W375LaneCode
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem laneLoads (bits : Nat → F) (reg : RegularBasis bits) (ys : List F)
    (cap : ys.length ≤ 32) (ls : List (Fin 16)) (nd : ls.Nodup)
    (f : Z F → F) (hf : Tracks bits ys ls f)
    (p : Public Data F) (v : Scales F) (i : Pad) (miss : Vanishes p v f i) :
    ∃ js : List Pad, js.Nodup ∧ (laneMask ls f).length + ls.length*3 - 1 ≤ js.length ∧
      ∀ j ∈ js, Loaded p f j ∧ j ≠ i ∧ laneOf j ∈ ls := by
  let blocks := Salted.pairs ls (fun _ => List.finRange 3)
  have pickable (t : Fin 16 × Fin 3) : ∃ j : Pad, t ∈ blocks →
      laneOf j = t.1 ∧ j.val/512 = t.2.val+1 ∧ f (unitVec (.inl j)) ≠ 0 := by
    by_cases mem : t ∈ blocks
    · obtain ⟨k,lo,hi,nz⟩ := (hf.2.2 t.1).mp (Salted.memPairs.mp mem).1
      obtain ⟨T,h,eq⟩ := hf.2.1 t.1
      rw [eq k hi] at nz
      obtain ⟨j,lt,ne⟩ := chunkLive bits reg ys 5 (by decide) cap T h k lo hi nz
        (t.2.val+1) (by omega)
      rw [← eq _ (by omega)] at ne
      unfold valueAt at ne
      rw [wordPad _ (by omega)] at ne
      exact ⟨_,fun _ => ⟨Fin.ext (by simp only [laneOf]; omega),by simp only; omega,ne⟩⟩
    · exact ⟨0,fun h => (mem h).elim⟩
  let pick := fun t => Classical.choose (pickable t)
  have spec (t) (ht : t ∈ blocks) : laneOf (pick t) = t.1 ∧
      (pick t).val/512 = t.2.val+1 ∧ f (unitVec (.inl (pick t))) ≠ 0 :=
    Classical.choose_spec (pickable t) ht
  have low (j : Pad) (hj : j ∈ laneMask ls f) :
      laneOf j ∈ ls ∧ j.val < 512 ∧ f (unitVec (.inl j)) ≠ 0 := by
    obtain ⟨m,nz⟩ := List.mem_filter.mp hj
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
    refine ⟨?_,by simp only [padLane]; omega,bne_iff_ne.mp nz⟩
    have eq : laneOf (padLane t.1 ⟨t.2.val,by omega⟩) = t.1 :=
      Fin.ext (by simp only [laneOf,padLane]; omega)
    rw [eq]; exact (Salted.memPairs.mp ht).1
  let ps := laneMask ls f ++ blocks.map pick
  have uniq : ps.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.Nodup.sublist List.filter_sublist (laneDistinct ls nd),?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (Salted.distinctPairs _ _ nd (List.nodup_finRange _))
      intro a b ha hb ne eq
      have x := spec a ha
      rw [eq] at x
      have y := spec b hb
      exact ne (Prod.ext (x.1.symm.trans y.1) (Fin.ext (by omega)))
    · intro a ha b hb eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
      have := (spec t ht).2.1
      have := (low a ha).2.1
      omega
  refine ⟨ps.erase i,uniq.erase i,?_,?_⟩
  · have len : ps.length = (laneMask ls f).length + ls.length*3 := by
      unfold ps blocks; rw [List.length_append,List.length_map,Salted.countPairs,List.length_finRange]
    by_cases m : i ∈ ps
    · rw [List.length_erase_of_mem m,len]; omega
    · rw [List.erase_of_not_mem m,len]; omega
  · intro j hj
    have ne : j ≠ i := by intro e; subst j; exact uniq.not_mem_erase hj
    have live : laneOf j ∈ ls ∧ f (unitVec (.inl j)) ≠ 0 := by
      rcases List.mem_append.mp (List.mem_of_mem_erase hj) with a|b
      · exact ⟨(low j a).1,(low j a).2.2⟩
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp b
        rw [(spec t ht).1]
        exact ⟨(Salted.memPairs.mp ht).1,(spec t ht).2.2⟩
    exact ⟨Classical.byContradiction fun empty => live.2
      ((unloadedColumn p v f hf.1 j empty).symm.trans (miss j ne)),ne,live.1⟩

#print axioms laneLoads

end Layer.Direct.Witness
