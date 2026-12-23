/- Remove inactive blocks before applying the short-list bound. -/
import W375MessageLanes
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

def keepBlocks (f : Z F → F) : List Block :=
  (List.finRange 8).map (fun i => ⟨i.val,by omega⟩) ++
    (activeBlocks f).map fun b => ⟨b.val+8,by omega⟩

omit [DecidableEq F] in
private theorem clearOne (a c : F) (nc : c ≠ 0) : a*c⁻¹*c + a = 0 := by
  have := Field.inv_mul_cancel nc
  grind

omit [DecidableEq F] [IsCharP F 2] in
private theorem zeroTerm (a b : F) : a*0+b = b := by grind

theorem trimMessages (rows : Block → Q F)
    (delta : ∀ b : Fin 248, ∃ c : F, c ≠ 0 ∧ ∀ i : Block,
      dot (unitVec (.inr (b,(0:Lane)))) (rows i).row = if i.val = b.val+8 then c else 0) (f : Z F → F)
    (hf : InRows (List.ofFn rows) f) :
    InRows ((keepBlocks f).map rows) f := by
  refine ⟨hf.1,?_⟩
  intro z hz
  have aux (is : List Block) (nd : is.Nodup) (y : Z F)
      (quiet : ∀ i ∈ keepBlocks f, dot y (rows i).row = 0)
      (rest : ∀ i : Block, i ∉ is → dot y (rows i).row = 0) : f y = 0 := by
    induction is generalizing y with
    | nil =>
      apply hf.2
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact rest i (by simp)
    | cons i is ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      by_cases mem : i ∈ keepBlocks f
      · apply ih tail y quiet
        intro j hj
        by_cases e : j = i
        · subst j; exact quiet i mem
        · exact rest j (by simp [e,hj])
      have large : 8 ≤ i.val := by
        apply Nat.le_of_not_lt
        intro lt
        exact mem (List.mem_append.mpr (.inl (List.mem_map.mpr
          ⟨⟨i.val,lt⟩,List.mem_finRange _,rfl⟩)))
      let b : Fin 248 := ⟨i.val-8,by omega⟩
      have eq : i.val = b.val+8 := by unfold b; simp; omega
      let x : Z F := unitVec (.inr (b,0))
      have zero : f x = 0 := by
        apply Classical.byContradiction
        intro nz
        exact mem (List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨b,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr nz⟩,Fin.ext eq.symm⟩)))
      obtain ⟨c,nc,hit⟩ := delta b
      let k := dot y (rows i).row * c⁻¹
      have same (j : Block) (ne : j ≠ i) :
          dot (axpy k x y) (rows j).row = dot y (rows j).row := by
        rw [dotAdd]
        have off : j.val ≠ b.val+8 := fun e => ne (Fin.ext (e.trans eq.symm))
        unfold x; rw [hit,ite_eq_right off]; simp only [zeroTerm]
      have a := ih tail (axpy k x y) (by
        intro j hj; rw [same j (by rintro rfl; contradiction),quiet j hj]) (by
        intro j hj
        by_cases e : j = i
        · subst j
          rw [dotAdd]
          unfold x k
          rw [hit,ite_eq_left eq]
          exact clearOne _ _ nc
        · rw [same j e,rest j (by simp [e,hj])])
      rw [hf.1,zero,zeroTerm] at a; exact a
  exact aux (List.finRange 256) (List.nodup_finRange _) z
    (fun i hi => hz _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    (fun i hi => (hi (List.mem_finRange _)).elim)

theorem messageExcluded (bits : Nat → F) (d : Draws F) (h : Interior d) (f : Z F → F)
    (hf : InRows (List.ofFn (messages d)) f) (nz : ∃ j, coeffAt f j ≠ 0) :
    ¬Narrow (fixed (wide bits d (fun _ => 0))) f := by
  intro small
  obtain ⟨⟨b,l⟩,ne⟩ := nz
  have pos : 0 < (activeBlocks f).length := List.length_pos_of_mem
    (show b ∈ activeBlocks f from List.mem_filter.mpr
      ⟨List.mem_finRange _,bne_iff_ne.mpr (laneActive d h f hf b l 0 ne)⟩)
  have len : (activeBlocks f).length ≤ 248 := by
    unfold activeBlocks; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have a := small _ (by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_ofFn.mpr ⟨i,rfl⟩))))) (by
        simp only [keepBlocks,List.length_map,List.length_append,List.length_finRange]; omega)
    (trimMessages (messages d) (fun b => blockDelta d h b 0) f hf)
  rw [liveBlocks d h f hf] at a
  simp only [keepBlocks,List.length_map,List.length_append,List.length_finRange,cutoff] at a
  split at a <;> omega

#print axioms messageExcluded

end Layer.Direct.Witness
