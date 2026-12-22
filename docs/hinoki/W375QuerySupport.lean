/- The initial queries and the two halves of round zero have explicit lane restrictions. -/
import W375EvaluationSpread
import W375LocalRank
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def residue (l : Lane) : Fin 16 := ⟨l.val%16,by omega⟩

omit [DecidableEq F] [IsCharP F 2] in
theorem inputOff (b : DataBlock) (l : Lane) (n : Nat) (ne : l.val%16 ≠ n%16) :
    dot (unitVec (.inr (b,l)) : Z F) (input n) = 0 := by
  simp only [input,loc,dot,unitVec]
  split
  · simp; grind
  · have off : l.val ≠ n%256 := by omega
    simp [Prod.ext_iff,Fin.ext_iff,off] <;> grind

def restrictedRows (bits : Nat → F) (d : Draws F) (js : List (Fin 16)) (q : Q F) :=
  PadOnly q ∨
  (∃ i : Fin 31, ∃ j ∈ js, q = (wide bits d (fun _ => 0)).first i j) ∨
  (∃ j : Fin 12, (∀ k : Fin 16, k.val%2 = j.val%2 → k ∈ js) ∧
    q = (wide bits d (fun _ => 0)).deep₁ 0 j)

omit [IsCharP F 2] in
theorem restrictedOff (bits : Nat → F) (d : Draws F) (js : List (Fin 16))
    (qs : List (Q F)) (rows : ∀ q ∈ qs, restrictedRows bits d js q)
    (g : Z F → F) (hg : InRows qs g) (b : DataBlock) (l : Lane)
    (ne : residue l ∉ js) : coeffAt g (b,l) = 0 := by
  apply hg.2
  intro q hq
  rcases rows q hq with pad|⟨i,j,hj,rfl⟩|⟨j,all,rfl⟩
  · exact (pad _ (fun _ => 0) (by intro i; simp [unitVec])).trans (zeroDot _)
  · simp only [wide,leaf]
    apply vanishGather
    intro k _
    apply inputOff
    intro e
    have same : residue l = j := Fin.ext (by simp only [residue]; omega)
    exact ne (same.symm ▸ hj)
  · simp only [wide,deepRow]
    apply vanishGather
    intro k _
    change dot _ (input (2*k + j.val%2)) = 0
    apply inputOff
    intro e
    exact ne (all _ (by simp only [residue]; omega))

omit [IsCharP F 2] in
theorem restrictedSize (bits : Nat → F) (d : Draws F)
    (js : List (Fin 16)) (qs : List (Q F))
    (rows : ∀ q ∈ qs, restrictedRows bits d js q)
    (g : Z F → F) (hg : InRows qs g) (b : DataBlock) :
    blockLive g b ≤ js.length * 16 := by
  let lanes := (List.finRange 256).filter fun l => coeffAt g (b,l) != 0
  let pool := js.flatMap fun j => (List.finRange 16).map fun k =>
    (⟨16*k.val + j.val,by omega⟩ : Lane)
  have sub : lanes ⊆ pool := by
    intro l hl
    have nz := bne_iff_ne.mp (List.mem_filter.mp hl).2
    have mem : residue l ∈ js := Classical.byContradiction fun ne =>
      nz (restrictedOff bits d js qs rows g hg b l ne)
    exact List.mem_flatMap.mpr ⟨residue l,mem,List.mem_map.mpr
      ⟨⟨l.val/16,by omega⟩,List.mem_finRange _,Fin.ext (by simp only [residue]; omega)⟩⟩
  have nd : lanes.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  apply Nat.le_trans (nd.length_le_of_subset sub)
  simp only [pool,List.length_flatMap,List.length_map,List.length_finRange,Schedule.sumConst]
  exact Nat.le_refl _

theorem restrictedSupport (bits : Nat → F) (d : Draws F) (h : Interior d)
    (js : List (Fin 16)) (cap : js.length ≤ 8) (qs : List (Q F))
    (rows : ∀ q ∈ qs, restrictedRows bits d js q)
    (g m f : Z F → F) (hg : InRows qs g) (hm : InRows (List.ofFn (messages d)) m)
    (eq : ∀ z, f z = g z + m z) :
    (live g dataSlots).length ≤ (live f dataSlots).length := by
  apply Nat.le_trans _ (supportFloor d h g m f hm eq)
  apply Nat.le_of_eq
  symm
  apply sparseOptimal d h
  intro b
  exact Nat.le_trans (restrictedSize bits d js qs rows g hg b)
    (Nat.mul_le_mul_right 16 cap)

#print axioms restrictedSupport

end Layer.Direct.Witness
