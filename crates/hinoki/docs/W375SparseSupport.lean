/- Necessary support conditions on the concrete remaining event. -/
import W375BlockRigidity
import W375PadSupport
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] msg messageWeight mode fixed wide evaluations

def normalizedEval (d : Draws F) (g : Z F → F) (z : Z F) :=
  g z + correctionRows d (mode d g) (List.finRange 248) z

theorem sparseCorrection (d : Draws F) (h : Interior d) (g m f : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (eq : ∀ z, f z = g z + m z) :
    ∃ bs : List Block, bs.length ≤ 8 + (crowded f).length ∧
      InRows (bs.map (messages d)) (fun z => f z + normalizedEval d g z) := by
  let u := fun z => f z + normalizedEval d g z
  let a := correctionRows d (mode d g) (List.finRange 248)
  have same (z : Z F) : u z = m z + a z := by
    change f z + (g z + a z) = _
    rw [eq]; grind
  have ha : InRows (List.ofFn (messages d)) a := correctionSpan _ _ _
  have hu : InRows (List.ofFn (messages d)) u := by
    constructor
    · intro k x y; rw [same,same,same,hm.1,ha.1]; grind
    · intro z hz; rw [same,hm.2 z hz,ha.2 z hz]; grind
  have sub : activeBlocks u ⊆ crowded f := by
    intro b hb
    have nz := bne_iff_ne.mp (List.mem_filter.mp hb).2
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,decide_eq_true (Nat.le_of_not_lt ?_)⟩
    intro small
    have e := rigid d h g m f hm eq b small 0
    have ac : coeffAt a (b,0) = mode d g b * messageWeight d b 0 := by
      unfold a
      rw [correctionCoeff d h _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]
    change coeffAt f (b,0) + (coeffAt g (b,0) + coeffAt a (b,0)) ≠ 0 at nz
    grind
  have nd : (activeBlocks u).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  refine ⟨keepBlocks u,?_,trimMessages (messages d) (fun b => blockDelta d h b 0) u hu⟩
  simp only [keepBlocks,List.length_append,List.length_map,List.length_finRange]
  exact Nat.add_le_add_left (nd.length_le_of_subset sub) _

-- The lower bound is evaluated before choosing the final message rows.
-- A short representation also limits the number of free corrections.
theorem remainingSupport (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (r : Raw) (v : Scales F) (h : Interior d) (bad : Remaining p bits d r v) :
    ∃ g f, InRows (evaluations (wide bits d (fun _ => 0))) g ∧
      ¬InRows (List.ofFn (messages d)) g ∧
      (∃ i, Vanishes (base p r) v f i) ∧ ¬WideSupport (base p r) f 1252 ∧
      max (floorSum d g) ((padSupport f).length - 1) ≤ (live f dataSlots).length ∧
      (live f dataSlots).length < 17820 ∧
      ∃ bs : List Block, bs.length ≤ 147 ∧
        InRows (bs.map (messages d)) (fun z => f z + normalizedEval d g z) ∧
        ∀ ts : List (Q F), ts ⊆ fixed (wide bits d (fun _ => 0)) → ts.length ≤ 392 →
          InRows ts f → floorSum d g < cutoff ts.length ∧
          128 * (bs.length - 8) < cutoff ts.length := by
  obtain ⟨f,hf,_,⟨i,miss⟩,few,thin,narrow,other⟩ := bad
  obtain ⟨g,m,hg,hm,eq⟩ := splitFixed _ _ _ _ hf
  have floor := supportFloor d h g m f hm eq
  have pads := padLower _ _ _ hf.1 i miss
  obtain ⟨bs,len,span⟩ := sparseCorrection d h g m f hm eq
  have cost := crowdedCost f
  refine ⟨g,f,hg,?_,⟨i,miss⟩,thin,Nat.max_le.mpr ⟨floor,by omega⟩,
    few,bs,by omega,span,?_⟩
  · intro also
    apply other
    refine ⟨hf.1,?_⟩
    intro z hz; rw [eq,also.2 z hz,hm.2 z hz]; grind
  · intro ts sub cap form
    have lt := narrow ts sub cap form
    omega

#print axioms sparseCorrection
#print axioms remainingSupport

end Layer.Direct.Witness
