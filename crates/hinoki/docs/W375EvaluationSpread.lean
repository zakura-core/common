/- Count blocks where no single message multiplier matches more than half the lanes. -/
import W375SparseSupport
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def spreadBlocks (d : Draws F) (g : Z F → F) :=
  (List.finRange 248).filter fun b => decide (128 ≤ distance d g b)

theorem spreadBlocksIff (d : Draws F) (h : Interior d) (g : Z F → F) (b : DataBlock) :
    b ∈ spreadBlocks d g ↔ ∀ c, 128 ≤ deviations d g b c := by
  constructor
  · intro hb c
    exact Nat.le_trans (_root_.of_decide_eq_true (List.mem_filter.mp hb).2)
      (distanceLe d h g b c)
  · intro all
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (all (mode d g b))⟩

omit [IsCharP F 2] in
theorem spreadCost (d : Draws F) (g : Z F → F) :
    128 * (spreadBlocks d g).length ≤ floorSum d g := by
  exact thresholdCost _ (distance d g) 128

theorem spreadExcludes (d : Draws F) (h : Interior d) (g m f : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (eq : ∀ z, f z = g z + m z)
    (many : 140 ≤ (spreadBlocks d g).length) :
    17920 ≤ (live f dataSlots).length := by
  exact Nat.le_trans (Nat.mul_le_mul_left 128 many)
    (Nat.le_trans (spreadCost d g) (supportFloor d h g m f hm eq))

-- Every remaining combination has a strict majority agreeing with
-- a single ratio in at least 109 data blocks, before message adjustment.
theorem remainingSpread (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (r : Raw) (v : Scales F) (h : Interior d) (bad : Remaining p bits d r v) :
    ∃ g, InRows (evaluations (wide bits d (fun _ => 0))) g ∧
      ¬InRows (List.ofFn (messages d)) g ∧
      floorSum d g < 17820 ∧ (spreadBlocks d g).length ≤ 139 ∧
      ∀ b ∉ spreadBlocks d g, ∃ c, deviations d g b c < 128 ∧
        ∀ t, deviations d g b t < 128 → t = c := by
  obtain ⟨g,f,hg,other,_,_,lower,few,_⟩ := remainingSupport p bits d r v h bad
  have cost := spreadCost d g
  refine ⟨g,hg,other,by omega,by omega,?_⟩
  intro b hb
  have lo : deviations d g b (mode d g b) < 128 :=
    Nat.lt_of_not_le fun big => hb (List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true big⟩)
  refine ⟨_,lo,?_⟩
  intro t ht
  apply Classical.byContradiction
  intro ne
  have := twoCosts d h g b t _ ne
  omega

#print axioms spreadExcludes
#print axioms remainingSpread


-- If an evaluation combination already touches at most half of each
-- block, no message correction can reduce its support at all.
theorem sparseOptimal (d : Draws F) (h : Interior d) (g : Z F → F)
    (sparse : ∀ b, blockLive g b ≤ 128) :
    floorSum d g = (live g dataSlots).length := by
  rw [supportSum]
  suffices distance d g = blockLive g by rw [← this]; rfl
  funext b
  have zero : blockLive g b = deviations d g b 0 := by
    apply adjusted
    intro l; grind
  have upper := distanceLe d h g b 0
  have cap := sparse b
  unfold distance at upper ⊢
  by_cases e : mode d g b = 0
  · rw [e,zero]
  have low := twoCosts d h g b _ 0 e
  omega

theorem shortSpread (d : Draws F) (h : Interior d) (g m f : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (eq : ∀ z, f z = g z + m z)
    (qs ts : List (Q F)) (small : Narrow qs f) (sub : ts ⊆ qs)
    (cap : ts.length ≤ 16) (form : InRows ts f) :
    floorSum d g < 144 ∧ (spreadBlocks d g).length ≤ 1 ∧
      (crowded f).length ≤ 1 := by
  have upper := small ts sub (by omega) form
  rw [cutoff,ite_eq_left cap] at upper
  have := supportFloor d h g m f hm eq
  have := spreadCost d g
  have := crowdedCost f
  omega

#print axioms sparseOptimal
#print axioms shortSpread

end Layer.Direct.Witness
