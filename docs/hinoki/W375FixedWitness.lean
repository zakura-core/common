/- After W375SpanSearch and W375LowRows. All searches start at the
   sampled scales and keep the same target, including when a different
   witness is used for each reserved pad. -/
import W375SpanSearch
import W375LowRows
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def allPads : Pad → Bool := fun _ => true
def exceptPad (i : Pad) : Pad → Bool := fun j => decide (i ≠ j)

omit [DecidableEq F] [IsCharP F 2] in
theorem useAll (p : Public Data F) : eval p allPads = matrix p := by
  have h (r : Pads F) : mask allPads r = r := by funext i; simp [mask,allPads]
  funext r; unfold eval; rw [h]

omit [DecidableEq F] [IsCharP F 2] in
theorem useExcept (p : Public Data F) (v : Scales F) (i : Pad) :
    eval (setScales p v) (exceptPad i) = col p v i := by
  have h (r : Pads F) : mask (exceptPad i) r = reserve i r := by
    funext j; by_cases e : i = j <;> simp [mask,exceptPad,reserve,e]
  funext r; unfold eval col; rw [h]

def succeeds (G : Group F) (v : Scales F) (use : Pad → Bool) :=
  ∃ w, search G.p G.g v use G.qs = some w

def certified (G : Group F) (v : Scales F) :=
  succeeds G v allPads ∧ ∀ i, G.invariantAt i ∨ succeeds G v (exceptPad i)

theorem certificate (G : Group F) (v : Scales F) (hv : G.inside v) :
    certified G v ↔ G.robust := by
  unfold Group.inside at hv
  simp only [certified,succeeds,exactSearch,useAll,useExcept,hv,Group.robust,
    Group.complete,Group.redundant,Group.inside]

def fixedGroup (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) : Group F where
  p := p
  g := g
  b := key p g v
  qs := fixed (wide bits d (key p g v))
  small := by rw [(sizes _ 0).1]; decide

attribute [local irreducible] fixed wide

theorem fixedWitness (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) {w : Scales F}
    (ok : search p g v allPads (fixed (wide bits d (key p g v))) = some w) :
    key p g w = key p g v ∧ ∀ z : Z F,
      let qs := fixed (wide bits d (key p g v))
      let r := solve (setScales p w) allPads qs z
      ∀ q ∈ qs, matrix (setScales p w) r q = dot z q.row := by
  obtain ⟨e,h⟩ := found _ _ _ _ _ ok
  simp only [Matches,useAll] at h
  exact ⟨e,h⟩

-- This sublist can be handled jointly at the sampled scales. No
-- restriction on the remaining query points or the mixer is needed.
theorem lowWitness (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) (qs : List (Q F))
    (sub : qs.Sublist (fixed (wide bits d (key p g v))))
    (rows : let s := wide bits d (key p g v)
      ∀ q ∈ qs, (∃ i : Block, i.val < 8 ∧ q = s.message i) ∨
        ∃ i j, Low bits (bits (d.first i).val) ∧ q = s.first i j) :
    certified {fixedGroup p g v bits d with
      qs := qs
      small := Nat.le_trans sub.length_le (fixedGroup p g v bits d).small} v := by
  rw [certificate _ v (by rfl)]
  refine padRobust _ v rfl ?_
  intro q hq
  rcases rows q hq with ⟨i,hi,rfl⟩ | ⟨i,j,h,rfl⟩
  · exact firstBlocks _ _ _ i hi
  · exact firstLow _ _ _ i h j

theorem supportFromSearch (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (a : Data → F) (d u : Draws F) (t : F)
    (ok : certified (selectedRows p g (key p g v) (wide bits (along d u 0) (key p g v))
      (Nat.le_refl 15) id t) v)
    (move : let s := wide bits (along d u 0) (key p g v)
      ∀ y : Slot → F, ∃ z : Z F, (∀ q ∈ fixed s, dot z q.row = 0) ∧
      ∀ i, response s z t i = y i) : supported p g bits a d (key p g v) :=
  fullSupport p g bits a d u _ t (by rw [certificate _ v (by rfl)] at ok; exact ok) move

#print axioms fixedWitness
#print axioms lowWitness
#print axioms supportFromSearch

end Layer.Direct.Witness
