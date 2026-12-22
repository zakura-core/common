/- After W375FixedLayout. The main pass has no reserved pad.
   Each deletion starts again at the original target. The construction
   is greedy. Failure to find a pivot need not mean no completion exists. -/
import W375FixedLayout
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] part fixed wide

def Ready (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (lo : List (Q F)) : List (Q F) → Prop
  | [] => True
  | q::qs => Room p g v (qs ++ lo) q ∧ Ready p g v lo qs

omit [IsCharP F 2] in
theorem readyEnough (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (lo hi : List (Q F)) (init : Enough p g v lo) (h : Ready p g v lo hi) :
    Enough p g v (hi ++ lo) := by
  induction hi with
  | nil => exact init
  | cons q qs ih =>
    rw [Ready] at h
    rw [List.cons_append,Enough]
    exact ⟨h.1,ih h.2⟩

def FixedReady (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) :=
  let b := key p g v
  Ready p g v (part bits d b true) (part bits d b false)

def orderRows (bits : Nat → F) (d : Draws F) (b : Vec F) :=
  part bits d b false ++ part bits d b true

def fixedStage (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) :=
  build p g v [] (orderRows bits d (key p g v))

theorem preserved (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (ban : List Pad) (qs : List (Q F)) :
    key p g (build p g v ban qs).2 = key p g v := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [build]
    split
    · exact ih
    next i w h =>
      unfold pickMove at h
      have mem := List.mem_of_find?_eq_some h
      exact (keySpliceAt p g i w _ (optionSafe p g _ _ _ i w mem).2.2).trans ih

theorem fixedRobust (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) (h : FixedReady p g v bits d) :
    (fixedGroup p g v bits d).robust := by
  let b := key p g v
  refine robustOrder _ v rfl _ (layoutMem bits d b) ?_
  exact readyEnough p g v _ _ (padEnough p g v _ (prefixOnly bits d b)) h

theorem jointFixed (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F) (h : FixedReady p g v bits d) :
    let b := key p g v
    let s := fixedStage p g v bits d
    key p g s.2 = b ∧ ∀ z : Z F,
      let r := correction p s.2 s.1 (orderRows bits d b) z
      ∀ q ∈ fixed (wide bits d b), matrix (setScales p s.2) r q = dot z q.row := by
  intro b s
  have a := construct p g v [] (by decide) (orderRows bits d b)
    (fun z => ⟨z,by simp,fun _ _ => rfl⟩)
    (readyEnough p g v _ _ (padEnough p g v _ (prefixOnly bits d b)) h)
  exact ⟨a.2.2.1,fun z q hq => (corrected p s.2 s.1 (orderRows bits d b) a.2.2.2 z).2 q
    ((layoutMem bits d b q).mp hq)⟩

#print axioms preserved
#print axioms fixedRobust
#print axioms jointFixed

end Layer.Direct.Witness
