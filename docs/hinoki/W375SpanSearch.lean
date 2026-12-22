/- After W375ColumnExchange. The finite search is an existence
   criterion. The Cartesian product is too large to run at BEEP size.
   Individual candidates can be checked without generating the list. -/
import W375ColumnExchange
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def variants (p : Public Data F) (g : Claim Data F) (v : Scales F) :
    List Pad → List (Scales F)
  | [] => [v]
  | i::is => (variants p g v is).flatMap fun a =>
      (choices p g v i).map fun w => splice p i w a

theorem preserves (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (is : List Pad) (a : Scales F) (mem : a ∈ variants p g v is) :
    key p g a = key p g v := by
  induction is generalizing a with
  | nil => simp [variants] at mem; rw [mem]
  | cons i is ih =>
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have eq := ih b hb
    exact (keySpliceAt p g i w b ((sameMass p g v i hw).trans
      (congrFun eq i.val).symm)).trans eq

theorem restrictTo (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (use : Pad → Bool) (qs : List (Q F)) (is : List Pad)
    (u : Scales F) (eq : key p g u = key p g v)
    (cov : CoversRows qs (eval (setScales p u) use)) :
    ∃ a ∈ variants p g v is, ∃ b : Scales F, key p g b = key p g v ∧
      CoversRows qs (eval (setScales p b) use) ∧
      ∀ j, p.mixer.anchor j ∈ is → a j = b j := by
  induction is with
  | nil => exact ⟨v,by simp [variants],u,eq,cov,by simp⟩
  | cons i is ih =>
    obtain ⟨a,ha,b,hb,hc,agree⟩ := ih
    obtain ⟨w,hw,he,hf⟩ := exchange p g use qs i v b hb hc
    refine ⟨splice p i w a,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,
      splice p i w b,he,hf,?_⟩
    intro j hj
    unfold splice; split
    · rfl
    next h => exact agree j ((List.mem_cons.mp hj).resolve_left h)

def search (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (use : Pad → Bool) (qs : List (Q F)) :=
  (variants p g v (List.finRange 2048)).find? fun w => test (setScales p w) use qs

theorem found (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (use : Pad → Bool) (qs : List (Q F)) {w : Scales F}
    (h : search p g v use qs = some w) :
    key p g w = key p g v ∧ ∀ z, Matches (setScales p w) use qs z
      (solve (setScales p w) use qs z) := by
  unfold search at h
  refine ⟨preserves p g v (List.finRange 2048) w (List.mem_of_find?_eq_some h),?_⟩
  intro z
  obtain ⟨r,hr⟩ := (testExact (setScales p w) use qs).mp (List.find?_some (p := fun a => test (setScales p a) use qs) h) z
  exact recover _ _ _ _ r hr

theorem exactSearch (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (use : Pad → Bool) (qs : List (Q F)) :
    (∃ w, search p g v use qs = some w) ↔
    ∃ u, key p g u = key p g v ∧ CoversRows qs (eval (setScales p u) use) := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨e,c⟩ := found p g v use qs h
    exact ⟨w,e,fun z => ⟨_,c z⟩⟩
  · rintro ⟨u,e,c⟩
    obtain ⟨a,ha,b,_,hb,agree⟩ := restrictTo p g v use qs (List.finRange 2048) u e c
    have eq : a = b := funext fun j => agree j (List.mem_finRange _)
    subst b
    cases h : search p g v use qs with
    | some w => exact ⟨w,rfl⟩
    | none =>
      have fail := List.find?_eq_none.mp h a ha
      have ok := (testExact _ _ _).mpr hb
      simp [ok] at fail

#print axioms found
#print axioms exactSearch

end Layer.Direct.Witness
