/- After W375FixedAssembly. Split the actual seven disclosure families
   by their input support. The order is for solving equations only. -/
import W375FixedAssembly
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def tagged {n m : Nat} (row : Fin n → Fin m → Q F) (low : Fin n → Fin m → Bool) :=
  (List.finRange n).flatMap fun i => List.ofFn fun j => (row i j,low i j)

instance belowDec (bits : Nat → F) (m : Nat) (x : F) : Decidable (Below bits m x) := by
  unfold Below; infer_instance

instance deepDec (bits : Nat → F) (r : Nat) (x : F) : Decidable (DeepLow bits r x) := by
  unfold DeepLow; split <;> infer_instance

def layout (bits : Nat → F) (d : Draws F) (b : Vec F) : List (Q F × Bool) :=
  let s := wide bits d b
  List.ofFn (fun i => (s.pins i,decide (Below bits 7 ((d.pins i)^16)))) ++
  tagged s.deep₁ (fun i j => decide (DeepLow bits i.val (sample d i.val (j.val/2)))) ++
  List.ofFn (fun i => (s.switchPins i,decide (Below bits 7 (d.switch i)))) ++
  tagged s.first (fun i _ => decide (Low bits (bits (d.first i).val))) ++
  tagged s.deep₂ (fun i j => decide (DeepLow bits (i.val+4) (sample d (i.val+4) (j.val/2)))) ++
  tagged s.last (fun i _ => decide (Below bits 3 (bits (d.last i).val))) ++
  List.ofFn (fun i => (s.message i,decide (i.val < 8)))

def part (bits : Nat → F) (d : Draws F) (b : Vec F) (low : Bool) :=
  ((layout bits d b).filter (fun x => x.2 == low)).map Prod.fst

attribute [local irreducible] wide fixed

omit [IsCharP F 2] in
theorem layoutMem (bits : Nat → F) (d : Draws F) (b : Vec F) (q : Q F) :
    q ∈ fixed (wide bits d b) ↔
      q ∈ part bits d b false ++ part bits d b true := by
  have a : q ∈ part bits d b false ++ part bits d b true ↔
      q ∈ (layout bits d b).map Prod.fst := by
    simp only [part,List.mem_append,List.mem_map,List.mem_filter,beq_iff_eq]
    constructor
    · rintro (⟨x,⟨h,_⟩,e⟩ | ⟨x,⟨h,_⟩,e⟩) <;> exact ⟨x,h,e⟩
    · rintro ⟨x,h,e⟩
      cases hx : x.2
      · exact .inl ⟨x,⟨h,hx⟩,e⟩
      · exact .inr ⟨x,⟨h,hx⟩,e⟩
  rw [a]
  have blk {n m : Nat} (r : Fin n → Fin m → Q F) (l : Fin n → Fin m → Bool) :
      (tagged r l).map Prod.fst = block r := by
    simp [tagged,block,List.map_flatMap,List.map_ofFn,Function.comp_def]
  simp only [layout,List.map_append,blk,List.map_ofFn,Function.comp_def,fixed,List.mem_append]
  grind only

omit [IsCharP F 2] in
theorem prefixOnly (bits : Nat → F) (d : Draws F) (b : Vec F) (q : Q F)
    (mem : q ∈ part bits d b true) : PadOnly q := by
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨h,low⟩ := List.mem_filter.mp h
  simp only [layout,tagged,List.mem_append,List.mem_ofFn,List.mem_flatMap] at h
  rcases h with (((((⟨i,rfl⟩ | ⟨i,_,j,rfl⟩) | ⟨i,rfl⟩) | ⟨i,_,j,rfl⟩) |
    ⟨i,_,j,rfl⟩) | ⟨i,_,j,rfl⟩) | ⟨i,rfl⟩ <;>
    simp only [beq_iff_eq,decide_eq_true_eq] at low
  · exact pinPrefix _ _ _ i low
  · simp only [wide]; exact deepPrefix _ _ _ _ (by omega) low
  · exact switchPrefix _ _ _ i low
  · exact firstLow _ _ _ i low j
  · simp only [wide]; exact deepPrefix _ _ _ _ (by omega) low
  · exact lastPrefix _ _ _ i j low
  · exact firstBlocks _ _ _ i low

#print axioms layoutMem
#print axioms prefixOnly

end Layer.Direct.Witness
