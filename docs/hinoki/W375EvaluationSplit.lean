/- Separate the six evaluation families from the final message rows. -/
import W375ReadyBound
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def evaluations (s : Wide F) :=
  List.ofFn s.pins ++ block s.deep₁ ++ List.ofFn s.switchPins ++ block s.first ++
    block s.deep₂ ++ block s.last

omit [DecidableEq F] in
theorem splitRows (qs ts : List (Q F)) (f : Z F → F) (hf : InRows (qs ++ ts) f) :
    ∃ g m, InRows qs g ∧ InRows ts m ∧ ∀ z, f z = g z + m z := by
  induction qs generalizing f with
  | nil =>
    refine ⟨fun _ => 0,f,⟨?_,fun _ _ => rfl⟩,hf,?_⟩
    · intro k x y; grind
    · intro z; grind
  | cons q qs ih =>
    obtain ⟨c,hc⟩ := splitHead q (qs ++ ts) f hf
    obtain ⟨g,m,hg,hm,eq⟩ := ih (fun z => f z + c * dot z q.row) (by
      constructor
      · intro k x y; simp only; rw [hf.1,dotAdd]; grind
      · intro z hz; simp only; rw [hc z hz]; grind)
    refine ⟨fun z => g z + c * dot z q.row,m,⟨?_,?_⟩,hm,?_⟩
    · intro k x y; simp only; rw [hg.1,dotAdd]; grind
    · intro z hz
      simp only
      rw [hg.2 z (fun t ht => hz t (List.mem_cons_of_mem _ ht)),hz q (by simp)]
      grind
    · intro z; specialize eq z; grind

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem fixedReorder (s : Wide F) (q : Q F) :
    q ∈ fixed s ↔ q ∈ evaluations s ++ List.ofFn s.message := by
  simp only [fixed,evaluations,List.mem_append]
  grind only

theorem splitFixed (bits : Nat → F) (d : Draws F) (b : Vec F) (f : Z F → F)
    (hf : InRows (fixed (wide bits d b)) f) :
    ∃ g m, InRows (evaluations (wide bits d b)) g ∧
      InRows (List.ofFn (messages d)) m ∧ ∀ z, f z = g z + m z := by
  apply splitRows
  exact ⟨hf.1,fun z hz => hf.2 z fun q hq => hz q ((fixedReorder _ _).mp hq)⟩

#print axioms splitFixed

end Layer.Direct.Witness
