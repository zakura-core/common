/- Reindex the mixer's sparse extended claim as the dense BEEP vector.
   Check after W375Difference. -/
import W375Difference
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening Schedule
variable {F : Type} [Field F] [IsCharP F 2]

def position : Addr Data → Nat
| .inl i => i.val
| .inr (b,l) => (b.val+8)*256+l.val

theorem location (a : Addr Data) : position a < 65536 ∧
    loc ⟨position a / 256 % 256,by omega⟩ ⟨position a % 256,by omega⟩ = a := by
  constructor
  · rcases a with i|⟨b,l⟩ <;> simp only [position] <;> omega
  unfold loc
  split <;> rcases a with i|⟨b,l⟩ <;> rename_i h <;> simp only [position] at h ⊢
  · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))

def spike (k i : Nat) : F := if k = i then 1 else 0

def dense : R F → Vec F
| [] => fun _ => 0
| (a,c)::qs => fun i => c*spike (position a) i + dense qs i

omit [IsCharP F 2] in
theorem spikeDot (z : Z F) (k n : Nat) :
    dot z (gather input (spike k) n) = if k < n then dot z (input k) else 0 := by
  induction n with
  | zero => simp [gather,dot]
  | succ n ih =>
    rw [gatherSucc,ih]
    by_cases eq : k = n
    · subst k; simp [spike] <;> grind
    · have e : k < n+1 ↔ k < n := by omega
      simp [spike,eq,e] <;> grind

omit [IsCharP F 2] in
theorem denseDot (z : Z F) (q : R F) : dot z (gather input (dense q) 65536) = dot z q := by
  induction q with
  | nil =>
    have e (n : Nat) : dot z (gather input (fun _ => 0) n) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [gatherSucc,ih]; grind
    exact e _
  | cons p q ih =>
    obtain ⟨a,c⟩ := p
    rw [dense,blend,ih,spikeDot,ite_eq_left (location a).1]
    simp only [input,(location a).2,dot]
    grind

def targetVec (m : Mixer Data F) (g : Claim Data F) := dense (extend m g.weights)

theorem initVan (m : Mixer Data F) (g : Claim Data F) (w : Data → F) (r : Pads F)
    (h : plain w g.weights = 0) :
    Van (mix m w r) input 65536 (targetVec m g) := by
  unfold Van targetVec
  rw [denseDot,corrected,h]

end Layer.Concrete
