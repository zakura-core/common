/- After W375DirectClass. Count the 79 additive coefficients together
   before averaging over raw shuffle words and accepted scale vectors.
   A class fixes the other challenges, positions and the actual mixer. -/
import W375DirectClass
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete BatchLine RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def covered (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (a : Data → F) :=
  Sweep.possible (Ready p bits (targetVec p.mixer g) a)

noncomputable def uncoveredCount (e : Experiment F) (p : Public Data F)
    (g : Claim Data F) (bits : Nat → F) (a : Data → F) :=
  count e.draws fun d => ¬covered p g bits a d

theorem perMixer (e : Experiment F) (p : Public Data F) (g : Claim Data F)
    (bits : Nat → F) (a : Data → F) :
    (2^128-1)*scarceCount e p g bits a e.draws ≤
      15*e.draws.length + (2^128-16)*uncoveredCount e p g bits a := by
  classical
  let P := Ready p bits (targetVec p.mixer g) a
  let C := Sweep.possible P
  have cost := Sweep.sweepLoss P e (readyLoss p bits (targetVec p.mixer g) a)
  have split (ds : List (Draws F)) :
      scarceCount e p g bits a ds ≤ count ds (fun d => ¬C d) + count ds (Sweep.lost P) ∧
      count ds C + count ds (fun d => ¬C d) = ds.length := by
    induction ds with
    | nil => simp [scarceCount,hits,count]
    | cons d ds ih =>
      have ok : P d → scarce e p (instanceAt p g bits d) a = false :=
        plenty e p bits _ a d
      change _ ≤ _ + count (d::ds) (fun d => C d ∧ ¬P d) ∧ _
      simp only [scarceCount,hits,count,List.filter_cons,decide_eq_true_eq,List.length_cons] at ih ⊢
      by_cases c : C d <;> by_cases h : P d <;>
        simp [c,h,show Sweep.lost P = (fun d => C d ∧ ¬P d) from rfl] at ih ⊢ <;>
        first | omega | (rw [ok h]; simp; omega) | (split <;> simp_all only [List.length_cons] <;> omega)
  obtain ⟨le,total⟩ := split e.draws
  change (2^128-1)*count e.draws (Sweep.lost P) ≤ 15*count e.draws C at cost
  change _ ≤ _ + (2^128-16)*count e.draws (fun d => ¬C d)
  omega

noncomputable def uncoveredTotal (p : Public Data F) (g : Claim Data F)
    (bits : Nat → F) (a : Data → F) (s : Sampling F) (e : Experiment F) :=
  tally s.raw fun r => tally s.scales.values fun v =>
    uncoveredCount e (placed p r v) g bits a

private theorem collect {A : Type} (xs : List A) (f h : A → Nat) (n : Nat)
    (bd : ∀ i, (2^128-1)*f i ≤ 15*n + (2^128-16)*h i) :
    (2^128-1)*tally xs f ≤ 15*(n*xs.length) + (2^128-16)*tally xs h := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have b := bd x
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem averaged (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (s : Sampling F) (e : Experiment F) :
    (2^128-1)*scarceTotal p g bits a s e ≤
      15*samples s e + (2^128-16)*uncoveredTotal p g bits a s e := by
  unfold samples
  rw [Nat.mul_comm s.raw.length]
  apply collect
  intro r
  apply collect
  intro v
  exact perMixer e (placed p r v) g bits a

-- The count of uncovered classes is weighted by the number of draws
-- in each class. It remains to bound it for the concrete row family.
theorem fromClasses (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (s : Sampling F) (e : Experiment F)
    (bound : 2^128*uncoveredTotal p g bits a s e ≤ 226*samples s e) :
    (2^128-15)*scarceTotal p g bits a s e ≤ 241*samples s e := by
  have h := averaged p g bits a s e
  omega

#print axioms averaged
#print axioms fromClasses
end Layer.Direct
