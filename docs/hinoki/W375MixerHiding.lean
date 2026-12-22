/- Joint field hiding averaged over the wide compact mixer.
   Check after W375MixerAverage. The observer sees even the raw UInt64
   choices and all accepted scales. No successful-test conditioning. -/
import W375MixerAverage
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

abbrev Test (F : Type) := Raw → Scales F → Observer F

def observations (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w : Data → F) (s : Sampling F) (e : Experiment F) (test : Test F) :=
  tally s.raw fun r => tally s.scales.values fun v =>
    Concrete.total (placed p r v) g bits w e (test r v) (trials e.field e.draws)

theorem sumNear {A : Type} (xs : List A) (f g h : A → Nat) (k : Nat)
    (bound : ∀ a, Near (f a) (g a) (h a*k)) :
    Near (tally xs f) (tally xs g) (tally xs h*k) := by
  induction xs with
  | nil => simp [Near,tally]
  | cons x l ih =>
    have b := bound x
    simp only [Near,tally,List.map_cons,List.sum_cons,Nat.add_mul] at ih b ⊢
    omega

theorem affineSum {A : Type} (xs : List A) (f : A → Nat) (c k : Nat) :
    tally xs (fun x => c + k*f x) = c*xs.length + k*tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons x l ih =>
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add] at ih ⊢
    omega

omit [IsCharP F 2] in
theorem budget (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    tally s.raw (fun r => tally s.scales.values (fun v => allowance (placed p r v) bits e.draws)) =
      15*samples s e + (2^128-15)*referenceFailures p bits s e := by
  unfold allowance
  have eq (r : Raw) :
      tally s.scales.values (fun v => 15*e.draws.length +
        (2^128-15)*rejected (placed p r v) bits e.draws) =
      15*e.draws.length*s.scales.values.length + (2^128-15)*misses p bits s.scales r e.draws :=
    affineSum _ _ _ _
  simp only [eq]
  rw [affineSum,referenceFailures,samples]
  rw [Nat.mul_assoc 15,Nat.mul_comm _ s.raw.length,Nat.mul_left_comm s.raw.length]

omit [DecidableEq F] in
theorem positive (s : Sampling F) (e : Experiment F) :
    0 < samples s e * 2^128 * e.pads.length := by
  have h : 0 < s.raw.length := List.length_pos_of_mem (s.all (fun _ => 0))
  have one : Valid (fun _ => (1:F)) := by intro i; grind
  have k := List.length_pos_of_mem ((s.scales.support _).2 one)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h (Nat.mul_pos e.positive k)) (by decide))
    (List.length_pos_of_mem (e.allPads (fun _ => 0)))

theorem referenceCost (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (s : Sampling F) (e : Experiment F) (test : Test F) :
    Near (observations p g bits y s e test) (observations p g bits w s e test)
      ((15*samples s e + (2^128-15)*referenceFailures p bits s e)*e.pads.length) := by
    rw [← budget p bits s e]
    apply sumNear
    intro r
    apply sumNear
    intro v
    exact (jointHiding (placed p r v) g bits w y hw hy e (test r v)).2.2

-- Divide both counts by samples * 2^128 * pads.length. The resulting
-- advantage is at most 1280 / 2^128 plus the fraction of placements and
-- draws with no passing assignment. The latter still needs an estimate.
theorem averagedHiding (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (s : Sampling F) (e : Experiment F) (test : Test F) :
    Near (observations p g bits y s e test) (observations p g bits w s e test)
      ((1280*samples s e + 2^128*impossible p bits s e)*e.pads.length) := by
  have h := referenceCost p g bits w y hw hy s e test
  have le : 15*samples s e + (2^128-15)*referenceFailures p bits s e ≤
      1280*samples s e + 2^128*impossible p bits s e := by
    have b := (average p bits s e).2
    unfold width at b
    omega
  have c := Nat.mul_le_mul_right e.pads.length le
  exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left c _),Nat.le_trans h.2 (Nat.add_le_add_left c _)⟩

#print axioms averagedHiding
end Layer.RandomMixer
