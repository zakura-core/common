/- Build after W375ShuffleCount and W375MixerBudget. Separate the
   probability of repeated collisions from the existence of a coordinate
   selection argument for the rows. The latter remains a hypothesis. -/
import W375ShuffleCount
import W375MixerBudget
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

-- Allow one possible starting point per data coordinate. No union
-- over subsets of the 2048 pads is needed, since choices are adaptive.
set_option exponentiation.threshold 300 in
omit [IsCharP F 2] [DecidableEq F] in
theorem manyCollisions (s : Sampling F) (bad : Raw → Prop)
    (events : Nat → Raw → Prop)
    (cover : ∀ r, bad r → ∃ j < 63488, events j r)
    (traces : ∀ j < 63488, Streak 288 (events j)) :
    2^128 * count s.raw bad ≤ s.raw.length := by
  let cap := 12^288 * s.raw.length / 17^288
  have h := Coverage.union s.raw bad events 63488 cap (fun r _ => cover r)
    (fun j hj => (Nat.le_div_iff_mul_le (by decide : 0 < (17:Nat)^288)).2 (by
      rw [Nat.mul_comm]; exact consecutive s (traces j hj)))
  have ratio : 2^128 * 63488 * 12^288 ≤ (17:Nat)^288 := by decide
  apply Nat.le_trans (Nat.mul_le_mul_left (2^128) h)
  rw [← Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (17:Nat)^288)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  rw [← Nat.mul_assoc,Nat.mul_comm s.raw.length]
  exact Nat.mul_le_mul_right _ ratio

def Selection (s : Wide F) :=
  Moves s ∧ ∃ events : Nat → Raw → Prop,
    (∀ j < 63488, Streak 288 (events j)) ∧
    ∀ r, ¬Grouped s r → ∃ j < 63488, events j r

theorem selected (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (d : Draws F) (good : Selection (wide bits d (fun _ => 0))) :
    2^128 * count s.raw (fun r => obstructed p bits s.scales r d = true) ≤ s.raw.length := by
  obtain ⟨m,events,traces,cover⟩ := good
  apply manyCollisions s _ events _ traces
  intro r fail
  apply cover
  intro g
  have ok := (exactObstruction p bits d s.scales r e).2 ⟨m,g⟩
  exact Bool.false_ne_true (ok.symm.trans fail)

-- Sum in the opposite order to impossible. Repeated raw words mapping
-- to a placement retain their individual weights.
open scoped Classical in
theorem exchange {A B : Type} (xs : List A) (ys : List B) (f : A → B → Bool) (n : Nat) :
    tally xs (fun x => hits ys (f x) * n) =
      tally ys (fun y => count xs (fun x => f x y = true)) * n := by
  induction xs with
  | nil => simp [tally,count,Schedule.sumConst]
  | cons x l ih =>
    have eq : tally ys (fun y => count (x::l) (fun a => f a y = true)) =
        hits ys (f x) + tally ys (fun y => count l (fun a => f a y = true)) := by
      clear ih
      induction ys with
      | nil => simp [tally,hits]
      | cons y t ht =>
        cases h : f x y <;>
          simp [tally,hits,count,h] at ht ⊢ <;> omega
    rw [eq,Nat.add_mul,← ih]
    rfl
-- One unit of 2^-128 for shuffle collisions and up to 63 units
-- for challenge draws without a selection argument.
theorem obstructionBudget (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) (except : Draws F → Prop)
    (select : ∀ d, ¬except d → Selection (wide bits d (fun _ => 0))) :
    2^128 * impossible p bits s e ≤ samples s e +
      2^128 * (count e.draws except * (s.raw.length * s.scales.values.length)) := by
  classical
  let f := fun r => obstructed p bits s.scales r
  have bd (ds : List (Draws F)) :
      2^128 * tally ds (fun d => count s.raw (fun r => f r d = true)) ≤
        ds.length*s.raw.length + 2^128 * (count ds except * s.raw.length) := by
    induction ds with
    | nil => simp [tally,count]
    | cons d ds ih =>
      by_cases hd : except d
      · have h : count s.raw (fun r => f r d = true) ≤ s.raw.length := List.length_filter_le _ _
        simp only [tally,List.map_cons,List.sum_cons,List.length_cons,count,List.filter_cons,
          decide_eq_true hd,ite_true,Nat.add_mul,Nat.one_mul,Nat.mul_add] at ih h ⊢
        omega
      · have h : 2^128 * count s.raw (fun r => f r d = true) ≤ s.raw.length :=
          selected p bits s e d (select d hd)
        simp only [tally,List.map_cons,List.sum_cons,List.length_cons,count,List.filter_cons,
          decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.add_mul,Nat.one_mul,Nat.mul_add] at ih h ⊢
        omega
  unfold impossible blocked samples
  rw [exchange s.raw e.draws f]
  have h := Nat.mul_le_mul_right s.scales.values.length (bd e.draws)
  rw [Nat.add_mul,Nat.mul_comm e.draws.length s.raw.length] at h
  simpa only [Nat.mul_assoc] using h

theorem obstructionTarget (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) (except : Draws F → Prop)
    (select : ∀ d, ¬except d → Selection (wide bits d (fun _ => 0)))
    (rare : 2^128 * count e.draws except ≤ 63 * e.draws.length) :
    2^122 * impossible p bits s e ≤ samples s e := by
  have h := obstructionBudget p bits s e except select
  have b := Nat.mul_le_mul_right (s.raw.length*s.scales.values.length) rare
  rw [Nat.mul_assoc,Nat.mul_assoc 63,Nat.mul_left_comm e.draws.length] at b
  unfold samples at *
  omega

#print axioms manyCollisions
#print axioms obstructionTarget
end Layer.RandomMixer
