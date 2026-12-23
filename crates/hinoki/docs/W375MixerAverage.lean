/- Average the concrete BEEP reference test over the original UInt64
   words and independent accepted scales. Build after W375Sampling.
   The obstruction count ranges over placements and challenge draws only.
   It is an obstruction to this certificate, not evidence of disclosure. -/
import W375Sampling
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def tally {A : Type} (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem sumBound {A : Type} (xs : List A) (f g : A → Nat) (k c : Nat)
    (bound : ∀ a ∈ xs, k*f a ≤ c*g a) :
    k*tally xs f ≤ c*tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x l ih =>
    have a := bound x (by simp)
    have b := ih (fun y hy => bound y (by simp [hy]))
    simp only [tally,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

def obstructed (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (d : Draws F) :=
  !(s.values.any fun v => passes (placed p r v) bits d)

def failures (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (d : Draws F) :=
  hits s.values (fun v => !(passes (placed p r v) bits d))

-- Exact dichotomy for a placement, including zero or repeated field
-- challenges. No existence of a full-rank placement is presumed.
theorem placement (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (d : Draws F) (e : Experiment F) :
    if obstructed p bits s r d then failures p bits s r d = s.values.length
    else width * failures p bits s r d ≤ 1264 * s.values.length := by
  unfold obstructed
  split
  next h =>
    simp only [Bool.not_eq_true',List.any_eq_false] at h
    exact congrArg List.length (List.filter_eq_self.mpr (by
      intro v hv; simp [h v hv]))
  next h =>
    simp only [Bool.not_eq_true',Bool.not_eq_false,List.any_eq_true] at h
    obtain ⟨v,_,ok⟩ := h
    rw [Nat.mul_comm width,Nat.mul_comm 1264]
    exact scaleBound e.field e.size s (placed p r v) bits d ok

def blocked (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (ds : List (Draws F)) := hits ds (obstructed p bits s r)

def misses (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (ds : List (Draws F)) :=
  tally s.values (fun v => rejected (placed p r v) bits ds)

omit [IsCharP F 2] in
theorem nextDraw (p : Public Data F) (bits : Nat → F) (s : Accepted F) (r : Raw)
    (d : Draws F) (l : List (Draws F)) :
      misses p bits s r (d::l) = failures p bits s r d + misses p bits s r l := by
    suffices h : ∀ vs : List (Scales F),
        tally vs (fun v => rejected (placed p r v) bits (d::l)) =
        hits vs (fun v => !(passes (placed p r v) bits d)) +
        tally vs (fun v => rejected (placed p r v) bits l) from h _
    intro vs
    induction vs with
    | nil => simp [hits,tally]
    | cons v vs ih =>
      cases h : passes (placed p r v) bits d <;>
        simp [tally,rejected,hits,h] at ih ⊢ <;> omega

theorem acrossDraws (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (ds : List (Draws F)) (e : Experiment F) :
    let b := blocked p bits s r ds * s.values.length
    b ≤ misses p bits s r ds ∧ width * misses p bits s r ds ≤
      1264 * (ds.length * s.values.length) + (width - 1264)*b := by
  induction ds with
  | nil =>
    simp only [blocked,hits,List.filter_nil,List.length_nil,misses,tally,rejected]
    simp [Schedule.sumConst]
  | cons d l ih =>
    have bd := placement p bits s r d e
    dsimp only at ih ⊢
    rw [nextDraw]
    have plus (n : Nat) : (n+1)*s.values.length = n*s.values.length+s.values.length := Nat.succ_mul _ _
    have eq1 := plus l.length
    have eq2 := plus (blocked p bits s r l)
    cases h : obstructed p bits s r d <;>
      simp only [blocked,hits,List.filter_cons,h,Bool.false_eq_true,ite_true,ite_false,
        List.length_cons,width] at eq2 ih bd ⊢ <;> omega

def samples (s : Sampling F) (e : Experiment F) :=
  s.raw.length * (e.draws.length * s.scales.values.length)

def impossible (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  tally s.raw (fun r => blocked p bits s.scales r e.draws * s.scales.values.length)

def referenceFailures (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  tally s.raw (fun r => misses p bits s.scales r e.draws)

theorem average (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    impossible p bits s e ≤ referenceFailures p bits s e ∧
    width * referenceFailures p bits s e ≤
      1264 * samples s e + (width - 1264) * impossible p bits s e := by
  unfold impossible referenceFailures samples
  generalize s.raw = rs
  induction rs with
  | nil => simp [tally]
  | cons r rs ih =>
    have b := acrossDraws p bits s.scales r e.draws e
    have h := Nat.succ_mul rs.length (e.draws.length*s.scales.values.length)
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons,width] at ih b ⊢
    rw [show (rs.length+1)*(e.draws.length*s.scales.values.length) = _ from h]
    omega

-- Count exactly the event in W375Marginal, after averaging the mixer.
-- Unsuccessful final projections are excluded here, never resampled.
noncomputable def residual (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) := tally s.raw (fun r =>
      tally s.scales.values (fun v => residualCount e (placed p r v) bits))

omit [IsCharP F 2] in
theorem residualLe (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) : residual p bits s e ≤ referenceFailures p bits s e := by
  classical
  have mono {A : Type} (l : List A) (f g : A → Nat) (h : ∀ i, f i ≤ g i) :
      tally l f ≤ tally l g := by
    simpa using sumBound l f g 1 1 (fun i _ => by simpa using h i)
  apply mono
  intro r
  apply mono
  intro v
  unfold residualCount count rejected hits
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist e.distinct)
  intro d hd
  obtain ⟨hd,a⟩ := List.mem_filter.mp hd
  have h := (@_root_.of_decide_eq_true _ (Classical.propDecidable _) a).2
  exact List.mem_filter.mpr ⟨hd,by simpa using h⟩

theorem residualUpper (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) :
    width * residual p bits s e ≤ 1264 * samples s e + (width - 1264) * impossible p bits s e := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (residualLe p bits s e)) (average p bits s e).2

#print axioms average
#print axioms residualUpper
end Layer.RandomMixer
