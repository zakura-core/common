/- Three cases for each placement and challenge draw. Build after
   W375FirstLoss and W375MixerHiding. No rank or frequency assumptions
   in the averaged failure bound. The numerical corollary is conditional. -/
import W375FirstLoss
import W375MixerHiding
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def Robust (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (d : Draws F) :=
  ∃ v ∈ s.values, passes (placed p r v) bits d = true ∧
    Redundant (placed p r v) (wide bits d (fun _ => 0))

open scoped Classical in
noncomputable def fragile (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (d : Draws F) :=
  !(obstructed p bits s r d) && decide (¬Robust p bits s r d)

noncomputable def sensitive (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) :=
  tally s.raw fun r => hits e.draws (fragile p bits s.scales r) * s.scales.values.length

theorem perPlacement (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (d : Draws F) (e : Experiment F) :
    2^234 * failures p bits s r d ≤ s.values.length +
      (if fragile p bits s r d then 1265*2^106 * s.values.length else 0) +
      (if obstructed p bits s r d then 2^234 * s.values.length else 0) := by
  classical
  have b := placement p bits s r d e
  by_cases h : Robust p bits s r d
  · obtain ⟨v,_,ok,red⟩ := h
    have k : 2^234 * failures p bits s r d ≤ s.values.length :=
      secondOrder e.field e.size s (placed p r v) bits d ok red
    omega
  · cases eq : obstructed p bits s r d <;> simp only [fragile,eq,Bool.not_true,Bool.not_false,
      Bool.false_and,Bool.true_and,decide_eq_true_eq,ite_true,ite_false,Bool.false_eq_true,
      width,ite_eq_left h] at b ⊢ <;> omega

theorem perRaw (p : Public Data F) (bits : Nat → F) (s : Accepted F)
    (r : Raw) (ds : List (Draws F)) (e : Experiment F) :
    2^234 * misses p bits s r ds ≤ ds.length*s.values.length +
      1265*2^106 * (hits ds (fragile p bits s r) * s.values.length) +
      2^234 * (blocked p bits s r ds * s.values.length) := by
  induction ds with
  | nil => simp [misses,tally,hits,rejected,blocked,sumConst]
  | cons d l ih =>
    have b := perPlacement p bits s r d e
    rw [nextDraw]
    have plus (n : Nat) : (n+1)*s.values.length = n*s.values.length+s.values.length :=
      Nat.succ_mul _ _
    have h := plus l.length
    have f := plus (hits l (fragile p bits s r))
    have a := plus (blocked p bits s r l)
    cases hf : fragile p bits s r d <;> cases ha : obstructed p bits s r d <;>
      simp only [blocked,hits,List.filter_cons,hf,ha,Bool.false_eq_true,ite_true,ite_false,
        List.length_cons] at a f b ih ⊢ <;> omega

theorem averagedFailure (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^234 * referenceFailures p bits s e ≤ samples s e +
      1265*2^106 * sensitive p bits s e + 2^234 * impossible p bits s e := by
  unfold referenceFailures samples sensitive impossible
  generalize s.raw = rs
  induction rs with
  | nil => simp [tally]
  | cons r rs ih =>
    have b := perRaw p bits s.scales r e.draws e
    have h : (rs.length+1)*(e.draws.length*s.scales.values.length) =
        rs.length*(e.draws.length*s.scales.values.length) + e.draws.length*s.scales.values.length :=
      Nat.succ_mul _ _
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

-- The residual counts only failures with full projection. averagedFailure
-- already bounds all reference failures, including projection loss.
theorem remaining (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^234 * residual p bits s e ≤ samples s e +
      1265*2^106 * sensitive p bits s e + 2^234 * impossible p bits s e := by
  apply Nat.le_trans _ (averagedFailure p bits s e)
  exact Nat.mul_le_mul_left _ (residualLe p bits s e)

-- Sufficient frequency targets, not estimates of the two frequencies.
-- The total experiment has samples * 2^128 * pads.length outcomes.
theorem target (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (s : Sampling F) (e : Experiment F) (test : Test F)
    (weak : 8 * sensitive p bits s e ≤ samples s e)
    (none : 2^122 * impossible p bits s e ≤ samples s e) :
    Near (observations p g bits y s e test) (observations p g bits w s e test)
      (2^8 * samples s e * e.pads.length) := by
  have h := referenceCost p g bits w y hw hy s e test
  have le : 15*samples s e + (2^128-15)*referenceFailures p bits s e ≤ 2^8*samples s e := by
    have b := averagedFailure p bits s e
    omega
  have c := Nat.mul_le_mul_right e.pads.length le
  exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left c _),Nat.le_trans h.2 (Nat.add_le_add_left c _)⟩

#print axioms averagedFailure
#print axioms remaining
#print axioms target
end Layer.RandomMixer
