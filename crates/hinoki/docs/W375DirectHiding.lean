/- After W375DirectTest. Compare the actual answers at the actual
   multiplier, retaining the final constant in the observer's view. -/
import W375DirectTest
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def instanceAt (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (d : Draws F) :=
  wide bits d (targetVec p.mixer g)

def success (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (t : Trial F) := corrects p (instanceAt p g bits t.1) a t.2

theorem same (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (e : Experiment F) (test : Observer F) (t : Trial F)
    (ok : success p g bits (axpy 1 y w) t = true) :
    score p g bits y e.pads test t = score p g bits w e.pads test t := by
  obtain ⟨r,f,m⟩ := (exactTest _ _ _ _).1 ok
  have zero := initVan p.mixer g (axpy 1 y w) r (by rw [plainLin g,hw,hy]; grind)
  have fixedZero : ∀ q ∈ fixed (instanceAt p g bits t.1),
      Holds (mix p.mixer (axpy 1 y w) r) q := by
    intro q h
    unfold Holds
    rw [f q h]
    simp only [fixed,block,List.mem_append,List.mem_flatMap,List.mem_ofFn] at h
    rcases h with ((((((⟨i,rfl⟩|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩) <;> rfl
  have all := forced bits t.1 _ t.2 _ zero fixedZero m
  apply translated p g bits w y e test t r
  intro u hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have z := all q hq
  have off : q.offset = 0 := by
    rcases slots _ _ _ hq with a|⟨j,rfl⟩|rfl
    · exact (fixedZero q a).symm.trans (f q a)
    · rfl
    · rfl
  unfold Holds at z
  rw [mixed,signalLin,off] at z
  change dot (mix p.mixer y r) q.row = signal p.mixer w q.row
  rw [mixed]; grind

def scarceCount (e : Experiment F) (p : Public Data F) (g : Claim Data F)
    (bits : Nat → F) (a : Data → F) (ds : List (Draws F)) :=
  hits ds fun d => scarce e p (instanceAt p g bits d) a

theorem trialBound (e : Experiment F) (p : Public Data F) (g : Claim Data F)
    (bits : Nat → F) (a : Data → F) (ds : List (Draws F)) :
    hits (trials e.field ds) (fun t => !(success p g bits a t)) ≤
      15*ds.length + (2^128-15)*scarceCount e p g bits a ds := by
  induction ds with
  | nil => simp [hits,trials,scarceCount]
  | cons d ds ih =>
    let s := instanceAt p g bits d
    have bd : hits e.field.elems (fun x => !(corrects p s a x)) ≤
        if scarce e p s a then 2^128 else 15 := by
      have h := dichotomy e p s a
      dsimp only at h
      split
      next => exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq e.size)
      next no => rw [ite_eq_right no] at h; exact h
    simp only [trials,List.flatMap_cons,hits,List.filter_append,List.filter_map,List.length_map,
      List.length_append,Function.comp_def,scarceCount,List.length_cons,success,s] at ih bd ⊢
    cases h : scarce e p (instanceAt p g bits d) a <;> simp only [List.filter_cons,h,
      Bool.false_eq_true,ite_true,ite_false,List.length_cons] at bd ⊢ <;> omega

theorem fixedMixer (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (e : Experiment F) (test : Observer F) :
    let ts := trials e.field e.draws
    Near (Concrete.total p g bits y e test ts) (Concrete.total p g bits w e test ts)
      ((15*e.draws.length + (2^128-15)*scarceCount e p g bits (axpy 1 y w) e.draws)*e.pads.length) := by
  have h := scoreBound p g bits w y e test _ (same p g bits w y hw hy e test) (trials e.field e.draws)
  have le := Nat.mul_le_mul_right e.pads.length (trialBound e p g bits (axpy 1 y w) e.draws)
  exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left le _),Nat.le_trans h.2 (Nat.add_le_add_left le _)⟩

-- Preserve the raw-word multiplicities and the nonzero scale distribution.
def scarceTotal (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (s : Sampling F) (e : Experiment F) :=
  tally s.raw fun r => tally s.scales.values fun v =>
    scarceCount e (placed p r v) g bits a e.draws

theorem joint (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (s : Sampling F) (e : Experiment F) (test : Test F) :
    Near (observations p g bits y s e test) (observations p g bits w s e test)
      ((15*samples s e + (2^128-15)*scarceTotal p g bits (axpy 1 y w) s e)*e.pads.length) := by
  let f r v := scarceCount e (placed p r v) g bits (axpy 1 y w) e.draws
  have budget : tally s.raw (fun r => tally s.scales.values (fun v =>
      15*e.draws.length + (2^128-15)*f r v)) =
      15*samples s e + (2^128-15)*scarceTotal p g bits (axpy 1 y w) s e := by
    simp only [affineSum,samples,scarceTotal,f]
    rw [Nat.mul_assoc 15,Nat.mul_comm _ s.raw.length,Nat.mul_left_comm s.raw.length]
  rw [← budget]
  apply sumNear
  intro r
  apply sumNear
  intro v
  exact fixedMixer (placed p r v) g bits w y hw hy e (test r v)

-- Sufficient frequency for advantage at most 2^-120. This hypothesis
-- concerns the actual pair of payloads and still requires a count.
theorem target (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (s : Sampling F) (e : Experiment F) (test : Test F)
    (bound : (2^128-15)*scarceTotal p g bits (axpy 1 y w) s e ≤ 241*samples s e) :
    Near (observations p g bits y s e test) (observations p g bits w s e test)
      (2^8*samples s e*e.pads.length) := by
  have h := joint p g bits w y hw hy s e test
  have le : 15*samples s e + (2^128-15)*scarceTotal p g bits (axpy 1 y w) s e ≤
      2^8*samples s e := by omega
  have c := Nat.mul_le_mul_right e.pads.length le
  exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left c _),Nat.le_trans h.2 (Nat.add_le_add_left c _)⟩

#print axioms fixedMixer
#print axioms joint
#print axioms target
end Layer.Direct
