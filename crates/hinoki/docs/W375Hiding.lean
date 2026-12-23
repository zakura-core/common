/- Joint field-view indistinguishability for the independent challenge
   experiment. Check after W375Uniform. Include every challenge and every
   field sent, so the observer may perform arbitrary public processing. -/
import W375Uniform
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening Schedule
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

abbrev Trial (F : Type) := Draws F × F
abbrev Observer (F : Type) := Trial F → List F → Bool

def answers (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w : Data → F) (t : Trial F) (r : Pads F) :=
  (wire (wide bits t.1 (targetVec p.mixer g)) t.2).map fun q => dot (mix p.mixer w r) q.row

def score (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w : Data → F) (pads : List (Pads F)) (test : Observer F) (t : Trial F) :=
  hits pads (fun r => test t (answers p g bits w t r))

theorem translated (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (e : Experiment F) (test : Observer F) (t : Trial F)
    (u : Pads F) (h : ∀ q ∈ schedule p g bits t.1 w t.2, Holds (mix p.mixer y u) q) :
    score p g bits y e.pads test t = score p g bits w e.pads test t := by
  have agree (r : Pads F) : answers p g bits y t (add u r) = answers p g bits w t r := by
    apply List.map_congr_left
    intro q hq
    have a : dot (mix p.mixer y u) q.row = signal p.mixer w q.row :=
      h (offset p w q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
    rw [mixed] at a
    rw [Joint.split,mixed,a]
  have bd := coverCount e.pads e.unique (add u) (fun _ => true)
    (answers p g bits y t) (answers p g bits w t) (fun _ _ => e.allPads _)
    (fun r _ _ => agree r) (by
      intro r s _ _ _ _ eq
      funext i
      have a := congrFun eq i
      unfold add at a; grind) (test t)
  have z : hits e.pads (fun _ => false) = 0 := by
    unfold hits
    rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  change Near (score p g bits y e.pads test t) (score p g bits w e.pads test t)
    (hits e.pads (fun _ => false)) at bd
  rw [z] at bd
  unfold Near at bd; omega

theorem perTrial (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (e : Experiment F) (test : Observer F) (t : Trial F)
    (ok : accepts p g bits w t = true) :
    score p g bits y e.pads test t = score p g bits w e.pads test t := by
  obtain ⟨u,h⟩ := (checkExact p g (schedule p g bits t.1 w t.2) ⟨w,hw⟩).1 ok y hy
  exact translated p g bits w y e test t u h

def total (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w : Data → F) (e : Experiment F) (test : Observer F) (ts : List (Trial F)) :=
  (ts.map (score p g bits w e.pads test)).sum

omit [IsCharP F 2] in
theorem scoreBound (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (e : Experiment F) (test : Observer F) (ok : Trial F → Bool)
    (agree : ∀ t, ok t = true → score p g bits y e.pads test t = score p g bits w e.pads test t)
    (ts : List (Trial F)) :
    Near (total p g bits y e test ts) (total p g bits w e test ts)
      (hits ts (fun t => !(ok t)) * e.pads.length) := by
  induction ts with
  | nil => simp [Near,total,hits]
  | cons t ts ih =>
    have le (a : Data → F) : score p g bits a e.pads test t ≤ e.pads.length :=
      List.length_filter_le _ _
    have l := le y
    have r := le w
    cases h : ok t
    · simp only [total,List.map_cons,List.sum_cons,Near,hits,List.filter_cons,h,
        Bool.not_false,ite_true,List.length_cons,Nat.succ_mul] at ih ⊢
      omega
    · have eq := agree t h
      simp only [total,List.map_cons,List.sum_cons,Near,hits,List.filter_cons,h,
        Bool.not_true,Bool.false_eq_true,ite_false] at ih ⊢
      omega

theorem jointHiding (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (e : Experiment F) (test : Observer F) :
    let ts := trials e.field e.draws
    0 < ts.length * e.pads.length ∧ ts.length = e.draws.length * 2^128 ∧
    Near (total p g bits y e test ts) (total p g bits w e test ts)
      (allowance p bits e.draws * e.pads.length) := by
  have bd := scoreBound p g bits w y e test (accepts p g bits w)
    (perTrial p g bits w y hw hy e test)
  have len := trialCount e.field e.draws
  rw [e.size] at len
  refine ⟨Nat.mul_pos ?_ (List.length_pos_of_mem (e.allPads (fun _ => 0))),len,?_⟩
  · rw [len]; exact Nat.mul_pos e.positive (by decide)
  · have b := bd (trials e.field e.draws)
    have c := Nat.mul_le_mul_right e.pads.length (jointFailure p g bits w hw e.field e.size e.draws)
    unfold Near at *
    exact ⟨Nat.le_trans b.1 (Nat.add_le_add_left c _),Nat.le_trans b.2 (Nat.add_le_add_left c _)⟩

#print axioms jointHiding
end Layer.Concrete
