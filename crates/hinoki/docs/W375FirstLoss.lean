/- Reveal scales by pad, keeping all scales using a pad together. The
   first prefix with no successful completion must both lose one column
   and need that column. Build after W375Reserve. -/
import W375Reserve
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 800000

def prior (p : Public Data F) (n : Nat) (v : Scales F) : Scales F :=
  fun j => if (p.mixer.anchor j).val < n then v j else 0

def Possible (p : Public Data F) (s : Wide F) (n : Nat) (w : Scales F) :=
  ∃ u, prior p n u = w ∧ spans p s u

def First (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F) :=
  Possible p s i.val (prior p i.val v) ∧
    ¬Possible p s (i.val+1) (prior p (i.val+1) v)

omit [IsCharP F 2] in
theorem firstLoss (p : Public Data F) (s : Wide F) (v : Scales F)
    (bad : ¬spans p s v) : ∃ i, First p s i v := by
  have endFail : ¬Possible p s 2048 (prior p 2048 v) := by
    rintro ⟨u,e,h⟩
    have eq (w : Scales F) : prior p 2048 w = w := by
      funext j; exact ite_eq_left (p.mixer.anchor j).isLt
    rw [eq,eq] at e
    exact bad (e ▸ h)
  suffices h : ∀ n ≤ 2048, ¬Possible p s n (prior p n v) → ∃ i, First p s i v from
    h 2048 (Nat.le_refl _) endFail
  intro n
  induction n with
  | zero =>
    intro _ no
    exact (no ⟨p.mixer.scale,by funext j; simp [prior],fun r => ⟨r,fun _ _ => rfl⟩⟩).elim
  | succ n ih =>
    intro hn fail
    by_cases h : Possible p s n (prior p n v)
    · exact ⟨⟨n,by omega⟩,h,fail⟩
    exact ih (by omega) h

open scoped Classical in
noncomputable def pickAt (p : Public Data F) (s : Wide F) (i : Pad) (w : Scales F) :=
  if h : Possible p s i.val w then Classical.choose h else w

-- On the current column take a working completion chosen solely from
-- earlier columns. Keep the actual suffix for the counting bijection.
noncomputable def center (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F) : Scales F :=
  fun j => if p.mixer.anchor j = i then pickAt p s i (prior p i.val v) j else v j

theorem awayLine (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F) (x : F) :
    Away p i (line (center p s i v) v x) v := by
  intro j ne
  simp only [line,center,ite_eq_right ne]; grind

omit [IsCharP F 2] in
theorem priorAway (p : Public Data F) (i : Pad) (v w : Scales F) (h : Away p i v w) :
    prior p i.val v = prior p i.val w := by
  funext j; unfold prior; split
  next lt => exact h j (by intro eq; rw [eq] at lt; omega)
  next => rfl

theorem stableCenter (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F) (x : F) :
    center p s i (line (center p s i v) v x) = center p s i v := by
  have h := awayLine p s i v x
  suffices aux : ∀ w, Away p i w v → center p s i w = center p s i v from aux _ h
  intro w h
  funext j; unfold center
  rw [priorAway _ _ _ _ h]
  split
  next => rfl
  next ne => exact h j ne

theorem needed (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F) (x : F)
    (h : First p s i v) : ¬spare p s i (line (center p s i v) v x) := by
  intro a
  unfold spare at a
  rw [awayCol _ _ _ _ (awayLine p s i v x)] at a
  exact h.2 ⟨v,rfl,spareSpans p s i v a⟩

theorem singleLoss [DecidableEq F] (p : Public Data F) (s : Wide F)
    (ok : fixedOK p s = true) (rank : independent p s 0)
    (i : Pad) (v : Scales F) (x y : F)
    (hx : First p s i (line (center p s i v) v x))
    (hy : First p s i (line (center p s i v) v y)) : x = y := by
  let u := pickAt p s i (prior p i.val v)
  have good := hx.1
  rw [priorAway _ _ _ _ (awayLine p s i v x)] at good
  have hu : prior p i.val u = prior p i.val v ∧ spans p s u := by
    unfold u pickAt
    rw [dite_eq_left good]; exact Classical.choose_spec good
  let w := fun j => if p.mixer.anchor j = i then v j else u j
  have same : Away p i u w := fun j ne => by simp [w,ne]
  have lose (t : F) (h : First p s i (line (center p s i v) v t)) :
      ¬spans p s (line u w t) := by
    intro yes
    apply h.2
    refine ⟨line u w t,?_,yes⟩
    funext j
    unfold prior
    split
    next lt =>
      by_cases eq : p.mixer.anchor j = i
      · simp only [line,center,w,eq,ite_true,u]
      have lt' : (p.mixer.anchor j).val < i.val := by
        have ne : (p.mixer.anchor j).val ≠ i.val := fun e => eq (Fin.ext e)
        omega
      have e := congrFun hu.1 j
      simp only [prior,ite_eq_left lt'] at e
      rw [awayLine p s i v t j eq]
      simp only [line,w,ite_eq_right eq]; grind
    next => rfl
  exact oneColumn p s ok rank i u w same hu.2 x y (lose x hx) (lose y hy)

open scoped Classical in
theorem firstCount [DecidableEq F] (a : Alphabet F) (size : a.elems.length = 2^128)
    (sc : Accepted F) (p : Public Data F) (s : Wide F)
    (ok : fixedOK p s = true) (rank : independent p s 0) (i : Pad) :
    count sc.values (First p s i) * width ≤ count sc.values (fun v => ¬spare p s i v) := by
  classical
  let bad := fun v => @decide _ (Classical.propDecidable (First p s i v))
  let flag := fun v => @decide _ (Classical.propDecidable (¬spare p s i v))
  have bd := sweep a size sc (center p s i) bad flag 1 (stableCenter p s i)
    (by
      intro v x h
      exact @_root_.decide_eq_true _ (Classical.propDecidable _)
        (needed p s i v x (@_root_.of_decide_eq_true _ (Classical.propDecidable _) h)))
    (by
      intro v
      apply atMostOne _ a.nd
      intro x y hx hy
      exact singleLoss p s ok rank i v x y
        (@_root_.of_decide_eq_true _ (Classical.propDecidable _) hx)
        (@_root_.of_decide_eq_true _ (Classical.propDecidable _) hy))
  rw [Nat.mul_one] at bd
  exact bd

open scoped Classical in
theorem spareCount [DecidableEq F] (a : Alphabet F) (size : a.elems.length = 2^128)
    (sc : Accepted F) (p : Public Data F) (s : Wide F)
    (ok : fixedOK p s = true) (rank : independent p s 0)
    (i : Pad) (u : Scales F) (base : spare p s i u) :
    count sc.values (fun v => ¬spare p s i v) * width ≤ sc.values.length * 1264 := by
  classical
  let bad := fun v => @decide _ (Classical.propDecidable (¬spare p s i v))
  have h := sweep a size sc (fun _ => u) bad (fun _ => true) 1264
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by
      intro v
      apply spareLine p s ok rank i u v base _ (List.Nodup.sublist List.filter_sublist a.nd)
      intro x hx
      exact @_root_.of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2)
  have all : hits sc.values (fun _ => true) = sc.values.length :=
    congrArg List.length (List.filter_eq_self.mpr (fun _ _ => rfl))
  rw [all] at h
  exact h

-- Each pad may have its own reference assignment. This suffices since
-- it is used only to count the probability the other columns lose rank.
def Redundant (p : Public Data F) (s : Wide F) := ∀ i, ∃ u, spare p s i u

theorem secondOrder [DecidableEq F] (a : Alphabet F) (size : a.elems.length = 2^128)
    (sc : Accepted F) (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (ok : passes p bits d = true) (red : Redundant p (wide bits d (fun _ => 0))) :
    2^234 * hits sc.values (fun v => !(passes (setScales p v) bits d)) ≤ sc.values.length := by
  classical
  let s := wide bits d (fun _ => 0)
  obtain ⟨h,k⟩ := reference p bits d ok (fun _ => 0)
  let bad := fun v => passes (setScales p v) bits d ≠ true
  have eq : hits sc.values (fun v => !(passes (setScales p v) bits d)) = count sc.values bad := by
    unfold hits count
    congr 1
    apply List.filter_congr
    intro v _
    simp [bad]
  have b := Coverage.union sc.values bad (fun n => First p s ⟨n%2048,by omega⟩) 2048
    (sc.values.length*1264/(width*width)) (by
      intro v _ hv
      have fail : ¬spans p s v := by
        intro inc
        obtain ⟨f,r⟩ := transfer p _ s h k inc
        exact hv (Bool.and_eq_true_iff.mpr ⟨f,(testExact _ _).2 r⟩)
      obtain ⟨i,e⟩ := firstLoss p s v fail
      refine ⟨i.val,i.isLt,?_⟩
      simpa only [Nat.mod_eq_of_lt i.isLt,Fin.eta] using e)
    (by
      intro n _
      let i : Pad := ⟨n%2048,by omega⟩
      obtain ⟨u,hu⟩ := red i
      have one := firstCount a size sc p s h k i
      have two := spareCount a size sc p s h k i u hu
      apply (Nat.le_div_iff_mul_le (by decide : 0 < width*width)).2
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ one) two)
  rw [eq]
  change count sc.values bad ≤ 2048*(sc.values.length*1264/(width*width)) at b
  unfold width at b
  omega

#print axioms secondOrder
end Layer.RandomMixer
