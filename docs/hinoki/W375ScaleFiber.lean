/- After W375FirstLoss and W375Columns. Group scales by the extended
   opening weights. A single anchor and its associated data can be
   resampled within the group without changing any disclosure row. -/
import W375FirstLoss
import W375Columns
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def key (p : Public Data F) (g : Claim Data F) (v : Scales F) :=
  targetVec (setScales p v).mixer g

def splice (p : Public Data F) (i : Pad) (u v : Scales F) : Scales F :=
  fun j => if p.mixer.anchor j = i then u j else v j

omit [DecidableEq F] in
theorem keyLine (p : Public Data F) (g : Claim Data F) (u v : Scales F)
    (x : F) (eq : key p g u = key p g v) :
    key p g (line u v x) = key p g v := by
  funext k
  have aux (l : List (Data × F)) :
      let f := fun w => dense (extend (setScales p w).mixer l) k
      f (line u v x) = f u + x*(f u + f v) := by
    induction l with
    | nil => simp only [extend,dense]; grind
    | cons b l ih =>
      cases b
      simp only [extend,dense,setScales,line] at ih ⊢
      grind
  have h := aux g.weights
  change key p g (line u v x) k = key p g u k + x*(key p g u k + key p g v k) at h
  rw [eq] at h; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem keySpliceAt (p : Public Data F) (g : Claim Data F) (i : Pad) (u v : Scales F)
    (eq : key p g u i.val = key p g v i.val) : key p g (splice p i u v) = key p g v := by
  funext k
  let w := if i.val = k then u else v
  have aux (l : List (Data × F)) :
      dense (extend (setScales p (splice p i u v)).mixer l) k =
        dense (extend (setScales p w).mixer l) k := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      obtain ⟨j,c⟩ := b
      simp only [extend,dense,ih]
      simp only [setScales,position,spike,splice,w]
      by_cases h : (p.mixer.anchor j).val = k
      · have e : p.mixer.anchor j = i ↔ i.val = k := by omega
        by_cases hi : i.val = k <;> simp [h,e,hi]
      · simp [h] <;> grind
  exact (aux g.weights).trans (show key p g w k = key p g v k by
    unfold w; split
    next h => rw [← h]; exact eq
    next => rfl)

omit [IsCharP F 2] [DecidableEq F] in
theorem keySplice (p : Public Data F) (g : Claim Data F) (i : Pad) (u v : Scales F)
    (eq : key p g u = key p g v) : key p g (splice p i u v) = key p g v :=
  keySpliceAt p g i u v (congrFun eq i.val)

-- The same width applies after restricting the count to a single
-- key. Only the accepted endpoints carry probability mass.
theorem fiberSweep (e : Experiment F) (s : Accepted F) (p : Public Data F) (g : Claim Data F)
    (b : Vec F) (u : Scales F → Scales F) (bad flag : Scales F → Prop) (n : Nat)
    (within : ∀ v, key p g v = b → key p g (u v) = b)
    (stable : ∀ v x, key p g v = b → u (line (u v) v x) = u v)
    (need : ∀ v x, key p g v = b → bad v → flag (line (u v) v x))
    (bound : ∀ v, key p g v = b → ∀ xs : List F, xs.Nodup →
      (∀ x ∈ xs, bad (line (u v) v x)) → xs.length ≤ n) :
    count s.values (fun v => key p g v = b ∧ bad v) * width ≤
      count s.values (fun v => key p g v = b ∧ flag v) * n := by
  classical
  let c := fun v => if key p g v = b then u v else v
  have same (v : Scales F) (x : F) : key p g (line (c v) v x) = key p g v := by
    apply keyLine
    unfold c; split
    next h => exact (within v h).trans h.symm
    next => rfl
  unfold count
  apply sweep e.field e.size s c
  · intro v x
    unfold c at *
    rw [same]
    split
    next h => exact stable v x h
    next h => funext i; unfold line; grind
  · intro v x h
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨(same v x).trans h.1,by unfold c; rw [ite_eq_left h.1]; exact need v x h.1 h.2⟩
  · intro v
    by_cases h : key p g v = b
    · apply bound v h _ (List.Nodup.sublist List.filter_sublist e.field.nd)
      intro x hx
      have a := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq,c,ite_eq_left h] at a
      exact a.2
    · rw [List.filter_eq_nil_iff.mpr (by simp [same,h])]; simp

#print axioms fiberSweep
end Layer.Direct
