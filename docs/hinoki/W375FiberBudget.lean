/- After W375FiberLoss and W375DirectBudget. Each group has the mass
   of its actual accepted scale vectors. No uniformity on targets. -/
import W375FiberLoss
import W375DirectBudget
import W375Obstruction
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

-- Sum over a list of labels. Repeated labels are counted only once.
private theorem byKey {A B : Type} (xs : List A) (f : A → B) (bad : A → Prop) (k : Nat)
    (bound : ∀ b, k * count xs (fun a => f a = b ∧ bad a) ≤ count xs (fun a => f a = b)) :
    k * count xs bad ≤ xs.length := by
  classical
  have aux (bs : List B) (P : B → Prop) (sub : ∀ x ∈ xs, P (f x) → f x ∈ bs) :
      k * count xs (fun x => P (f x) ∧ bad x) ≤ count xs (fun x => P (f x)) := by
    induction bs generalizing P with
    | nil =>
      have eq : count xs (fun x => P (f x) ∧ bad x) = 0 := by
        unfold count; rw [List.filter_eq_nil_iff.mpr (by
          intro x hx; simp [show ¬P (f x) from fun h => List.not_mem_nil (sub x hx h)])]; rfl
      rw [eq]; simp
    | cons b bs ih =>
      by_cases h : P b
      · have split (l : List A) :
            count l (fun x => P (f x) ∧ bad x) = count l (fun x => f x = b ∧ bad x) +
              count l (fun x => (P (f x) ∧ f x ≠ b) ∧ bad x) ∧
            count l (fun x => P (f x)) = count l (fun x => f x = b) +
              count l (fun x => P (f x) ∧ f x ≠ b) := by
          induction l with
          | nil => simp [count]
          | cons x l t =>
            by_cases eq : f x = b
            · by_cases e : bad x <;> simp [count,eq,h,e] at t ⊢ <;> omega
            · by_cases p : P (f x) <;> by_cases e : bad x <;>
                simp [count,eq,p,e] at t ⊢ <;> omega
        rw [(split xs).1,(split xs).2,Nat.mul_add]
        exact Nat.add_le_add (bound b) (ih (fun t => P t ∧ t ≠ b)
          (fun x hx a => (List.mem_cons.mp (sub x hx a.1)).resolve_left a.2))
      · exact ih P (fun x hx a => (List.mem_cons.mp (sub x hx a)).resolve_left
          (fun eq => h (eq ▸ a)))
  have a := aux (xs.map f) (fun _ => True) (fun x hx _ => List.mem_map.mpr ⟨x,hx,rfl⟩)
  simpa [count,List.filter_eq_self.mpr (show ∀ _ ∈ xs, true = true from fun _ _ => rfl)] using a

-- The selected rows may omit dependencies. Require full control of
-- their responses in the unrestricted message space before reserving
-- any mixer column.
def selectedRows (p : Public Data F) (g : Claim Data F) (b : Vec F) (s : Wide F)
    {n : Nat} (le : n ≤ 15) (J : Fin n → Slot) (t : F) : Group F where
  p := p
  g := g
  b := b
  qs := fixed s ++ List.ofFn (fun i => moving s t (J i))
  small := by rw [List.length_append,List.length_ofFn,(sizes s t).1]; omega

def supported (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (a : Data → F)
    (d : Draws F) (b : Vec F) :=
  ∃ u : Draws F, ∃ n : Nat, ∃ le : n ≤ 15, ∃ J : Fin n → Slot, ∃ t : F,
    let s := wide bits (along d u 0) b
    (selectedRows p g b s le J t).robust ∧
    (∀ y : Fin n → F, ∃ z : Z F, (∀ q ∈ fixed s, dot z q.row = 0) ∧
      ∀ i, response s z t (J i) = y i) ∧
    ∀ v, key p g v = b → ∀ w x j,
      ¬Extra (setScales p v) (wide bits (along d w 0) b) a J x j

-- When all 15 moving rows have witnesses the extra-coordinate
-- condition is automatic, since each coordinate is already selected.
theorem fullSupport (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (d u : Draws F) (b : Vec F) (t : F)
    (red : (selectedRows p g b (wide bits (along d u 0) b) (Nat.le_refl 15) id t).robust)
    (move : let s := wide bits (along d u 0) b
      ∀ y : Slot → F, ∃ z : Z F, (∀ q ∈ fixed s, dot z q.row = 0) ∧
        ∀ i, response s z t i = y i) : supported p g bits a d b := by
  refine ⟨u,15,Nat.le_refl _,id,t,red,move,?_⟩
  intro v _ w x j extra
  obtain ⟨r,c,_,zero,one⟩ := extra (fun _ => 0) 1
  have h := zero j
  simp only [id] at h
  rw [h] at one; grind

theorem onKey (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (a : Data → F)
    (d : Draws F) (b : Vec F) (e : Experiment F) (sc : Accepted F)
    (h : supported p g bits a d b) :
    2^234 * count sc.values (fun v => key p g v = b ∧ ¬covered (setScales p v) g bits a d) ≤
      count sc.values (fun v => key p g v = b) := by
  obtain ⟨u,n,le,J,t,red,move,maximal⟩ := h
  let s := wide bits (along d u 0) b
  let G := selectedRows p g b s le J t
  apply Nat.le_trans _ (G.scaleLoss e sc red)
  apply Nat.mul_le_mul_left
  apply monotoneCount
  intro v hv
  refine ⟨hv.1,fun cov => hv.2 ⟨u,?_⟩⟩
  change Ready (setScales p v) bits (key p g v) a (along d u 0)
  rw [hv.1]
  refine ⟨?_,n,le,J,t,?_,?_⟩
  · obtain ⟨r,hr⟩ := cov (mix (setScales p v).mixer a (fun _ => 0))
    refine ⟨r,?_⟩
    intro q hq
    have f : noise (setScales p v).mixer r q.row = signal (setScales p v).mixer a q.row :=
      hr q (List.mem_append_left _ hq)
    rw [mixed,f]; grind
  · intro y
    obtain ⟨z,hz,hy⟩ := move y
    obtain ⟨r,hr⟩ := cov z
    exact ⟨r,fun q hq => (hr q (List.mem_append_left _ hq)).trans (hz q hq),
      fun i => (hr _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))).trans (hy i)⟩
  · intro w; rw [BatchLine.stable]; exact maximal v hv.1 w


theorem perDraw (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (a : Data → F)
    (d : Draws F) (e : Experiment F) (sc : Accepted F) :
    2^234 * count sc.values (fun v => ¬covered (setScales p v) g bits a d) ≤
      sc.values.length + 2^234 * count sc.values (fun v => ¬supported p g bits a d (key p g v)) := by
  classical
  let miss := fun v => ¬covered (setScales p v) g bits a d
  let ok := supported p g bits a d
  have h : 2^234 * count sc.values (fun v => ok (key p g v) ∧ miss v) ≤ sc.values.length := by
    apply byKey _ (key p g)
    intro b
    by_cases good : ok b
    · apply Nat.le_trans _ (onKey p g bits a d b e sc good)
      exact Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ h => ⟨h.1,h.2.2⟩))
    · have z : count sc.values (fun v => key p g v = b ∧ ok (key p g v) ∧ miss v) = 0 := by
        unfold count
        rw [List.filter_eq_nil_iff.mpr (by
          intro v _
          simp only [decide_eq_true_eq]
          exact fun t => good (t.1 ▸ t.2.1))]
        rfl
      rw [z]; simp
  have split (l : List (Scales F)) : count l miss ≤ count l (fun v => ok (key p g v) ∧ miss v) +
      count l (fun v => ¬ok (key p g v)) := by
    induction l with
    | nil => simp [count]
    | cons v l ih =>
      by_cases hv : miss v <;> by_cases k : ok (key p g v) <;>
        simp [count,hv,k] at ih ⊢ <;> omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (split sc.values))
  rw [Nat.mul_add]
  exact Nat.add_le_add_right h _

theorem swapCount {A B : Type} (xs : List A) (ys : List B) (f : A → B → Prop) :
    tally xs (fun x => count ys (f x)) = tally ys (fun y => count xs (fun x => f x y)) := by
  classical
  have eq := RandomMixer.exchange xs ys (fun x y => decide (f x y)) 1
  simpa only [hits,Nat.mul_one,decide_eq_true_eq,count] using eq

private theorem sumCost {A : Type} (xs : List A) (f g : A → Nat) (n : Nat)
    (bd : ∀ x, 2^234*f x ≤ n + 2^234*g x) :
    2^234*tally xs f ≤ xs.length*n + 2^234*tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have b := bd x
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.succ_mul xs.length]
    omega

def base (p : Public Data F) (r : Raw) := placed p r (fun _ => 1)

noncomputable def unsupportedTotal (p : Public Data F) (g : Claim Data F)
    (bits : Nat → F) (a : Data → F) (s : Sampling F) (e : Experiment F) :=
  tally s.raw fun r => tally e.draws fun d =>
    count s.scales.values fun v => ¬supported (base p r) g bits a d (key (base p r) g v)

theorem scaleBudget (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (s : Sampling F) (e : Experiment F) :
    2^234*uncoveredTotal p g bits a s e ≤
      samples s e + 2^234*unsupportedTotal p g bits a s e := by
  unfold samples
  apply sumCost
  intro r
  unfold uncoveredCount
  rw [swapCount s.scales.values e.draws (fun v d => ¬covered (placed p r v) g bits a d)]
  apply sumCost
  intro d
  exact perDraw (base p r) g bits a d e s.scales

-- Every draw is counted, including groups with no known construction.
-- This is an unconditional bound on the direct test under the sampling
-- model. The last term is a sufficient certificate's residual mass.
theorem directBudget (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (s : Sampling F) (e : Experiment F) :
    (2^128-15)*scarceTotal p g bits a s e ≤
      16*samples s e + (2^128-15)*unsupportedTotal p g bits a s e := by
  have h := scaleBudget p g bits a s e
  have k := averaged p g bits a s e
  omega

theorem fromSupport (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (a : Data → F) (s : Sampling F) (e : Experiment F)
    (bound : 2^128*unsupportedTotal p g bits a s e ≤ 225*samples s e) :
    (2^128-15)*scarceTotal p g bits a s e ≤ 241*samples s e := by
  have h := directBudget p g bits a s e
  omega

#print axioms fullSupport
#print axioms scaleBudget
#print axioms directBudget
#print axioms fromSupport
end Layer.Direct
