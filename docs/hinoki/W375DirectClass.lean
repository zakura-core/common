/- After W375DirectRank. Adding the payload difference to the pad
   columns must not make an additional moving row independently
   controllable. This allows dependencies, including repeated rows. -/
import W375DirectRank
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F] {n : Nat}

def Extra (p : Public Data F) (s : Wide F) (a : Data → F) (J : Fin n → Slot)
    (t : F) (j : Slot) :=
  ∀ y : Fin n → F, ∀ b : F, ∃ r : Pads F, ∃ c : F,
    let z := mix p.mixer (fun i => c*a i) r
    (∀ q ∈ fixed s, dot z q.row = 0) ∧
      (∀ i, response s z t (J i) = y i) ∧ response s z t j = b

def FixedFits (p : Public Data F) (s : Wide F) (a : Data → F) :=
  ∃ r, ∀ q ∈ fixed s, dot (mix p.mixer a r) q.row = 0

omit [DecidableEq F] in
theorem fit (p : Public Data F) (s : Wide F) (a : Data → F) (J : Fin n → Slot) (t : F)
    (fixedFit : FixedFits p s a) (reach : Reach p s J t)
    (maximal : ∀ j, ¬Extra p s a J t j) : Can p s a t := by
  obtain ⟨u,hu⟩ := fixedFit
  obtain ⟨r,quiet,hit⟩ := reach (fun i => response s (mix p.mixer a u) t (J i))
  let z := mix p.mixer a (add u r)
  have sum (q : Q F) : dot z q.row = dot (mix p.mixer a u) q.row + matrix p r q := by
    unfold z; rw [Joint.split,mixed]; rfl
  have f (q) (hq : q ∈ fixed s) : dot z q.row = 0 := by rw [sum,hu q hq,quiet q hq]; grind
  have h (i) : response s z t (J i) = 0 := by
    unfold response; rw [sum,hit]; unfold response; grind
  refine ⟨add u r,f,?_⟩
  intro j
  change response s z t j = 0
  apply Classical.byContradiction
  intro nz
  apply maximal j
  intro y b
  obtain ⟨v,qv,hv⟩ := reach y
  let k := (b + matrix p v (moving s t j)) * (response s z t j)⁻¹
  refine ⟨axpy k (add u r) v,k,?_⟩
  have m : mix p.mixer (fun i => k*a i) (axpy k (add u r) v) =
      axpy k z (mix p.mixer (fun _ => 0) v) := by
    funext i; cases i <;> simp only [z,mix,axpy]; grind
  have e (q : Q F) : dot (mix p.mixer (fun i => k*a i) (axpy k (add u r) v)) q.row =
      k * dot z q.row + matrix p v q := by rw [m,dotAdd]; rfl
  refine ⟨?_,?_,?_⟩
  · intro q hq; rw [e,f q hq,qv q hq]; grind
  · intro i; unfold response; rw [e,hv]; have hi := h i; unfold response at hi; grind
  · unfold response; rw [e]; have inv := Field.inv_mul_cancel nz
    unfold k; unfold response at inv ⊢; grind

-- The subset and the witnessing multiplier can depend on the mixer,
-- the payload difference and all draws outside the additive batch.
def Ready (p : Public Data F) (bits : Nat → F) (v : Vec F) (a : Data → F) (d : Draws F) :=
  FixedFits p (wide bits d v) a ∧
  ∃ n ≤ 15, ∃ J : Fin n → Slot, ∃ t : F, Reach p (wide bits d v) J t ∧
    ∀ u x j, ¬Extra p (wide bits (along d u 0) v) a J x j

omit [IsCharP F 2] [DecidableEq F] in
theorem alongSelf (d : Draws F) : along d d 0 = d := by
  simp [along,origin]

theorem plenty (e : Experiment F) (p : Public Data F) (bits : Nat → F) (v : Vec F)
    (a : Data → F) (d : Draws F) (h : Ready p bits v a d) :
    scarce e p (wide bits d v) a = false := by
  obtain ⟨f,n,le,J,t,reach,maximal⟩ := h
  let s := wide bits d v
  let test := corrects p s a
  have bd : hits (probes e) (fun x => !(test x)) ≤ n := by
    apply targetLoss p s J t reach _ ((probesSpec e).2.1.filter _)
    intro x hx ok
    have b : !(corrects p s a x) = true := (List.mem_filter.mp hx).2
    have m := maximal d x
    rw [alongSelf] at m
    rw [(exactTest p s a x).2 (fit p s a J x f ok m)] at b
    contradiction
  have part := partition (probes e) test
  rw [(probesSpec e).1] at part
  exact decide_eq_false (show ¬hits (probes e) test ≤ 15 by omega)

theorem readyLoss (p : Public Data F) (bits : Nat → F) (v : Vec F) (a : Data → F)
    (d u : Draws F) (good : Ready p bits v a (along d u 0))
    (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬Ready p bits v a (along d u x)) : xs.length ≤ 15 := by
  obtain ⟨f,n,le,J,t,reach,maximal⟩ := good
  apply Nat.le_trans (additiveLoss p bits v d u J t reach xs nd _) le
  intro x hx hit
  apply bad x hx
  refine ⟨f,n,le,J,t,hit,?_⟩
  intro w
  rw [BatchLine.stable]
  have m := maximal w
  rw [BatchLine.stable] at m
  exact m

#print axioms plenty
#print axioms readyLoss
end Layer.Direct
