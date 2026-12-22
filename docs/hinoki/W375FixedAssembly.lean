/- After W375PadRoom. If a row set cannot be matched with one pad
   reserved even before mixing, it determines that pad. In this case
   the scale proof uses invariance instead of deletion. -/
import W375PadRoom
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

omit [DecidableEq F] in
theorem bypassOrRead (qs : List (Q F)) (i : Pad) :
    Bypass [i] qs ∨ ∀ z w : Z F, (∀ q ∈ qs, dot z q.row = dot w q.row) →
      z (.inl i) = w (.inl i) := by
  by_cases h : ∃ z : Z F, Silent qs z ∧ z (.inl i) ≠ 0
  · obtain ⟨z,hz,nz⟩ := h
    left; intro w
    let c := w (.inl i) * (z (.inl i))⁻¹
    refine ⟨axpy c z w,?_,?_⟩
    · intro j hj; simp at hj; subst j
      have := Field.inv_mul_cancel nz
      unfold axpy c; grind
    · intro q hq; rw [dotAdd,hz q hq]; grind
  · right; intro z w eq
    have silent : Silent qs (axpy 1 z w) := by
      intro q hq; rw [dotAdd,eq q hq]; grind
    have e : axpy 1 z w (.inl i) = 0 := Classical.byContradiction fun ne => h ⟨_,silent,ne⟩
    simp only [axpy] at e; grind

-- The construction processes the list from the right. Any order
-- giving the same row membership suffices, including repeated rows.
theorem robustOrder (G : Group F) (v : Scales F) (hv : G.inside v)
    (qs : List (Q F)) (mem : ∀ q, q ∈ G.qs ↔ q ∈ qs) (ok : Enough G.p G.g v qs) :
    G.robust := by
  constructor
  · obtain ⟨_,_,e,h⟩ := construct G.p G.g v [] (by decide) qs
      (fun z => ⟨z,by simp,fun _ _ => rfl⟩) ok
    refine ⟨_,e.trans hv,?_⟩
    intro z; obtain ⟨r,_,a⟩ := h z
    exact ⟨r,fun q hq => a q ((mem q).mp hq)⟩
  · intro i
    rcases bypassOrRead qs i with bp | read
    · right
      obtain ⟨_,avoid,e,h⟩ := construct G.p G.g v [i] (by simp) qs bp ok
      refine ⟨_,e.trans hv,?_⟩
      intro z; obtain ⟨r,hr,a⟩ := h z
      have eq : reserve i r = r := by
        funext j; unfold reserve; split
        next he => subst j; exact (hr i (avoid i (by simp))).symm
        next => rfl
      refine ⟨r,?_⟩; unfold col; rw [eq]; exact fun q hq => a q ((mem q).mp hq)
    · left; apply G.determined i
      exact fun z w h => read z w (fun q hq => h q ((mem q).mpr hq))

theorem padEnough (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (qs : List (Q F)) (pads : ∀ q ∈ qs, PadOnly q) : Enough p g v qs := by
  induction qs with
  | nil => exact True.intro
  | cons q qs ih =>
    rw [Enough]
    refine ⟨?_,ih (fun t ht => pads t (by simp [ht]))⟩
    intro ban _ _ s f _ data
    have eq := gapSilent p s.2 s.1 qs q
    obtain ⟨j,hj⟩ := data
    have zero (t : Q F) (ht : t ∈ q::qs) : dot (unitVec (.inr j)) t.row = 0 := by
      rw [pads t ht _ (fun _ => 0) (by intro; simp [unitVec])]
      induction t.row with
      | nil => rfl
      | cons a l ih => cases a; simp only [dot,ih]; grind
    exact (hj ((eq _ (fun t ht => zero t (by simp [ht]))).trans (zero q (by simp)))).elim

#print axioms robustOrder
#print axioms padEnough

end Layer.Direct.Witness
