/- After W375FixedResidual. Enumerate functionals on the original
   observations, without assuming independence or testing rank. -/
import W375FixedResidual
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def forms (a : Alphabet F) : List (Q F) → List (Z F → F)
  | [] => [fun _ => 0]
  | q::qs => (forms a qs).flatMap fun f =>
    a.elems.map fun c z => c * dot z q.row + f z

omit [DecidableEq F] [IsCharP F 2] in
theorem formCount (a : Alphabet F) (qs : List (Q F)) :
    (forms a qs).length = a.elems.length ^ qs.length := by
  induction qs with
  | nil => simp [forms]
  | cons q qs ih =>
    simp only [forms,List.length_flatMap,List.length_map,Schedule.sumConst,ih,
      List.length_cons,Nat.pow_succ]

omit [DecidableEq F] in
theorem splitHead (q : Q F) (qs : List (Q F)) (f : Z F → F)
    (h : InRows (q::qs) f) : ∃ c : F, ∀ z, Silent qs z → f z = c * dot z q.row := by
  by_cases new : ∃ x : Z F, Silent qs x ∧ dot x q.row ≠ 0
  · obtain ⟨x,hx,nz⟩ := new
    refine ⟨f x * (dot x q.row)⁻¹,?_⟩
    intro z hz
    let k := dot z q.row * (dot x q.row)⁻¹
    have eq := h.2 (axpy k x z) (by
      intro t ht; rw [dotAdd]
      rcases List.mem_cons.mp ht with e | m
      · subst t; have := Field.inv_mul_cancel nz; unfold k; grind
      · rw [hx t m,hz t m]; grind)
    rw [h.1] at eq; unfold k at eq; grind
  · refine ⟨0,?_⟩
    intro z hz
    have e := h.2 z (by
      intro t ht
      rcases List.mem_cons.mp ht with e | m
      · subst t; exact Classical.byContradiction fun ne => new ⟨z,hz,ne⟩
      · exact hz t m)
    grind

omit [DecidableEq F] in
theorem represented (a : Alphabet F) (qs : List (Q F)) (f : Z F → F)
    (h : InRows qs f) : f ∈ forms a qs := by
  induction qs generalizing f with
  | nil =>
    have eq : f = fun _ => 0 := funext fun z => h.2 z (by intro q hq; cases hq)
    simp [forms,eq]
  | cons q qs ih =>
    obtain ⟨c,hc⟩ := splitHead q qs f h
    let g := fun z => c * dot z q.row + f z
    have sub : InRows qs g := by
      constructor
      · intro k x y; unfold g; rw [dotAdd,h.1]; grind
      · intro z hz; unfold g; rw [hc z hz]; grind
    apply List.mem_flatMap.mpr
    refine ⟨g,ih g sub,List.mem_map.mpr ⟨c,a.all c,?_⟩⟩
    funext z; unfold g; grind

theorem unionScaled {A B : Type} (xs : List A) (ys : List B) (p : A → B → Prop)
    (scale bound : Nat) (h : ∀ x ∈ xs, scale * count ys (p x) ≤ bound) :
    scale * count ys (fun y => ∃ x ∈ xs, p x y) ≤ xs.length * bound := by
  induction xs with
  | nil => unfold count; rw [List.filter_eq_nil_iff.mpr (by simp)]; simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    have e := eitherCount ys (p x) (fun y => ∃ i ∈ xs, p i y)
      (fun y => ∃ i ∈ x::xs, p i y) (by
        rintro y ⟨i,m,hp⟩; rcases List.mem_cons.mp m with rfl|hi
        · exact .inl hp
        · exact .inr ⟨i,hi,hp⟩)
    rw [List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left scale e)
    rw [Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add b a

#print axioms represented

end Layer.Direct.Witness
