/- After W375RowForms. Record just the first n nonzero addresses. A
   tested zero removes one generator. A hit costs one address. This
   bounds the number of possible lists before sampling any anchors. -/
import W375RowForms
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def probe (j : Data) (q : Q F) := dot (unitVec (.inr j)) q.row

open scoped Classical in
noncomputable def removeAt (qs : List (Q F)) (j : Data) (q : Q F) :=
  (qs.erase q).map fun t => combine (probe j t * (probe j q)⁻¹) q t

omit [DecidableEq F] in
theorem reduceForm (qs : List (Q F)) (j : Data) (q : Q F) (nz : probe j q ≠ 0)
    (f : Z F → F) (h : InRows qs f) (zero : coeffAt f j = 0) :
    InRows (removeAt qs j q) f := by
  classical
  refine ⟨h.1,?_⟩
  intro z hz
  let k := dot z q.row * (probe j q)⁻¹
  have eq := h.2 (axpy k (unitVec (.inr j)) z) (by
    intro t ht; rw [dotAdd]
    by_cases same : t = q
    · subst t
      have inv := Field.inv_mul_cancel nz
      unfold k; unfold probe at *; grind
    · have m := (List.mem_erase_of_ne same).mpr ht
      have e := hz _ (List.mem_map_of_mem
        (f := fun a => combine (probe j a * (probe j q)⁻¹) q a) m)
      simp only [combine,linRow] at e
      unfold k; unfold probe at *; grind)
  unfold coeffAt at zero
  rw [h.1,zero] at eq; grind

noncomputable def patterns : List Data → List (Q F) → Nat → List (List Data)
  | [], _, n => if n = 0 then [[]] else []
  | j::js, qs, n =>
    match n with
    | 0 => [[]]
    | k+1 =>
      match qs.find? (fun q => probe j q != 0) with
      | none => patterns js qs (k+1)
      | some q => (patterns js qs k).map (j :: ·) ++
          patterns js (removeAt qs j q) (k+1)

def live (f : Z F → F) (js : List Data) := js.filter fun j => coeffAt f j != 0

theorem patternMem (js : List Data) (qs : List (Q F)) (f : Z F → F) (h : InRows qs f)
    (n : Nat) (le : n ≤ (live f js).length) :
    (live f js).take n ∈ patterns js qs n := by
  induction js generalizing qs n with
  | nil => simp [live] at le; simp [patterns,le]
  | cons j js ih =>
    cases n with
    | zero => simp [patterns]
    | succ n =>
      rw [patterns]
      have cons : live f (j::js) =
          if coeffAt f j ≠ 0 then j :: live f js else live f js := by
        simp [live,List.filter_cons]
      rw [cons] at le ⊢
      cases e : qs.find? (fun q => probe j q != 0) with
      | none =>
        have z : coeffAt f j = 0 := h.2 _ (by
          intro t ht; change probe j t = 0
          simpa using List.find?_eq_none.mp e t ht)
        simp only [z,ne_eq,not_true_eq_false,ite_false] at le ⊢
        exact ih qs h _ le
      | some q =>
        have nz : probe j q ≠ 0 := by simpa using List.find?_some e
        by_cases z : coeffAt f j = 0
        · simp only [z,ne_eq,not_true_eq_false,ite_false] at le ⊢
          exact List.mem_append_right _ (ih _ (reduceForm qs j q nz f h z) _ le)
        · simp only [ite_eq_left z,List.length_cons,Nat.succ_le_succ_iff,List.take_succ_cons] at le ⊢
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih qs h n le,rfl⟩)

omit [IsCharP F 2] in
theorem patternBound (js : List Data) (qs : List (Q F)) (n : Nat) :
    15^n * (patterns js qs n).length ≤ 16^qs.length * 16^n := by
  classical
  induction js generalizing qs n with
  | nil =>
    cases n <;> simp [patterns]
    exact Nat.one_le_pow _ _ (by decide)
  | cons j js ih =>
    cases n with
    | zero => simp [patterns]; exact Nat.one_le_pow _ _ (by decide)
    | succ n =>
      rw [patterns]
      cases e : qs.find? (fun q => probe j q != 0) with
      | none => exact ih _ _
      | some q =>
        have mem := List.mem_of_find?_eq_some e
        have len : qs.length = (removeAt qs j q).length + 1 := by
          rw [removeAt,List.length_map,List.length_erase_of_mem mem]
          have := List.length_pos_of_mem mem; omega
        have a := Nat.mul_le_mul_left 15 (ih qs n)
        have b := ih (removeAt qs j q) (n+1)
        simp only [List.length_append,List.length_map,Nat.mul_add]
        have pw : 15^(n+1) = (15:Nat)*15^n := Nat.pow_succ'
        rw [pw, Nat.mul_assoc]
        have t := Nat.add_le_add a b
        rw [pw] at t
        apply Nat.le_trans t
        rw [len,Nat.pow_succ',Nat.pow_succ']
        simp only [Nat.mul_assoc,Nat.mul_left_comm (16^(removeAt qs j q).length) 16]
        omega

#print axioms patternMem
#print axioms patternBound

end Layer.Direct.Witness
