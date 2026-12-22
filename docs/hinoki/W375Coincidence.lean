/- After W375PinMass. Count the union with its exact overlap. -/
import W375PinMass
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

theorem unionExact {A : Type} (xs : List A) (p q t : A → Prop)
    (eq : ∀ a, t a ↔ p a ∨ q a) :
    count xs t + count xs (fun a => p a ∧ q a) = count xs p + count xs q := by
  classical
  unfold count
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq,eq x]
    split <;> split <;> split <;> split <;> grind

omit [DecidableEq F] in
theorem onePin (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F) (i : Fin 2) :
    2^128 * count e.draws (onQuery bits i) = 31 * e.draws.length := by
  have h := pinMass bits enc e i (fun _ => True) (by simp)
  have eq : (fun d => True ∧ onQuery bits i d) = onQuery bits i := by funext d; simp
  have all : count e.draws (fun _ => True) = e.draws.length := by
    unfold count
    exact congrArg List.length (List.filter_eq_self.mpr (fun _ _ =>
      @_root_.decide_eq_true _ (Classical.propDecidable _) trivial))
  rw [eq,all] at h
  exact h

omit [IsCharP F 2] [DecidableEq F] in
theorem splitEvent (bits : Nat → F) (d : Draws F) :
    Coincides bits d ↔ onQuery bits 0 d ∨ onQuery bits 1 d := by
  constructor
  · rintro ⟨i,j,h⟩
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl
    · exact .inl ⟨j,h⟩
    · exact .inr ⟨j,h⟩
  · rintro (a|b)
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩

theorem exactArithmetic (n a b c u : Nat)
    (p : 2^128 * a = 31*n) (q : 2^128 * b = 31*n)
    (r : 2^128 * c = 31*a) (h : u+c = a+b) :
    2^256 * u = (62*2^128-961)*n := by
  have tot : 2^128 * (u+c) = 62*n := by
    rw [h,Nat.mul_add,p,q,← Nat.add_mul]
  have overlap : 2^256*c = 961*n := by
    rw [show (2:Nat)^256 = 2^128*2^128 by decide,Nat.mul_assoc,r,
      Nat.mul_left_comm,p,← Nat.mul_assoc]
  have mass : 2^256*(u+c) = (62*2^128)*n := by
    rw [show (2:Nat)^256 = 2^128*2^128 by decide,Nat.mul_assoc,tot,← Nat.mul_assoc,
      Nat.mul_comm (2^128) 62]
  rw [Nat.mul_add,overlap] at mass
  apply Nat.add_right_cancel (m := 961*n)
  rw [← Nat.add_mul,Nat.sub_add_cancel (by decide)]
  exact mass

omit [DecidableEq F] in
theorem coincidenceMass (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F) :
    2^256 * count e.draws (Coincides bits) = (62*2^128-961) * e.draws.length := by
  have both := pinMass bits enc e 1 (onQuery bits 0) (by
    intro d x h
    exact h)
  exact exactArithmetic _ _ _ _ _ (onePin bits enc e 0) (onePin bits enc e 1) both
    (unionExact e.draws _ _ _ (splitEvent bits))

#print axioms coincidenceMass
end Layer.BatchLine
