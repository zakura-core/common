/- The two parities of a pin or DEEP sample each have one common geometric ratio. -/
import W375MixedBudget
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide novel

def firstPoints (bits : Nat → F) (d : Draws F) :=
  List.ofFn fun i : Fin 31 => bits (d.first i).val

def spike (x y : F) : F := if y = x then 1 else 0

def Coupled (bits : Nat → F) (d : Draws F) (f : Z F → F) :=
  ∃ T : Fin 16 → (F → F) → F,
    (∀ l, Moments (outerPoints bits d) (T l)) ∧
    (∀ l k, k < 4096 → valueAt f l k = T l (fun x => novel bits x 12 k)) ∧
    ∀ x ∉ firstPoints bits d, ∀ r : F, r^8 = x → ∀ l m : Fin 16, l.val%2 = m.val%2 →
      T l (spike x) * r^(m.val/2) = T m (spike x) * r^(l.val/2)

omit [DecidableEq F] in
theorem eighthInj (a b : F) (eq : a^8 = b^8) : a = b := by
  apply powInj
  rw [show 16 = 8+8 by decide,Semiring.pow_add,Semiring.pow_add,eq]

omit [IsCharP F 2] [DecidableEq F] in
theorem squarePow (a : F) (n : Nat) : (a^2)^n = a^(2*n) := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]

theorem coupledRow (bits : Nat → F) (d : Draws F)
    (q : Q F) (hq : q ∈ selectedRows bits d (outerPoints bits d)) :
    Coupled bits d (fun z => dot z q.row) := by
  rcases (selectedIff bits d _ q).mp hq with ⟨i,h,rfl⟩|⟨j,h,rfl⟩|⟨i,j,h,rfl⟩
  · refine ⟨fun l u => u ((d.pins i)^16) * (d.pins i)^l.val,
      fun _ => atPointMoments _ _ _ h,pinValue bits d i,?_⟩
    intro x _ r hr l m par
    simp only [spike]
    split
    · next e =>
        have eq := eighthInj r ((d.pins i)^2) (hr.trans (by rw [squarePow]; exact e.symm))
        rw [eq,squarePow,squarePow]
        have p : l.val+2*(m.val/2) = m.val+2*(l.val/2) := by omega
        have a := congrArg (fun n : Nat => (d.pins i)^n) p
        simp only [Semiring.pow_add] at a
        grind
    · grind
  · let y := sample d 0 (j.val/2)
    refine ⟨fun l u => u (y^8) * (if l.val%2 = j.val%2 then y^(l.val/2) else 0),
      fun _ => atPointMoments _ _ _ h,deepValue bits d j,?_⟩
    intro x _ r hr l m par
    simp only [spike,par]
    by_cases e : y^8 = x
    · rw [eighthInj r y (hr.trans e.symm)]; split <;> split <;> grind
    · rw [ite_eq_right e]; grind
  · let y := bits (d.first i).val
    refine ⟨fun l u => u y * (if l = j then 1 else 0),
      fun _ => atPointMoments _ _ _ h,firstValue bits d i j,?_⟩
    intro x away r _ l m _
    have ne : y ≠ x := fun e => away (List.mem_ofFn.mpr ⟨i,e⟩)
    simp only [spike,ite_eq_right ne]; grind


theorem coupledSpan (bits : Nat → F) (d : Draws F) (qs : List (Q F))
    (sub : qs ⊆ selectedRows bits d (outerPoints bits d)) (f : Z F → F)
    (hf : InRows qs f) : Coupled bits d f := by
  induction qs generalizing f with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ => ⟨?_,fun _ _ => rfl⟩,?_,?_⟩
    · intro k u v; grind
    · intro l k _; exact hf.2 _ (by intro q hq; cases hq)
    · intro x _ r _ l m _; grind
  | cons q qs ih =>
    obtain ⟨a,ha⟩ := splitHead q qs f hf
    let g := fun z => a * dot z q.row + f z
    have hg : InRows qs g := by
      constructor
      · intro k x y; unfold g; rw [dotAdd,hf.1]; grind
      · intro z hz; unfold g; rw [ha z hz]; grind
    obtain ⟨U,hu,eu,cu⟩ := coupledRow bits d q (sub (by simp))
    obtain ⟨T,ht,et,ct⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) g hg
    refine ⟨fun l w => a * U l w + T l w,fun l => ⟨?_,?_⟩,?_,?_⟩
    · intro k u v; simp only; rw [(hu l).lin,(ht l).lin]; grind
    · intro u h; simp only; rw [(hu l).zero u h,(ht l).zero u h]; grind
    · intro l k hk; simp only; rw [← eu l k hk,← et l k hk]; unfold valueAt g; grind
    · intro x hx r hr l m par
      have := cu x hx r hr l m par
      have := ct x hx r hr l m par
      grind

omit [IsCharP F 2] in
theorem restrictMoments (xs ys : List F) (T : (F → F) → F) (h : Moments xs T)
    (off : ∀ x ∈ xs, x ∉ ys → T (spike x) = 0) : Moments ys T := by
  refine ⟨h.lin,?_⟩
  intro u hu
  have kill (zs : List F) (sub : zs ⊆ xs) (v : F → F)
      (zero : ∀ x ∈ xs, x ∉ zs → v x = 0) (vy : ∀ x ∈ ys, v x = 0) : T v = 0 := by
    induction zs generalizing v with
    | nil => exact h.zero v (fun x hx => zero x hx (by simp))
    | cons x zs ih =>
      have e : v x * T (spike x) = 0 := by
        by_cases m : x ∈ ys
        · rw [vy x m]; grind
        · rw [off x (sub (by simp)) m]; grind
      have a := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
        (fun z => -(v x) * spike x z + v z) (by
          intro z hz nz
          by_cases eq : z = x
          · simp only [eq,spike,ite_true]; grind
          · rw [zero z hz (by simp [eq,nz])]; simp only [spike,ite_eq_right eq]; grind)
        (by
          intro z hz
          by_cases eq : z = x
          · simp only [eq,spike,ite_true]; grind
          · rw [vy z hz]; simp only [spike,ite_eq_right eq]; grind)
      rw [h.lin] at a; grind
  exact kill xs (fun _ m => m) u (fun _ m n => (n m).elim) hu

#print axioms coupledSpan

end Layer.Direct.Witness
