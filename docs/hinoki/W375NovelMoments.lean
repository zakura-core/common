/- Interpolation on a list of points. Repeated points need no division or independence hypothesis. -/
import W375MajorityBudget
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- A weighted sum of evaluations supported on xs, described by its action
-- on functions of the evaluation point.
structure Moments (xs : List F) (T : (F → F) → F) : Prop where
  lin : ∀ (k : F) (u v : F → F), T (fun x => k*u x + v x) = k*T u + T v
  zero : ∀ u, (∀ x ∈ xs, u x = 0) → T u = 0

omit [IsCharP F 2] [DecidableEq F] in
theorem Moments.mul {xs : List F} {T : (F → F) → F} (h : Moments xs T)
    (w : F → F) : Moments xs (fun u => T (fun x => u x * w x)) := by
  constructor
  · intro k u v
    simp only
    rw [← h.lin]
    congr 1; funext x; grind
  · intro u hu
    apply h.zero
    intro x hx; rw [hu x hx]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem Moments.scale {xs : List F} {T : (F → F) → F} (h : Moments xs T)
    (a : F) (u : F → F) : T (fun x => a*u x) = a*T u := by
  have eq := h.lin a u (fun _ => 0)
  rw [h.zero (fun _ => 0) (by intro; intro; rfl)] at eq
  rw [show (fun x => a*u x + 0) = (fun x => a*u x) by funext; grind] at eq
  grind

omit [DecidableEq F] in
theorem interpolate (xs : List F) (T : (F → F) → F) (h : Moments xs T)
    (zero : ∀ i < xs.length, T (fun x => x^i) = 0) (u : F → F) : T u = 0 := by
  induction xs generalizing T u with
  | nil => exact h.zero _ (by simp)
  | cons a xs ih =>
    let U := fun v : F → F => T (fun x => v x * (x+a))
    have hu : Moments xs U := by
      refine ⟨(h.mul (fun x => x+a)).lin,?_⟩
      intro v hv
      apply h.zero
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · grind
      · rw [hv x mem]; grind
    have vanish (v : F → F) : U v = 0 := by
      apply ih U hu
      intro i hi
      unfold U
      rw [show (fun x : F => x^i*(x+a)) = (fun x => a*x^i+x^(i+1)) by
        funext; rw [Semiring.pow_succ]; grind,h.lin,zero i (by simp; omega),
        zero (i+1) (by simp; omega)]
      grind
    have unit := zero 0 (by simp)
    simp only [Semiring.pow_zero] at unit
    have c := h.scale (u a) (fun _ => 1)
    rw [unit] at c
    let v := fun x => (u x + u a)*(x+a)⁻¹
    have eq : u = fun x => 1*(v x*(x+a)) + u a*1 := by
      funext x; unfold v
      by_cases e : x+a = 0
      · grind
      · have := Field.inv_mul_cancel e; grind
    have z := vanish v
    unfold U at z
    calc
      T u = T (fun x => 1*(v x*(x+a)) + u a*1) := congrArg T eq
      _ = 0 := by rw [h.lin,z,c]; grind

omit [DecidableEq F] in
theorem towerLeading (bits : Nat → F) (n : Nat) (xs : List F)
    (T : (F → F) → F) (h : Moments xs T) (k : Nat)
    (low : ∀ i < 2^n, T (fun x => x^(i+k)) = 0) :
    T (fun x => subspace (norms bits n) x * x^k) = T (fun x => x^(2^n+k)) := by
  induction n generalizing T k with
  | zero =>
    simp only [Nat.pow_zero,norms,subspace,List.foldl_nil,Semiring.pow_add,Semiring.pow_one]
  | succ n ih =>
    let s := subspace (norms bits n)
    let c := s (bits (2^n))
    rw [Nat.pow_succ] at low ⊢
    have left := ih T h k (by intro i hi; apply low; omega)
    have right := ih T h (2^n+k) (by
      intro i hi; rw [← Nat.add_assoc]; apply low; omega)
    have mid := ih (fun u => T (fun x => u x * s x)) (h.mul s) k (by
      intro i hi
      simp only
      rw [show (fun x => x^(i+k)*s x) = (fun x => s x*x^(i+k)) by funext; grind]
      exact (ih T h (i+k) (by intro j hj; rw [← Nat.add_assoc]; apply low; omega)).trans
        (by rw [← Nat.add_assoc]; apply low; omega))
    have eq : (fun x => subspace (norms bits (n+1)) x*x^k) =
        (fun x => c*(s x*x^k) + s x*x^k*s x) := by
      funext x
      have step : subspace (norms bits (n+1)) x = s x*(s x+c) := by
        simp only [s,c,norms,subspace,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [step]; grind
    change T (fun x => s x*x^k) = _ at left
    change T (fun x => s x*x^k*s x) = T (fun x => x^(2^n+k)*s x) at mid
    change T (fun x => s x*x^(2^n+k)) = _ at right
    rw [eq,h.lin,left,low (2^n) (by have := Nat.two_pow_pos n; omega),mid,
      show (fun x => x^(2^n+k)*s x) = (fun x => s x*x^(2^n+k)) by funext; grind,
      right,show 2^n*2+k = 2^n+(2^n+k) by omega]
    grind


omit [DecidableEq F] in
theorem prefixMoments (bits : Nat → F) (reg : RegularBasis bits) (xs : List F)
    (n : Nat) (hn : n ≤ 12) (T : (F → F) → F) (h : Moments xs T)
    (m : Nat) (size : m ≤ 2^n) (kill : ∀ i < m, T (fun x => novel bits x n i) = 0) :
    ∀ i < m, T (fun x => x^i) = 0 := by
  induction n generalizing T m with
  | zero =>
    intro i hi
    have : i = 0 := by simp at size; omega
    subst i; simpa only [novel,Semiring.pow_zero] using kill 0 hi
  | succ n ih =>
    rw [Nat.pow_succ] at size
    by_cases small : m ≤ 2^n
    · apply ih (by omega) T h m small
      intro i hi
      have lt : i < 2^n := by omega
      simpa only [novel,Nat.testBit_lt_two_pow lt,Bool.false_eq_true,ite_false] using kill i hi
    have low := ih (by omega) T h (2^n) (by omega) (by
      intro i hi
      simpa only [novel,Nat.testBit_lt_two_pow hi,Bool.false_eq_true,ite_false] using
        kill i (by omega))
    let s := subspace (norms bits n)
    let c := s (bits (2^n))
    have nz : c ≠ 0 := reg n (by omega)
    have top := ih (by omega) (fun u => T (fun x => u x * s x)) (h.mul s) (m-2^n) (by omega) (by
      intro i hm
      have hi : i < 2^n := by omega
      have lower (x : F) : novel bits x n (2^n+i) = novel bits x n i := by
        suffices a : ∀ j ≤ n, novel bits x j (2^n+i) = novel bits x j i from a n (by omega)
        intro j hj
        induction j with
        | zero => rfl
        | succ j prev =>
          simp only [novel,Nat.testBit_two_pow_add_gt (show j < n by omega),prev (by omega)]
      have e := kill (2^n+i) (by omega)
      simp only [novel,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hi,Bool.not_false,
        ite_true,lower] at e
      have eq : (fun x => novel bits x n i * (s x*c⁻¹)) =
          (fun x => c⁻¹ * (novel bits x n i * s x)) := by funext; grind
      change T (fun x => novel bits x n i * (s x*c⁻¹)) = 0 at e
      rw [eq,h.scale] at e
      have := Field.inv_mul_cancel nz
      simp only; grind)
    have extend (k : Nat) (hk : k ≤ m-2^n) : ∀ i < 2^n+k, T (fun x => x^i) = 0 := by
      induction k with
      | zero => exact low
      | succ k prev =>
        intro i hi
        by_cases e : i = 2^n+k
        · subst i
          rw [← towerLeading bits n xs T h k (by
            intro j hj; exact prev (by omega) _ (by omega))]
          have a := top k (by omega)
          change T (fun x => x^k*s x) = 0 at a
          exact Eq.trans (congrArg T (show (fun x => s x*x^k) = (fun x => x^k*s x) by
            funext; grind)) a
        · exact prev (by omega) _ (by omega)
    intro i hi
    exact extend (m-2^n) (by omega) i (by omega)

#print axioms prefixMoments

end Layer.Direct.Witness
