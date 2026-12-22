/- Factor the low four basis bits from each of the eight pad groups. -/
import W375NovelMoments
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] novel

omit [IsCharP F 2] [DecidableEq F] in
theorem chunkFactor (bits : Nat → F) (x : F) (r : Nat) (hr : r ≤ 12) (a i : Nat) (hi : i < 2^r) :
    novel bits x 12 (2^r*a+i) = novel bits x r i * novel bits x 12 (2^r*a) := by
  have lo (j : Nat) (hj : j ≤ r) (k : Nat) (hk : k < 2^r) :
      novel bits x j (2^r*a+k) = novel bits x j k := by
    induction j with
    | zero => simp [novel]
    | succ j ih =>
      have t := Nat.testBit_two_pow_mul_add a (i:=r) (b:=k) hk j
      rw [ite_eq_left (by omega)] at t
      change (2^r*a+k).testBit j = _ at t
      simp only [novel,t,ih (by omega)]
  have one (j : Nat) : novel bits x j 0 = 1 := by
    induction j with
    | zero => unfold novel; rfl
    | succ j ih => simp [novel,ih]
  have step (n : Nat) : novel bits x (r+n) (2^r*a+i) =
      novel bits x r i * novel bits x (r+n) (2^r*a) := by
    induction n with
    | zero =>
      have eq := lo r (by omega) 0 (Nat.two_pow_pos r)
      rw [Nat.add_zero,one] at eq
      rw [Nat.add_zero,lo r (by omega) i hi,eq]; grind
    | succ n ih =>
      have t : (2^r*a+i).testBit (r+n) = (2^r*a).testBit (r+n) := by
        have e := Nat.testBit_two_pow_mul_add a (i:=r) (b:=i) hi (r+n)
        have z := Nat.testBit_two_pow_mul_add a (i:=r) (b:=0) (Nat.two_pow_pos r) (r+n)
        simp only [ite_eq_right (show ¬r+n < r by omega),Nat.add_zero] at e z
        exact e.trans z.symm
      rw [Nat.add_succ]
      simp only [novel,t,ih]
      split <;> grind
  have e := step (12-r)
  rw [Nat.add_sub_of_le hr] at e; exact e

omit [DecidableEq F] in
theorem chunkUnique (bits : Nat → F) (reg : RegularBasis bits) (xs : List F)
    (r : Nat) (hr : r ≤ 12) (cap : xs.length ≤ 2^r) (T : (F → F) → F) (h : Moments xs T) (a : Nat)
    (zero : ∀ i < 2^r, T (fun x => novel bits x 12 (2^r*a+i)) = 0) (u : F → F) :
    T (fun x => u x * novel bits x 12 (2^r*a)) = 0 := by
  let w := fun x => novel bits x 12 (2^r*a)
  have t := h.mul w
  have power := prefixMoments bits reg xs r hr _ t (2^r) (by omega) (by
    intro i hi
    simp only [w,← chunkFactor bits _ r hr a i hi]
    exact zero i hi)
  exact interpolate xs _ t (fun i hi => power i (Nat.lt_of_lt_of_le hi cap)) u

omit [DecidableEq F] in
theorem chunkLive (bits : Nat → F) (reg : RegularBasis bits) (xs : List F)
    (r : Nat) (hr : r ≤ 12) (cap : xs.length ≤ 2^r) (T : (F → F) → F) (h : Moments xs T)
    (k : Nat) (lo : 128 ≤ k) (hi : k < 4096)
    (liveK : T (fun x => novel bits x 12 k) ≠ 0)
    (a : Nat) (ha : 2^r*a < 128) : ∃ i < 2^r, T (fun x => novel bits x 12 (2^r*a+i)) ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have zero (i : Nat) (lt : i < 2^r) : T (fun x => novel bits x 12 (2^r*a+i)) = 0 :=
    Classical.byContradiction fun bad => no ⟨i,lt,bad⟩
  let u := fun x => novel bits x 12 k * (novel bits x 12 (2^r*a))⁻¹
  apply liveK
  have eq : (fun x => novel bits x 12 k) = (fun x => u x * novel bits x 12 (2^r*a)) := by
    funext x
    unfold u
    by_cases low : Low bits x
    · rw [truncate bits x low 12 k lo hi]; grind
    · have := Field.inv_mul_cancel (prefixNZ bits reg x low 12 (by decide) (2^r*a) (by omega))
      grind
  rw [eq]
  exact chunkUnique bits reg xs r hr cap T h a zero u

#print axioms chunkLive

end Layer.Direct.Witness
