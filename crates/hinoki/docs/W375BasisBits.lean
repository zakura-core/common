/- Derive nonzero normalizers from the low-bit encoding used for the first evaluation domain. -/
import W375NovelMass
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- Adding a fresh high bit is field addition in the binary representation.
def BinaryWords (bits : Nat → F) :=
  PositionEncoding bits ∧ bits 0 = 0 ∧
    ∀ n < 12, ∀ j < 2^n, bits (2^n + j) = bits (2^n) + bits j

omit [DecidableEq F] in
theorem additiveTower (ns : List F) (x y : F) :
    subspace ns (x+y) = subspace ns x + subspace ns y := by
  induction ns generalizing x y with
  | nil => rfl
  | cons c ns ih =>
    change subspace ns ((x+y)*(x+y+c)) = subspace ns (x*(x+c)) + subspace ns (y*(y+c))
    rw [show (x+y)*(x+y+c) = x*(x+c)+y*(y+c) by grind,ih]

omit [DecidableEq F] in
theorem lowWord (bits : Nat → F) (enc : BinaryWords bits) (n : Nat) (hn : n ≤ 12)
    (x : F) (low : Below bits n x) : ∃ j < 2^n, bits j = x := by
  induction n generalizing x with
  | zero => exact ⟨0,by decide,enc.2.1.trans (show x = 0 from low).symm⟩
  | succ n ih =>
    let s := subspace (norms bits n)
    have eq : s x * (s x + s (bits (2^n))) = 0 := by
      simp only [Below,norms,subspace,List.foldl_append,List.foldl_cons,List.foldl_nil] at low
      exact low
    rw [Nat.pow_succ]
    by_cases a : s x = 0
    · obtain ⟨j,hj,e⟩ := ih (by omega) x a
      exact ⟨j,by omega,e⟩
    have b : s x + s (bits (2^n)) = 0 :=
      Classical.byContradiction fun ne => productNZ a ne eq
    have c : Below bits n (x+bits (2^n)) := (additiveTower _ _ _).trans b
    obtain ⟨j,hj,e⟩ := ih (by omega) _ c
    exact ⟨2^n+j,by omega,by rw [enc.2.2 n (by omega) j hj,e]; grind⟩

omit [DecidableEq F] in
theorem regularBits (bits : Nat → F) (enc : BinaryWords bits) : RegularBasis bits := by
  intro n hn low
  obtain ⟨j,hj,e⟩ := lowWord bits enc n (by omega) (bits (2^n)) low
  have a : 2^n ≤ 2^12 := Nat.pow_le_pow_right (by decide) (by omega)
  have same := enc.1 ⟨j,by omega⟩ ⟨2^n,by omega⟩ e
  have : j = 2^n := congrArg Fin.val same
  omega

#print axioms regularBits

end Layer.Direct.Witness
