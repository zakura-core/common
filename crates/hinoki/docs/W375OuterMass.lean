/- One binding point or one paired DEEP evaluation, plus arbitrary later observations. -/
import W375OuterProbe
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] novel msg

def PinCase (bits : Nat → F) (d : Draws F) (g : Z F → F) :=
  ∃ (i : Fin 2) (a : F) (u : Z F → F), a ≠ 0 ∧ AfterFirst d u ∧
    ∀ z, g z = a * dot z ((wide bits d (fun _ => 0)).pins i).row + u z

def DeepCase (bits : Nat → F) (d : Draws F) (g : Z F → F) :=
  ∃ (i : Fin 6) (a c : F) (u : Z F → F),
    a * d.fold 0 + c * (1+d.fold 0) ≠ 0 ∧ AfterFirst d u ∧
    ∀ z, g z = a * dot z (deepRow bits d 0 (2*i.val)) +
      c * dot z (deepRow bits d 0 (2*i.val+1)) + u z

def PinLow (bits : Nat → F) (i : Fin 2) (d : Draws F) :=
  Below bits 11 ((d.pins i)^16) ∨ gate (d.fold 0) (d.pins i) = 0

def DeepSmall (bits : Nat → F) (i : Fin 6) (d : Draws F) :=
  Below bits 11 ((d.samples₁ 0 i)^8)

def OuterException (bits : Nat → F) (d : Draws F) :=
  (∃ i ∈ List.finRange 2, PinLow bits i d) ∨
    ∃ i ∈ List.finRange 6, DeepSmall bits i d

omit [IsCharP F 2] [DecidableEq F] in
theorem interNZ (bits : Nat → F) (reg : RegularBasis bits) (x : F) (n : Nat)
    (pos : 0 < n) (ok : ¬Below bits 11 (x^n)) (k : Nat) :
    interleaved bits n x k ≠ 0 := by
  have nz : x ≠ 0 := by
    intro e
    have zero : x^n = 0 := by
      cases n with
      | zero => omega
      | succ n => rw [Semiring.pow_succ,e]; grind
    apply ok
    rw [zero]
    exact highZero bits 0 (m:=0) rfl 11 (by decide)
  exact productNZ (novelNZ bits reg _ ok 12 (by decide) _) (powerNZ nz _)

theorem outerHit (bits : Nat → F) (reg : RegularBasis bits) (d : Draws F)
    (outside : ¬OuterException bits d) (g : Z F → F)
    (caseG : PinCase bits d g ∨ DeepCase bits d g) (b : DataBlock) (j : PairIndex) :
    g (testPair d b j) ≠ 0 := by
  rcases caseG with ⟨i,a,u,nz,hu,eq⟩|⟨i,a,c,u,nz,hu,eq⟩
  · have good : ¬PinLow bits i d := fun h => outside (.inl ⟨i,List.mem_finRange _,h⟩)
    rw [eq,hu b j]
    have response := probePin bits d (d.pins i) b j
    unfold pinWeights at response
    simp only [wide,response]
    have ne := productNZ nz (productNZ
      (interNZ bits reg (d.pins i) 16 (by decide) (fun e => good (.inl e)) (2*pairSlot b j))
      (show gate (d.fold 0) (d.pins i) ≠ 0 from fun e => good (.inr e)))
    grind
  · have good : ¬DeepSmall bits i d := fun h => outside (.inr ⟨i,List.mem_finRange _,h⟩)
    have ne := productNZ (interNZ bits reg (d.samples₁ 0 i) 8 (by decide) good (pairSlot b j)) nz
    have first := probeDeep bits d i 0 (by decide) b j
    simp only [Nat.add_zero,ite_true] at first
    rw [eq,hu b j,first,probeDeep bits d i 1 (by decide)]
    grind

omit [DecidableEq F] in
theorem outerMass (bits : Nat → F) (e : Experiment F) :
    2^128 * count e.draws (OuterException bits) ≤ 16386 * e.draws.length := by
  have pins := unionScaled (List.finRange 2) e.draws (PinLow bits) (2^128)
    (2049 * e.draws.length) (by
      intro i _
      have a := lowMass bits e (.pin i) (fun x => x^16) powInj 11
      have t := guessCost (BatchLine.foldGuess i) e
      have sub := eitherCount e.draws (fun d => Below bits 11 ((read d (.pin i))^16))
        (matchesGuess (BatchLine.foldGuess i)) (PinLow bits i) (by
          intro d h; exact Or.imp_right (forcedFold d i) h)
      omega)
  have deep := unionScaled (List.finRange 6) e.draws (DeepSmall bits) (2^128)
    (2048 * e.draws.length) (by
      intro i _
      exact lowMass bits e (.sampleFirst 0 i) (fun x => x^8) (by
        intro x y eq; apply powInj
        rw [show 16 = 8+8 by decide, Semiring.pow_add,Semiring.pow_add,eq]) 11)
  have sub := eitherCount e.draws (fun d => ∃ i ∈ List.finRange 2, PinLow bits i d)
    (fun d => ∃ i ∈ List.finRange 6, DeepSmall bits i d) (OuterException bits) (fun _ h => h)
  rw [List.length_finRange] at pins deep
  omega

def OuterMajority (bits : Nat → F) (d : Draws F) :=
  Interior d ∧ ∃ g, Lin g ∧ (PinCase bits d g ∨ DeepCase bits d g) ∧
    (spreadBlocks d g).length < 248

theorem majorityMass (bits : Nat → F) (reg : RegularBasis bits) (e : Experiment F) :
    2^128 * count e.draws (OuterMajority bits) ≤ 16386 * e.draws.length := by
  apply Nat.le_trans _ (outerMass bits e)
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro d ⟨h,g,lin,c,few⟩
  apply Classical.byContradiction
  intro out
  rw [(pairSpread d h g lin (outerHit bits reg d out g c)).1] at few
  omega

#print axioms majorityMass

end Layer.Direct.Witness
