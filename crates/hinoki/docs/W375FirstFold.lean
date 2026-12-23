/- After W375Independence. The first stopping condition is stronger
   than vanishing on the fixed disclosures. Count the draws where it
   could admit a nonzero first quadratic response. -/
import W375Independence
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1100000
attribute [local irreducible] novel

def pinWeights (bits : Nat → F) (p : F) := interleaved bits 16 p

omit [IsCharP F 2] [DecidableEq F] in
theorem pinOdd (bits : Nat → F) (p : F) (i : Nat) :
    pinWeights bits p (2*i+1) = pinWeights bits p (2*i) * p := by
  have a : (2*i+1)/16 = 2*i/16 := by omega
  have b : (2*i+1)%16 = 2*i%16+1 := by omega
  unfold pinWeights interleaved
  rw [a,b,Semiring.pow_succ]
  grind

def delta (bits : Nat → F) (p : F) (z : Z F) (n : Nat) :=
  dot z (gather (fun i => input (2*i) ++ input (2*i+1))
    (fun i => pinWeights bits p (2*i)) n)

def gate (x p : F) := x + (1+x)*p

-- Split the original evaluation into a folded evaluation and a
-- weighted sum of differences. No nonzero challenge is assumed.
omit [DecidableEq F] in
theorem splitPin (bits : Nat → F) (p x : F) (z : Z F) (n : Nat) :
    dot z (gather input (pinWeights bits p) (2*n)) =
      (1+p)*dot z (gather (foldWords input x) (fun i => pinWeights bits p (2*i)) n)
      + gate x p * delta bits p z n := by
  unfold delta gate
  induction n with
  | zero => simp only [Nat.mul_zero,gather,List.range_zero,List.flatMap_nil,dot]; grind
  | succ n ih =>
    rw [Nat.mul_succ,gatherSucc,gatherSucc z input (2*n),ih,
      gatherSucc z (foldWords input x),gatherSucc z (fun i => input (2*i) ++ input (2*i+1)),
      pinOdd]
    simp only [foldWords,scaleDot,appendDot]
    grind

def firstQuad (bits : Nat → F) (d : Draws F) (n : Nat) :=
  rows quadratic ((cellsAt input (weights bits d (fun _ => 0) 0) n).map (atPoint 0))

omit [IsCharP F 2] [DecidableEq F] in
theorem firstWeight (bits : Nat → F) (d : Draws F) (i : Nat) :
    (weights bits d (fun _ => 0) 0 i).base =
      d.pinBatch 0 * pinWeights bits (d.pins 0) i +
      d.pinBatch 1 * pinWeights bits (d.pins 1) i := by
  simp only [weights,show List.finRange 2 = [0,1] from rfl,W375Projection.sum,pinWeights]
  grind

omit [IsCharP F 2] [DecidableEq F] in
theorem splitQuad (bits : Nat → F) (d : Draws F) (z : Z F) (n : Nat) :
    dot z (firstQuad bits d n) =
      d.pinBatch 0 * (1+d.pins 0) * delta bits (d.pins 0) z n +
      d.pinBatch 1 * (1+d.pins 1) * delta bits (d.pins 1) z n := by
  unfold firstQuad delta
  induction n with
  | zero => simp only [rows,cellsAt,List.range_zero,List.map_nil,List.flatMap_nil,gather,dot]; grind
  | succ n ih =>
    simp only [rows,cellsAt] at ih ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,List.flatMap_append,
      List.flatMap_singleton,appendDot,ih,quadratic,atPoint,scaleDot,Line.eval,firstWeight,pinOdd]
    rw [gatherSucc,gatherSucc z _ n (fun i => pinWeights bits (d.pins 1) (2*i))]
    rw [appendDot]
    grind
theorem deltaZero (bits : Nat → F) (d : Draws F) (z : Z F)
    (h : Stops bits d 0 z) (i : Fin 2) (nz : gate (d.fold 0) (d.pins i) ≠ 0) :
    delta bits (d.pins i) z (half 0) = 0 := by
  have pin : dot z (gather input (pinWeights bits (d.pins i)) (2*half 0)) = 0 := by
    rw [show 2*half 0 = 65536 by decide]
    have mem : (scheduleAt bits d).pins i ∈ fixed (scheduleAt bits d) := by
      simp only [fixed,List.mem_append,List.mem_ofFn]
      exact .inl (.inl (.inl (.inl (.inl (.inl ⟨i,rfl⟩)))))
    have hp := h.1 _ mem
    simp only [scheduleAt,wide] at hp
    unfold pinWeights; exact hp
  have fold : ∀ j < half 0, dot z (foldWords input (d.fold 0) j) = 0 := by
    have e := h.2
    rw [show msg d (0+1) = foldWords (msg d 0) (d.fold 0) from msgNext d 0] at e
    exact e
  rw [splitPin bits _ (d.fold 0),vanishGather _ _ _ _ fold] at pin
  have := Field.inv_mul_cancel nz
  grind

theorem firstNecessary (bits : Nat → F) (d : Draws F) (z : Z F)
    (h : Stops bits d 0 z) (nz : dot z (coeff bits d 0 true) ≠ 0) :
    gate (d.fold 0) (d.pins 0) = 0 ∨ gate (d.fold 0) (d.pins 1) = 0 := by
  apply Classical.byContradiction
  intro no
  apply nz
  change dot z (firstQuad bits d (half 0)) = 0
  rw [splitQuad,deltaZero bits d z h 0 (fun e => no (.inl e)),
    deltaZero bits d z h 1 (fun e => no (.inr e))]
  grind

#print axioms firstNecessary
end Layer.BatchLine
