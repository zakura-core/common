/- After W375FirstFold. Compare a binding evaluation with the
   sixteen lanes of a first query at the same outer point. All rows
   here are evaluated at the zero reference target multiplier. -/
import W375FirstFold
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
attribute [local irreducible] novel

-- Regroup an interleaved sum by lane, preserving the original order
-- within each lane. Use a recursive sum over a partial last block.
def total (f : Nat → F) : Nat → F
  | 0 => 0
  | n+1 => total f n + f n

omit [IsCharP F 2] [DecidableEq F] in
theorem totalStep (f : Nat → F) (n k : Nat) :
    total f (n+k) = total f n + total (fun j => f (n+j)) k := by
  induction k with
  | zero => simp only [Nat.add_zero,total]; grind
  | succ k ih => rw [Nat.add_succ,total,ih]; simp only [total]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem regroup (f : Nat → F) (s n : Nat) :
    total f (s*n) = total (fun j => total (fun i => f (s*i+j)) n) s := by
  have add (a b : Nat → F) (k : Nat) :
      total (fun j => a j+b j) k = total a k + total b k := by
    induction k with
    | zero => simp only [total]; grind
    | succ k ih => simp only [total,ih]; grind
  induction n with
  | zero =>
    rw [Nat.mul_zero,total]
    suffices h : ∀ k, total (fun _ => (0:F)) k = 0 from (h s).symm
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [total,ih]; grind
  | succ n ih =>
    rw [Nat.mul_succ,totalStep,ih]
    simp only [total,add]

omit [IsCharP F 2] [DecidableEq F] in
theorem gatherTotal (z : Z F) (m : Words F) (w : Vec F) (n : Nat) :
    dot z (gather m w n) = total (fun i => w i * dot z (m i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gatherSucc,ih,total]

def halfPin (bits : Nat → F) (p : F) (z : Z F) (b n : Nat) :=
  dot z (gather (lane input 2 b) (fun i => pinWeights bits p (2*i)) n)

omit [IsCharP F 2] [DecidableEq F] in
theorem leafHalf (bits : Nat → F) (p : F) (z : Z F) (b n : Nat) (hb : b < 2)
    (h : ∀ k < 16, Van z (lane input 16 k) n (novel bits (p^16) 12)) :
    halfPin bits p z b (8*n) = 0 := by
  rw [halfPin,gatherTotal,regroup]
  have col (j : Nat) (hj : j < 8) :
      total (fun i => pinWeights bits p (2*(8*i+j)) *
        dot z (lane input 2 b (8*i+j))) n = 0 := by
    have v := h (2*j+b) (by omega)
    unfold Van at v
    rw [gatherTotal] at v
    have eq (l : Nat) : total (fun i => pinWeights bits p (2*(8*i+j)) *
        dot z (lane input 2 b (8*i+j))) l =
        p^(2*j) * total (fun i => novel bits (p^16) 12 i *
          dot z (lane input 16 (2*j+b) i)) l := by
      induction l with
      | zero => simp only [total]; grind
      | succ i ih =>
        simp only [total,ih]
        simp only [pinWeights,interleaved,lane,show 2*(8*i+j)/16 = i by omega,
          show 2*(8*i+j)%16 = 2*j by omega,show 2*(8*i+j)+b = 16*i+(2*j+b) by omega]
        grind
    rw [eq,v]; grind
  suffices aux : ∀ k ≤ 8, total (fun j => total (fun i => pinWeights bits p (2*(8*i+j)) *
      dot z (lane input 2 b (8*i+j))) n) k = 0 from aux 8 (by decide)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [total,ih (by omega),col k (by omega)]; grind
omit [IsCharP F 2] [DecidableEq F] in
theorem deltaHalves (bits : Nat → F) (p : F) (z : Z F) (n : Nat) :
    delta bits p z n = halfPin bits p z 0 n + halfPin bits p z 1 n := by
  unfold delta halfPin
  induction n with
  | zero => simp only [gather,List.range_zero,List.flatMap_nil,dot]; grind
  | succ n ih =>
    simp only [gatherSucc,ih,appendDot,lane,Nat.add_zero]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem pinHalves (bits : Nat → F) (p : F) (z : Z F) (n : Nat) :
    dot z (gather input (pinWeights bits p) (2*n)) =
      halfPin bits p z 0 n + p * halfPin bits p z 1 n := by
  unfold halfPin
  induction n with
  | zero => simp only [Nat.mul_zero,gather,List.range_zero,List.flatMap_nil,dot]; grind
  | succ n ih =>
    rw [Nat.mul_succ,gatherSucc,gatherSucc z input (2*n),ih,pinOdd]
    simp only [gatherSucc,lane,Nat.add_zero]; grind

def firstConst (bits : Nat → F) (d : Draws F) (n : Nat) :=
  rows constant ((cellsAt input (weights bits d (fun _ => 0) 0) n).map (atPoint 0))

omit [IsCharP F 2] [DecidableEq F] in
theorem splitConst (bits : Nat → F) (d : Draws F) (z : Z F) (n : Nat) :
    dot z (firstConst bits d n) =
      d.pinBatch 0 * halfPin bits (d.pins 0) z 0 n +
      d.pinBatch 1 * halfPin bits (d.pins 1) z 0 n := by
  unfold firstConst halfPin
  induction n with
  | zero => simp only [rows,cellsAt,List.range_zero,List.map_nil,List.flatMap_nil,gather,dot]; grind
  | succ n ih =>
    simp only [rows,cellsAt] at ih ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,List.flatMap_append,
      List.flatMap_singleton,appendDot,ih,constant,atPoint,scaleDot,Line.eval,firstWeight]
    simp only [gatherSucc,lane,Nat.add_zero]; grind

def Coincides (bits : Nat → F) (d : Draws F) :=
  ∃ i j, (d.pins i)^16 = bits (d.first j).val

def oddValue (bits : Nat → F) (d : Draws F) (z : Z F) (i : Fin 2) :=
  halfPin bits (d.pins i) z 1 (half 0)

omit [IsCharP F 2] [DecidableEq F] in
theorem oddZero (bits : Nat → F) (d : Draws F) (z : Z F)
    (h : ZeroBatches z bits d) (i : Fin 2) (j : Fin 31) (same : (d.pins i)^16 = bits (d.first j).val) :
    oddValue bits d z i = 0 := by
  unfold oddValue
  rw [show half 0 = 8*4096 by decide]
  apply leafHalf _ _ _ _ _ (by decide)
  rw [same]; exact h.leaves j

-- On the common kernel of the pin rows, each pin contributes
-- just one scalar to the two answers in round zero.
omit [DecidableEq F] in
theorem roundZero (bits : Nat → F) (d : Draws F) (z : Z F) (h : ZeroBatches z bits d) :
    let a := fun i => d.pinBatch i * d.pins i
    let b := fun i => d.pinBatch i * (1+d.pins i) * (1+d.pins i)
    let y := oddValue bits d z
    dot z (coeff bits d 0 false) = a 0 * y 0 + a 1 * y 1 ∧
    dot z (coeff bits d 0 true) = b 0 * y 0 + b 1 * y 1 := by
  have even (i : Fin 2) : halfPin bits (d.pins i) z 0 (half 0) =
      d.pins i * halfPin bits (d.pins i) z 1 (half 0) := by
    have p : dot z (gather input (pinWeights bits (d.pins i)) (2*half 0)) = 0 := by
      rw [show 2*half 0 = 65536 by decide]; exact h.pins i
    rw [pinHalves] at p
    grind
  constructor
  · change dot z (firstConst bits d (half 0)) = _
    rw [splitConst,even,even]
    unfold oddValue; grind
  · change dot z (firstQuad bits d (half 0)) = _
    rw [splitQuad,deltaHalves,deltaHalves,even,even]
    unfold oddValue; grind

theorem noRank (bits : Nat → F) (d : Draws F) (hit : Coincides bits d) :
    ¬independentAt bits d := by
  intro rank
  obtain ⟨i,j,eq⟩ := hit
  have get (a b : F) : ∃ z, oddValue bits d z i = 0 ∧
      dot z (coeff bits d 0 false) = a ∧ dot z (coeff bits d 0 true) = b ∧
      ZeroBatches z bits d := by
    obtain ⟨z,f,m⟩ := rank (fun k => if k.val = 0 then a else b)
    have h := silentBatches bits d z f
    have e (k : Slot) : dot z (coeff bits d (roundOf k).val (isQuad k)) =
        if k.val = 0 then a else b := m k
    refine ⟨z,oddZero bits d z h i j eq,?_,?_,h⟩
    · simpa only [show roundOf 0 = 0 from rfl,show isQuad 0 = false from rfl,
        Fin.val_zero,ite_true] using e 0
    · simpa only [show roundOf 1 = 0 from rfl,show isQuad 1 = true from rfl,
        Fin.val_zero,Fin.val_one,Nat.one_ne_zero,ite_false] using e 1
  obtain ⟨u,hu,ua,ub,fu⟩ := get 1 0
  obtain ⟨v,hv,va,vb,fv⟩ := get 0 1
  obtain ⟨a,b⟩ := roundZero bits d u fu
  obtain ⟨c,e⟩ := roundZero bits d v fv
  rw [ua] at a
  rw [ub] at b
  rw [va] at c
  rw [vb] at e
  have casesI : i = 0 ∨ i = 1 := by omega
  rcases casesI with rfl|rfl <;> grind

theorem noReference (bits : Nat → F) (d : Draws F) (hit : Coincides bits d) :
    ¬possible bits d := by
  rintro ⟨u,h⟩
  exact noRank bits (along d u 0) hit h

#print axioms noReference
end Layer.BatchLine
