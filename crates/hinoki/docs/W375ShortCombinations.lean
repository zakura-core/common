/- After W375ShortShuffle and W375FixedSampling. For m selected rows,
   allow 11 bits per row index. Repeated indices remain in the count. -/
import W375ShortShuffle
import W375FixedSampling
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def stepCount (m : Nat) := m + m/8 + 3
def cutoff (m : Nat) := if m ≤ 16 then 4*36 else 4*(4*m+44)
def factorFor (m : Nat) := if m ≤ 16 then 64 else 4

private theorem byBlocks (m c k rate : Nat) (ratio : 2^rate*16^4 ≤ (15*c)^4)
    (slack : 256+11*m+11*(stepCount m+1)+4*m ≤ rate*k) :
    2^(256+11*m) * (2048^(stepCount m+1) * 16^m * 16^(4*k)) ≤ (15*c)^(4*k) := by
  have a : (2:Nat)^(rate*k) * 16^(4*k) ≤ (15*c)^(4*k) := by
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left ratio k
  apply Nat.le_trans _ a
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [show (2048:Nat) = 2^11 by rfl,show (16:Nat) = 2^4 by rfl,
    ← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem shortRatio (m : Nat) :
    2^(256 + 11*m) * (2048^(stepCount m+1) * 16^m * 16^cutoff m) ≤
      (15*factorFor m)^cutoff m := by
  by_cases h : m ≤ 16
  · simp only [cutoff,factorFor,ite_eq_left h]
    exact byBlocks m 64 36 23 (by decide) (by unfold stepCount; omega)
  · simp only [cutoff,factorFor,ite_eq_right h]
    exact byBlocks m 4 (4*m+44) 7 (by decide) (by unfold stepCount; omega)

def ShortEvent (p : Public Data F) (qs : List (Q F)) (r : Raw) (v : Scales F) :=
  let m := qs.length
  ShortCompression p qs (cutoff m) (stepCount m+1) r ∨ DenseEvent (base p r) qs (stepCount m) v

theorem shortCost (p : Public Data F) (qs : List (Q F)) (s : Sampling F) (e : Experiment F)
    (cap : qs.length ≤ 392) :
    2^(255+11*qs.length) * tally s.raw (fun r => count s.scales.values (ShortEvent p qs r)) ≤
      s.raw.length * s.scales.values.length := by
  let m := qs.length
  let n := stepCount m
  have cap' : n + 1 ≤ 448 := by unfold n stepCount m; omega
  have e2 : (2:Nat)^(255+11*m) + 2^(255+11*m) = 2^(256+11*m) := by
    rw [← Nat.two_mul,← Nat.pow_succ']; congr 1; omega
  refine unionAverage s.raw s.scales.values (ShortCompression p qs (cutoff m) (n+1))
    (fun r => DenseEvent (base p r) qs n) _ ?_ ?_
  · rw [e2]
    let c := 2048^(n+1) * 16^m * 16^cutoff m
    have pos : 0 < c := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc,Nat.mul_comm c]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (shortRatio m))
      (shortCount p qs s (cutoff m) (n+1) (factorFor m) cap' (by
        unfold factorFor
        split
        · unfold n stepCount; omega
        · omega))
  · intro r; rw [e2]
    apply scaleCost _ _ e _ _ _ (by omega)
    unfold n stepCount m; omega

theorem jointUnion {A B C : Type} (xs : List A) (ys : List B) (zs : List C)
    (event : A → B → C → Prop) (k n : Nat)
    (h : ∀ x ∈ xs, k * tally ys (fun y => count zs (event x y)) ≤ n) :
    k * tally ys (fun y => count zs (fun z => ∃ x ∈ xs, event x y z)) ≤ xs.length * n := by
  induction xs with
  | nil =>
    have zero (y : B) : count zs (fun z => ∃ x ∈ ([] : List A), event x y z) = 0 := by
      unfold count; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
    simp only [zero,tally,Schedule.sumConst,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.le_refl]
  | cons x xs ih =>
    have b := ih (fun j hj => h j (by simp [hj]))
    have aux (l : List B) :
        tally l (fun y => count zs (fun z => ∃ a ∈ x::xs, event a y z)) ≤
        tally l (fun y => count zs (event x y)) +
        tally l (fun y => count zs (fun z => ∃ a ∈ xs, event a y z)) := by
      induction l with
      | nil => simp [tally]
      | cons y l prev =>
        have a := eitherCount zs (event x y) (fun z => ∃ j ∈ xs, event j y z)
          (fun z => ∃ j ∈ x::xs, event j y z) (by
            rintro z ⟨j,hj,e⟩; rcases List.mem_cons.mp hj with rfl|m
            · exact .inl e
            · exact .inr ⟨j,m,e⟩)
        simp only [tally,List.map_cons,List.sum_cons] at prev ⊢
        omega
    apply Nat.le_trans (Nat.mul_le_mul_left k (aux ys))
    rw [Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add b (h x (by simp))

def ByLength (p : Public Data F) (qs : List (Q F)) (m : Nat) (r : Raw) (v : Scales F) :=
  ∃ ts ∈ tapes qs m, ShortEvent p ts r v

theorem lengthCost (p : Public Data F) (qs : List (Q F)) (s : Sampling F) (e : Experiment F)
    (m : Nat) (cap : m ≤ 392) (len : qs.length ≤ 2048) :
    2^255 * tally s.raw (fun r => count s.scales.values (ByLength p qs m r)) ≤
      s.raw.length * s.scales.values.length := by
  have h := jointUnion (tapes qs m) s.raw s.scales.values (ShortEvent p)
    (2^(255+11*m)) (s.raw.length * s.scales.values.length) (by
      intro ts ht
      have l := tapeLength _ _ _ ht
      have b := shortCost p ts s e (by omega)
      rw [l] at b; exact b)
  have pos : 0 < 2048^m := Nat.pow_pos (by decide)
  rw [tapeCount,Nat.pow_add,Nat.pow_mul,show (2:Nat)^11 = 2048 by rfl,
    Nat.mul_comm (2^255),Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len m))

#print axioms lengthCost

end Layer.Direct.Witness
