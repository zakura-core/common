/- After W375PatternShuffle. Separate two counted events from the
   outstanding sparse combinations. Do not classify the latter as
   permitted exceptions or assume a uniform distribution on placements. -/
import W375PatternShuffle
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Sparse (p : Public Data F) (qs : List (Q F)) (v : Scales F) :=
  ∃ f, InRows qs f ∧ (∃ j, coeffAt f j ≠ 0) ∧ (∃ i, Vanishes p v f i) ∧
    (live f dataSlots).length < 17820 ∧ ¬WideSupport p f 1252

def Counted (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  let qs := fixed (wide bits d (fun _ => 0))
  Compressed p qs 17820 r ∨ DenseEvent (base p r) qs 1251 v

theorem fixedOutside (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (r : Raw) (v : Scales F) (outside : ¬Counted p bits d r v)
    (small : ¬Sparse (base p r) (fixed (wide bits d (fun _ => 0))) v) (g : Claim Data F) :
    FixedReady (base p r) g v bits d := by
  apply fixedOriginal
  rintro ⟨f,hf,nz,miss⟩
  have thin : ¬WideSupport (base p r) f 1252 :=
    fun many => outside (.inr ⟨f,hf,many,miss⟩)
  have few : (live f dataSlots).length < 17820 :=
    Nat.lt_of_not_le fun le => outside (.inl ⟨f,hf,le,thin⟩)
  exact small ⟨f,hf,nz,miss,few,thin⟩

theorem unionAverage {A B : Type} (xs : List A) (ys : List B)
    (bad : A → Prop) (other : A → B → Prop) (k : Nat)
    (left : (k+k)*count xs bad ≤ xs.length)
    (right : ∀ x, (k+k)*count ys (other x) ≤ ys.length) :
    k * tally xs (fun x => count ys (fun y => bad x ∨ other x y)) ≤ xs.length * ys.length := by
  classical
  have aux (l : List A) :
      (k+k)*tally l (fun x => count ys (fun y => bad x ∨ other x y)) ≤
        (k+k)*count l bad * ys.length + l.length * ys.length := by
    induction l with
    | nil => simp [count,tally]
    | cons x l ih =>
      have b : count ys (fun y => bad x ∨ other x y) ≤
          (if bad x then ys.length else 0) + count ys (other x) := by
        by_cases h : bad x
        · rw [ite_eq_left h]; exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_add_right _ _)
        · simp [h]
      have t := Nat.mul_le_mul_left (k+k) b
      rw [Nat.mul_add] at t
      have a := right x
      simp only [tally,List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,
        Nat.succ_mul] at ih ⊢
      by_cases h : bad x
      · rw [ite_eq_left h] at t
        rw [show count (x::l) bad = count l bad + 1 by simp [count,h],
          Nat.mul_add,Nat.mul_one,Nat.add_mul ((k+k)*count l bad) (k+k) ys.length]; omega
      · rw [ite_eq_right h,Nat.mul_zero] at t
        rw [show count (x::l) bad = count l bad by simp [count,h]]; omega
  have b := aux xs
  have c := Nat.mul_le_mul_right ys.length left
  rw [Nat.add_mul k k (tally _ _)] at b
  omega

theorem countedDraw (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (d : Draws F) :
    2^243 * tally s.raw (fun r => count s.scales.values (Counted p bits d r)) ≤
      s.raw.length * s.scales.values.length := by
  let qs := fixed (wide bits d (fun _ => 0))
  refine unionAverage s.raw s.scales.values (Compressed p qs 17820)
    (fun r => DenseEvent (base p r) qs 1251) _ ?_ ?_
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2^243+2^243 ≤ (2:Nat)^246))
      (compressedFixed p s bits d)
  · intro r
    rw [show (2:Nat)^243 + 2^243 = 2^244 by decide]
    exact denseFixed (base p r) s.scales e bits d

noncomputable def countedTotal (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => tally s.raw fun r => count s.scales.values (Counted p bits d r)

theorem countedBudget (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) : 2^243 * countedTotal p bits s e ≤ samples s e := by
  have b := sumBound e.draws
    (fun d => tally s.raw fun r => count s.scales.values (Counted p bits d r))
    (fun _ => s.raw.length * s.scales.values.length) (2^243) 1 (by
      intro d _; rw [Nat.one_mul]; exact countedDraw p bits s e d)
  simp only [Nat.one_mul,tally,Schedule.sumConst] at b
  unfold samples; rw [Nat.mul_left_comm]
  exact b

#print axioms fixedOutside
#print axioms countedBudget

end Layer.Direct.Witness
