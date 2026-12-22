/- After W375FixedWitness. Count input words before folding. The pad
   prefix has 2048 words, regardless of the stride or fold round. -/
import W375FixedWitness
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

omit [DecidableEq F] [IsCharP F 2] in
theorem prefixGather (d : Draws F) (r s j n k : Nat) (w : Vec F) (hj : j < s)
    (fits : s*k*2^r ≤ 2048) (tail : ∀ i, k ≤ i → i < n → w i = 0) :
    PadOnly ⟨gather (lane (msg d r) s j) w n,0⟩ := by
  intro z y e
  simp only
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gatherSucc,gatherSucc,ih (fun i hi h => tail i hi (by omega))]
    by_cases h : k ≤ n
    · rw [tail n h (by omega)]; grind
    have le : s*n+j+1 ≤ s*k := by
      have a := Nat.mul_le_mul_left s (show n+1 ≤ k by omega)
      rw [Nat.mul_succ] at a; omega
    have eq : dot z (lane (msg d r) s j n) = dot y (lane (msg d r) s j n) := by
      apply foldEq z y e
      exact Nat.le_trans (Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide)
        (List.length_take_le _ _))) fits
    rw [eq]

omit [DecidableEq F] [IsCharP F 2] in
theorem interPrefix (bits : Nat → F) (d : Draws F) (x : F) (s j l : Nat)
    (h : Below bits 7 (x^l)) (hj : j < s) (hl : 0 < l) (size : s*l = 16) :
    PadOnly ⟨gather (lane (msg d 0) s j) (interleaved bits l x) (l*4096),0⟩ := by
  apply prefixGather d 0 s j _ (l*128) _ hj (by rw [← Nat.mul_assoc,size]; decide)
  intro i lo hi
  have a : 128 ≤ i/l := (Nat.le_div_iff_mul_le hl).mpr (by rw [Nat.mul_comm]; exact lo)
  have b : i/l < 2^12 := (Nat.div_lt_iff_lt_mul hl).mpr (by rw [Nat.mul_comm]; exact hi)
  rw [interleaved,truncate bits _ h _ _ a b]; grind

def DeepLow (bits : Nat → F) (r : Nat) (x : F) :=
  if r = 0 then Below bits 7 (x^8) else Below bits (10-r) x

omit [DecidableEq F] [IsCharP F 2] in
theorem deepPrefix (bits : Nat → F) (d : Draws F) (r j : Nat) (hr : r < 8)
    (h : DeepLow bits r (sample d r (j/2))) : PadOnly ⟨deepRow bits d r j,0⟩ := by
  unfold deepRow deep DeepLow at *
  by_cases hz : r = 0
  · subst r; simp only [ite_true] at h ⊢
    exact interPrefix bits d _ 2 (j%2) 8 h (by omega) (by decide) (by decide)
  simp only [ite_eq_right hz] at h ⊢
  refine prefixGather d r 2 _ _ (2^(10-r)) _ (by omega) ?_ ?_
  · rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (show r ≤ 10 by omega)]; decide
  · exact fun i lo hi => truncate bits _ h _ _ lo hi

attribute [local irreducible] wide leaf

omit [IsCharP F 2] in
theorem pinPrefix (bits : Nat → F) (d : Draws F) (b : Vec F) (i : Fin 2)
    (h : Below bits 7 ((d.pins i)^16)) : PadOnly ((wide bits d b).pins i) := by
  have eq : lane (msg d 0) 1 0 = input := by funext j; simp [lane,msg]
  have a := interPrefix bits d (d.pins i) 1 0 16 h (by decide) (by decide) (by decide)
  rw [eq] at a; simp only [wide]; exact a

omit [IsCharP F 2] in
theorem switchPrefix (bits : Nat → F) (d : Draws F) (b : Vec F) (i : Fin 2)
    (h : Below bits 7 (d.switch i)) : PadOnly ((wide bits d b).switchPins i) := by
  have eq : lane (msg d 4) 1 0 = msg d 4 := by funext j; simp [lane]
  simp only [wide]; rw [← eq]
  exact prefixGather d 4 1 0 _ 128 _ (by decide) (by decide)
    (fun _ lo hi => truncate bits _ h 12 _ lo hi)

omit [IsCharP F 2] in
theorem lastPrefix (bits : Nat → F) (d : Draws F) (b : Vec F) (i : Fin 27) (j : Fin 15)
    (h : Below bits 3 (bits (d.last i).val)) : PadOnly ((wide bits d b).last i j) := by
  simp only [wide,leaf]
  exact prefixGather d 4 16 _ _ 8 _ (by unfold sent; split <;> omega) (by decide)
    (fun _ lo hi => truncate bits _ h 8 _ lo hi)

#print axioms deepPrefix
#print axioms pinPrefix
#print axioms switchPrefix
#print axioms lastPrefix

end Layer.Direct.Witness
