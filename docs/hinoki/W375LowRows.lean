/- After W375PadSolver. A first query in the low seven-dimensional
   subspace reads only pads. The first eight final message blocks also
   use only pads, for every draw of the fold challenges. -/
import W375PadSolver
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def Below (bits : Nat → F) (m : Nat) (x : F) := subspace (norms bits m) x = 0

abbrev Low (bits : Nat → F) := Below bits 7

omit [DecidableEq F] [IsCharP F 2] in
theorem highZero (bits : Nat → F) (x : F) {m : Nat} (h : Below bits m x) (n : Nat) (hn : m ≤ n) :
    subspace (norms bits n) x = 0 := by
  induction n with
  | zero => have : m = 0 := (by omega); subst m; exact h
  | succ n ih =>
    by_cases he : n+1 = m
    · rw [he]; exact h
    specialize ih (by omega)
    simp only [norms,subspace,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih]; grind

omit [DecidableEq F] [IsCharP F 2] in
theorem truncate (bits : Nat → F) (x : F) {m : Nat} (h : Below bits m x) (n j : Nat)
    (lo : 2^m ≤ j) (hi : j < 2^n) : novel bits x n j = 0 := by
  induction n with
  | zero => have := Nat.two_pow_pos m; simp at hi; omega
  | succ n ih =>
    by_cases a : j < 2^n
    · simp only [novel,Nat.testBit_lt_two_pow a,Bool.false_eq_true,ite_false,ih a]
    have hn : m ≤ n := by
      apply Nat.le_of_not_lt; intro ne
      have e := Nat.pow_le_pow_right (by decide : 0 < 2) ne
      omega
    have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt a) hi
    simp only [novel,b,ite_true,highZero bits x h n hn]; grind

def PadOnly (q : Q F) := ∀ z w : Z F, (∀ i, z (.inl i) = w (.inl i)) →
    dot z q.row = dot w q.row

omit [DecidableEq F] [IsCharP F 2] in
private theorem inputEq (z w : Z F) (e : ∀ i, z (.inl i) = w (.inl i))
    (k : Nat) (lt : k < 2048) : dot z (input k) = dot w (input k) := by
  simp only [input,loc,dite_eq_left (show k/256%256 < 8 by omega),dot,e]

attribute [local irreducible] leaf msg

omit [IsCharP F 2] in
theorem firstLow (bits : Nat → F) (d : Draws F) (b : Vec F)
    (i : Fin 31) (h : Low bits (bits (d.first i).val)) (j : Fin 16) :
    PadOnly ((wide bits d b).first i j) := by
  intro z w e
  let m := lane (input (F:=F)) 16 j.val
  let a := novel bits (bits (d.first i).val) 12
  have aux (n : Nat) (hn : n ≤ 2^12) :
      dot z (gather m a n) = dot w (gather m a n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [gatherSucc,gatherSucc,ih (by omega)]
      by_cases lo : 128 ≤ n
      · have eq : a n = 0 := truncate bits _ h _ _ lo hn
        rw [eq]; grind
      · have eq : dot z (m n) = dot w (m n) := inputEq z w e (16*n+j.val) (by omega)
        rw [eq]
  simp only [wide,leaf]; exact aux _ (Nat.le_refl _)

omit [DecidableEq F] [IsCharP F 2] in
theorem foldEq (z w : Z F) (e : ∀ i, z (.inl i) = w (.inl i))
    (xs : List F) (k : Nat) (lt : (k+1)*2^xs.length ≤ 2048) :
    dot z (xs.foldl foldWords input k) = dot w (xs.foldl foldWords input k) := by
  rw [← List.reverse_reverse xs] at lt ⊢
  generalize xs.reverse = ys at lt ⊢
  induction ys generalizing k with
  | nil => simp at lt; exact inputEq z w e k (by omega)
  | cons x xs ih =>
    rw [List.reverse_cons] at lt ⊢
    simp only [List.length_append,List.length_singleton,Nat.pow_succ,← Nat.mul_assoc] at lt
    have h : (2*k+1+1)*2^xs.reverse.length ≤ 2048 := by
      rw [show 2*k+1+1 = 2*(k+1) by omega,Nat.mul_assoc]
      rw [Nat.mul_comm 2]; exact lt
    have l := Nat.le_trans (Nat.mul_le_mul_right (2^xs.reverse.length) (Nat.le_succ (2*k+1))) h
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,foldWords,appendDot,scaleDot,
      ih _ h,ih _ l]

omit [IsCharP F 2] in
theorem firstBlocks (bits : Nat → F) (d : Draws F) (b : Vec F) (i : Block) (hi : i.val < 8) :
    PadOnly ((wide bits d b).message i) := by
  intro z w e
  simp only [wide,msg]
  apply foldEq z w e
  simp only [folds,List.length_take,List.length_ofFn,show min 8 8 = (8:Nat) by decide]; omega

omit [DecidableEq F] [IsCharP F 2] in
theorem padCoverage (p : Public Data F) (qs : List (Q F)) (h : ∀ q ∈ qs, PadOnly q) :
    CoversRows qs (matrix p) := by
  intro z
  exact ⟨fun i => z (.inl i),fun q hq =>
    h q hq (mix p.mixer (fun _ => 0) (fun i => z (.inl i))) z (fun _ => rfl)⟩

omit [DecidableEq F] [IsCharP F 2] in
theorem padRobust (G : Group F) (v : Scales F) (hv : G.inside v)
    (h : ∀ q ∈ G.qs, PadOnly q) : G.robust := by
  exact ⟨⟨v,hv,padCoverage _ _ h⟩,fun _ => .inl fun _ _ _ _ _ _ => padCoverage _ _ h⟩

#print axioms firstLow
#print axioms firstBlocks
#print axioms padRobust
end Layer.Direct.Witness
