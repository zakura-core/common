/- Probe the concrete interleaved binding evaluation and paired round-zero DEEP openings. -/
import W375PairSpread
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] novel

omit [DecidableEq F] [IsCharP F 2] in
theorem gatherPair (d : Draws F) (b : DataBlock) (j : PairIndex) (w : Vec F)
    (n : Nat) (hn : n ≤ 32768) :
    dot (testPair d b j) (gather input w (2*n)) =
      if pairSlot b j < n then w (2*pairSlot b j)*d.fold 0 +
        w (2*pairSlot b j+1)*(1+d.fold 0) else 0 := by
  induction n with
  | zero => simp [gather,dot]
  | succ n ih =>
    rw [Nat.mul_succ,gatherSucc,gatherSucc,ih (by omega),
      (testInput d b j n (by omega)).1,(testInput d b j n (by omega)).2]
    by_cases e : n = pairSlot b j
    · subst n; simp only [Nat.lt_irrefl,ite_false,Nat.lt_succ_self,ite_true]; grind
    · rw [ite_eq_right e,ite_eq_right e]
      split <;> split <;> first | omega | grind

omit [DecidableEq F] [IsCharP F 2] in
theorem gatherHalf (d : Draws F) (b : DataBlock) (j : PairIndex) (w : Vec F)
    (s : Nat) (hs : s < 2) (n : Nat) (hn : n ≤ 32768) :
    dot (testPair d b j) (gather (lane input 2 s) w n) =
      if pairSlot b j < n then w (pairSlot b j)*(if s = 0 then d.fold 0 else 1+d.fold 0)
      else 0 := by
  induction n with
  | zero => simp [gather,dot]
  | succ n ih =>
    have hit : dot (testPair d b j) (lane input 2 s n) =
        if n = pairSlot b j then (if s = 0 then d.fold 0 else 1+d.fold 0) else 0 := by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
      · exact (testInput d b j n (by omega)).1
      · exact (testInput d b j n (by omega)).2
    rw [gatherSucc,ih (by omega),hit]
    by_cases e : n = pairSlot b j
    · subst n; simp only [Nat.lt_irrefl,ite_false,Nat.lt_succ_self,ite_true]; grind
    · rw [ite_eq_right e]; grind

omit [DecidableEq F] [IsCharP F 2] in
theorem slotBound (b : DataBlock) (j : PairIndex) : pairSlot b j < 32768 := by
  unfold pairSlot; omega

omit [DecidableEq F] [IsCharP F 2] in
theorem probePin (bits : Nat → F) (d : Draws F) (p : F) (b : DataBlock) (j : PairIndex) :
    dot (testPair d b j) (gather input (pinWeights bits p) 65536) =
      pinWeights bits p (2*pairSlot b j) * gate (d.fold 0) p := by
  rw [gatherPair d b j _ 32768 (by decide),ite_eq_left (slotBound b j),pinOdd]
  unfold gate; grind

omit [DecidableEq F] [IsCharP F 2] in
theorem probeDeep (bits : Nat → F) (d : Draws F) (i : Fin 6) (s : Nat) (hs : s < 2)
    (b : DataBlock) (j : PairIndex) :
    dot (testPair d b j) (deepRow bits d 0 (2*i.val+s)) =
      interleaved bits 8 (d.samples₁ 0 i) (pairSlot b j) *
        (if s = 0 then d.fold 0 else 1+d.fold 0) := by
  have e : sample d 0 ((2*i.val+s)/2) = d.samples₁ 0 i := by
    simp only [sample,show 0 < 4 by decide,dite_true]
    congr 1; apply Fin.ext; simp only; omega
  unfold deepRow
  rw [e,show (2*i.val+s)%2 = s by omega]
  change dot _ (gather (lane input 2 s) (interleaved bits 8 (d.samples₁ 0 i)) 32768) = _
  rw [gatherHalf d b j _ s hs _ (by decide),ite_eq_left (slotBound b j)]

#print axioms probePin
#print axioms probeDeep

end Layer.Direct.Witness
