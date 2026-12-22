/- Joint cost of a fixed set of data addresses and allowed columns under the two Rust sampling laws. -/
import W375LaterMasks
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- The next raw word has at least 1793 eligible choices. Rounding the
-- maximum word multiplicity up still gives a denominator of 1792.
omit [IsCharP F 2] [DecidableEq F] in
theorem maskLands (s : Sampling F) (bs : List Pad) (cap : bs.length ≤ 1264)
    (js : List Data) (ord : Ordered js) :
    1792^js.length * count s.raw (lands bs js) ≤ bs.length^js.length * s.raw.length := by
  rw [← List.reverse_reverse js] at ord ⊢
  generalize js.reverse = l at ord ⊢
  induction l with
  | nil =>
    rw [List.reverse_nil,List.length_nil,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    exact List.length_filter_le _ _
  | cons j l ih =>
    rw [List.reverse_cons] at ord ⊢
    obtain ⟨pr,_,before⟩ := List.pairwise_append.mp ord
    have stable (r : Raw) (hr : lands bs l.reverse r) (x : UInt64) :
        lands bs l.reverse (putWord r j x) := by
      intro k hk
      rw [anchorEarlier r j k x (before k hk j (by simp))]
      exact hr k hk
    let a : Trial (lands bs l.reverse) :=
      ⟨fun _ => j,fun _ => bs,fun _ => cap,fun r hr x => ⟨stable r hr x,rfl,rfl⟩⟩
    have b := wordBound s a bs.length (fun _ => Nat.le_refl _)
    have step : 1792 * count s.raw (lands bs (l.reverse ++ [j])) ≤
        bs.length * count s.raw (lands bs l.reverse) := by
      have sub := monotoneCount s.raw (lands bs (l.reverse ++ [j])) (collision a)
        (fun r h => ⟨fun k hk => h k (List.mem_append_left _ hk),h j (by simp)⟩)
      apply Nat.le_trans (Nat.mul_le_mul_left _ sub)
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (2:Nat)^64)
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ b)
      rw [show 1792 * (count s.raw (lands bs l.reverse) * (bs.length * RandomMixer.limit)) =
        bs.length * count s.raw (lands bs l.reverse) * (1792 * RandomMixer.limit) by ac_rfl]
      exact Nat.mul_le_mul_left _ (by unfold RandomMixer.limit; decide)
    rw [List.length_append,List.length_singleton,Nat.pow_succ,Nat.pow_succ bs.length,
      Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_left_comm,Nat.mul_right_comm _ bs.length,Nat.mul_comm _ bs.length]
    exact Nat.mul_le_mul_left _ (ih pr)

omit [DecidableEq F] in
theorem stopsCost (p : Public Data F) (s : Accepted F) (e : Experiment F)
    (bs : List Pad) (nd : bs.Nodup) (f : Z F → F) (lin : Lin f) :
    (2^128-1)^(bs.length-1) * count s.values (Stops p bs f) ≤ bs.length * s.values.length := by
  apply unionScaled bs s.values
    (fun i v => (∀ j ∈ bs, j ≠ i → Loaded p f j) ∧ Vanishes p v f i)
  intro i hi
  by_cases load : ∀ j ∈ bs, j ≠ i → Loaded p f j
  · have b := scalePower p f lin e.field s (bs.erase i) (nd.erase i) (by
      intro j hj
      exact load j (List.mem_of_mem_erase hj) (by intro eq; subst j; exact nd.not_mem_erase hj))
    rw [e.size,List.length_erase_of_mem hi] at b
    apply Nat.le_trans _ b
    apply Nat.mul_le_mul_left
    apply monotoneCount
    exact fun v h j hj => h.2 j (by intro eq; subst j; exact nd.not_mem_erase hj)
  · unfold count
    rw [List.filter_eq_nil_iff.mpr (by
      intro v _; simp only [decide_eq_true_eq]; exact fun h => load h.1)]
    simp

#print axioms maskLands
#print axioms stopsCost

end Layer.Direct.Witness
