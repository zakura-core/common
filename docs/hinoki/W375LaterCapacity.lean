/- A scale-independent size test on the possible directions sharing a column set. -/
import W375LaterBudget
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 2400
attribute [local irreducible] dataSlots masks wide fixed

-- A candidate must hit every column in the set with at most one exception.
-- This test reads the placement, but no scales.
open scoped Classical in
noncomputable def candidates (ds : List (Z F → F)) (bs : List Pad) (r : Raw) :=
  (fitting ds bs).filter fun f => decide (lands bs (live f dataSlots) r ∧
    ∃ i ∈ bs, ∀ j ∈ bs, j ≠ i → (∃ k ∈ live f dataSlots, RandomMixer.anchor r k = j) ∧
      ∃ a b : Addr Data, a ∈ activeInputs f ∧ b ∈ activeInputs f ∧ a ≠ b ∧
        Sum.elim id (RandomMixer.anchor r) a = j ∧ Sum.elim id (RandomMixer.anchor r) b = j)

theorem candidateMem (p : Public Data F) (ds : List (Z F → F)) (bs : List Pad) (r : Raw)
    (f : Z F → F) (mem : f ∈ ds) (fit : Fits bs f) (hit : lands bs (live f dataSlots) r)
    (lin : Lin f) (v : Scales F) (valid : Valid v) (stop : Stops (base p r) bs f v) : f ∈ candidates ds bs r := by
  classical
  obtain ⟨i,hi,load,van⟩ := stop
  simp only [candidates,fitting,List.mem_filter,decide_eq_true_eq]
  refine ⟨⟨mem,fit⟩,hit,i,hi,?_⟩
  intro j hj ne
  refine ⟨?_,pairedColumn _ v valid f lin j (load j hj ne) (van j ne)⟩
  obtain ⟨k,e,nz⟩ := load j hj ne
  exact ⟨k,List.mem_filter.mpr ⟨dataMem _,bne_iff_ne.mpr nz⟩,e⟩

def capacity (m k : Nat) :=
  2^(244 + min 2048 (11*m+11)) * (k*m) ≤ (2^128-1)^(m-1)

def Excess (bits : Nat → F) (a : Alphabet F) (d : Draws F) (r : Raw) :=
  ∃ bs ∈ masks, ¬capacity bs.length (candidates (directions a bits d) bs r).length

def withinMask (p : Public Data F) (ds : List (Z F → F)) (r : Raw)
    (bs : List Pad) (v : Scales F) :=
  bs ∈ masks ∧ capacity bs.length (candidates ds bs r).length ∧
    ∃ f ∈ candidates ds bs r, Stops (base p r) bs f v

theorem withinCost (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (s : Accepted F) (e : Experiment F) (r : Raw) (bs : List Pad)
    (n : Nat) (room : bs ∈ masks → capacity bs.length
      (candidates (directions e.field bits d) bs r).length →
      n ≤ 244 + min 2048 (11*bs.length+11)) :
    2^n * count s.values (withinMask p (directions e.field bits d) r bs) ≤ s.values.length := by
  let ds := directions e.field bits d
  let fs := candidates ds bs r
  by_cases ok : bs ∈ masks ∧ capacity bs.length fs.length
  · have b := unionScaled fs s.values (Stops (base p r) bs)
      ((2^128-1)^(bs.length-1)) (bs.length*s.values.length) (by
        intro f hf
        have mem : f ∈ ds := (List.mem_filter.mp (List.mem_filter.mp hf).1).1
        exact stopsCost _ _ e _ (maskSpec bs ok.1).1 f (directionSpec _ _ _ f mem).1)
    have a := Nat.le_trans (Nat.mul_le_mul_right (fs.length*bs.length)
      (Nat.pow_le_pow_right (n:=2) (by decide) (room ok.1 ok.2))) ok.2
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=bs.length-1)
      (by decide : 0 < (2:Nat)^128-1))
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ h => h.2.2))) b))
    rw [← Nat.mul_assoc fs.length,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ a
  · unfold count
    rw [List.filter_eq_nil_iff.mpr (by
      intro v _; simp only [decide_eq_true_eq]; exact fun h => ok ⟨h.1,h.2.1⟩)]
    simp


def within (p : Public Data F) (ds : List (Z F → F)) (r : Raw) (v : Scales F) :=
  ∃ bs ∈ masks, withinMask p ds r bs v

theorem withinScales (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (s : Accepted F) (e : Experiment F) (r : Raw) :
    2^243 * count s.values (within p (directions e.field bits d) r) ≤ s.values.length := by
  let ev := withinMask p (directions e.field bits d) r
  let short := fun m v => m < 186 ∧ ∃ bs ∈ tapes (List.finRange 2048) m, ev bs v
  let long := fun (bs : List Pad) v => 186 ≤ bs.length ∧ ev bs v
  have small := unionScaled (List.range 186) s.values short (2^255) s.values.length (by
    intro m hm
    have h := List.mem_range.mp hm
    have b := unionScaled (tapes (List.finRange 2048) m) s.values ev
      (2^(11*m+255)) s.values.length (by
        intro bs mb
        have := tapeLength _ _ _ mb
        exact withinCost p bits d s e r bs _ (by intro _ _; omega))
    rw [tapeCount,List.length_finRange,show (2048:Nat)^m = 2^(11*m) by rw [Nat.pow_mul],
      Nat.pow_add,Nat.mul_assoc] at b
    apply Nat.le_trans _ (Nat.le_of_mul_le_mul_left b (Nat.two_pow_pos _))
    exact Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ h => h.2)))
  rw [List.length_range] at small
  have big := unionScaled masks s.values long (2^(2048+244)) s.values.length (by
    intro bs _
    by_cases h : 186 ≤ bs.length
    · apply Nat.le_trans _ (withinCost p bits d s e r bs (2048+244) (by intro _ _; omega))
      exact Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ a => a.2))
    · unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro v _; simp only [decide_eq_true_eq]; exact fun a => h a.1)]
      simp)
  have cap : masks.length ≤ 2^2048 := by
    unfold masks
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [subsetCount,List.length_finRange]; omega)
  have b := Nat.le_trans big (Nat.mul_le_mul_right _ cap)
  rw [Nat.pow_add,Nat.mul_assoc] at b
  have c := Nat.le_of_mul_le_mul_left b (Nat.two_pow_pos _)
  have u := eitherCount s.values (fun v => ∃ m ∈ List.range 186, short m v)
    (fun v => ∃ bs ∈ masks, long bs v) (within p (directions e.field bits d) r) (by
      rintro v ⟨bs,mb,ok⟩
      by_cases h : bs.length < 186
      · exact .inl ⟨bs.length,List.mem_range.mpr h,h,bs,
          allLists _ _ (fun j _ => List.mem_finRange j),ok⟩
      · exact .inr ⟨bs,mb,by omega,ok⟩)
  omega

#print axioms withinScales

end Layer.Direct.Witness
