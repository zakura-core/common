/- Count possible active lanes, their prefix supports, values and the reserved column. -/
import W375LaneLoads
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 1300

def laneEvent (p : Public Data F) (bits : Nat → F) (ys : List F) (ls : List (Fin 16))
    (is : List Pad) (vs : List F) (i : Pad) (v : Scales F) :=
  ∃ f, Tracks bits ys ls f ∧ laneMask ls f = is ∧ recordPads is f = vs ∧ Vanishes p v f i

theorem laneEventCost (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (ys : List F) (cap : ys.length ≤ 32) (ls : List (Fin 16)) (nd : ls.Nodup)
    (s : Accepted F) (e : Experiment F) (is : List Pad) (vs : List F) (i : Pad) :
    (2^128-1)^(is.length+ls.length*3-1) * count s.values (laneEvent p bits ys ls is vs i)
      ≤ s.values.length := by
  by_cases ex : ∃ v, laneEvent p bits ys ls is vs i v
  · obtain ⟨v,f,hf,same,recF,miss⟩ := ex
    obtain ⟨js,uniq,len,all⟩ := laneLoads bits reg ys cap ls nd f hf p v i miss
    have b := scalePower p f hf.1 e.field s js uniq (fun j hj => (all j hj).1)
    rw [e.size] at b
    rw [same] at len
    apply Nat.le_trans _ b
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) len)
    apply monotoneCount
    rintro w ⟨g,hg,sameG,recG,van⟩ j hj
    exact (sameColumns bits reg ys cap ls f g hf hg (same.trans sameG.symm)
      (by rw [same,recF,recG]) p w j (all j hj).2.2).trans (van j (all j hj).2.1)
  · unfold count
    rw [List.filter_eq_nil_iff.mpr (by
      intro v _; simp only [decide_eq_true_eq]; exact fun h => ex ⟨v,h⟩)]
    simp

def onLanes (p : Public Data F) (bits : Nat → F) (ys : List F)
    (ls : List (Fin 16)) (v : Scales F) :=
  ls.Nodup ∧ 1 ≤ ls.length ∧ ls.length ≤ 16 ∧
    ∃ f, Tracks bits ys ls f ∧ ∃ i, Vanishes p v f i

theorem onLanesCost (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (ys : List F) (cap : ys.length ≤ 32) (ls : List (Fin 16))
    (s : Accepted F) (e : Experiment F) :
    2^212 * count s.values (onLanes p bits ys ls) ≤ s.values.length := by
  let ev := fun is v => ∃ f, Tracks bits ys ls f ∧ laneMask ls f = is ∧ ∃ i, Vanishes p v f i
  by_cases ok : ls.Nodup ∧ 1 ≤ ls.length ∧ ls.length ≤ 16
  · obtain ⟨nd,lo,hi⟩ := ok
    have bound := unionScaled (subsets (lanePrefix ls)) s.values ev
      (2^(ls.length*32+212)) s.values.length (by
        intro is _
        by_cases small : is.length ≤ ls.length*32
        · let n := is.length+ls.length*3-1
          have b := unionScaled (tapes e.field.elems is.length) s.values
            (fun vs v => ∃ i ∈ List.finRange 2048, laneEvent p bits ys ls is vs i v)
            ((2^128-1)^n) (2048*s.values.length) (by
              intro vs _
              have a := unionScaled (List.finRange 2048) s.values (laneEvent p bits ys ls is vs)
                ((2^128-1)^n) s.values.length
                (fun i _ => laneEventCost p bits reg ys cap ls nd s e is vs i)
              rw [List.length_finRange] at a; exact a)
          rw [tapeCount,e.size] at b
          apply scaleRatio is.length n _ _ _ (by unfold n; omega) (by unfold n; omega)
          apply Nat.le_trans _ b
          apply Nat.mul_le_mul_left
          apply monotoneCount
          rintro v ⟨f,hf,same,i,miss⟩
          have mem := allLists e.field.elems (recordPads is f) (fun _ _ => e.field.all _)
          rw [show (recordPads is f).length = is.length by simp [recordPads]] at mem
          exact ⟨_,mem,i,List.mem_finRange _,f,hf,same,rfl,miss⟩
        · unfold count
          rw [List.filter_eq_nil_iff.mpr (by
            intro v _; simp only [decide_eq_true_eq]
            rintro ⟨f,_,rfl,_⟩
            exact small (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (laneSize ls))))]
          simp)
    rw [subsetCount,laneSize,Nat.pow_add,Nat.mul_assoc] at bound
    apply Nat.le_trans _ (Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos _))
    apply Nat.mul_le_mul_left
    apply monotoneCount
    rintro v ⟨_,_,_,f,hf,miss⟩
    exact ⟨laneMask ls f,filterMem _ _,f,hf,rfl,miss⟩
  · unfold count
    rw [List.filter_eq_nil_iff.mpr (by
      intro v _; simp only [decide_eq_true_eq]
      rintro ⟨nd,lo,hi,_⟩; exact ok ⟨nd,lo,hi⟩)]
    simp

#print axioms onLanesCost


def SparseCancel (p : Public Data F) (bits : Nat → F) (d : Draws F) (v : Scales F) :=
  ∃ f, InRows (selectedRows bits d (outerPoints bits d)) f ∧ ¬EightLanes f ∧
    (∃ j, coeffAt f j ≠ 0) ∧ ∃ i, Vanishes p v f i

theorem sparseScales (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (d : Draws F) (ys : List F) (cap : ys.length ≤ 32) (cover : CoversLow bits d ys)
    (s : Accepted F) (e : Experiment F) :
    2^196 * count s.values (SparseCancel p bits d) ≤ s.values.length := by
  classical
  have bound := unionScaled (subsets (List.finRange 16)) s.values (onLanes p bits ys)
    (2^212) s.values.length (fun ls _ => onLanesCost p bits reg ys cap ls s e)
  rw [subsetCount,List.length_finRange,show (2:Nat)^212 = 2^16*2^196 by decide,
    Nat.mul_assoc] at bound
  apply Nat.le_trans _ (Nat.le_of_mul_le_mul_left bound (by decide))
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro v ⟨f,hf,few,⟨⟨b,t⟩,nz⟩,miss⟩
  let ls := (List.finRange 16).filter fun l => decide (LiveLane f l)
  have mem (l) : l ∈ ls ↔ LiveLane f l := by simp [ls]
  have live : residue t ∈ ls := by
    apply (mem _).mpr
    refine ⟨(b.val+8)*16+t.val/16,by omega,by omega,?_⟩
    unfold valueAt
    rw [show 16*((b.val+8)*16+t.val/16)+(residue t).val =
      (b.val+8)*256+t.val by simp only [residue]; omega,wordData]
    exact nz
  exact ⟨ls,filterMem _ _,List.Nodup.sublist List.filter_sublist (List.nodup_finRange _),
    List.length_pos_of_mem live,Nat.le_trans (List.length_filter_le _ _) (by simp),
    f,⟨hf.1,reduceLanes bits reg d ys cover f hf few,mem⟩,miss⟩

#print axioms sparseScales

end Layer.Direct.Witness
