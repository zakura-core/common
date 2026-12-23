/- After W375Pivots and W375BatchCount. The two pin multipliers
   are uniform field draws in the independent experiment. Count the
   exact mass of the all-zero pair without conditioning it away. -/
import W375Pivots
import W375BatchCount
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def bothZero (d : Draws F) := ∀ i, d.pinBatch i = 0

def setPins (d : Draws F) (x y : F) : Draws F :=
  {d with pinBatch := fun i => if i.val = 0 then x else y}

omit [IsCharP F 2] [DecidableEq F] in
theorem pinCount (e : Experiment F) :
    2^256 * count e.draws bothZero = e.draws.length := by
  classical
  let zeros := e.draws.filter fun d => decide (bothZero d)
  let pairs := Salted.pairs e.field.elems (fun _ => e.field.elems)
  let src := Salted.pairs zeros (fun _ => pairs)
  let put := fun t : Draws F × F × F => setPins t.1 t.2.1 t.2.2
  let get := fun d : Draws F => (setPins d 0 0,d.pinBatch 0,d.pinBatch 1)
  have left (t : Draws F × F × F) (ht : t ∈ src) : get (put t) = t := by
    obtain ⟨d,x,y⟩ := t
    have h : bothZero d := of_decide_eq_true (List.mem_filter.mp (Salted.memPairs.mp ht).1).2
    have z : d.pinBatch = fun _ => 0 := funext h
    simp [put,get,setPins,← z] <;> congr 1 <;> funext i <;> exact (h i).symm
  have right (d : Draws F) : put (get d) = d := by
    unfold put get setPins
    congr 1
    funext i
    split
    next h => rw [show i = 0 from Fin.ext h]
    next h => rw [show i = 1 from Fin.ext (by simp only [Fin.val_one]; omega)]
  have dz : zeros.Nodup := List.Nodup.sublist List.filter_sublist e.distinct
  have nd : src.Nodup := Salted.distinctPairs _ _ dz (Salted.distinctPairs _ _ e.field.nd e.field.nd)
  have inj : (src.map put).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    exact ne (((left a ha).symm.trans (congrArg get eq)).trans (left b hb))
  have sub : e.draws ⊆ src.map put := by
    intro d _
    refine List.mem_map.mpr ⟨get d,?_,right d⟩
    apply Salted.memPairs.mpr
    refine ⟨List.mem_filter.mpr ⟨e.exhaustive _,_root_.decide_eq_true ?_⟩,
      Salted.memPairs.mpr ⟨e.field.all _,e.field.all _⟩⟩
    intro i; simp [setPins]
  have eq := Nat.le_antisymm (inj.length_le_of_subset (l₂:=e.draws) (fun _ _ => e.exhaustive _))
    (e.distinct.length_le_of_subset sub)
  simp only [List.length_map,src,pairs,Salted.countPairs,e.size] at eq
  rw [Nat.mul_comm]; exact eq

theorem dependentDraw (bits : Nat → F) (e : Experiment F) :
    ∃ d ∈ e.draws, independentTest (scheduleAt bits d) = false := by
  obtain ⟨d,_⟩ := List.exists_mem_of_ne_nil e.draws (List.ne_nil_of_length_pos e.positive)
  let t := setPins d 0 0
  refine ⟨t,e.exhaustive t,Bool.eq_false_iff.mpr fun good => ?_⟩
  exact zeroPins bits t (by intro i; simp [t,setPins]) ((concreteIndependence bits t).1 good)

#print axioms pinCount
#print axioms dependentDraw
end Layer.BatchLine
