/- Queries may use both lanes of up to three residue pairs at all 31 first positions. -/
import W375OuterMass
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def queryPairs (bits : Nat → F) (d : Draws F) (ks : List (Fin 8)) (q : Q F) :=
  ∃ (i : Fin 31) (t : Fin 16), (⟨t.val/2,by omega⟩ : Fin 8) ∈ ks ∧
    q = (wide bits d (fun _ => 0)).first i t

def pairClass (j : PairIndex) : Fin 8 := ⟨j.val%8,by omega⟩

omit [IsCharP F 2] in
theorem queriesOff (bits : Nat → F) (d : Draws F) (ks : List (Fin 8))
    (qs : List (Q F)) (rows : ∀ q ∈ qs, queryPairs bits d ks q)
    (v : Z F → F) (hv : InRows qs v) (b : DataBlock) (j : PairIndex)
    (off : pairClass j ∉ ks) : v (testPair d b j) = 0 := by
  rw [testResponse d v hv.1]
  have zero (l : Lane) (e : (l.val%16)/2 = j.val%8) : coeffAt v (b,l) = 0 := by
    let js := (List.finRange 16).filter fun t => decide ((⟨t.val/2,by omega⟩ : Fin 8) ∈ ks)
    apply restrictedOff bits d js qs _ v hv b l
    · intro h
      have mem := _root_.of_decide_eq_true (List.mem_filter.mp h).2
      have same : (⟨(residue l).val/2,by omega⟩ : Fin 8) = pairClass j := Fin.ext e
      exact off (same ▸ mem)
    · intro q hq
      obtain ⟨i,t,mem,rfl⟩ := rows q hq
      exact .inr (.inl ⟨i,t,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true mem⟩,rfl⟩)
  rw [zero (leftLane j) (by unfold leftLane; simp only; omega),
    zero (rightLane j) (by unfold rightLane; simp only; omega)]
  grind

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem cleanPairs (ks : List (Fin 8)) (cap : ks.length ≤ 3) :
    ∃ js : List PairIndex, js.Nodup ∧ 80 ≤ js.length ∧ ∀ j ∈ js, pairClass j ∉ ks := by
  let xs := List.finRange 128
  let used := fun j => decide (pairClass j ∈ ks)
  let pool := ks.flatMap fun k => (List.finRange 16).map fun i =>
    (⟨8*i.val+k.val,by omega⟩ : PairIndex)
  have sub : xs.filter used ⊆ pool := by
    intro j hj
    have mem : pairClass j ∈ ks := _root_.of_decide_eq_true (List.mem_filter.mp hj).2
    exact List.mem_flatMap.mpr ⟨pairClass j,mem,List.mem_map.mpr
      ⟨⟨j.val/8,by omega⟩,List.mem_finRange _,Fin.ext (by simp only [pairClass]; omega)⟩⟩
  have nd : xs.Nodup := List.nodup_finRange _
  have size := (List.Nodup.sublist List.filter_sublist nd).length_le_of_subset sub
  simp only [pool,List.length_flatMap,List.length_map,List.length_finRange,Schedule.sumConst] at size
  refine ⟨xs.filter (fun j => !used j),List.Nodup.sublist List.filter_sublist nd,?_,?_⟩
  · have eq : (xs.filter used).length + (xs.filter (fun j => !used j)).length = xs.length := by
      generalize xs = ys
      induction ys with
      | nil => simp
      | cons j ys ih =>
        cases h : used j <;> simp [h] <;> omega
    have len : xs.length = 128 := List.length_finRange
    omega
  · intro j hj
    simpa [used] using (List.mem_filter.mp hj).2


def WithQueries (bits : Nat → F) (d : Draws F) (f : Z F → F) :=
  ∃ (ks : List (Fin 8)) (qs : List (Q F)) (g v : Z F → F), ks.length ≤ 3 ∧
    (∀ q ∈ qs, queryPairs bits d ks q) ∧ InRows qs v ∧
    (PinCase bits d g ∨ DeepCase bits d g) ∧ ∀ z, f z = g z + v z

theorem queryFloor (bits : Nat → F) (reg : RegularBasis bits) (d : Draws F)
    (out : ¬OuterException bits d) (f : Z F → F) (lin : Lin f) (mix : WithQueries bits d f) :
    19840 ≤ (live f dataSlots).length := by
  obtain ⟨ks,qs,g,v,cap,rows,hv,c,eq⟩ := mix
  obtain ⟨js,nd,len,off⟩ := cleanPairs ks cap
  have cost (b : DataBlock) : 80 ≤ blockLive f b := by
    apply Nat.le_trans len
    apply listedPairCost d f lin b js nd
    intro j hj
    rw [eq,queriesOff bits d ks qs rows v hv b j (off j hj)]
    have := outerHit bits reg d out g c b j
    grind
  have a := sumBound (List.finRange 248) (fun _ => 80) (blockLive f) 1 1
    (by intro b _; rw [Nat.one_mul,Nat.one_mul]; exact cost b)
  rw [supportSum]
  simp only [Nat.one_mul,tally,Schedule.sumConst,List.length_finRange] at a
  exact a

def QuerySparse (bits : Nat → F) (d : Draws F) :=
  ∃ f, Lin f ∧ WithQueries bits d f ∧ (live f dataSlots).length < 17820

theorem querySparseMass (bits : Nat → F) (reg : RegularBasis bits) (e : Experiment F) :
    2^128 * count e.draws (QuerySparse bits) ≤ 16386 * e.draws.length := by
  apply Nat.le_trans _ (outerMass bits e)
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro d ⟨f,lin,mix,few⟩
  apply Classical.byContradiction
  intro out
  have := queryFloor bits reg d out f lin mix
  omega

#print axioms queryFloor
#print axioms querySparseMass

end Layer.Direct.Witness
