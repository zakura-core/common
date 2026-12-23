/- Two distinct low draws among the two pins and six first DEEP samples. -/
import W375LaneCount
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev OuterIndex := Sum (Fin 2) (Fin 6)

def outerIndices : List OuterIndex :=
  (List.finRange 2).map Sum.inl ++ (List.finRange 6).map Sum.inr

theorem indexMem (i : OuterIndex) : i ∈ outerIndices := by
  cases i <;> simp [outerIndices]

def outerCoord : OuterIndex → Coordinate
  | .inl i => .pin i
  | .inr i => .sampleFirst 0 i

def outerPower : OuterIndex → F → F
  | .inl _ => fun x => x^16
  | .inr _ => fun x => x^8

def point (i : OuterIndex) (d : Draws F) := outerPower i (read d (outerCoord i))

omit [DecidableEq F] in
theorem powerInj (i : OuterIndex) (a b : F) (h : outerPower i a = outerPower i b) : a = b := by
  cases i
  · exact powInj a b h
  · exact eighthInj a b h

omit [IsCharP F 2] [DecidableEq F] in
theorem unchangedPoint (i j : OuterIndex) (ne : i ≠ j) (d : Draws F) (x : F) :
    point j (write d x (outerCoord i)) = point j d := by
  cases i <;> cases j <;> simp [point,outerCoord,RandomMixer.read,write] <;> grind

def lowAt (bits : Nat → F) (i : OuterIndex) (d : Draws F) := Low bits (point i d)

omit [DecidableEq F] in
theorem oneWithLow (bits : Nat → F) (e : Experiment F) (i j : OuterIndex) (ne : i ≠ j)
    (y : F) : 2^128 * count e.draws (fun d => point i d = y ∧ lowAt bits j d) ≤
      count e.draws (lowAt bits j) := by
  classical
  let ev := fun d => point i d = y ∧ lowAt bits j d
  let ds := e.draws.filter fun d => @decide (ev d) (Classical.propDecidable _)
  let src := Salted.pairs ds (fun _ => e.field.elems)
  let send := fun t : Draws F × F => write t.1 t.2 (outerCoord i)
  have hit (d x) (h : (d,x) ∈ src) : point i d = y ∧ lowAt bits j d :=
    @_root_.of_decide_eq_true (ev d) (Classical.propDecidable _) (List.mem_filter.mp (Salted.memPairs.mp h).1).2
  have inj : (src.map send).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (Salted.distinctPairs ds e.field.elems
      (List.Nodup.sublist List.filter_sublist e.distinct) e.field.nd)
    rintro ⟨d,x⟩ ⟨t,z⟩ hd ht diff eq
    have a := powerInj i (read d (outerCoord i)) (read t (outerCoord i))
      ((hit d x hd).1.trans (hit t z ht).1.symm)
    have b := congrArg (fun v => read v (outerCoord i)) eq
    simp only [send,readWrite] at b
    have c := congrArg (fun v => write v (read d (outerCoord i)) (outerCoord i)) eq
    simp only [send,overwrite,reset] at c
    rw [a,reset] at c
    exact diff (Prod.ext c b)
  have sub : src.map send ⊆ e.draws.filter (fun d => decide (lowAt bits j d)) := by
    intro u hu
    obtain ⟨⟨d,x⟩,hd,rfl⟩ := List.mem_map.mp hu
    refine List.mem_filter.mpr ⟨e.exhaustive _,_root_.decide_eq_true ?_⟩
    simp only [lowAt,send,unchangedPoint i j ne]
    exact (hit d x hd).2
  have h := inj.length_le_of_subset sub
  rw [List.length_map,Salted.countPairs,e.size,Nat.mul_comm] at h
  exact h

def lowPair (bits : Nat → F) (i j : OuterIndex) (d : Draws F) :=
  i ≠ j ∧ lowAt bits i d ∧ lowAt bits j d

omit [DecidableEq F] in
theorem lowPairCost (bits : Nat → F) (e : Experiment F) (i j : OuterIndex) :
    2^242 * count e.draws (lowPair bits i j) ≤ e.draws.length := by
  by_cases ne : i ≠ j
  · obtain ⟨xs,len,cover⟩ := towerCover bits 7 0
    have a := unionScaled xs e.draws (fun y d => point i d = y ∧ lowAt bits j d)
      (2^128) (count e.draws (lowAt bits j)) (fun y _ => oneWithLow bits e i j ne y)
    have b : 2^128 * count e.draws (lowPair bits i j) ≤ 2^7 * count e.draws (lowAt bits j) := by
      apply Nat.le_trans _ (Nat.le_trans a (Nat.mul_le_mul_right _ len))
      apply Nat.mul_le_mul_left
      apply monotoneCount
      exact fun d h => ⟨_,cover _ h.2.1,rfl,h.2.2⟩
    have c : 2^128 * count e.draws (lowAt bits j) ≤ 2^7 * e.draws.length :=
      lowMass bits e (outerCoord j) (outerPower j) (powerInj j) 7
    omega
  · unfold count
    rw [List.filter_eq_nil_iff.mpr (by
      intro d _; simp only [decide_eq_true_eq]; exact fun h => ne h.1)]
    simp

#print axioms lowPairCost


def twoLow (bits : Nat → F) (d : Draws F) :=
  ∃ i ∈ outerIndices, ∃ j ∈ outerIndices, lowPair bits i j d

omit [DecidableEq F] in
theorem twoLowCost (bits : Nat → F) (e : Experiment F) :
    2^236 * count e.draws (twoLow bits) ≤ e.draws.length := by
  have a := unionScaled outerIndices e.draws
    (fun i d => ∃ j ∈ outerIndices, lowPair bits i j d) (2^242)
    (outerIndices.length * e.draws.length) (fun i _ =>
      unionScaled outerIndices e.draws (lowPair bits i) (2^242) e.draws.length
        (fun j _ => lowPairCost bits e i j))
  rw [show outerIndices.length = 8 by decide] at a
  unfold twoLow; omega

omit [DecidableEq F] [IsCharP F 2] in
theorem lowCover (bits : Nat → F) (d : Draws F) (ok : ¬twoLow bits d) :
    ∃ ys : List F, ys.length ≤ 32 ∧ CoversLow bits d ys := by
  have single : ∃ x : F, ∀ i, lowAt bits i d → point i d = x := by
    by_cases ex : ∃ i, lowAt bits i d
    · obtain ⟨i,h⟩ := ex
      refine ⟨point i d,?_⟩
      intro j hj
      have eq : i = j := Classical.byContradiction fun ne =>
        ok ⟨i,indexMem _,j,indexMem _,ne,h,hj⟩
      rw [eq]
    · exact ⟨0,fun i h => (ex ⟨i,h⟩).elim⟩
  obtain ⟨x,hx⟩ := single
  refine ⟨x :: firstPoints bits d,by simp [firstPoints],fun _ h => List.mem_cons_of_mem _ h,?_⟩
  intro y hy low
  simp only [outerPoints,List.mem_append,List.mem_ofFn] at hy
  rcases hy with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩
  · exact List.mem_cons.mpr (.inl (hx (.inl i) low))
  · exact List.mem_cons.mpr (.inl (hx (.inr i) low))
  · exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

#print axioms twoLowCost

end Layer.Direct.Witness
