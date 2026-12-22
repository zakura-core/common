/- Project the independent concrete experiment onto its eight fold draws.
   Check after W375Hiding. -/
import W375Hiding
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def replace (d : Draws F) (i : Fin 8) (v : F) : Draws F :=
  {d with fold := fun j => if j = i then v else d.fold j}

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem undo (d : Draws F) (i : Fin 8) (v : F) :
    replace (replace d i v) i (d.fold i) = d := by
  have e : (fun j => if j = i then d.fold i else if j = i then v else d.fold j) = d.fold := by
    funext j; by_cases h : j=i <;> simp [h]
  simp only [replace,e]

omit [Field F] [IsCharP F 2] in
theorem prefixSame (d : Draws F) (i : Fin 8) (v : F) :
    (folds (replace d i v)).take i.val = (folds d).take i.val := by
  apply List.ext_getElem
  · simp only [List.length_take,folds,List.length_ofFn]
  · intro j hj hk
    have e : j < i.val := by rw [List.length_take] at hj; omega
    rw [List.getElem_take,List.getElem_take]
    simp only [folds,List.getElem_ofFn,replace]
    split
    next h => have := congrArg Fin.val h; dsimp only at this; omega
    next => rfl

def projection (m : Mixer Data F) (d : Draws F) : Sample F := ⟨m,folds d⟩

omit [IsCharP F 2] [DecidableEq F] in
theorem challenge (m : Mixer Data F) (d : Draws F) (i : Fin 8) :
    Coverage.draw (projection m d) i.val = d.fold i := by
  have h : i.val < (folds d).length := by rw [folds,List.length_ofFn]; exact i.isLt
  simp only [projection,Coverage.draw,List.getElem?_eq_getElem h,Option.getD_some]; simp only [folds,List.getElem_ofFn]

omit [IsCharP F 2] in
theorem concreteGuess (e : Experiment F) (m : Mixer Data F) :
    GuessBound (e.draws.map (projection m)) (e.draws.length / 2^128) := by
  classical
  intro n hn f
  let i : Fin 8 := ⟨n,hn⟩
  let win := fun s : Sample F => @decide _ (Classical.propDecidable (Coverage.draw s n = f s.mixer (history s n)))
  let good := e.draws.filter (win ∘ projection m)
  have hit (d : Draws F) (hd : d ∈ good) : d.fold i = f m ((folds d).take n) := by
    have a : Coverage.draw (projection m d) n = f m ((folds d).take n) :=
      @_root_.of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hd).2
    exact (challenge m d i).symm.trans a
  let src := Salted.pairs good (fun _ => e.field.elems)
  let put := fun t : Draws F × F => replace t.1 i t.2
  have inv (d : Draws F) (v : F) (hd : d ∈ good) :
      replace (replace d i v) i (f m ((folds (replace d i v)).take i.val)) = d := by
    rw [prefixSame,show f m ((folds d).take i.val) = d.fold i from (hit d hd).symm,undo]
  have inj : (src.map put).Nodup := by
    apply List.pairwise_map.mpr
    have nd := Salted.distinctPairs good e.field.elems
      (List.Nodup.sublist List.filter_sublist e.distinct) e.field.nd
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨a,x⟩ ⟨b,y⟩ ha hb ne eq
    change replace a i x = replace b i y at eq
    have u := inv a x (Salted.memPairs.mp ha).1
    rw [eq,inv b y (Salted.memPairs.mp hb).1] at u
    have v := congrArg (fun d => d.fold i) eq
    simp only [replace,ite_true] at v
    exact ne (Prod.ext u.symm v)
  have bd : (src.map put).length ≤ e.draws.length := inj.length_le_of_subset (fun _ _ => e.exhaustive _)
  rw [List.length_map,Salted.countPairs,e.size] at bd
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^128)).2
  unfold count
  rw [List.filter_map,List.length_map]
  exact bd




theorem projectionLoss (e : Experiment F) (m : Mixer Data F) (ok : Legal m) :
    2^117 * count (e.draws.map (projection m)) (fun s => ¬Full (stage s.mixer s.draws 0)) ≤
      e.draws.length := by
  have h := uniformExample e.field _ _ (fun p hp => by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨ok,by simp only [projection,folds,List.length_ofFn]⟩)
    (concreteGuess e m) (by rw [List.length_map,Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  rwa [List.length_map] at h

-- This is a count on actual independent draws, not an arbitrary list of
-- unclassified tapes. It does not involve the target, payload or pad values.
noncomputable def residualCount (e : Experiment F) (p : Public Data F) (bits : Nat → F) :=
  count e.draws (fun d => Full (stage p.mixer (folds d) 0) ∧ passes p bits d ≠ true)

theorem splitLoss (e : Experiment F) (p : Public Data F) (bits : Nat → F) (ok : Legal p.mixer) :
    rejected p bits e.draws ≤ e.draws.length / 2^117 + residualCount e p bits := by
  classical
  have eq : rejected p bits e.draws = count e.draws (fun d => passes p bits d ≠ true) := by
    unfold rejected hits count
    congr 1
    apply List.filter_congr
    intro d _
    simp
  rw [eq]
  apply Nat.le_trans (partitionLoss _ (projection p.mixer) _)
  apply Nat.add_le_add _ (Nat.le_refl _)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^117)).2
  rw [Nat.mul_comm]
  exact projectionLoss e p.mixer ok

theorem concreteBound (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (w y : Data → F) (hw : plain w g.weights = g.target) (hy : plain y g.weights = g.target)
    (e : Experiment F) (test : Observer F) (ok : Legal p.mixer) :
    let ts := trials e.field e.draws
    Near (total p g bits y e test ts) (total p g bits w e test ts)
      ((2063 * e.draws.length + (2^128 - 15) * residualCount e p bits) * e.pads.length) := by
  have h := (jointHiding p g bits w y hw hy e test).2.2
  have le : allowance p bits e.draws ≤
      2063 * e.draws.length + (2^128 - 15) * residualCount e p bits := by
    have := splitLoss e p bits ok
    unfold allowance
    omega
  have c := Nat.mul_le_mul_right e.pads.length le
  exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left c _),Nat.le_trans h.2 (Nat.add_le_add_left c _)⟩

#print axioms concreteBound
end Layer.Concrete
