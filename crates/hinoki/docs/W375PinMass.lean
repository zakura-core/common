/- After W375PinLeaves. Count pin coincidences using the independent
   experiment, including the intersection where both pins coincide.
   The conversion from a first query position to a field element must
   distinguish distinct positions, as F128::from_bits does. -/
import W375PinLeaves
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def PositionEncoding (bits : Nat → F) :=
  ∀ i j : Fin 524288, bits i.val = bits j.val → i = j

omit [DecidableEq F] in
theorem squareInj (a b : F) (eq : a*a = b*b) : a = b := by
  by_cases h : a+b = 0
  · grind
  have := Field.inv_mul_cancel h
  grind

omit [DecidableEq F] in
theorem powInj (a b : F) (eq : a^16 = b^16) : a = b := by
  let sq := fun x : F => x*x
  have power (x : F) : x^16 = sq (sq (sq (sq x))) := by unfold sq; grind
  rw [power,power] at eq
  exact squareInj _ _ (squareInj _ _ (squareInj _ _ (squareInj _ _ eq)))

omit [DecidableEq F] in
theorem rootExists (e : Experiment F) (y : F) : ∃ x : F, x^16 = y := by
  classical
  let images := e.field.elems.map (fun x => x^16)
  have nd : images.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (powInj _ _ eq)) e.field.nd
  have mem : y ∈ images := by
    apply Classical.byContradiction
    intro no
    have h := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (l₂:=e.field.elems)
      (fun _ _ => e.field.all _)
    simp only [images,List.length_cons,List.length_map] at h
    omega
  obtain ⟨x,_,hx⟩ := List.mem_map.mp mem
  exact ⟨x,hx⟩

def onQuery (bits : Nat → F) (i : Fin 2) (d : Draws F) :=
  ∃ j, (d.pins i)^16 = bits (d.first j).val

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem queryUnique (bits : Nat → F) (enc : PositionEncoding bits) (d : Draws F)
    (j k : Fin 31) (eq : bits (d.first j).val = bits (d.first k).val) : j = k := by
  have e := enc _ _ eq
  rcases Nat.lt_trichotomy j.val k.val with h|h|h
  · have lt := d.firstSorted j k h; omega
  · exact Fin.ext h
  · have lt := d.firstSorted k j h; omega

-- Replace one pin by the unique sixteenth root of a selected
-- query point and save its old value. The output draw determines
-- the selected index, so this is a bijection even under a condition
-- on the other pin.
omit [DecidableEq F] in
theorem pinMass (bits : Nat → F) (enc : PositionEncoding bits) (e : Experiment F)
    (i : Fin 2) (p : Draws F → Prop)
    (unchanged : ∀ d x, p d → p (write d x (.pin i))) :
    2^128 * count e.draws (fun d => p d ∧ onQuery bits i d) = 31 * count e.draws p := by
  classical
  let all := e.draws.filter fun d => decide (p d)
  let good := e.draws.filter fun d => @decide (p d ∧ onQuery bits i d) (Classical.propDecidable _)
  let src := Salted.pairs all (fun _ => List.finRange 31)
  let dst := Salted.pairs good (fun _ => e.field.elems)
  let root := fun y => Classical.choose (rootExists e y)
  have rt (y : F) : (root y)^16 = y := Classical.choose_spec (rootExists e y)
  let select := fun (d : Draws F) (j : Fin 31) => write d (root (bits (d.first j).val)) (.pin i)
  let send := fun a : Draws F × Fin 31 => (select a.1 a.2,a.1.pins i)
  have point (d : Draws F) (j : Fin 31) :
      ((select d j).pins i)^16 = bits ((select d j).first j).val := by
    simp only [select,write,ite_true,rt]
  have restore (d : Draws F) (j : Fin 31) :
      write (select d j) (d.pins i) (.pin i) = d := by
    unfold select
    rw [overwrite]; exact reset d (.pin i)
  have nd : src.Nodup := Salted.distinctPairs _ _ (List.Nodup.sublist List.filter_sublist e.distinct)
    (List.nodup_finRange 31)
  have inj : (src.map send).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨d,j⟩ ⟨t,k⟩ _ _ ne eq
    simp only [send,Prod.mk.injEq] at eq
    have u := restore d j
    rw [eq.1,eq.2,restore] at u
    have a := point d j
    rw [eq.1] at a
    exact ne (Prod.ext u.symm (queryUnique bits enc (select t k) j k (a.symm.trans (point t k))))
  have sub : src.map send ⊆ dst := by
    intro z hz
    obtain ⟨⟨d,j⟩,mem,rfl⟩ := List.mem_map.mp hz
    have h : p d := of_decide_eq_true (List.mem_filter.mp (Salted.memPairs.mp mem).1).2
    have b : p (select d j) ∧ onQuery bits i (select d j) := ⟨unchanged d _ h,j,point d j⟩
    exact Salted.memPairs.mpr ⟨List.mem_filter.mpr ⟨e.exhaustive _,@_root_.decide_eq_true _ (Classical.propDecidable _) b⟩,e.field.all _⟩
  have surj : dst ⊆ src.map send := by
    rintro ⟨d,x⟩ mem
    have hit : p d ∧ onQuery bits i d :=
      @_root_.of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp (Salted.memPairs.mp mem).1).2
    obtain ⟨h,j,a⟩ := hit
    let t := write d x (.pin i)
    refine List.mem_map.mpr ⟨(t,j),Salted.memPairs.mpr ⟨List.mem_filter.mpr
      ⟨e.exhaustive _,_root_.decide_eq_true (unchanged d x h)⟩,List.mem_finRange _⟩,?_⟩
    have eq : root (bits (t.first j).val) = d.pins i := powInj _ _ ((rt _).trans a.symm)
    change (select t j,t.pins i) = (d,x)
    unfold select
    rw [eq]
    unfold t
    rw [overwrite]
    exact Prod.ext (reset d (.pin i)) (readWrite d x (.pin i))
  have nn : dst.Nodup := Salted.distinctPairs _ _
    (List.Nodup.sublist List.filter_sublist e.distinct) e.field.nd
  have eq := Nat.le_antisymm (nn.length_le_of_subset surj) (inj.length_le_of_subset sub)
  simp only [List.length_map,src,dst,Salted.countPairs,List.length_finRange,e.size] at eq
  exact (Nat.mul_comm (2^128) good.length).trans (eq.trans (Nat.mul_comm all.length 31))

#print axioms pinMass
end Layer.BatchLine
