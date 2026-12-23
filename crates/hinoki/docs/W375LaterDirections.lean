/- Projective representatives for the remaining fixed rows, before either mixer draw. -/
import W375SparseBudget
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide fixed dataSlots

open scoped Classical in
noncomputable def uniqueList {A : Type} : List A → List A
  | [] => []
  | x::xs => if x ∈ xs then uniqueList xs else x :: uniqueList xs

theorem uniqueMem {A : Type} (xs : List A) (x : A) : x ∈ uniqueList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons y ys ih =>
    rw [uniqueList]; split <;> simp only [List.mem_cons,ih] <;> grind

theorem uniqueNodup {A : Type} (xs : List A) : (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons y ys ih =>
    rw [uniqueList]; split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => by grind [uniqueMem],ih⟩

-- These restrictions are independent of the placement and scales.
def Later (bits : Nat → F) (d : Draws F) (f : Z F → F) :=
  let qs := fixed (wide bits d (fun _ => 0))
  InRows qs f ∧ (∃ j, coeffAt f j ≠ 0) ∧ (live f dataSlots).length < 17820 ∧
    Narrow qs f ∧
    ¬InRows (selectedRows bits d (outerPoints bits d)) f

def OutsideCancel (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  ∃ f, InRows (fixed (wide bits d (fun _ => 0))) f ∧
    ¬InRows (selectedRows bits d (outerPoints bits d)) f ∧
    (∃ j, coeffAt f j ≠ 0) ∧ ∃ i, Vanishes (base p r) v f i

def LaterResidual (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  Valid v ∧ ∃ f, Later bits d f ∧ ¬WideSupport (base p r) f 1252 ∧ ∃ i, Vanishes (base p r) v f i

omit [IsCharP F 2] in
theorem outsideSplit (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F)
    (valid : Valid v) (bad : OutsideCancel p bits d r v) : Charged p bits d r v ∨ LaterResidual p bits d r v := by
  obtain ⟨f,hf,other,data,miss⟩ := bad
  by_cases ok : Charged p bits d r v
  · exact .inl ok
  have thin : ¬WideSupport (base p r) f 1252 :=
    fun many => ok (.inl (.inr ⟨f,hf,many,miss⟩))
  have few : (live f dataSlots).length < 17820 :=
    Nat.lt_of_not_le fun big => ok (.inl (.inl ⟨f,hf,big,thin⟩))
  refine .inr ⟨valid,f,⟨hf,data,few,?_,other⟩,thin,miss⟩
  intro ts sub len h
  apply Nat.lt_of_not_le
  intro big
  apply ok
  refine .inr ⟨ts.length,List.mem_range.mpr (by omega),ts,allLists _ _ sub,?_⟩
  by_cases many : WideSupport (base p r) f (stepCount ts.length+1)
  · exact .inr ⟨f,h,many,miss⟩
  · exact .inl ⟨f,h,big,many⟩

def normalizeData (f : Z F → F) : Z F → F :=
  match (live f dataSlots).head? with
  | none => f
  | some j => fun z => (coeffAt f j)⁻¹ * f z

open scoped Classical in
noncomputable def directions (a : Alphabet F) (bits : Nat → F) (d : Draws F) :=
  uniqueList (((forms a (fixed (wide bits d (fun _ => 0)))).filter
    fun f => decide (Later bits d f)).map normalizeData)

theorem normalizeSpec (f : Z F → F) (data : ∃ j, coeffAt f j ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ (∀ z, normalizeData f z = c*f z) ∧
      ∃ j js, live f dataSlots = j::js ∧ coeffAt (normalizeData f) j = 1 := by
  obtain ⟨j,nz⟩ := data
  have mem : j ∈ live f dataSlots := List.mem_filter.mpr ⟨dataMem _,bne_iff_ne.mpr nz⟩
  cases h : live f dataSlots with
  | nil => rw [h] at mem; contradiction
  | cons k ks =>
    have a : k ∈ live f dataSlots := by rw [h]; simp
    have b := Field.inv_mul_cancel (bne_iff_ne.mp (List.mem_filter.mp a).2)
    refine ⟨(coeffAt f k)⁻¹,?_,?_,k,ks,rfl,?_⟩
    · intro e; rw [e] at b; grind
    · intro z; simp only [normalizeData,h,List.head?_cons]
    · simp only [coeffAt,normalizeData,h,List.head?_cons]; exact b

theorem normalizedSupport (f : Z F → F) (data : ∃ j, coeffAt f j ≠ 0) :
    live (normalizeData f) dataSlots = live f dataSlots ∧
      padSupport (normalizeData f) = padSupport f := by
  obtain ⟨c,nz,eq,_⟩ := normalizeSpec f data
  have same (z : Z F) : (normalizeData f z != 0) = (f z != 0) := by
    rw [eq]; apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
    exact ⟨fun ne e => ne (by rw [e]; grind),productNZ nz⟩
  constructor <;> apply List.filter_congr <;> intro i _ <;> exact same _

theorem directionSpec (a : Alphabet F) (bits : Nat → F) (d : Draws F)
    (f : Z F → F) (hf : f ∈ directions a bits d) :
    Lin f ∧ Ordered (live f dataSlots) ∧ (live f dataSlots).length < 17820 ∧
      ∃ j js, live f dataSlots = j::js ∧ coeffAt f j = 1 := by
  classical
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((uniqueMem _ _).mp hf)
  have h : Later bits d g := of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨c,_,eq,j,js,liveG,one⟩ := normalizeSpec g h.2.1
  rw [(normalizedSupport g h.2.1).1]
  refine ⟨?_,List.Pairwise.filter _ orderedData,h.2.2.1,j,js,liveG,one⟩
  intro k x y; rw [eq,eq,eq,h.1.1]; grind

#print axioms directionSpec

end Layer.Direct.Witness
