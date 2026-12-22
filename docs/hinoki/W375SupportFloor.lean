/- The distance is sharp before imposing mixer-column constraints. -/
import W375BlockDistance
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 100000
set_option maxRecDepth 4096

attribute [local irreducible] msg messageWeight mode

def blockLive (f : Z F → F) (b : DataBlock) :=
  ((List.finRange 256).filter fun l => coeffAt f (b,l) != 0).length

omit [IsCharP F 2] in
theorem supportSum (f : Z F → F) :
    (live f dataSlots).length = tally (List.finRange 248) (blockLive f) := by
  unfold live dataSlots tally
  generalize List.finRange 248 = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.map_cons,List.sum_cons,
      List.filter_map,List.length_map]
    rfl

theorem adjusted (d : Draws F) (g f : Z F → F) (b : DataBlock) (c : F)
    (eq : ∀ l, coeffAt f (b,l) = coeffAt g (b,l) + c * messageWeight d b l) :
    blockLive f b = deviations d g b c := by
  unfold blockLive deviations
  have same : (fun l => coeffAt f (b,l) != 0) =
      (fun l => coeffAt g (b,l) != c * messageWeight d b l) := by
    funext l
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,eq]
    grind
  rw [same]

theorem supportFloor (d : Draws F) (h : Interior d) (g m f : Z F → F)
    (hm : InRows (List.ofFn (messages d)) m) (eq : ∀ z, f z = g z + m z) :
    floorSum d g ≤ (live f dataSlots).length := by
  rw [supportSum]
  have a := sumBound (List.finRange 248) (distance d g) (blockLive f) 1 1 (by
    intro b _
    obtain ⟨c,hc⟩ := proportional d h m hm b
    rw [Nat.one_mul,Nat.one_mul,adjusted d g f b c (by
      intro l; rw [← hc]; exact eq _)]
    exact distanceLe d h g b c)
  simpa only [floorSum,Nat.one_mul] using a

def correctionRows (d : Draws F) (c : DataBlock → F) : List DataBlock → Z F → F
  | [] => fun _ => 0
  | b::bs => fun z => c b * dot z (msg d 8 (b.val+8)) + correctionRows d c bs z

omit [DecidableEq F] in
theorem correctionSpan (d : Draws F) (c : DataBlock → F) (bs : List DataBlock) :
    InRows (List.ofFn (messages d)) (correctionRows d c bs) := by
  induction bs with
  | nil =>
    constructor
    · intro k x y; simp only [correctionRows]; grind
    · intro z _; rfl
  | cons b bs ih =>
    constructor
    · intro k x y
      simp only [correctionRows,dotAdd,ih.1 k x y]; grind
    · intro z hz
      have zero : dot z (msg d 8 (b.val+8)) = 0 :=
        hz _ (List.mem_ofFn.mpr ⟨⟨b.val+8,by omega⟩,rfl⟩)
      simp only [correctionRows,zero,ih.2 z hz]; grind

omit [DecidableEq F] in
theorem correctionCoeff (d : Draws F) (h : Interior d) (c : DataBlock → F)
    (bs : List DataBlock) (nd : bs.Nodup) (b : DataBlock) (l : Lane) :
    coeffAt (correctionRows d c bs) (b,l) =
      if b ∈ bs then c b * messageWeight d b l else 0 := by
  unfold coeffAt
  induction bs with
  | nil => simp [correctionRows]
  | cons a bs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have eq := (weightDelta d h b l).2 ⟨a.val+8,by omega⟩
    change dot _ (msg d 8 (a.val+8)) = if a.val+8 = b.val+8 then _ else _ at eq
    simp only [correctionRows,eq,ih tail]
    by_cases e : a = b
    · subst a; simp [fresh] <;> grind
    · have ne : a.val+8 ≠ b.val+8 := fun he => e (Fin.ext (Nat.add_right_cancel he))
      simp only [ite_eq_right ne,List.mem_cons,Ne.symm e,false_or]; grind

theorem attainFloor (d : Draws F) (h : Interior d) (g : Z F → F) :
    ∃ m, InRows (List.ofFn (messages d)) m ∧
      (live (fun z => g z + m z) dataSlots).length = floorSum d g := by
  let m := correctionRows d (mode d g) (List.finRange 248)
  refine ⟨m,correctionSpan _ _ _,?_⟩
  rw [supportSum]
  unfold floorSum
  suffices blockLive (fun z => g z + m z) = distance d g by rw [this]
  funext b
  exact adjusted d g (fun z => g z + m z) b (mode d g b) (by
    intro l
    change coeffAt g (b,l) + coeffAt m (b,l) = _
    unfold m
    rw [correctionCoeff d h _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)])

#print axioms supportFloor
#print axioms attainFloor

end Layer.Direct.Witness
