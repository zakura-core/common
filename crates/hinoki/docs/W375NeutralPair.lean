/- After W375FreshPad. Work with the aggregate claim weight at a data
   address. A pair at the same anchor can change one row response
   while cancelling its entire contribution to the target change. -/
import W375FreshPad
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def weight (p : Public Data F) (g : Claim Data F) (j : Data) :=
  mass p g (p.mixer.anchor j) (unitVec j)

def coeffAt (f : Z F → F) (j : Data) := f (unitVec (.inr j))

def Separates (p : Public Data F) (g : Claim Data F) (f : Z F → F) (i : Pad) :=
  ∃ a, p.mixer.anchor a = i ∧
    ((weight p g a = 0 ∧ coeffAt f a ≠ 0) ∨
     ∃ b, p.mixer.anchor b = i ∧ weight p g b * coeffAt f a ≠ weight p g a * coeffAt f b)

omit [IsCharP F 2] [DecidableEq F] in
theorem pairColumn (p : Public Data F) (v : Scales F) (i : Pad) (a b : Data)
    (ha : p.mixer.anchor a = i) (hb : p.mixer.anchor b = i) (x y : F) :
    column p (axpy x (unitVec a) (axpy y (unitVec b) v)) i =
      axpy x (unitVec (.inr a)) (axpy y (unitVec (.inr b)) (column p v i)) := by
  funext j
  cases j with
  | inl => simp [column,mix,axpy,unitVec] <;> grind
  | inr j =>
    by_cases h : p.mixer.anchor j = i
    · simp [column,mix,axpy,unitVec,setScales,h] <;> grind
    have u : a ≠ j := by grind
    have t : b ≠ j := by grind
    simp [column,mix,axpy,unitVec,setScales,u,t] <;> grind

-- First try the current columns. For each untouched anchor, a single
-- scale of weight zero or a pair with cancelling weights can be used.
def tweaks (p : Public Data F) (g : Claim Data F) (v : Scales F) (i : Pad) :=
  let js := dataSlots.filter fun a => decide (p.mixer.anchor a = i)
  js.flatMap fun a =>
    if weight p g a = 0 then [axpy 1 (unitVec a) v]
    else js.map fun b => axpy (weight p g b) (unitVec a) (axpy (weight p g a) (unitVec b) v)

def options (p : Public Data F) (g : Claim Data F) (v : Scales F) (ban is : List Pad) :=
  let avail := (List.finRange 2048).filter fun i => decide (i ∉ ban)
  avail.map (fun i => (i,v)) ++ avail.flatMap fun i =>
    if i ∈ is then [] else (tweaks p g v i).map fun w => (i,w)

omit [IsCharP F 2] in
theorem currentMem (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (ban is : List Pad) (i : Pad) (hi : i ∉ ban) : (i,v) ∈ options p g v ban is :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp [hi,List.mem_finRange],rfl⟩)

theorem optionSafe (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (ban is : List Pad) (i : Pad) (w : Scales F) (h : (i,w) ∈ options p g v ban is) :
    i ∉ ban ∧ (i ∉ is ∨ w = v) ∧ mass p g i w = mass p g i v := by
  rcases List.mem_append.mp h with orig|change
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp orig
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨by simpa [List.mem_finRange] using hj,.inr rfl,rfl⟩
  obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp change
  split at mem
  · simp at mem
  next free =>
    obtain ⟨u,hu,e⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨by simpa [List.mem_finRange] using hj,.inl free,?_⟩
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_filter,decide_eq_true_eq] at ha
    split at mem
    next zero =>
      simp only [List.mem_singleton] at mem
      simp only [weight,ha.2] at zero
      rw [mem,massLin,zero]; grind
    next =>
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      simp only [List.mem_filter,decide_eq_true_eq] at hb
      simp only [massLin,weight,ha.2,hb.2]; grind

theorem activate (p : Public Data F) (g : Claim Data F) (v : Scales F) (ban is : List Pad)
    (f : Z F → F) (lin : Lin f) (i : Pad) (hi : i ∉ ban) (free : i ∉ is)
    (base : f (column p v i) = 0) (sep : Separates p g f i) :
    ∃ w, (i,w) ∈ options p g v ban is ∧ f (column p w i) ≠ 0 := by
  have use (w) (hw : w ∈ tweaks p g v i) : (i,w) ∈ options p g v ban is := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,by simp [hi,List.mem_finRange],by
      rw [ite_eq_right free]; exact List.mem_map.mpr ⟨w,hw,rfl⟩⟩
  obtain ⟨a,ha,h⟩ := sep
  have single (j : Data) (hj : p.mixer.anchor j = i) (z : weight p g j = 0)
      (nz : coeffAt f j ≠ 0) :
      ∃ w, (i,w) ∈ options p g v ban is ∧ f (column p w i) ≠ 0 := by
    refine ⟨axpy 1 (unitVec j) v,use _ (List.mem_flatMap.mpr
      ⟨j,by simp [dataMem,hj],by simp [z]⟩),?_⟩
    have eq := pairColumn p v i j j hj hj 1 0
    have zz {I : Type} (x y : I → F) : axpy 0 x y = y := by funext k; unfold axpy; grind
    rw [zz,zz] at eq
    rw [eq,lin,base]; unfold coeffAt at nz; grind
  rcases h with ⟨zero,nz⟩ | ⟨b,hb,ne⟩
  · exact single a ha zero nz
  by_cases z : weight p g a = 0
  · exact single a ha z (by grind)
  refine ⟨axpy (weight p g b) (unitVec a) (axpy (weight p g a) (unitVec b) v),
    use _ (List.mem_flatMap.mpr ⟨a,by simp [dataMem,ha],?_⟩),?_⟩
  · rw [ite_eq_right z]; exact List.mem_map.mpr ⟨b,by simp [dataMem,hb],rfl⟩
  · rw [pairColumn p v i a b ha hb,lin,lin,base]
    unfold coeffAt at ne; grind

omit [DecidableEq F] in
theorem onlyPads (f : Z F → F) (lin : Lin f) (h : ∀ j, coeffAt f j = 0)
    (z w : Z F) (eq : ∀ i, z (.inl i) = w (.inl i)) : f z = f w := by
  have zero : f (axpy 1 z w) = 0 := by
    have eqv : axpy 1 z w = fun j => Sum.elim (fun _ => 0)
        (fun a => z (.inr a) + w (.inr a)) j := by
      funext j; cases j <;> simp [axpy,eq] <;> grind
    rw [eqv]
    apply zeroOnBasis dataSlots (fun x => f (fun j => Sum.elim (fun _ => 0) x j))
      _ _ (fun j => z (.inr j) + w (.inr j)) (fun j hj => (hj (dataMem j)).elim)
    · intro k a b
      rw [← lin]
      congr 1
      funext i; cases i <;> simp [axpy] <;> grind
    · intro j
      refine Eq.trans ?_ (h j); unfold coeffAt
      congr 1
      funext i; cases i <;> simp [unitVec]
  rw [lin] at zero; grind

#print axioms activate

end Layer.Direct.Witness
