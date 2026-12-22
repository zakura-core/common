/- After W375FixedConstruction. On an unused anchor, trying pairs is
   complete even against simultaneous changes of every scale there. -/
import W375FixedConstruction
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Aligned (p : Public Data F) (g : Claim Data F) (f : Z F → F) (i : Pad) :=
  ∃ c : F, ∀ j, p.mixer.anchor j = i → coeffAt f j = c * weight p g j

omit [DecidableEq F] [IsCharP F 2] in
theorem alignedIff (p : Public Data F) (g : Claim Data F) (f : Z F → F) (i : Pad) :
    Aligned p g f i ↔ ¬Separates p g f i := by
  constructor
  · rintro ⟨c,h⟩ ⟨a,ha,hit⟩
    have ea := h a ha
    rcases hit with ⟨z,nz⟩ | ⟨b,hb,ne⟩
    · grind
    · have eb := h b hb; grind
  · intro none
    by_cases nz : ∃ b, p.mixer.anchor b = i ∧ weight p g b ≠ 0
    · obtain ⟨b,hb,ne⟩ := nz
      refine ⟨coeffAt f b * (weight p g b)⁻¹,?_⟩
      intro a ha
      have e : weight p g b * coeffAt f a = weight p g a * coeffAt f b :=
        Classical.byContradiction fun h => none ⟨a,ha,.inr ⟨b,hb,h⟩⟩
      have := Field.inv_mul_cancel ne
      grind
    · refine ⟨0,?_⟩
      intro a ha
      have zero : weight p g a = 0 := Classical.byContradiction fun h => nz ⟨a,ha,h⟩
      have z : coeffAt f a = 0 := Classical.byContradiction fun h => none ⟨a,ha,.inl ⟨zero,h⟩⟩
      grind

def dataOnly (x : Scales F) : Z F := Sum.elim (fun _ => 0) x

omit [DecidableEq F] in
theorem stableColumn (p : Public Data F) (g : Claim Data F) (f : Z F → F) (lin : Lin f)
    (i : Pad) (h : Aligned p g f i) (u w : Scales F) (e : key p g w = key p g u) :
    f (column p w i) = f (column p u i) := by
  obtain ⟨c,hc⟩ := h
  let x := axpy 1 (splice p i w u) u
  have mx : mass p g i x = 0 := by
    unfold x; rw [massLin]; unfold mass; rw [keySplice p g i w u e]; grind
  let localize := fun y : Scales F => fun j => if p.mixer.anchor j = i then y j else 0
  have keep : localize x = x := by
    funext j; simp only [localize,x,splice,axpy]; split <;> grind
  let l := fun y => f (dataOnly y) + c * mass p g i y
  have z : l x = 0 := by
    rw [← keep]
    apply zeroOnBasis dataSlots (fun y => l (localize y)) _ _ x (fun j hj => (hj (dataMem j)).elim)
    · intro k a b; unfold l
      have ld : localize (axpy k a b) = axpy k (localize a) (localize b) := by
        funext j; unfold localize axpy; split <;> grind
      rw [ld]
      have eq : dataOnly (axpy k (localize a) (localize b)) = axpy k (dataOnly (localize a)) (dataOnly (localize b)) := by
        funext j; cases j <;> simp [dataOnly,axpy] <;> grind
      rw [eq,lin,massLin]; grind
    · intro j
      have eq : dataOnly (unitVec (F:=F) j) = unitVec (.inr j) := by
        funext a; cases a <;> simp [dataOnly,unitVec]
      by_cases hj : p.mixer.anchor j = i
      · have a := hc j hj
        have same : localize (unitVec j) = unitVec j := by
          funext k; unfold localize unitVec; grind
        unfold l; rw [same,eq]; simp only [weight,coeffAt,hj] at a; grind
      · have zero : localize (unitVec j) = axpy 1 x x := by
          funext k; unfold localize unitVec axpy; grind
        have dz : dataOnly (axpy 1 x x) = axpy 1 (dataOnly x) (dataOnly x) := by
          funext k; cases k <;> simp [dataOnly,axpy] <;> grind
        unfold l; rw [zero,dz,lin,massLin]; grind
  have d : dataOnly x = axpy 1 (column p w i) (column p u i) := by
    funext j; cases j with
    | inl => simp only [dataOnly,Sum.elim_inl,axpy,column,mix]; grind
    | inr j =>
      by_cases a : p.mixer.anchor j = i
      · simp [dataOnly,x,axpy,splice,column,mix,setScales,a,unitVec] <;> grind
      · simp [dataOnly,x,axpy,splice,column,mix,setScales,a,unitVec,Ne.symm a] <;> grind
  unfold l at z; rw [mx,d,lin] at z; grind


-- If no pivot is found, even an arbitrary reassignment at every
-- unused anchor with the same target cannot produce a pivot.
theorem localComplete (p : Public Data F) (g : Claim Data F) (ban : List Pad)
    (s : Stage F) (qs : List (Q F)) (q : Q F) (none : pickMove p g ban s qs q = .none)
    (w : Scales F) (keyEq : key p g w = key p g s.2)
    (keep : ∀ j, p.mixer.anchor j ∈ s.1 → w j = s.2 j)
    (i : Pad) (hi : i ∉ ban) : gap p s.2 s.1 qs q (column p w i) = 0 := by
  let f := gap p s.2 s.1 qs q
  have lin : Lin f := gapLin _ _ _ _ _
  have miss (u) (hu : (i,u) ∈ options p g s.2 ban s.1) : f (column p u i) = 0 := by
    unfold pickMove at none
    simpa [f] using List.find?_eq_none.mp none (i,u) hu
  have base := miss s.2 (currentMem _ _ _ _ _ i hi)
  by_cases h : i ∈ s.1
  · have e : splice p i w s.2 = s.2 := by
      funext j; unfold splice; split
      next hj => exact keep j (hj ▸ h)
      next => rfl
    rw [← columnSplice p s.2 w i,e]; exact base
  have aligned : Aligned p g f i := by
    apply (alignedIff _ _ _ _).mpr
    intro sep
    obtain ⟨u,hu,nz⟩ := activate p g s.2 ban s.1 f lin i hi h base sep
    exact nz (miss u hu)
  exact (stableColumn p g f lin i aligned _ w keyEq).trans base

#print axioms alignedIff
#print axioms stableColumn
#print axioms localComplete

end Layer.Direct.Witness
