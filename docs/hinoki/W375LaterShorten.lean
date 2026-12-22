/- Eliminate coordinates outside a proposed column set before looking at scales. -/
import W375LaterFixed
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] fixed wide dataSlots coords

def reading (j : Addr Data) (q : Q F) := dot (unitVec j) q.row

-- Retain one generator for every row other than the selected pivot.
-- Removing zero rows also removes all copies of the pivot.
def eliminate (j : Addr Data) (q t : Q F) :=
  combine (reading j t * (reading j q)⁻¹) q t

def nonzeroRows (qs : List (Q F)) :=
  qs.filter fun q => coords.any fun a => reading a q != 0

def shorten : List (Addr Data) → List (Q F) → List (Q F)
  | [], qs => nonzeroRows qs
  | j::js, qs =>
    match qs.find? (fun q => reading j q != 0) with
    | none => shorten js qs
    | some q => shorten js (nonzeroRows (qs.map (eliminate j q)))

theorem keepNonzero (qs : List (Q F)) (f : Z F → F) (hf : InRows qs f) :
    InRows (nonzeroRows qs) f := by
  refine ⟨hf.1,?_⟩
  intro z hz
  apply hf.2
  intro q hq
  by_cases mem : q ∈ nonzeroRows qs
  · exact hz q mem
  · apply zeroOnBasis coords (fun y => dot y q.row) (fun _ _ _ => dotAdd _ _ _ _) _ z
      (fun i hi => (hi (memCoords i)).elim)
    intro j
    apply Classical.byContradiction
    intro ne
    exact mem (List.mem_filter.mpr ⟨hq,List.any_eq_true.mpr
      ⟨j,memCoords _,bne_iff_ne.mpr ne⟩⟩)

theorem shortenKeeps (js : List (Addr Data)) (qs : List (Q F)) (f : Z F → F)
    (h : InRows qs f) (zero : ∀ j ∈ js, f (unitVec j) = 0) :
    InRows (shorten js qs) f := by
  induction js generalizing qs with
  | nil => exact keepNonzero qs f h
  | cons j js ih =>
    have tail := fun a (m : a ∈ js) => zero a (List.mem_cons_of_mem _ m)
    rw [shorten]
    cases eq : qs.find? (fun q => reading j q != 0) with
    | none => exact ih qs h tail
    | some q =>
      apply ih _ _ tail
      apply keepNonzero
      refine ⟨h.1,?_⟩
      intro z hz
      let k := dot z q.row * (reading j q)⁻¹
      have hit := h.2 (axpy k (unitVec j) z) (by
        intro t ht; rw [dotAdd]
        have e := hz _ (List.mem_map_of_mem (f := eliminate j q) ht)
        simp only [eliminate,combine,linRow,reading] at e
        unfold k reading; grind)
      rw [h.1,zero j (by simp)] at hit; grind

def offMask (r : Raw) (bs : List Pad) :=
  coords.filter fun a => decide (Sum.elim id (RandomMixer.anchor r) a ∉ bs)

def shortened (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad) :=
  shorten (offMask r bs) (fixed (wide bits d (fun _ => 0)))

theorem candidateRows (bits : Nat → F) (d : Draws F) (a : Alphabet F) (r : Raw)
    (bs : List Pad) (f : Z F → F) (hf : f ∈ candidates (directions a bits d) bs r) :
    InRows (shortened bits d r bs) f ∧ ¬InRows (selectedRows bits d (outerPoints bits d)) f := by
  classical
  have lin := (directionSpec a bits d f (List.mem_filter.mp (List.mem_filter.mp hf).1).1).1
  simp only [candidates,fitting,List.mem_filter,decide_eq_true_eq] at hf
  obtain ⟨⟨mem,fit⟩,land,_⟩ := hf
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((uniqueMem _ _).mp mem)
  have h : Later bits d g := of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨c,nz,eq,_⟩ := normalizeSpec g h.2.1
  constructor
  · apply shortenKeeps
    · refine ⟨lin,?_⟩
      intro z hz; rw [eq,h.1.2 z hz]; grind
    · intro j hj
      have out := _root_.of_decide_eq_true (List.mem_filter.mp hj).2
      apply Classical.byContradiction
      intro ne
      cases j with
      | inl i => exact out (fit.1 (List.mem_filter.mpr ⟨List.mem_finRange i,bne_iff_ne.mpr ne⟩))
      | inr k => exact out (land k (List.mem_filter.mpr ⟨dataMem _,bne_iff_ne.mpr ne⟩))
  · intro sub
    apply h.2.2.2.2
    refine ⟨h.1.1,?_⟩
    intro z hz
    have e := sub.2 z hz
    rw [eq] at e
    exact Classical.byContradiction fun ne => productNZ nz ne e

#print axioms candidateRows

end Layer.Direct.Witness
