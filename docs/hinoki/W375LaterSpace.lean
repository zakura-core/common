/- The shortened row space, including all its data addresses, fits the same column set. -/
import W375LaterPatterns
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide fixed coords dataSlots masks

theorem shortenSilent (js : List (Addr Data)) (qs : List (Q F)) (z : Z F)
    (h : Silent qs z ∨ ∃ j ∈ js, z = unitVec j) : Silent (shorten js qs) z := by
  induction js generalizing qs with
  | nil =>
    rcases h with quiet|⟨_,m,_⟩
    · exact fun q hq => quiet q (List.mem_filter.mp hq).1
    · contradiction
  | cons j js ih =>
    have casesZ : (Silent qs z ∨ z = unitVec j) ∨ ∃ k ∈ js, z = unitVec k := by
      rcases h with quiet|⟨k,m,eq⟩
      · exact .inl (.inl quiet)
      rcases List.mem_cons.mp m with rfl|hk
      · exact .inl (.inr eq)
      · exact .inr ⟨k,hk,eq⟩
    rw [shorten]
    cases e : qs.find? (fun q => reading j q != 0) with
    | none =>
      apply ih
      rcases casesZ with (quiet|rfl)|rest
      · exact .inl quiet
      · left; intro q hq
        change reading j q = 0
        simpa using List.find?_eq_none.mp e q hq
      · exact .inr rest
    | some q =>
      apply ih
      rcases casesZ with head|tail
      · left; intro u hu
        obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
        simp only [eliminate,combine,linRow]
        rcases head with quiet|rfl
        · rw [quiet t mt,quiet q (List.mem_of_find?_eq_some e)]; grind
        · have nz : reading j q ≠ 0 := by simpa using List.find?_some e
          have := Field.inv_mul_cancel nz
          unfold reading at *; grind
      · exact .inr tail

open scoped Classical in
noncomputable def allDirections (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (a : Alphabet F) :=
  uniqueList ((forms a (shortened bits d r bs)).filter fun f => decide (InRows (shortened bits d r bs) f))

theorem directionIff (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (a : Alphabet F) (f : Z F → F) :
    f ∈ allDirections bits d r bs a ↔ InRows (shortened bits d r bs) f := by
  simp only [allDirections,uniqueMem,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨represented _ _ _ h,h⟩⟩

theorem familyRows (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (a : Alphabet F) (f : Z F → F) (hf : f ∈ allDirections bits d r bs a) :
    InRows (fixed (wide bits d (fun _ => 0))) f ∧ lands bs (live f dataSlots) r := by
  have sub := (directionIff _ _ _ _ _ _).mp hf
  refine ⟨⟨sub.1,fun z hz => sub.2 z (shortenSilent _ _ _ (.inl hz))⟩,?_⟩
  intro j hj
  apply Classical.byContradiction
  intro away
  exact (bne_iff_ne.mp (List.mem_filter.mp hj).2) (sub.2 _ (shortenSilent _ _ _
    (.inr ⟨.inr j,List.mem_filter.mpr ⟨memCoords _,_root_.decide_eq_true away⟩,rfl⟩)))

theorem familySize (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (a : Alphabet F) :
    (candidates (directions a bits d) bs r).length ≤ (allDirections bits d r bs a).length := by
  have nd : (candidates (directions a bits d) bs r).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.Nodup.sublist List.filter_sublist (uniqueNodup _))
  exact nd.length_le_of_subset fun f hf =>
    (directionIff _ _ _ _ _ _).mpr (candidateRows bits d a r bs f hf).1

def activeData (ts : List (Q F)) :=
  dataSlots.filter fun j => ts.any fun q => probe j q != 0

theorem allLive (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad) (a : Alphabet F) :
    familyLive (allDirections bits d r bs a) dataSlots =
      activeData (shortened bits d r bs) := by
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,directionIff,bne_iff_ne]
  constructor
  · rintro ⟨f,hf,nz⟩
    apply Classical.byContradiction
    intro no
    exact nz (hf.2 _ (fun q hq => Classical.byContradiction fun ne => no ⟨q,hq,ne⟩))
  · rintro ⟨q,hq,nz⟩
    exact ⟨fun z => dot z q.row,⟨fun _ _ _ => dotAdd _ _ _ _,fun z hz => hz q hq⟩,nz⟩

#print axioms allLive

end Layer.Direct.Witness
