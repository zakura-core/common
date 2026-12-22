/- A nonzero scale rules out a single live input at any constrained column. -/
import W375LaterDirections
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] dataSlots

def activeInputs (f : Z F → F) : List (Addr Data) :=
  (padSupport f).map Sum.inl ++ (live f dataSlots).map Sum.inr

def attached (p : Public Data F) : Addr Data → Pad :=
  Sum.elim id p.mixer.anchor

def Paired (p : Public Data F) (f : Z F → F) (j : Pad) :=
  ∃ a b : Addr Data, a ∈ activeInputs f ∧ b ∈ activeInputs f ∧ a ≠ b ∧
    attached p a = j ∧ attached p b = j

theorem pairedColumn (p : Public Data F) (v : Scales F) (valid : Valid v)
    (f : Z F → F) (lin : Lin f) (j : Pad) (load : Loaded p f j)
    (zero : f (column p v j) = 0) : Paired p f j := by
  obtain ⟨k,hit,nz⟩ := load
  have liveK : Sum.inr k ∈ activeInputs f := List.mem_append_right _
    (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨dataMem _,bne_iff_ne.mpr nz⟩,rfl⟩)
  apply Classical.byContradiction
  intro no
  have emptyPad : f (unitVec (.inl j)) = 0 := by
    apply Classical.byContradiction
    intro ne
    exact no ⟨.inr k,.inl j,liveK,List.mem_append_left _ (List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr ne⟩,rfl⟩),
      by simp,hit,rfl⟩
  let g := fun z : Z F => f z + coeffAt f k * z (.inr k)
  have lg : Lin g := by intro c x y; unfold g; rw [lin]; simp only [axpy]; grind
  have empty : ¬Loaded p g j := by
    rintro ⟨l,hl,ne⟩
    by_cases same : l = k
    · subst l; apply ne; simp only [coeffAt,g,unitVec,ite_true]; grind
    · have nl : coeffAt f l ≠ 0 := by
        intro h; apply ne
        change coeffAt f l + coeffAt f k * (unitVec (.inr l) : Z F) (.inr k) = 0
        rw [h]; simp [unitVec]; grind
      exact no ⟨.inr k,.inr l,liveK,List.mem_append_right _ (List.mem_map.mpr
        ⟨l,List.mem_filter.mpr ⟨dataMem _,bne_iff_ne.mpr nl⟩,rfl⟩),
        by simp [Ne.symm same],hit,hl⟩
  have e := unloadedColumn p v g lg j empty
  unfold g at e
  rw [zero,emptyPad] at e
  have atK : column p v j (.inr k) = v k := by
    simp [column,mix,setScales,unitVec,hit]; grind
  rw [atK] at e
  have prod := productNZ nz (valid k)
  simp only [unitVec,reduceCtorEq,ite_false] at e
  grind

omit [IsCharP F 2] in
theorem pairSize (p : Public Data F) (f : Z F → F) (bs : List Pad)
    (nd : bs.Nodup) (pairs : ∀ j ∈ bs, Paired p f j) :
    bs.length * 2 ≤ (padSupport f).length + (live f dataSlots).length := by
  have pick (j : Pad) : ∃ u : Fin 2 → Addr Data, j ∈ bs →
      (∀ t, u t ∈ activeInputs f ∧ attached p (u t) = j) ∧ u 0 ≠ u 1 := by
    by_cases h : j ∈ bs
    · obtain ⟨a,b,ha,hb,ne,x,y⟩ := pairs j h
      refine ⟨fun t => if t = 0 then a else b,fun _ => ⟨?_,by simpa using ne⟩⟩
      intro t; simp only; split
      · exact ⟨ha,x⟩
      · exact ⟨hb,y⟩
    · exact ⟨fun _ => .inl j,fun m => (h m).elim⟩
  let src := Salted.pairs bs (fun _ => List.finRange 2)
  let send := fun t : Pad × Fin 2 => Classical.choose (pick t.1) t.2
  have spec (t : Pad × Fin 2) (ht : t ∈ src) :
      send t ∈ activeInputs f ∧ attached p (send t) = t.1 :=
    (Classical.choose_spec (pick t.1) (Salted.memPairs.mp ht).1).1 _
  have uniq : (src.map send).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (Salted.distinctPairs _ _ nd (List.nodup_finRange _))
    rintro ⟨j,a⟩ ⟨k,b⟩ hj hk ne eq
    have e : j = k := (spec _ hj).2.symm.trans ((congrArg (attached p) eq).trans (spec _ hk).2)
    subst k
    have diff := (Classical.choose_spec (pick j) (Salted.memPairs.mp hj).1).2
    simp only [send] at eq
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> grind
  have le := uniq.length_le_of_subset (l₂:=activeInputs f) (by
    intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; exact (spec _ ht).1)
  simpa only [src,List.length_map,Salted.countPairs,List.length_finRange,activeInputs,
    List.length_append] using le

#print axioms pairedColumn
#print axioms pairSize

end Layer.Direct.Witness
