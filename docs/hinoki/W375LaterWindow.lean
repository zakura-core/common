/- The remaining test only needs the support of shortened rows and the draw and placement. -/
import W375LaterCode
import W375LaterSpread
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 800
attribute [local irreducible] dataSlots wide fixed masks coords

-- A large family must remain distinguishable using every single lane.
theorem laneMinimum (bits : Nat → F) (d : Draws F) (good : Interior d) (r : Raw)
    (e : Experiment F) (bs : List Pad) (mb : bs ∈ masks)
    (bad : ¬capacity bs.length (candidates (directions e.field bits d) bs r).length)
    (l : Fin 16) : bs.length - 564 ≤ (slice (possible bits d r bs) l).length := by
  have a := Nat.le_trans (familySize bits d r bs e.field) (commonCode bits d good r bs l e)
  apply Nat.le_of_not_lt
  intro few
  exact bad (capacityFromLength _ _ _ (maskSpec _ mb).2.2 a (by omega))

omit [IsCharP F 2] in
theorem laneLimit (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (few : (activeData (shortened bits d r bs)).length < supportCut bs.length)
    (each : ∀ l, bs.length - 564 ≤ (slice (possible bits d r bs) l).length) :
    bs.length ≤ 921 := by
  have a := sumLe (List.finRange 16) (fun _ => bs.length-564)
    (fun l => (slice (possible bits d r bs) l).length) (fun l _ => each l)
  rw [slicesTotal] at a
  simp only [tally,Schedule.sumConst,List.length_finRange,possible,List.length_append,
    List.length_map] at a
  unfold supportCut at few
  split at few <;> omega

def visible (ts : List (Q F)) (a : Addr Data) := ∃ q ∈ ts, reading a q ≠ 0

def possiblePairs (r : Raw) (bs : List Pad) (ts : List (Q F)) :=
  (∃ k ∈ dataSlots, visible ts (.inr k)) ∧
  ∃ i ∈ bs, ∀ j ∈ bs, j ≠ i →
    ∃ a b : Addr Data, visible ts a ∧ visible ts b ∧ a ≠ b ∧
      Sum.elim id (RandomMixer.anchor r) a = j ∧ Sum.elim id (RandomMixer.anchor r) b = j

theorem candidatePairs (bits : Nat → F) (d : Draws F) (r : Raw) (e : Experiment F)
    (bs : List Pad) (bad : ¬capacity bs.length (candidates (directions e.field bits d) bs r).length) :
    possiblePairs r bs (maskRows bits d r bs) := by
  classical
  have someF : ∃ f, f ∈ candidates (directions e.field bits d) bs r := by
    cases eq : candidates (directions e.field bits d) bs r with
    | nil => rw [eq] at bad; exact (bad (by simp [capacity])).elim
    | cons f fs => exact ⟨f,by simp⟩
  obtain ⟨f,hf⟩ := someF
  have inside := (candidateRows bits d e.field r bs f hf).1
  have hit (a : Addr Data) (nz : f (unitVec a) ≠ 0) : visible (maskRows bits d r bs) a := by
    apply Classical.byContradiction
    intro no
    apply nz
    apply inside.2
    apply retain
    exact fun q hq => Classical.byContradiction fun ne => no ⟨q,hq,ne⟩
  have seen (a : Addr Data) (m : a ∈ activeInputs f) : visible (maskRows bits d r bs) a := by
    apply hit
    rcases List.mem_append.mp m with h|h <;>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h <;> exact bne_iff_ne.mp (List.mem_filter.mp hi).2
  obtain ⟨k,_,_,one⟩ := (directionSpec e.field bits d f
    (List.mem_filter.mp (List.mem_filter.mp hf).1).1).2.2.2
  refine ⟨⟨k,dataMem _,hit _ (by change coeffAt f k ≠ 0; rw [one]; grind)⟩,?_⟩
  simp only [candidates,List.mem_filter,decide_eq_true_eq] at hf
  obtain ⟨i,hi,all⟩ := hf.2.2
  refine ⟨i,hi,?_⟩
  intro j hj ne
  obtain ⟨a,b,ha,hb,diff,x,y⟩ := (all j hj ne).2
  exact ⟨a,b,seen _ ha,seen _ hb,diff,x,y⟩

def smallSpace (bits : Nat → F) (d : Draws F) (r : Raw) :=
  ∃ bs ∈ masks, rankMask bits d r bs ∧ possiblePairs r bs (maskRows bits d r bs) ∧
    (activeData (shortened bits d r bs)).length < supportCut bs.length ∧
    (Interior d → bs.length ≤ 921 ∧
      ∀ l, bs.length - 564 ≤ (slice (possible bits d r bs) l).length)

theorem excessSmall (bits : Nat → F) (d : Draws F) (r : Raw) (e : Experiment F)
    (h : Excess bits e.field d r) :
    (∃ bs ∈ masks, crowdedMask bits e d bs r) ∨ smallSpace bits d r := by
  obtain ⟨bs,mb,bad⟩ := h
  by_cases few : (activeData (shortened bits d r bs)).length < supportCut bs.length
  · refine .inr ⟨bs,mb,excessMask bits d r e bs mb bad,candidatePairs bits d r e bs bad,few,?_⟩
    intro good
    have each := laneMinimum bits d good r e bs mb bad
    exact ⟨laneLimit bits d r bs few each,each⟩
  · exact .inl ⟨bs,mb,bad,by omega⟩

#print axioms excessSmall


noncomputable def smallWords (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => count s.raw (smallSpace bits d)

theorem excessBound (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^256 * excessWords bits s e ≤ e.draws.length * s.raw.length + 2^256 * smallWords bits s e := by
  unfold excessWords smallWords
  generalize e.draws = ds
  induction ds with
  | nil => simp [tally]
  | cons d ds ih =>
    have a := eitherCount s.raw (fun r => ∃ bs ∈ masks, crowdedMask bits e d bs r)
      (smallSpace bits d) (Excess bits e.field d) (fun r => excessSmall bits d r e)
    have b := crowdedMasks bits d s e
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.succ_mul ds.length]; omega

theorem smallAllowance (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^13 * laterAllowance bits s e ≤ (2^13+1) * samples s e +
      2^256 * (smallWords bits s e * s.scales.values.length) := by
  have b := Nat.mul_le_mul_right s.scales.values.length (excessBound bits s e)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc (2^256),
    Nat.mul_comm e.draws.length,Nat.mul_assoc s.raw.length] at b
  have a : laterAllowance bits s e ≤ samples s e +
      2^243 * (excessWords bits s e * s.scales.values.length) := Nat.min_le_right _ _
  unfold samples at *
  omega

theorem laterCancellation (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^241 * eventMass s e (OutsideCancel p bits) ≤ samples s e +
      2^241 * (smallWords bits s e * s.scales.values.length) := by
  have := smallAllowance bits s e
  have := outsideBudget p bits s e
  omega

theorem fixedCancellation (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^195 * eventMass s e (fun d r v => ¬∀ g, FixedReady (base p r) g v bits d) ≤
      samples s e + 2^195 * (smallWords bits s e * s.scales.values.length) := by
  have := smallAllowance bits s e
  have := fixedLaterBudget p bits enc s e
  omega

#print axioms laterCancellation
#print axioms fixedCancellation

end Layer.Direct.Witness
