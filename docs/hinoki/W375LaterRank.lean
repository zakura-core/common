/- An alternative sufficient test computed by linear elimination on the actual fixed rows. -/
import W375LaterShorten
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide fixed dataSlots masks coords

def independentRows : List (Q F) → List (Q F)
  | [] => []
  | q::qs =>
    let rest := independentRows qs
    match pickCoord (projectRows rest) q with
    | none => rest
    | some _ => q :: rest

theorem retain (qs : List (Q F)) (z : Z F) (h : Silent (independentRows qs) z) :
    Silent qs z := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    rw [independentRows] at h
    cases e : pickCoord (projectRows (independentRows qs)) q with
    | none =>
      simp only [e] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|m
      · exact redundant (projection _) e z h
      · exact ih h _ m
    | some j =>
      simp only [e] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|m
      · exact h _ (by simp)
      · exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ m

def maskRows (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad) :=
  independentRows (shortened bits d r bs)

theorem maskDimension (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (e : Experiment F) :
    (candidates (directions e.field bits d) bs r).length ≤
      (2^128)^(maskRows bits d r bs).length := by
  have nd : (candidates (directions e.field bits d) bs r).Nodup :=
    List.Nodup.sublist List.filter_sublist
      (List.Nodup.sublist List.filter_sublist (uniqueNodup _))
  rw [← e.size,← formCount]
  apply nd.length_le_of_subset
  intro f hf
  have h := (candidateRows bits d e.field r bs f hf).1
  exact represented _ _ f ⟨h.1,fun z hz => h.2 z (retain _ z hz)⟩

theorem capacityFromLength (m k x : Nat) (cap : m ≤ 1252) (size : x ≤ (2^128)^k)
    (room : 256 + min 2048 (11*m+11) + 128*k ≤ 128*(m-1)) : capacity m x := by
  have a := scaleRatio k (m-1) (244 + min 2048 (11*m+11)) (x*m)
    ((2^128-1)^(m-1)) (by omega) (by omega) (by
      rw [Nat.mul_comm _ (x*m),← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul size (by omega)))
  exact a

-- Each surviving column needs a data coordinate. A combination from
-- just the first stage was already counted in firstStageBudget.
def rankMask (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad) :=
    let ts := maskRows bits d r bs
    128*(bs.length-1) < 256 + min 2048 (11*bs.length+11) + 128*ts.length ∧
    (∃ q ∈ ts, pickCoord (projectRows (selectedRows bits d (outerPoints bits d))) q ≠ none) ∧
    ∃ i ∈ bs, ∀ j ∈ bs, j ≠ i → ∃ k ∈ dataSlots, RandomMixer.anchor r k = j ∧
      ∃ q ∈ ts, probe k q ≠ 0

def rankRisk (bits : Nat → F) (d : Draws F) (r : Raw) :=
  ∃ bs ∈ masks, rankMask bits d r bs

theorem excessMask (bits : Nat → F) (d : Draws F) (r : Raw) (e : Experiment F)
    (bs : List Pad) (mb : bs ∈ masks)
    (bad : ¬capacity bs.length (candidates (directions e.field bits d) bs r).length) :
    rankMask bits d r bs := by
  classical
  have someF : ∃ f, f ∈ candidates (directions e.field bits d) bs r := by
    cases eq : candidates (directions e.field bits d) bs r with
    | nil => rw [eq] at bad; exact (bad (by simp [capacity])).elim
    | cons f fs => exact ⟨f,by simp⟩
  obtain ⟨f,hf⟩ := someF
  obtain ⟨inside,other⟩ := candidateRows bits d e.field r bs f hf
  have kill (z : Z F) (hz : Silent (maskRows bits d r bs) z) : f z = 0 :=
    inside.2 z (retain _ z hz)
  refine ⟨?_,?_,?_⟩
  · exact Nat.lt_of_not_le fun room => bad (capacityFromLength _ _ _
      (maskSpec bs mb).2.2 (maskDimension bits d r bs e) room)
  · apply Classical.byContradiction
    intro no
    apply other
    refine ⟨inside.1,?_⟩
    intro z hz; apply kill
    intro q hq
    exact redundant (projection _) (Classical.byContradiction fun ne => no ⟨q,hq,ne⟩) z hz
  · simp only [candidates,List.mem_filter,decide_eq_true_eq] at hf
    obtain ⟨i,hi,hit⟩ := hf.2.2
    refine ⟨i,hi,?_⟩
    intro j hj ne
    obtain ⟨k,hk,eq⟩ := (hit j hj ne).1
    refine ⟨k,dataMem _,eq,?_⟩
    apply Classical.byContradiction
    intro no
    exact (bne_iff_ne.mp (List.mem_filter.mp hk).2) (kill _ (fun q hq =>
      Classical.byContradiction fun nz => no ⟨q,hq,nz⟩))

theorem excessRank (bits : Nat → F) (d : Draws F) (r : Raw) (e : Experiment F)
    (h : Excess bits e.field d r) : rankRisk bits d r := by
  obtain ⟨bs,mb,bad⟩ := h
  exact ⟨bs,mb,excessMask bits d r e bs mb bad⟩

#print axioms excessRank


noncomputable def rankWords (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => count s.raw (rankRisk bits d)

theorem rankAllowance (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    laterAllowance bits s e ≤ samples s e +
      2^243 * (rankWords bits s e * s.scales.values.length) := by
  have le : excessWords bits s e ≤ rankWords bits s e :=
    sumLe _ _ _ (fun d _ => monotoneCount _ _ _ (fun r h => excessRank bits d r e h))
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)) _)

theorem outsideRankBudget (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^243 * eventMass s e (OutsideCancel p bits) ≤
      3 * samples s e + 2^243 * (rankWords bits s e * s.scales.values.length) := by
  have := rankAllowance bits s e
  have := outsideBudget p bits s e
  omega

-- The exceptional count has no scale coordinate. The conclusion is
-- simultaneous over all public claims, including the extended target.
theorem fixedRankBudget (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^195 * eventMass s e (fun d r v => ¬∀ g, FixedReady (base p r) g v bits d) ≤
      samples s e + 2^195 * (rankWords bits s e * s.scales.values.length) := by
  have := rankAllowance bits s e
  have := fixedLaterBudget p bits enc s e
  omega

#print axioms outsideRankBudget
#print axioms fixedRankBudget

end Layer.Direct.Witness
