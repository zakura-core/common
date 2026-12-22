/- Encode the functional by its initial pad coefficients. Count additional live pads separately. -/
import W375WordMoments
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def prefixPads (n : Fin 2049) := (List.finRange n.val).map fun j => (⟨j.val,by omega⟩ : Pad)

def usedPrefix (n : Fin 2049) (f : Z F → F) :=
  (prefixPads n).filter fun i => f (unitVec (.inl i)) != 0

def recordPads (is : List Pad) (f : Z F → F) :=
  is.map fun i => f (unitVec (.inl i))

theorem codeUnique (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 39) (n : Fin 2049) (fit : 16*xs.length ≤ n.val) (qs : List (Q F))
    (rows : ∀ q ∈ qs, LaneMoments bits xs (fun z => dot z q.row))
    (f g : Z F → F) (hf : InRows qs f) (hg : InRows qs g)
    (same : usedPrefix n f = usedPrefix n g)
    (eq : recordPads (usedPrefix n f) f = recordPads (usedPrefix n f) g) : f = g := by
  let u := fun z => f z + g z
  have hu : InRows qs u := by
    constructor
    · intro k a b; unfold u; rw [hf.1,hg.1]; grind
    · intro z hz; unfold u; rw [hf.2 z hz,hg.2 z hz]; grind
  have zero : ∀ i : Pad, i.val < 16*xs.length → u (unitVec (.inl i)) = 0 := by
    intro i hi
    have mem : i ∈ prefixPads n := List.mem_map.mpr ⟨⟨i.val,by omega⟩,List.mem_finRange _,rfl⟩
    unfold u
    by_cases yes : i ∈ usedPrefix n f
    · have a := List.map_inj_left.mp eq i yes
      change f (unitVec (.inl i)) = g (unitVec (.inl i)) at a
      grind
    · have no := yes
      rw [same] at no
      simp only [usedPrefix,List.mem_filter,mem,true_and,bne_iff_ne,not_not] at yes no
      rw [yes,no]; grind
  have h := prefixDetermines bits reg xs cap u hu.1 (inLaneSpan bits xs qs rows u hu) zero
  funext z; specialize h z; unfold u at h; grind

omit [DecidableEq F] in
theorem extraPads (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 16) (f : Z F → F)
    (traceF : LaneMoments bits xs f) (data : ∃ j, coeffAt f j ≠ 0) :
    ∃ ps : List Pad, ps.Nodup ∧ ps.length = 7 ∧
      ∀ i ∈ ps, 256 ≤ i.val ∧ f (unitVec (.inl i)) ≠ 0 := by
  obtain ⟨⟨b,t⟩,liveK⟩ := data
  let l := residue t
  let k := (b.val+8)*16+t.val/16
  obtain ⟨T,h,eq⟩ := traceF l
  have nz : T (fun x => novel bits x 12 k) ≠ 0 := by
    rw [← eq k (by unfold k; omega)]
    unfold valueAt
    rw [show 16*k+l.val = (b.val+8)*256+t.val by unfold k l residue; simp only; omega,wordData]
    exact liveK
  have existsPad (a : Fin 7) :
      ∃ i : Pad, i.val/256 = a.val+1 ∧ f (unitVec (.inl i)) ≠ 0 := by
    obtain ⟨j,hj,ne⟩ := chunkLive bits reg xs 4 (by decide) cap T h k (by unfold k; omega)
      (by unfold k; omega) nz (a.val+1) (by omega)
    rw [← eq _ (by omega)] at ne
    unfold valueAt at ne
    rw [wordPad _ (by omega)] at ne
    exact ⟨_,by simp only; omega,ne⟩
  let pick := fun a => Classical.choose (existsPad a)
  have spec (a : Fin 7) : (pick a).val/256 = a.val+1 ∧ f (unitVec (.inl (pick a))) ≠ 0 :=
    Classical.choose_spec (existsPad a)
  refine ⟨(List.finRange 7).map pick,?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b ne e
    have x := (spec a).1; rw [e] at x
    have y := (spec b).1
    exact ne (Fin.ext (by omega))
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨by have := (spec a).1; omega,(spec a).2⟩

#print axioms extraPads


def Surplus (n : Fin 2049) (t : Nat) (f : Z F → F) :=
  ∃ ps : List Pad, ps.Nodup ∧ ps.length = t+1 ∧
    ∀ i ∈ ps, n.val ≤ i.val ∧ f (unitVec (.inl i)) ≠ 0

theorem prefixLoaded (p : Public Data F) (v : Scales F) (n : Fin 2049) (t : Nat)
    (f : Z F → F) (lin : Lin f) (more : Surplus n t f) (i : Pad) (miss : Vanishes p v f i) :
    ∃ is : List Pad, is.Nodup ∧ (usedPrefix n f).length + t ≤ is.length ∧
      ∀ j ∈ is, Loaded p f j ∧ j ≠ i := by
  obtain ⟨ps,nd,len,extra⟩ := more
  have low (j : Pad) (hj : j ∈ usedPrefix n f) :
      j.val < n.val ∧ f (unitVec (.inl j)) ≠ 0 := by
    obtain ⟨mem,nz⟩ := List.mem_filter.mp hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨k.isLt,bne_iff_ne.mp nz⟩
  let activePads := usedPrefix n f ++ ps
  have uniq : activePads.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.Nodup.sublist List.filter_sublist ?_,nd,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro a b ne e; exact ne (Fin.ext (congrArg (fun i : Pad => i.val) e))
    · intro a ha b hb e
      subst b
      exact Nat.not_lt_of_le (extra a hb).1 (low a ha).1
  refine ⟨activePads.erase i,uniq.erase i,?_,?_⟩
  · have size : activePads.length = (usedPrefix n f).length + (t+1) := by
      unfold activePads; rw [List.length_append,len]
    by_cases mem : i ∈ activePads
    · rw [List.length_erase_of_mem mem]; omega
    · rw [List.erase_of_not_mem mem]; omega
  · intro j hj
    have ne : j ≠ i := by intro e; subst j; exact uniq.not_mem_erase hj
    refine ⟨?_,ne⟩
    apply Classical.byContradiction
    intro empty
    have z := (unloadedColumn p v f lin j empty).symm.trans (miss j ne)
    rcases List.mem_append.mp (List.mem_of_mem_erase hj) with a|b
    · exact (low j a).2 z
    · exact (extra j b).2 z

#print axioms prefixLoaded

end Layer.Direct.Witness
