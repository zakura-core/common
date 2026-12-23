/- After W375FixedResidual. One independent nonzero scale per distinct
   anchor suffices. The list of anchors is fixed before counting scales. -/
import W375FixedResidual
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def putScale (v : Scales F) (j : Data) (x : F) : Scales F :=
  fun k => if k = j then x else v k

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem elsewhere (u v : Scales F) (j : Data) (x y : F)
    (eq : putScale u j x = putScale v j y) (k : Data) (ne : k ≠ j) : u k = v k := by
  simpa [putScale,ne] using congrFun eq k

omit [DecidableEq F] in
theorem restoreScale (p : Public Data F) (f : Z F → F) (lin : Lin f)
    (j : Data) (nz : coeffAt f j ≠ 0) (u v : Scales F) (x y : F)
    (eq : putScale u j x = putScale v j y)
    (hu : f (column p u (p.mixer.anchor j)) = 0)
    (hv : f (column p v (p.mixer.anchor j)) = 0) : u = v ∧ x = y := by
  have xy : x = y := by simpa [putScale] using congrFun eq j
  let i := p.mixer.anchor j
  have e : column p u i = axpy (u j + v j) (unitVec (.inr j)) (column p v i) := by
    funext a; cases a with
    | inl => simp [axpy,unitVec,column,mix] <;> grind
    | inr k =>
      by_cases h : k = j
      · subst k; simp [i,column,mix,setScales,axpy,unitVec]; grind
      · simp [column,mix,setScales,axpy,unitVec,Ne.symm h,elsewhere u v j x y eq k h] <;> grind
  change f (column p u i) = 0 at hu
  rw [e,lin,hv] at hu
  have inv := Field.inv_mul_cancel nz
  unfold coeffAt at nz inv
  refine ⟨?_,xy⟩
  funext k; by_cases h : k = j
  · subst k; grind
  · exact elsewhere u v j x y eq k h

def Kill (p : Public Data F) (f : Z F → F) (is : List Pad) (v : Scales F) :=
  ∀ i ∈ is, f (column p v i) = 0

def Loaded (p : Public Data F) (f : Z F → F) (i : Pad) :=
  ∃ j, p.mixer.anchor j = i ∧ coeffAt f j ≠ 0

omit [DecidableEq F] in
theorem oneScale (p : Public Data F) (f : Z F → F) (lin : Lin f) (a : Alphabet F)
    (s : Accepted F) (i : Pad) (is : List Pad) (fresh : i ∉ is) (load : Loaded p f i) :
    (a.elems.length - 1) * count s.values (Kill p f (i::is)) ≤ count s.values (Kill p f is) := by
  classical
  obtain ⟨j,rfl,nz⟩ := load
  let bad := s.values.filter fun v => decide (Kill p f (p.mixer.anchor j::is) v)
  let src := Salted.pairs bad (fun _ => a.elems.erase 0)
  let send := fun t : Scales F × F => putScale t.1 j t.2
  have hit (v x) (h : (v,x) ∈ src) : Kill p f (p.mixer.anchor j::is) v :=
    of_decide_eq_true (List.mem_filter.mp (Salted.memPairs.mp h).1).2
  have nd : (src.map send).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (Salted.distinctPairs bad (a.elems.erase 0)
      (List.Nodup.sublist List.filter_sublist s.unique) (a.nd.erase 0))
    rintro ⟨u,x⟩ ⟨v,y⟩ hu hv ne eq
    obtain ⟨e,b⟩ := restoreScale p f lin j nz u v x y eq
      (hit _ _ hu _ (by simp)) (hit _ _ hv _ (by simp))
    exact ne (Prod.ext e b)
  have sub : src.map send ⊆ s.values.filter (fun v => decide (Kill p f is v)) := by
    intro w hw
    obtain ⟨⟨v,x⟩,h,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hv,hx⟩ := Salted.memPairs.mp h
    have valid := (s.support v).mp (List.mem_filter.mp hv).1
    refine List.mem_filter.mpr ⟨(s.support _).mpr ?_,_root_.decide_eq_true ?_⟩
    · intro k; simp only [send,putScale]; split
      · exact fun e => a.nd.not_mem_erase (e ▸ hx)
      · exact valid k
    · intro k hk
      have eq : column p (send (v,x)) k = column p v k := by
        funext l; cases l with
        | inl => rfl
        | inr m =>
          have ne : k ≠ p.mixer.anchor j := by intro e; subst k; contradiction
          by_cases e : m = j
          · subst m; simp [column,mix,setScales,unitVec,ne] <;> grind
          · simp [column,mix,setScales,send,putScale,e]
      rw [eq]; exact hit _ _ h k (by simp [hk])
  have bound := nd.length_le_of_subset sub
  rw [List.length_map,Salted.countPairs,List.length_erase_of_mem (a.all 0),Nat.mul_comm] at bound
  exact bound

omit [DecidableEq F] in
theorem scalePower (p : Public Data F) (f : Z F → F) (lin : Lin f) (a : Alphabet F)
    (s : Accepted F) (is : List Pad) (nd : is.Nodup) (loaded : ∀ i ∈ is, Loaded p f i) :
    (a.elems.length - 1)^is.length * count s.values (Kill p f is) ≤ s.values.length := by
  induction is with
  | nil => rw [List.length_nil,Nat.pow_zero,Nat.one_mul]; exact List.length_filter_le _ _
  | cons i is ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (oneScale p f lin a s i is fresh
      (loaded i (by simp)))) (ih d (fun k hk => loaded k (by simp [hk])))

#print axioms scalePower

end Layer.Direct.Witness
