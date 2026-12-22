/- After W375FiberColumn. For a fixed vector of target weights, deleting
   each pad in turn may use a different completion. The first loss must
   need the deleted column and fail to restore it. -/
import W375FiberColumn
namespace Layer.Direct.Group
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F] (G : Group F)

def robust :=
  (∃ u, G.inside u ∧ G.complete u) ∧
  ∀ i, G.invariantAt i ∨ ∃ u, G.inside u ∧ G.redundant i u

omit [DecidableEq F] in
theorem deletion (i : Pad) (u v : Scales F) (good : G.redundant i u)
    (xs : List F) (nd : xs.Nodup) (bad : ∀ x ∈ xs, ¬G.redundant i (line u v x)) :
    xs.length ≤ 1264 := by
  let a := col G.p u i
  let b : MapTo (Q F) F := fun r => diffMap (setScales G.p u) v (reserve i r)
  have lin : LinearMap a := by
    intro k r t; unfold a col; rw [reserveLin i,matrixLinear _]
  have bl : LinearMap b := by
    intro k r t; unfold b; rw [reserveLin i,diffLinear _ _]
  have inc : Contains G.qs a b := by
    intro r
    obtain ⟨z,hz⟩ := good (mix (setScales G.p u).mixer
      (fun j => (u j + v j)*reserve i r (G.p.mixer.anchor j)) (fun _ => 0))
    exact ⟨z,fun q hq => (hz q hq).trans (diffSignal (setScales G.p u) v (reserve i r) q).symm⟩
  apply Nat.le_trans _ G.small
  apply lossOnLine G.qs a b lin bl inc xs nd
  intro x hx yes
  apply bad x hx
  intro z
  obtain ⟨r,hr⟩ := good z
  obtain ⟨w,hw⟩ := yes r
  have eq : col G.p (line u v x) i = pencil a b x := by
    funext r; exact congrFun (RandomMixer.equation (setScales G.p u) v x) (reserve i r)
  exact ⟨w,fun q hq => by rw [eq]; exact (hw q hq).trans (hr q hq)⟩

omit [IsCharP F 2] [DecidableEq F] in
theorem restoreColumn (i : Pad) (v : Scales F) (h : G.redundant i v) : G.complete v := by
  intro z
  obtain ⟨r,hr⟩ := h z
  exact ⟨reserve i r,hr⟩

theorem cost (e : Experiment F) (s : Accepted F) (ok : G.robust) (i : Pad) :
    count s.values (fun v => G.inside v ∧ G.first i v) * (width*width) ≤
      count s.values G.inside * 1264 := by
  rcases ok.2 i with safe|⟨u,hu,good⟩
  · have z : count s.values (fun v => G.inside v ∧ G.first i v) = 0 := by
      unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro v _
        simp only [decide_eq_true_eq]
        exact fun h => G.neverFirst i safe v h.1 h.2)]
      rfl
    rw [z]; simp
  have one := fiberSweep e s G.p G.g G.b (G.pivotAt i) (G.first i)
    (fun v => ¬G.redundant i v) 1 (G.keeps i) (fun v x _ => G.stable i v x)
    (by
      intro v x hv h red
      unfold redundant at red
      rw [awayCol _ _ _ _ (G.away i v x)] at red
      exact h.2 ⟨v,rfl,hv,G.restoreColumn i v red⟩)
    (by
      intro v hv xs nd bad
      match xs with
      | [] => simp
      | [_] => simp
      | x::y::ys =>
        have eq := G.uniqueLoss i v hv x y (bad x (by simp)) (bad y (by simp))
        exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq))).elim)
  have two := fiberSweep e s G.p G.g G.b (fun _ => u) (fun v => ¬G.redundant i v)
    (fun _ => True) 1264 (fun _ _ => hu) (fun _ _ _ => rfl)
    (fun _ _ _ _ => trivial) (fun v _ => G.deletion i u v good)
  simp only [and_true] at two
  rw [Nat.mul_one] at one
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ one) two

theorem scaleLoss (e : Experiment F) (s : Accepted F) (ok : G.robust) :
    2^234 * count s.values (fun v => G.inside v ∧ ¬G.complete v) ≤ count s.values G.inside := by
  have base := ok.1
  have b := Coverage.union s.values (fun v => G.inside v ∧ ¬G.complete v)
    (fun n v => G.inside v ∧ G.first ⟨n%2048,by omega⟩ v) 2048
    (count s.values G.inside * 1264 / (width*width)) (by
      intro v _ hv
      obtain ⟨i,hi⟩ := G.locate v base hv.2
      refine ⟨i.val,i.isLt,hv.1,?_⟩
      simpa only [Nat.mod_eq_of_lt i.isLt,Fin.eta] using hi)
    (fun n _ => (Nat.le_div_iff_mul_le (by decide : 0 < width*width)).2
      (G.cost e s ok ⟨n%2048,by omega⟩))
  unfold width at b
  omega

#print axioms scaleLoss
end Layer.Direct.Group
