/- Pad deletion and variation of a single pad column. Check after
   W375ScaleCount. A reserved pad is set to zero only in a linear
   correction, never in the distribution sampled by the prover. -/
import W375ScaleCount
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {I F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 800000

omit [Field F] [IsCharP F 2] in
theorem compose {qs : List I} {a b c : MapTo I F} (ab : Contains qs a b)
    (bc : Contains qs b c) : Contains qs a c := by
  intro r
  obtain ⟨v,h⟩ := bc r
  obtain ⟨u,g⟩ := ab v
  exact ⟨u,fun j hj => (g j hj).trans (h j hj)⟩

def reserve (i : Pad) (r : Pads F) : Pads F := fun j => if i = j then 0 else r j

omit [IsCharP F 2] in
theorem reserveLin (i : Pad) : LinearMap (reserve (F:=F) i) := by
  intro k a b; funext j
  unfold axpy reserve
  split <;> grind

def col (p : Public Data F) (v : Scales F) (i : Pad) : MapTo (Q F) F :=
  fun r => matrix (setScales p v) (reserve i r)

def Away (p : Public Data F) (i : Pad) (u v : Scales F) :=
  ∀ j, p.mixer.anchor j ≠ i → u j = v j

omit [IsCharP F 2] in
theorem awayCol (p : Public Data F) (i : Pad) (u v : Scales F) (same : Away p i u v) :
    col p u i = col p v i := by
  funext r q
  have e : mix (setScales p u).mixer (fun _ => 0) (reserve i r) =
      mix (setScales p v).mixer (fun _ => 0) (reserve i r) := by
    funext j
    cases j with
    | inl => rfl
    | inr d =>
      simp only [mix,setScales,reserve]
      by_cases h : p.mixer.anchor d = i
      · simp [h] <;> grind
      · rw [same d h]; rfl
  unfold col matrix noise; rw [e]

def spans (p : Public Data F) (s : Wide F) (v : Scales F) :=
  Contains (freeRows s 0) (matrix (setScales p v)) (matrix p)

def spare (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F) :=
  Contains (freeRows s 0) (col p v i) (matrix p)

omit [IsCharP F 2] in
theorem spareSpans (p : Public Data F) (s : Wide F) (i : Pad) (v : Scales F)
    (h : spare p s i v) : spans p s v := by
  intro r
  obtain ⟨u,e⟩ := h r
  exact ⟨reserve i u,e⟩

-- Vary all remaining scales about a working deletion. The direction
-- belongs to the old image even when its endpoints use different scales.
theorem spareLine [DecidableEq F] (p : Public Data F) (s : Wide F)
    (ok : fixedOK p s = true) (rank : independent p s 0)
    (i : Pad) (u v : Scales F) (base : spare p s i u)
    (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬spare p s i (line u v x)) : xs.length ≤ 1264 := by
  let a := col p u i
  let b : MapTo (Q F) F := fun r => diffMap (setScales p u) v (reserve i r)
  have lin : LinearMap a := by
    intro k r t; unfold a col; rw [reserveLin i,matrixLinear _]
  have bl : LinearMap b := by
    intro k r t; unfold b; rw [reserveLin i,diffLinear _ _]
  have inc : Contains (freeRows s 0) a b := by
    apply compose base
    intro r
    obtain ⟨y,hy⟩ := changeWithin p s u ok rank (reserve i r)
    obtain ⟨z,hz⟩ := changeWithin p s v ok rank (reserve i r)
    refine ⟨axpy 1 y z,?_⟩
    intro j hj
    rw [matrixLinear p]
    change 1*matrix p y j + matrix p z j = _
    rw [hy j hj,hz j hj]
    simp only [b,diffMap,axpy,setScales]; grind
  have bd := lossOnLine (freeRows s 0) a b lin bl inc xs nd (by
    intro x hx good
    apply bad x hx
    have e : col p (line u v x) i = pencil a b x := by
      funext r
      exact congrFun (equation (setScales p u) v x) (reserve i r)
    unfold spare; rw [e]
    exact compose good base)
  rw [freeRows,List.length_append,List.length_ofFn,(sizes s 0).1] at bd
  exact bd

-- Along a single column the change depends only on r i. The denominator
-- in the rank-one update has at most one zero.
theorem columnLoss (p : Public Data F) (qs : List (Q F))
    (i : Pad) (u v : Scales F) (same : Away p i u v)
    (inc : Contains qs (matrix (setScales p u)) (diffMap (setScales p u) v))
    (x y : F) (bad : ∀ t, t = x ∨ t = y →
      ¬Contains qs (matrix (setScales p (line u v t))) (matrix (setScales p u))) :
    x = y := by
  let b := diffMap (setScales p u) v
  let e : Pads F := fun j => if j = i then 1 else 0
  let a := matrix (setScales p u)
  have scalar (r : Pads F) (q : Q F) : b r q = r i * b e q := by
    unfold b
    rw [diffSignal,diffSignal]
    have h : mix (setScales p u).mixer
        (fun j => ((setScales p u).mixer.scale j + v j)*r ((setScales p u).mixer.anchor j))
        (fun _ => 0) = axpy (r i)
        (mix (setScales p u).mixer
          (fun j => ((setScales p u).mixer.scale j + v j)*e ((setScales p u).mixer.anchor j))
          (fun _ => 0)) (fun _ => 0) := by
      funext k
      cases k with
      | inl => simp only [mix,axpy]; grind
      | inr j =>
        simp only [mix,setScales,e,axpy]
        split
        next h => rw [h]; grind
        next h => have := same j h; grind
    unfold signal
    rw [h]
    induction q.row with
    | nil => simp only [dot]; grind
    | cons t l ih => cases t; simp only [dot,axpy] at *; grind
  obtain ⟨z,hz⟩ := inc e
  have fail (t : F) (ht : t = x ∨ t = y) : 1+t*z i = 0 := by
    apply Classical.byContradiction
    intro nz
    apply bad t ht
    have eq : matrix (setScales p (line u v t)) = pencil a b t :=
      equation (setScales p u) v t
    rw [eq]
    intro r
    let c := t*r i*(1+t*z i)⁻¹
    have algebra : t*(c*z i+r i)+c = 0 := by
      have := Field.inv_mul_cancel nz
      unfold c; grind
    refine ⟨axpy c z r,?_⟩
    intro q hq
    have lin : LinearMap a := matrixLinear _
    rw [pencil]
    change t*b (axpy c z r) q + a (axpy c z r) q = _
    rw [lin,scalar]
    have h : a z q = b e q := hz q hq
    simp only [axpy,h]; grind
  have fx := fail x (.inl rfl)
  have fy := fail y (.inr rfl)
  have nz : z i ≠ 0 := by intro h; grind
  have := Field.inv_mul_cancel nz
  grind

theorem oneColumn [DecidableEq F] (p : Public Data F) (s : Wide F)
    (ok : fixedOK p s = true) (rank : independent p s 0)
    (i : Pad) (u v : Scales F) (same : Away p i u v) (base : spans p s u)
    (x y : F) (hx : ¬spans p s (line u v x)) (hy : ¬spans p s (line u v y)) :
    x = y := by
  apply columnLoss p (freeRows s 0) i u v same _ x y
  · intro t ht good
    have h : spans p s (line u v t) := compose good base
    rcases ht with rfl|rfl
    · exact hx h
    · exact hy h
  · intro e
    obtain ⟨c,hc⟩ := changeWithin p s u ok rank e
    obtain ⟨d,hd⟩ := changeWithin p s v ok rank e
    obtain ⟨z,hz⟩ := base (axpy 1 c d)
    refine ⟨z,?_⟩
    intro q hq
    have h := hz q hq
    rw [matrixLinear p] at h
    simp only [axpy,hc q hq,hd q hq] at h
    rw [h]
    simp only [diffMap,axpy,setScales]; grind

#print axioms oneColumn
end Layer.RandomMixer
